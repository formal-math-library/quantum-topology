import Canon.Lemmas.FurtherNotions.FermionTwist.LocalSystem.Operators

/-!
# Maps of local systems

## Main definitions

* `FurtherNotions.LocalSystem.Map f L M`: maps from the pullback of the local system `L` along the
  morphism `f` to the local system `M`.
* `FurtherNotions.LocalSystem.Map.pullback`: the pullback of functions with values in `L`.

## Main results

* `FurtherNotions.LocalSystem.Map.isPullback_pullback`: isomorphisms give pullbacks of families.
-/

open TopologicalSpace Set Filter
open scoped Topology

noncomputable section

universe u

namespace FurtherNotions.LocalSystem

open Supermanifold ModuleSheaf

variable {T S : Supermanifold.{u}} {f : Supermanifold.Hom T S}

theorem app_real_smul {V : ModuleSheaf S} {W : ModuleSheaf T} (φ : Cohomomorphism f V W)
    {U : Opens S.space} (c : ℝ) (x : V.sections U) : φ.app U (c • x) = c • φ.app U x := by
  rw [← algebraMap_smul (S.functions U), φ.app_smul,
    ← algebraMap_smul (T.functions (Opens.comap f.toContinuousMap U)) c (φ.app U x)]
  exact congrArg (· • φ.app U x) ((f.pullback U).toAlgHom.commutes c)

/-- A map from the pullback of the local system `L` along `f` to the local system `M`. -/
structure Map (f : Supermanifold.Hom T S) (L : LocalSystem S) (M : LocalSystem T) where
  /-- The map of the fibres. -/
  app : ∀ t, L.fibre (f t) →ₗ[ℝ] M.fibre t
  app_parity : ∀ t x, app t (L.parity (f t) x) = M.parity t (app t x)
  app_move : ∀ t, ∀ᶠ r in 𝓝 t, ∀ x, M.move t r (app t x) = app r (L.move (f t) (f r) x)

namespace Map

variable {L : LocalSystem S} {M : LocalSystem T} (φ : Map f L M) {U : Opens S.space}
  {W : Opens T.space}

/-- The image of a flat section. -/
def onFlat (h : W ≤ Opens.comap f.toContinuousMap U) : L.FlatSection U →ₗ[ℝ] M.FlatSection W where
  toFun e := ⟨fun t => φ.app t (e.1 ⟨f t, h t.2⟩), fun t => by
    have hf : Continuous fun r : W => (⟨f r, h r.2⟩ : U) := by fun_prop
    filter_upwards [hf.continuousAt.eventually (e.2 ⟨f t, h t.2⟩),
      continuous_subtype_val.continuousAt.eventually (φ.app_move t)] with r he hr
    exact (hr _).trans (congrArg (φ.app r) he)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul _ _ _)

theorem onFlat_flip (h : W ≤ Opens.comap f.toContinuousMap U) (e : L.FlatSection U) :
    φ.onFlat h e.flip = (φ.onFlat h e).flip :=
  Subtype.ext (funext fun _ => φ.app_parity _ _)

/-- The images of flat sections as functions with values in `M`. -/
def flatMap : FlatMap f L M.sheaf ⊤ where
  app _ h := M.flat.comp (φ.onFlat h)
  natural _ _ _ _ _ _ := rfl

variable (U) in
/-- The pullback of functions with values in a local system, as a linear map. -/
def pull : L.sheaf.sections U →ₗ[ℝ] M.sheaf.sections (Opens.comap f.toContinuousMap U) :=
  φ.flatMap.extend le_top le_rfl

theorem restrict_pull {V : Opens S.space} (h : V ≤ U) (x : L.sheaf.sections U) :
    M.sheaf.restrict (OrderHomClass.mono (Opens.comap f.toContinuousMap) h) (φ.pull U x) =
      φ.pull V (L.sheaf.restrict h x) :=
  φ.flatMap.restrict_extend le_top le_rfl h _ le_rfl x

theorem pull_smul_flat (a : S.functions U) (e : L.FlatSection U) :
    φ.pull U (a • L.flat e) = f.pullback U a • M.flat (φ.onFlat le_rfl e) := by
  rw [pull, FlatMap.extend_smul, FlatMap.extend_flat, T.restrict_refl]
  rfl

/-- The pullback of functions with values in a local system. -/
def pullback (φ : Map f L M) : Cohomomorphism f L.sheaf M.sheaf where
  app U := (φ.pull U).toAddMonoidHom
  continuous U :=
    FlatMap.continuous_extend (fun _ _ _ => continuous_const) continuous_id le_top le_rfl
  natural h x := (φ.restrict_pull h x).symm
  app_smul U a x := by
    have h := φ.flatMap.extend_smul le_top (le_refl (Opens.comap f.toContinuousMap U)) a x
    rwa [T.restrict_refl] at h
  app_parity U x := by
    refine ext_flat (N := M.sheaf) (F := fun V _ => (φ.pull V).toAddMonoidHom.comp
        (L.sheaf.parity V).toAddMonoidHom) (G := fun V _ => (M.sheaf.parity _).toAddMonoidHom.comp
          (φ.pull V).toAddMonoidHom) (fun h _ x => ?_) (fun h _ x => ?_) (fun V _ a e => ?_) x
    · exact (φ.restrict_pull h _).trans (congrArg _ (L.sheaf.restrict_parity h x))
    · exact (M.sheaf.restrict_parity _ _).trans (congrArg _ (φ.restrict_pull h x))
    · change φ.pull V (L.sheaf.parity V (a • L.flat e)) = M.sheaf.parity _ (φ.pull V (a • L.flat e))
      rw [L.sheaf.parity_smul, parity_flat, pull_smul_flat, pull_smul_flat, M.sheaf.parity_smul,
        parity_flat, onFlat_flip, ← (f.pullback V).map_parity]

theorem pullback_flat (e : L.FlatSection U) :
    φ.pullback.app U (L.flat e) = M.flat (φ.onFlat le_rfl e) :=
  φ.flatMap.extend_flat le_top le_rfl e

theorem isPullback_pullback (h : ∀ t, Function.Bijective (φ.app t)) : φ.pullback.IsPullback := by
  intro W' ψ
  let i t : L.fibre (f t) ≃ₗ[ℝ] M.fibre t := .ofBijective (φ.app t) (h t)
  let q t : M.fibre t →ₗ[ℝ] W'.sections (Opens.comap f.toContinuousMap (L.near (f t))) :=
    { toFun := fun x => ψ.app _ (L.flat (L.extend (f t) ((i t).symm x)))
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun c x => by
        rw [map_smul, map_smul, map_smul, app_real_smul, RingHom.id_apply] }
  have hψ {U : Opens S.space} (e : L.FlatSection U) {t : T.space} (ht : f t ∈ U) {x : M.fibre t}
      (hx : x = φ.app t (e.1 ⟨f t, ht⟩)) : EqNear W' t (ψ.app U (L.flat e)) (q t x) :=
    (eqNear_flat ht (L.mem_near _) (((L.move_self _ _).trans
      ((i t).symm_apply_eq.2 hx)).symm)).cohomomorphism ψ
  obtain ⟨F, hF, hu⟩ := existsUnique_operator (L := M) (N := W') (q := q)
    (fun t => L.mem_near (f t)) (fun t => by
      filter_upwards [φ.app_move t, (Opens.comap f.toContinuousMap (L.near (f t))).2.mem_nhds
        (L.mem_near (f t))] with r hr hr' x
      exact hψ _ hr' ((congrArg (M.move t r) ((i t).apply_symm_apply x).symm).trans (hr _)))
    fun t x => by
      have h := hψ (L.extend (f t) ((i t).symm x)).flip (L.mem_near (f t)) (x := M.parity t x)
        (Eq.trans (congrArg (M.parity t) (((i t).apply_symm_apply x).symm.trans
          (congrArg (φ.app t) (L.move_self _ _).symm))) (φ.app_parity t _).symm)
      rwa [← parity_flat, ψ.app_parity] at h
  refine ⟨F, fun U x => ?_, fun F' hF' => hu F' fun W e t => ?_⟩
  · refine ext_flat (F := fun V _ => (F.app _).toAddMonoidHom.comp (φ.pullback.app V))
      (G := fun V _ => ψ.app V) (fun h _ x => ?_) (fun h _ x => (ψ.natural h x).symm)
        (fun V _ a e => ?_) x
    · exact (F.natural _ _).symm.trans (congrArg (F.app _) (φ.restrict_pull h x))
    · refine (congrArg (F.app _) (φ.pull_smul_flat a e)).trans ((F.map_smul _ _ _).trans ?_)
      exact (congrArg _ ((hF _ _).eq fun t => hψ e t.2 rfl)).trans (ψ.app_smul V a _).symm
  · refine (eqNear_flat (e' := φ.onFlat le_rfl (L.extend (f t) ((i t).symm (e.1 t)))) t.2
      (L.mem_near (f t)) ?_).operator F' |>.trans ?_
    · exact ((congrArg (φ.app t) (L.move_self _ _)).trans ((i t).apply_symm_apply _)).symm
    · refine .of_restrict le_rfl (L.mem_near (f t)) ((W'.restrict_refl _ _).trans ?_)
      exact (congrArg (F'.app _) (φ.pullback_flat _).symm).trans (hF' _ _)

end Map

end FurtherNotions.LocalSystem

end
