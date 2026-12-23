import Canon.Lemmas.InfinityCat.CoherentApex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Replacing the apex of maps to a coherent nerve

A map `h : L ⟶ N C` to the coherent nerve of a simplicial category, with a map `τ : L ⟶ Δ[1]`
such that `h` is constant at the vertex of `m` on the simplices over `1`, becomes under a
transfer from `m` to `m'` a map that is constant at the vertex of `m'` on these simplices and
agrees with `h` on those over `0`.

## Main definitions and results

* `CoherentNerve.IsConstantAtOne T h τ`: the hypothesis on `h`.
* `CoherentNerve.ApexTransfer.nerveMap`: the new map.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The vertex of the coherent nerve of an object. -/
noncomputable abbrev vertexOf (m : C) : (SimplicialNerve C) _⦋0⦌ :=
  (ofNerve C).app (op ⦋0⦌) (nerveEquiv.symm m)

variable {L L' : SSet.{max u v}}

/-- The monotone map to `{0, 1}` that a map to `Δ[1]` gives on the vertices of a simplex. -/
def thr.{a, b} {K : SSet.{b}} (τ : K ⟶ Δ[1]) {d : SimplexCategoryᵒᵖ} (x : K.obj d) :
    ULift.{a} (Fin (d.unop.len + 1)) →o Fin 2 :=
  (SSet.stdSimplex.objEquiv (τ.app d x)).toOrderHom.comp ⟨ULift.down, fun _ _ h => h⟩

theorem thr_map.{a, b} {K : SSet.{b}} (τ : K ⟶ Δ[1]) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (x : K.obj d) :
    thr.{a, b} τ (K.map θ x) = (thr τ x).comp θ.unop.toOrderHom.uliftMap := by
  unfold thr
  rw [NatTrans.naturality_apply]
  rfl

namespace ApexTransfer

variable {m m' : C} (T : ApexTransfer m m')

/-- The map `h` takes the vertices over `0` to objects with the property of the transfer, and
the simplices over `1` to the degeneracies of the vertex of `m`. -/
structure IsConstantAtOne (h : L ⟶ SimplicialNerve C) (τ : L ⟶ Δ[1]) : Prop where
  bot : ∀ v : L _⦋0⦌, τ.app _ v = SSet.stdSimplex.obj₀Equiv.symm 0 →
    T.P ((show EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C from
      h.app _ v).obj ⟨ULift.up 0⟩)
  top : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d), (∀ a, thr.{v, max u v} τ x a = 1) →
    h.app d x = (SimplicialNerve C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf m)

theorem IsConstantAtOne.comp {T : ApexTransfer m m'} {h : L ⟶ SimplicialNerve C} {τ : L ⟶ Δ[1]}
    (H : T.IsConstantAtOne h τ) (f : L' ⟶ L) : T.IsConstantAtOne (f ≫ h) (f ≫ τ) :=
  ⟨fun v hv => H.bot (f.app _ v) hv, fun d x hx => H.top d (f.app d x) hx⟩

end ApexTransfer

/-- The values of the vertex of `m` on all chains are identities of `m`. -/
theorem vertexOf_sigma (m : C) (i j : ULift.{v} (Fin 1)) {d : SimplexCategoryᵒᵖ}
    (w : (Chains i j).obj d) :
    (⟨(vertexOf m).obj ⟨i⟩, (vertexOf m).obj ⟨j⟩, ((vertexOf m).map ⟨i⟩ ⟨j⟩).app d w⟩ :
        Σ A B : C, (sHom A B).obj d) = ⟨m, m, sId m d⟩ := by
  have : Subsingleton (ULift.{v} (Fin 1)) := ⟨fun a b => ULift.ext _ _ (Subsingleton.elim _ _)⟩
  obtain rfl : i = j := Subsingleton.elim _ _
  obtain rfl : w = Chains.id i d := Chains.ext fun k => by
    rw [Chains.id_obj]
    ext z
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim i z ▸ (w.obj k).left⟩
  exact congrArg (fun z => (⟨_, _, z⟩ : Σ A B : C, (sHom A B).obj d))
    (map_app_id (vertexOf m) i d)

/-- The values of a simplicial functor on two chains with the same sets and equal ends. -/
theorem map_app_sigma_congr {J : Type v} [LinearOrder J]
    (σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) {a b a' b' : J}
    {d : SimplexCategoryᵒᵖ} (v : (Chains a b).obj d) (v' : (Chains a' b').obj d)
    (ha : a' = a) (hb : b' = b) (h : ∀ k, (v'.obj k).I = (v.obj k).I) :
    (⟨σ.obj ⟨a'⟩, σ.obj ⟨b'⟩, (σ.map ⟨a'⟩ ⟨b'⟩).app d v'⟩ : Σ A B : C, (sHom A B).obj d) =
      ⟨σ.obj ⟨a⟩, σ.obj ⟨b⟩, (σ.map ⟨a⟩ ⟨b⟩).app d v⟩ := by
  subst ha hb
  rw [Chains.ext h]

namespace ApexTransfer

variable {m m' : C} {T : ApexTransfer m m'} {h : L ⟶ SimplicialNerve C} {τ : L ⟶ Δ[1]}

/-- The simplices of such a map have the apex `m` on their part over `1`. -/
theorem IsConstantAtOne.isApexed (H : T.IsConstantAtOne h τ) {d : SimplexCategoryᵒᵖ}
    (x : L.obj d) : T.IsApexed (h.app d x) (thr τ x) := by
  constructor
  · intro a ha
    have hv : τ.app _ (L.map (SimplexCategory.const ⦋0⦌ d.unop a.down).op x) =
        SSet.stdSimplex.obj₀Equiv.symm 0 := by
      refine SSet.stdSimplex.obj₀Equiv.injective ?_
      rw [Equiv.apply_symm_apply, NatTrans.naturality_apply]
      exact ha
    have h1 := H.bot _ hv
    rw [NatTrans.naturality_apply] at h1
    exact h1
  · intro a b d' v ha hb
    let θ : d.unop ⟶ d.unop := SimplexCategory.Hom.mk
      ⟨fun c => max a.down c, fun _ _ hc => max_le_max le_rfl hc⟩
    have hab : a ≤ b := SimplicialThickening.Path.le (v.obj 0)
    have hθ : ∀ c, a ≤ c → θ.toOrderHom.uliftMap c = c := fun c hc =>
      ULift.ext _ _ (max_eq_right hc)
    have hone : ∀ c, thr.{v, max u v} τ (L.map θ.op x) c = 1 := fun c => by
      rw [thr_map]
      refine le_antisymm (Fin.le_last _) ?_
      exact ha.symm.le.trans ((thr τ x).monotone (ULift.up_le.2 (le_max_left a.down c.down)))
    have hx := H.top d _ hone
    rw [NatTrans.naturality_apply] at hx
    refine (map_app_sigma_congr (h.app d x) v (Chains.push θ.toOrderHom.uliftMap v) (hθ a le_rfl)
      (hθ b hab) fun k => ?_).symm.trans ?_
    · rw [Chains.push_obj]
      exact Set.image_congr (fun c hc => hθ c ((v.obj k).left_le c hc)) |>.trans (Set.image_id' _)
    · refine Eq.trans (congrArg (fun F : EnrichedFunctor SSet.{v}
        (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) C =>
          (⟨F.obj ⟨a⟩, F.obj ⟨b⟩, (F.map ⟨a⟩ ⟨b⟩).app d' v⟩ : Σ A B : C, (sHom A B).obj d')) hx) ?_
      exact vertexOf_sigma m _ _
        (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap v)

variable (T) in
/-- The map with the new apex. -/
noncomputable def nerveMap (h : L ⟶ SimplicialNerve C) (τ : L ⟶ Δ[1])
    (H : T.IsConstantAtOne h τ) : L ⟶ SimplicialNerve C where
  app d := ↾fun x => T.functor (H.isApexed x)
  naturality d d' θ := by
    ext x
    have key : ∀ (σ' : EnrichedFunctor SSet.{v}
        (SimplicialThickening (ULift.{v} (Fin (d'.unop.len + 1)))) C)
        (t' : ULift.{v} (Fin (d'.unop.len + 1)) →o Fin 2) (p : T.IsApexed σ' t'),
        σ' = (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap).comp SSet (h.app d x) →
        t' = (thr τ x).comp θ.unop.toOrderHom.uliftMap →
        T.functor p = (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap).comp SSet
          (T.functor (H.isApexed x)) := by
      rintro σ' t' p rfl rfl
      exact T.functor_comap (H.isApexed x) _ p
    exact key _ _ _ (NatTrans.naturality_apply h θ x) (thr_map τ θ x)

/-- The map with the new apex commutes with maps into its source. -/
theorem comp_nerveMap (H : T.IsConstantAtOne h τ) (f : L' ⟶ L) :
    f ≫ T.nerveMap h τ H = T.nerveMap (f ≫ h) (f ≫ τ) (H.comp f) :=
  rfl

/-- The map with the new apex is constant at the vertex of `m'` on the simplices over `1`. -/
theorem nerveMap_app_of_one (H : T.IsConstantAtOne h τ) {d : SimplexCategoryᵒᵖ} (x : L.obj d)
    (hx : ∀ a, thr.{v, max u v} τ x a = 1) :
    (T.nerveMap h τ H).app d x =
      (SimplicialNerve C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf m') := by
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d' w => ?_
  change (⟨(T.functor (H.isApexed x)).obj ⟨i⟩, (T.functor (H.isApexed x)).obj ⟨j⟩,
    ((T.functor (H.isApexed x)).map ⟨i⟩ ⟨j⟩).app d' w⟩ : Σ A B : C, (sHom A B).obj d') = _
  refine (T.functor_sigma (H.isApexed x) i j
    ((thr τ x).monotone (SimplicialThickening.Path.le
      ((w : ComposableArrows _ _).obj 0))) w).trans ?_
  refine (sigma_apexApp_one (hx _) _ _ _ _).trans ?_
  exact (vertexOf_sigma m' _ _
    (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap w)).symm

/-- The map with the new apex agrees with the given one on the simplices over `0`. -/
theorem nerveMap_app_of_zero (H : T.IsConstantAtOne h τ) {d : SimplexCategoryᵒᵖ} (x : L.obj d)
    (hx : ∀ a, thr.{v, max u v} τ x a = 0) : (T.nerveMap h τ H).app d x = h.app d x := by
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d' w => ?_
  change (⟨(T.functor (H.isApexed x)).obj ⟨i⟩, (T.functor (H.isApexed x)).obj ⟨j⟩,
    ((T.functor (H.isApexed x)).map ⟨i⟩ ⟨j⟩).app d' w⟩ : Σ A B : C, (sHom A B).obj d') = _
  refine (T.functor_sigma (H.isApexed x) i j
    ((thr τ x).monotone (SimplicialThickening.Path.le
      ((w : ComposableArrows _ _).obj 0))) w).trans ?_
  exact sigma_apexApp_zero (hx _) (hx _) _ _ _ _

/-- A transfer followed by a transfer back that undoes it gives back the map. -/
theorem nerveMap_nerveMap {T' : ApexTransfer m' m}
    (hTT : ∀ {x : C} (hx : T.P x) (hx' : T'.P x) {d : SimplexCategoryᵒᵖ}
      (w : (sHom x m).obj d), T'.map hx' (T.map hx w) = w)
    (H : T.IsConstantAtOne h τ) (H' : T'.IsConstantAtOne (T.nerveMap h τ H) τ) :
    T'.nerveMap (T.nerveMap h τ H) τ H' = h := by
  ext d x
  exact functor_functor hTT (H.isApexed x) (H'.isApexed x)

end ApexTransfer

end CoherentNerve
