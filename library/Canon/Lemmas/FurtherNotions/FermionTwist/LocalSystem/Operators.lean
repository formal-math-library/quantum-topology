import Canon.Lemmas.FurtherNotions.FermionTwist.LocalSystem.Extension

/-!
# Operators given on the fibres

## Main definitions

* `FurtherNotions.EqNear N s y y'`: the sections `y` and `y'` of the family `N` agree near `s`.

## Main results

* `FurtherNotions.LocalSystem.existsUnique_operator`: linear maps from the fibres of a local system to
  sections of a family near the points define a linear operator on the functions with values in the
  local system, if they are compatible with the movement of vectors.
-/

open TopologicalSpace Set Filter
open scoped Topology

noncomputable section

universe u

namespace FurtherNotions

open Supermanifold ModuleSheaf

variable {S : Supermanifold.{u}} {N : ModuleSheaf S} {U V W : Opens S.space} {s : S.space}

/-- Two sections agree near a point. -/
def EqNear (N : ModuleSheaf S) (s : S.space) (y : N.sections U) (z : N.sections V) : Prop :=
  ∃ (W : Opens S.space) (h : W ≤ U) (h' : W ≤ V), s ∈ W ∧ N.restrict h y = N.restrict h' z

namespace EqNear

variable {y y' : N.sections U} {z z' : N.sections V} {w : N.sections W}

theorem symm (h : EqNear N s y z) : EqNear N s z y := by
  obtain ⟨O, h, h', hs, e⟩ := h
  exact ⟨O, h', h, hs, e.symm⟩

theorem mono (h : EqNear N s y z) {O : Opens S.space} (hs : s ∈ O) :
    ∃ (W : Opens S.space) (_ : W ≤ O) (h : W ≤ U) (h' : W ≤ V),
      s ∈ W ∧ N.restrict h y = N.restrict h' z := by
  obtain ⟨W, h, h', hs', e⟩ := h
  have e' := congrArg (N.restrict (inf_le_right : O ⊓ W ≤ W)) e
  rw [N.restrict_restrict, N.restrict_restrict] at e'
  exact ⟨O ⊓ W, inf_le_left, _, _, ⟨hs, hs'⟩, e'⟩

theorem trans (h : EqNear N s y z) (k : EqNear N s z w) : EqNear N s y w := by
  obtain ⟨O, h, h', hs, e⟩ := h
  obtain ⟨O', i, k, k', hs', e'⟩ := k.mono hs
  have e'' := congrArg (N.restrict i) e
  rw [N.restrict_restrict, N.restrict_restrict] at e''
  exact ⟨O', _, k', hs', e''.trans e'⟩

theorem of_restrict (h : V ≤ U) (hs : s ∈ V) (e : N.restrict h y = z) : EqNear N s y z :=
  ⟨V, h, le_rfl, hs, e.trans (N.restrict_refl V z).symm⟩

theorem refl (y : N.sections U) (hs : s ∈ U) : EqNear N s y y :=
  ⟨U, le_rfl, le_rfl, hs, rfl⟩

theorem zero (hs : s ∈ U) (hs' : s ∈ V) : EqNear N s (0 : N.sections U) (0 : N.sections V) :=
  ⟨U ⊓ V, inf_le_left, inf_le_right, ⟨hs, hs'⟩, (map_zero _).trans (map_zero _).symm⟩

theorem add (h : EqNear N s y z) (k : EqNear N s y' z') : EqNear N s (y + y') (z + z') := by
  obtain ⟨O, h, h', hs, e⟩ := h
  obtain ⟨O', i, k, k', hs', e'⟩ := k.mono hs
  have e'' := congrArg (N.restrict i) e
  rw [N.restrict_restrict, N.restrict_restrict] at e''
  exact ⟨O', k, k', hs', (map_add _ _ _).trans ((congrArg₂ (· + ·) e'' e').trans
    (map_add _ _ _).symm)⟩

theorem smul (h : EqNear N s y z) (c : ℝ) : EqNear N s (c • y) (c • z) := by
  obtain ⟨O, h, h', hs, e⟩ := h
  exact ⟨O, h, h', hs, (map_smul _ _ _).trans ((congrArg (c • ·) e).trans (map_smul _ _ _).symm)⟩

theorem parity (h : EqNear N s y z) : EqNear N s (N.parity U y) (N.parity V z) := by
  obtain ⟨O, h, h', hs, e⟩ := h
  exact ⟨O, h, h', hs, (N.restrict_parity h y).trans ((congrArg (N.parity O) e).trans
    (N.restrict_parity h' z).symm)⟩

theorem operator {N' : ModuleSheaf S} (h : EqNear N s y z) (F : Operator N N') :
    EqNear N' s (F.app U y) (F.app V z) := by
  obtain ⟨O, h, h', hs, e⟩ := h
  exact ⟨O, h, h', hs, (F.natural h y).symm.trans ((congrArg (F.app O) e).trans (F.natural h' z))⟩

theorem cohomomorphism {T : Supermanifold.{u}} {f : Supermanifold.Hom T S} {M : ModuleSheaf T}
    (ψ : Cohomomorphism f N M) {t : T.space} (h : EqNear N (f t) y z) :
    EqNear M t (ψ.app U y) (ψ.app V z) := by
  obtain ⟨O, h, h', hs, e⟩ := h
  exact ⟨Opens.comap f.toContinuousMap O, OrderHomClass.mono _ h, OrderHomClass.mono _ h', hs,
    (ψ.natural h y).symm.trans ((congrArg (ψ.app O) e).trans (ψ.natural h' z))⟩

end EqNear

theorem eq_of_eqNear {y y' : N.sections U} (h : ∀ s ∈ U, EqNear N s y y') : y = y' :=
  N.ext_near fun s hs => by
    obtain ⟨W, hW, _, h⟩ := h s hs
    exact ⟨W, hW, h⟩

namespace LocalSystem

variable {L : LocalSystem S} {O : S.space → Opens S.space}
  {q : ∀ s, L.fibre s →ₗ[ℝ] N.sections (O s)}

/-- Flat sections with the same value at a point agree near it. -/
theorem eqNear_flat {e : L.FlatSection U} {e' : L.FlatSection V} (hs : s ∈ U) (hs' : s ∈ V)
    (h : e.1 ⟨s, hs⟩ = e'.1 ⟨s, hs'⟩) : EqNear L.sheaf s (L.flat e) (L.flat e') := by
  obtain ⟨W, hW, hs, he⟩ := exists_opens (FlatSection.eventually_eq (s := ⟨s, hs, hs'⟩)
    (e := e.restrict inf_le_left) (e' := e'.restrict inf_le_right) h)
  refine ⟨W, hW.trans inf_le_left, hW.trans inf_le_right, hs, ?_⟩
  rw [restrict_flat, restrict_flat]
  exact congrArg L.flat (Subtype.ext (funext he))

/-- A section has, near every point, the value given by the linear maps `q` on the flat section
`e`. -/
def IsImage (q : ∀ s, L.fibre s →ₗ[ℝ] N.sections (O s)) (e : L.FlatSection U) (y : N.sections U) :
    Prop :=
  ∀ s : U, EqNear N s.1 y (q s (e.1 s))

theorem IsImage.restrict {e : L.FlatSection U} {y : N.sections U} (hy : IsImage q e y) (h : V ≤ U) :
    IsImage q (e.restrict h) (N.restrict h y) := fun s =>
  (EqNear.of_restrict h s.2 rfl).symm.trans (hy ⟨s, h s.2⟩)

theorem IsImage.eq {e : L.FlatSection U} {y z : N.sections U} (hy : IsImage q e y)
    (hz : IsImage q e z) : y = z :=
  eq_of_eqNear fun s hs => (hy ⟨s, hs⟩).trans (hz ⟨s, hs⟩).symm

theorem existsUnique_isImage (hO : ∀ s, s ∈ O s)
    (hq : ∀ s, ∀ᶠ t in 𝓝 s, ∀ x, EqNear N t (q s x) (q t (L.move s t x))) (e : L.FlatSection U) :
    ∃! y, IsImage q e y := by
  refine N.existsUnique_of_near (P := fun V h y => IsImage q (e.restrict h) y)
    (fun h _ _ hy => hy.restrict h) (fun y hy s => ?_) fun s hs => ?_
  · obtain ⟨W, hW, hs, hy⟩ := hy s s.2
    exact (EqNear.of_restrict hW hs rfl).trans (hy ⟨s, hs⟩)
  · obtain ⟨W, hW, hs', hm⟩ := exists_opens (s := ⟨s, hs⟩) ((e.2 ⟨s, hs⟩).and
      (continuous_subtype_val.continuousAt.eventually ((hq s).and ((O s).2.mem_nhds (hO s)))))
    refine ⟨W, hW, hs', ⟨N.restrict (fun t ht => (hm ⟨t, ht⟩).2.2) (q s (e.1 ⟨s, hs⟩)),
      fun t => ?_⟩, fun _ _ _ _ hy hz => hy.eq hz⟩
    have h := (hm t).2.1 (e.1 ⟨s, hs⟩)
    rw [(hm t).1] at h
    exact (EqNear.of_restrict _ t.2 rfl).symm.trans h

/-- Operators that agree on flat sections are equal. -/
theorem eq_of_flat {F G : Operator L.sheaf N}
    (h : ∀ (U : Opens S.space) (e : L.FlatSection U), F.app U (L.flat e) = G.app U (L.flat e)) :
    F = G := by
  ext U x
  refine ext_flat (f := .id S) (F := fun V _ => (F.app V).toAddMonoidHom)
    (G := fun V _ => (G.app V).toAddMonoidHom) (fun h _ x => (F.natural h x).symm)
      (fun h _ x => (G.natural h x).symm) (fun V _ a e => ?_) x
  exact (F.map_smul V a _).trans ((congrArg (a • ·) (h V e)).trans (G.map_smul V a _).symm)

/-- Linear maps from the fibres to sections near the points define an operator. -/
theorem existsUnique_operator (hO : ∀ s, s ∈ O s)
    (hq : ∀ s, ∀ᶠ t in 𝓝 s, ∀ x, EqNear N t (q s x) (q t (L.move s t x)))
    (hp : ∀ s x, EqNear N s (N.parity (O s) (q s x)) (q s (L.parity s x))) :
    ∃! F : Operator L.sheaf N,
      ∀ (U : Opens S.space) (e : L.FlatSection U), IsImage q e (F.app U (L.flat e)) := by
  choose y hy hu using fun U : Opens S.space => existsUnique_isImage (U := U) hO hq
  let ψ : FlatMap (.id S) L N ⊤ := {
    app := fun {V W} _ (hV : W ≤ V) =>
      { toFun := fun e => y W (e.restrict hV)
        map_add' := fun e e' => (hu W _ _ fun s => by
          have h := (hy W (e.restrict hV) s).add (hy W (e'.restrict hV) s)
          rwa [← map_add] at h).symm
        map_smul' := fun c e => (hu W _ _ fun s => by
          have h := (hy W (e.restrict hV) s).smul c
          rwa [← map_smul] at h).symm }
    natural := fun h _ _ h' _ e => hu _ _ _ ((hy _ _).restrict h') }
  have hψ (U : Opens S.space) (a : S.functions U) (x : L.sheaf.sections U) :
      ψ.extend le_top (le_refl U) (a • x) = a • ψ.extend le_top (le_refl U) x :=
    (ψ.extend_smul le_top (le_refl U) a x).trans
      (congrArg (· • ψ.extend le_top (le_refl U) x) (S.restrict_refl U a))
  have hψ' (U : Opens S.space) (e : L.FlatSection U) :
      ψ.extend le_top (le_refl U) (L.flat e) = y U e :=
    ψ.extend_flat le_top (le_refl U) e
  let G : Operator L.sheaf N := {
    app := fun U => ψ.extend le_top (le_refl U)
    continuous := fun U =>
      FlatMap.continuous_extend (fun _ _ _ => continuous_const) continuous_id _ _
    natural := fun h x => (ψ.restrict_extend le_top _ h h _ x).symm
    map_smul := hψ
    map_parity := fun U x => by
      refine ext_flat (f := .id S) (N := N)
        (F := fun V _ => ((ψ.extend le_top (le_refl V)).comp (L.sheaf.parity V)).toAddMonoidHom)
        (G := fun V _ => ((N.parity V).comp (ψ.extend le_top (le_refl V))).toAddMonoidHom)
        (fun {V V'} h _ x => (ψ.restrict_extend le_top (le_refl V) h h (le_refl V') _).trans
          (congrArg (ψ.extend le_top (le_refl V')) (L.sheaf.restrict_parity h x)))
        (fun {V V'} h _ x => (N.restrict_parity h _).trans (congrArg (N.parity V')
          (ψ.restrict_extend le_top (le_refl V) h h (le_refl V') x))) (fun V _ a e => ?_) x
      change ψ.extend le_top (le_refl V) (L.sheaf.parity V (a • L.flat e)) =
        N.parity V (ψ.extend le_top (le_refl V) (a • L.flat e))
      rw [L.sheaf.parity_smul, parity_flat, hψ, hψ, N.parity_smul, hψ', hψ']
      exact congrArg (_ • ·) (hu V _ _ fun s => (hy V e s).parity.trans (hp s _)).symm }
  exact ⟨G, fun U e => (hψ' U e).symm ▸ hy U e, fun F hF => eq_of_flat fun U e =>
    (hu U e _ (hF U e)).trans (hψ' U e).symm⟩

end LocalSystem

end FurtherNotions

end
