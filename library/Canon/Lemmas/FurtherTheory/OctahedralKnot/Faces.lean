/-
Straightened tetrahedra through a point of a face.
-/
import Canon.Lemmas.FurtherTheory.OctahedralKnot.Lifts
import Canon.Lemmas.ThreeDIndex.Gluing

/-!
# Lifts with a common side

A point in the open part of a side lies in just the two tetrahedra at that side, and lifts of one
tetrahedron through one point are equal.  So a lift that has the null vectors of a side of another
one at three of its vertices is that lift or is glued to it along the side.

## Main results

* `TuraevViro.IdealDeveloping.eq_or_eq_cross`: the points glued to a point of a side.
* `TuraevViro.IdealDeveloping.eq_or_isGlued`: lifts with a common side.
-/

noncomputable section

open Set
open scoped Manifold
open Hyperbolic Hyperbolic.UpperHalfSpace
open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping

namespace FurtherTheory.OctahedralKnot

section Crossing

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The point glued to a point of the side opposite to `b`. -/
def cross (b : Fin 4) (p : T.Tet × OpenTruncated) : T.Tet × OpenTruncated :=
  ((T.neighbourSide p.1 b).1, permTruncated (T.gluingPerm p.1 b) p.2)

theorem cross_cross (b : Fin 4) (p : T.Tet × OpenTruncated) :
    cross (T.neighbourSide p.1 b).2 (cross b p) = p := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show (T.neighbourSide (T.neighbourSide p.1 b).1 (T.neighbourSide p.1 b).2).1 = p.1
    rw [T.neighbourSide_neighbourSide]
  · funext a
    simp [cross, gluingPerm_neighbourSide]

/-- A step from a point of one side only is the crossing. -/
theorem eq_cross_of_step {p q : T.Tet × OpenTruncated} (h : OpenStep T p q) {b : Fin 4}
    (hb : ∀ a, p.2.1 a = 0 → a = b) : q = cross b p := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  obtain ⟨t, x⟩ := p
  obtain ⟨u, y⟩ := q
  subst h1 h3 h4
  obtain rfl := hb _ h2
  simp [cross, neighbourSide_side_false, gluingPerm_side_false]

/-- A step to a point of one side only comes from the crossing. -/
theorem eq_cross_of_step' {p q : T.Tet × OpenTruncated} (h : OpenStep T p q) {b : Fin 4}
    (hb : ∀ a, q.2.1 a = 0 → a = b) : p = cross b q := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  obtain ⟨t, x⟩ := p
  obtain ⟨u, y⟩ := q
  subst h1 h3 h4
  have : (T.side (f, true)).2 = b := hb _ (by
    rw [← T.perm_apex, permTruncated_apply, Equiv.symm_apply_apply]; exact h2)
  subst this
  refine Prod.ext (by simp [cross, neighbourSide_side_true]) (Subtype.ext (funext fun a => ?_))
  simp [cross, gluingPerm_side_true]

/-- **A point of one side only is glued just to its crossing.** -/
theorem eq_or_eq_cross (hI : ∀ t a, T.ideal t a) {t t' : T.Tet} {x y : OpenTruncated} {b : Fin 4}
    (hb : ∀ a, x.1 a = 0 → a = b)
    (h : interiorPoint hI t x = interiorPoint hI t' y) :
    (t', y) = (t, x) ∨ (t', y) = cross b (t, x) := by
  let c := (T.neighbourSide t b).2
  have hc : ∀ a, (cross (T := T) b (t, x)).2.1 a = 0 → a = c := fun a ha => by
    have := hb _ (show x.1 ((T.gluingPerm t b).symm a) = 0 from ha)
    rw [Equiv.symm_apply_eq, T.gluingPerm_apply_self] at this
    exact this
  have hcc : cross c (cross b (t, x)) = (t, x) := cross_cross b (t, x)
  suffices H : ∀ p q, Relation.EqvGen (OpenStep T) p q →
      ((p = (t, x) ∨ p = cross b (t, x)) ↔ (q = (t, x) ∨ q = cross b (t, x))) from
    (H _ _ ((interiorPoint_eq_iff hI).1 h)).1 (Or.inl rfl)
  intro p q hpq
  induction hpq with
  | rel p q hst =>
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr (eq_cross_of_step hst hb)
      · exact Or.inl ((eq_cross_of_step hst hc).trans hcc)
    · rintro (rfl | rfl)
      · exact Or.inr (eq_cross_of_step' hst hb)
      · exact Or.inl ((eq_cross_of_step' hst hc).trans hcc)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Crossing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}

/-- Lifts through one point lie over one point. -/
theorem interiorPoint_eq_of_map_eq (hI : ∀ t a, T.ideal t a) {L L' : T.Lift S}
    {x y : puncturedTetrahedron} (h : L.map x = L'.map y) :
    interiorPoint hI L.tet ⟨x.1, x.2⟩ = interiorPoint hI L'.tet ⟨y.1, y.2⟩ :=
  Subtype.ext ((L.proj_map x).symm.trans (by rw [h]; exact L'.proj_map y))

/-- Lifts of one tetrahedron through one point are equal. -/
theorem eq_of_map_eq {L L' : T.Lift S} (ht : L'.tet = L.tet) {x : puncturedTetrahedron}
    (h : L.map x = L'.map x) : L = L' := by
  obtain ⟨γ, ⟨hγ, hx⟩, -⟩ := L.existsUnique_deck L' ht
  have h1 : γ = 1 := S.free γ hγ (L.map x) ((hx x).symm.trans h.symm)
  obtain ⟨t, f, hf⟩ := L
  obtain ⟨t', f', hf'⟩ := L'
  obtain rfl : t' = t := ht
  have : f' = f := ContinuousMap.ext fun z => by
    simpa [h1] using hx z
  subst this
  rfl

variable {z : T.Tet → ℂ} {F : FittedDecoration T z}
  {G : T.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
  {L L' : T.Lift S} {g g' : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}

/-- The point of a translate is the combination of its vectors. -/
theorem exists_sheetVector_map (h : IsDeckMap F G L g) (x : puncturedTetrahedron) :
    ∃ s : ℝ, 0 < s ∧ sheetVector (L.map x) =
      s • ∑ a, weight ⟨x.1, x.2⟩ a • linearOf g (linearOf (G L.tet) (F.vec L.tet a)) := by
  refine ⟨(√(UpperHalfSpace.minkowskiPairing (combination (F.vec L.tet) ⟨x.1, x.2⟩)
    (combination (F.vec L.tet) ⟨x.1, x.2⟩)))⁻¹,
    inv_pos.2 (Real.sqrt_pos.2 (combination_sq_pos (F.isDecoration _) _)), ?_⟩
  rw [h.2, ← linearOf_sheetVector, ← linearOf_sheetVector, sheetVector_straighten, map_smul,
    map_smul, combination, map_sum, map_sum]
  simp only [map_smul]

/-- A combination of the vectors of a translate is one of its points. -/
theorem exists_map_eq (h : IsDeckMap F G L g) {X : Hyperbolic.UpperHalfSpace} {c : Fin 4 → ℝ}
    (hc : ∀ a, 0 ≤ c a)
    (hX : sheetVector X = ∑ a, c a • linearOf g (linearOf (G L.tet) (F.vec L.tet a))) :
    ∃ x, L.map x = X := by
  have hY : sheetVector ((g * G L.tet)⁻¹ X) = ∑ a, c a • F.vec L.tet a := by
    rw [← linearOf_sheetVector, hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, ← LinearMap.comp_apply (linearOf g), ← linearOf_mul, ← LinearMap.comp_apply,
      ← linearOf_mul, inv_mul_cancel, linearOf_one, LinearMap.id_apply]
  obtain ⟨x, hx, -⟩ := exists_straighten_eq (F.isDecoration L.tet) hc hY
  refine ⟨⟨x.1, x.2⟩, ?_⟩
  rw [h.2]
  show g (G L.tet (straighten (F.isDecoration L.tet) x)) = X
  rw [hx, ← IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self]

/-- **Lifts with the vectors of one side at three vertices are equal or glued along it.** -/
theorem eq_or_isGlued (hI : ∀ t a, T.ideal t a) (h : IsDeckMap F G L g) (h' : IsDeckMap F G L' g')
    {b : Fin 4} {σ : Equiv.Perm (Fin 4)}
    (hσ : ∀ a, a ≠ b → linearOf g' (linearOf (G L'.tet) (F.vec L'.tet (σ a))) =
      linearOf g (linearOf (G L.tet) (F.vec L.tet a))) :
    L = L' ∨ (L.IsGlued b L' ∧ (T.neighbourSide L.tet b).2 = σ b) := by
  have hmap : ∀ x : OpenTruncated, x.1 b = 0 →
      L'.map ⟨(permTruncated σ x).1, (permTruncated σ x).2⟩ = L.map ⟨x.1, x.2⟩ := by
    intro x hx
    rw [h.2, h'.2]
    exact (apply_straighten_eq (f := g * G L.tet) (g := g' * G L'.tet) (F.isDecoration L.tet)
      (F.isDecoration L'.tet) fun a ha => by
        rw [linearOf_mul, linearOf_mul, LinearMap.comp_apply, LinearMap.comp_apply,
          hσ a fun e => ha (e ▸ hx)]).symm
  -- a point of the side with distinct coordinates
  obtain ⟨r, hr⟩ : ∃ π : Equiv.Perm (Fin 4), π b = 0 := ⟨Equiv.swap b 0, Equiv.swap_apply_left b 0⟩
  let c : Fin 4 → ℝ := ![0, 1 / 6, 1 / 3, 1 / 2]
  have hcinj : Function.Injective c := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [c]
  let x : OpenTruncated := ⟨c ∘ r, ⟨fun a => by
      show 0 ≤ c (r a)
      generalize r a = i
      fin_cases i <;> simp [c], by
      show ∑ a, c (r a) = 1
      rw [Equiv.sum_comp r c]
      simp [c, Fin.sum_univ_four]
      norm_num⟩, fun a => by
      show c (r a) < 2 / 3
      generalize r a = i
      fin_cases i <;> simp [c] <;> norm_num⟩
  have hxb : x.1 b = 0 := by simp [x, c, hr]
  have hxu : ∀ a, x.1 a = 0 → a = b := fun a ha =>
    r.injective (hcinj ((show c (r a) = x.1 b by rw [hxb]; exact ha)))
  have hinj : Function.Injective x.1 := hcinj.comp r.injective
  have hsame : ∀ π : Equiv.Perm (Fin 4), permTruncated σ x = permTruncated π x → σ = π :=
    fun π e => Equiv.ext fun a => by
      have := congrFun (congrArg Subtype.val e) (σ a)
      rw [permTruncated_apply, permTruncated_apply, Equiv.symm_apply_apply] at this
      exact ((Equiv.eq_symm_apply π).1 (hinj this)).symm
  rcases eq_or_eq_cross hI hxu (interiorPoint_eq_of_map_eq hI (hmap x hxb).symm) with e | e
  · refine Or.inl (eq_of_map_eq (congrArg Prod.fst e) (x := ⟨x.1, x.2⟩) ?_)
    rw [← hmap x hxb]
    exact congrArg L'.map (Subtype.ext (congrArg (fun p => p.2.1) e))
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    obtain rfl := hsame _ e2
    refine Or.inr ⟨⟨e1, fun u v hu hv => ?_⟩, (T.gluingPerm_apply_self L.tet b).symm⟩
    rw [← hmap ⟨u.1, u.2⟩ hu]
    exact congrArg L'.map (Subtype.ext hv)

end FurtherTheory.OctahedralKnot

end
