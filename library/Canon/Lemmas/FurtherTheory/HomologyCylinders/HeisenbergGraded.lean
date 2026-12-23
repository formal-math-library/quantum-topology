/-
The graded Lie ring of the discrete Heisenberg group.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.TwoStep
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# The graded Lie algebra of the discrete Heisenberg group

The class two group `TwoStep.Elt` is the discrete Heisenberg group.  The graded Lie ring of its
filtration is `ℤ³` with the Heisenberg bracket `[a, b] = (0, 0, a₁ b₂ - a₂ b₁)`, the first two
coordinates in degree one and the third in degree two; so with coefficients in a commutative ring.

## Main results

* `FurtherTheory.Heisenberg.exists_intCoordinates`: over the integers.
* `FurtherTheory.Heisenberg.exists_coordinates`: over any commutative ring.
-/

noncomputable section

open scoped TensorProduct commutatorElement

namespace FurtherTheory.Heisenberg

open CongruenceFiltration FiniteTypeFoundations FiniteTypeFoundations.TwoStep

/-- The class in degree `k` of an element of that depth. -/
abbrev classOf (k : ℕ+) (x : Elt) (hx : filtration.rel k x 1) :
    filtration.AssociatedGraded :=
  DirectSum.of (fun n => Additive (filtration.gradedPiece n)) k
    (Additive.ofMul ⟨filtration.unitsMk k x, x, rfl, hx⟩)

/-- The abelianised coordinates on the degree one part. -/
def basePart : Additive (filtration.gradedPiece 1) →+ ℤ × ℤ :=
  AddMonoidHom.mk' (fun a => a.toMul.2.choose.base) fun a b => by
    obtain ⟨ha, -⟩ := a.toMul.2.choose_spec
    obtain ⟨hb, -⟩ := b.toMul.2.choose_spec
    obtain ⟨hab, -⟩ := (a + b).toMul.2.choose_spec
    refine level_two.1 (Aux.unitsMk_eq_iff (y := _ * _).1 (hab.trans ?_))
    rw [map_mul, ha, hb]
    rfl

theorem basePart_apply (x : Elt) (hx : filtration.rel ((1 : ℕ+) : ℕ) x 1) :
    basePart (Additive.ofMul ⟨filtration.unitsMk 1 x, x, rfl, hx⟩) = x.base :=
  level_two.1 (Aux.unitsMk_eq_iff.1
    (⟨filtration.unitsMk 1 x, x, rfl, hx⟩ : filtration.gradedPiece 1).2.choose_spec.1)

/-- Beyond degree one an element is determined by its class. -/
theorem eq_of_unitsMk_eq {k : ℕ+} (hk : k ≠ 1) {x y : Elt}
    (h : filtration.unitsMk k x = filtration.unitsMk k y) : x = y :=
  (level_of_three_le (k := (k : ℕ) + 1) (by
    have := k.pos
    have := PNat.coe_eq_one_iff.not.2 hk
    omega)).1 (Aux.unitsMk_eq_iff.1 h)

/-- The central coordinate on the degree two part. -/
def centrePart : Additive (filtration.gradedPiece 2) →+ ℤ :=
  AddMonoidHom.mk' (fun a => a.toMul.2.choose.centre) fun a b => by
    obtain ⟨ha, ha'⟩ := a.toMul.2.choose_spec
    obtain ⟨hb, -⟩ := b.toMul.2.choose_spec
    obtain ⟨hab, -⟩ := (a + b).toMul.2.choose_spec
    have h : (a + b).toMul.2.choose = a.toMul.2.choose * b.toMul.2.choose :=
      eq_of_unitsMk_eq (k := 2) (by decide) (by rw [hab, map_mul, ha, hb]; rfl)
    rw [h]
    change _ + _ + a.toMul.2.choose.base.1 * _ = _
    rw [level_two.1 ha']
    change _ + _ + 0 * _ = _
    rw [zero_mul, add_zero]

theorem centrePart_apply (x : Elt) (hx : filtration.rel ((2 : ℕ+) : ℕ) x 1) :
    centrePart (Additive.ofMul ⟨filtration.unitsMk 2 x, x, rfl, hx⟩) = x.centre :=
  congrArg Elt.centre (eq_of_unitsMk_eq (k := 2) (by decide)
    (⟨filtration.unitsMk 2 x, x, rfl, hx⟩ : filtration.gradedPiece 2).2.choose_spec.1)

/-- In the degrees above two all classes vanish. -/
theorem gradedPiece_eq_zero {k : ℕ+} (hk : 2 < k) (a : Additive (filtration.gradedPiece k)) :
    a = 0 := by
  obtain ⟨x, hxa, hx⟩ := a.toMul.2
  have h1 : x = 1 := (level_of_three_le (k := (k : ℕ)) hk).1 hx
  refine Additive.toMul.injective (Subtype.ext ?_)
  rw [← hxa, h1, map_one]
  rfl

/-- The coordinates on the graded Lie ring. -/
def coordinates : filtration.AssociatedGraded →+ ℤ × ℤ × ℤ :=
  let e := fun k => DFinsupp.evalAddMonoidHom (β := fun n => Additive (filtration.gradedPiece n)) k
  ((AddMonoidHom.fst ℤ ℤ).comp (basePart.comp (e 1))).prod
    (((AddMonoidHom.snd ℤ ℤ).comp (basePart.comp (e 1))).prod (centrePart.comp (e 2)))

theorem coordinates_apply (u : filtration.AssociatedGraded) :
    coordinates u = ((basePart (u 1)).1, (basePart (u 1)).2, centrePart (u 2)) := rfl

theorem coordinates_one (x : Elt) (hx : filtration.rel ((1 : ℕ+) : ℕ) x 1) :
    coordinates (classOf 1 x hx) = (x.base.1, x.base.2, 0) := by
  rw [coordinates_apply, classOf, DirectSum.of_eq_same,
    DirectSum.of_eq_of_ne _ _ _ (by decide), basePart_apply x hx, map_zero]

theorem coordinates_two (x : Elt) (hx : filtration.rel ((2 : ℕ+) : ℕ) x 1) :
    coordinates (classOf 2 x hx) = (0, 0, x.centre) := by
  rw [coordinates_apply, classOf, DirectSum.of_eq_same,
    DirectSum.of_eq_of_ne _ _ _ (by decide), centrePart_apply x hx, map_zero]
  rfl

theorem coordinates_of {k : ℕ+} (hk : 2 < k) (a : Additive (filtration.gradedPiece k)) :
    coordinates (DirectSum.of (fun n => Additive (filtration.gradedPiece n)) k a) = 0 := by
  rw [gradedPiece_eq_zero hk a, map_zero, map_zero]

theorem coordinates_bijective : Function.Bijective coordinates := by
  have h1 : ∀ a : Additive (filtration.gradedPiece 1), basePart a = 0 → a = 0 := fun a ha => by
    obtain ⟨x, hxa, hx⟩ := a.toMul.2
    have e : a = Additive.ofMul ⟨filtration.unitsMk 1 x, x, rfl, hx⟩ :=
      Additive.toMul.injective (Subtype.ext hxa.symm)
    rw [e, basePart_apply x hx] at ha
    rw [e]
    exact Additive.toMul.injective (Subtype.ext
      ((Aux.unitsMk_eq_iff.2 (level_two.2 ha)).trans (map_one (filtration.unitsMk 1))))
  have h2 : ∀ a : Additive (filtration.gradedPiece 2), centrePart a = 0 → a = 0 := fun a ha => by
    obtain ⟨x, hxa, hx⟩ := a.toMul.2
    have e : a = Additive.ofMul ⟨filtration.unitsMk 2 x, x, rfl, hx⟩ :=
      Additive.toMul.injective (Subtype.ext hxa.symm)
    rw [e, centrePart_apply x hx] at ha
    have hx1 : x = 1 := Elt.ext (level_two.1 hx) ha
    rw [e]
    exact Additive.toMul.injective (Subtype.ext ((congrArg _ hx1).trans
      (map_one (filtration.unitsMk 2))))
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => DFinsupp.ext fun k => ?_, fun c => ?_⟩
  · rw [coordinates_apply, Prod.mk_eq_zero, Prod.mk_eq_zero] at hu
    rcases lt_trichotomy k 2 with hk | rfl | hk
    · obtain rfl : k = 1 := le_antisymm (PNat.lt_add_one_iff.1 hk) one_le
      exact h1 _ (Prod.ext hu.1 hu.2.1)
    · exact h2 _ hu.2.2
    · exact gradedPiece_eq_zero hk _
  · have h : filtration.rel ((2 : ℕ+) : ℕ) ⟨0, c.2.2⟩ 1 := level_two.2 rfl
    refine ⟨classOf 1 ⟨(c.1, c.2.1), 0⟩ (rel_one _) + classOf 2 ⟨0, c.2.2⟩ h, ?_⟩
    rw [map_add, coordinates_one _ (rel_one _), coordinates_two _ h]
    simp

/-- The central coordinate of a commutator. -/
theorem centre_commutatorElement (x y : Elt) :
    (⁅x, y⁆ : Elt).centre = x.base.1 * y.base.2 - x.base.2 * y.base.1 := by
  change x.centre + y.centre + x.base.1 * y.base.2 + (-x.centre + x.base.1 * x.base.2) +
      (x.base.1 + y.base.1) * -x.base.2 + (-y.centre + y.base.1 * y.base.2) +
      (x.base.1 + y.base.1 + -x.base.1) * -y.base.2 = _
  ring

/-- The bracket in the coordinates. -/
theorem coordinates_lie (u v : filtration.AssociatedGraded) :
    coordinates ⁅u, v⁆ =
      (0, 0, (coordinates u).1 * (coordinates v).2.1 -
        (coordinates u).2.1 * (coordinates v).1) := by
  induction u using DirectSum.induction_on with
  | zero => rw [zero_lie, map_zero]; simp; rfl
  | add u u' hu hu' =>
    rw [add_lie, map_add, hu, hu', map_add]
    simp only [Prod.mk_add_mk, add_zero, Prod.fst_add, Prod.snd_add]
    ring_nf
  | of i a =>
    induction v using DirectSum.induction_on with
    | zero => rw [lie_zero, map_zero]; simp; rfl
    | add v v' hv hv' =>
      rw [lie_add, map_add, hv, hv', map_add]
      simp only [Prod.mk_add_mk, add_zero, Prod.fst_add, Prod.snd_add]
      ring_nf
    | of j b =>
      change coordinates (filtration.bracketHom _ _) = _
      rw [Aux.bracketHom_of_of]
      by_cases hij : i = 1 ∧ j = 1
      · obtain ⟨rfl, rfl⟩ := hij
        obtain ⟨x, hxa, hx⟩ := a.toMul.2
        obtain ⟨y, hyb, hy⟩ := b.toMul.2
        have ha : a = Additive.ofMul ⟨filtration.unitsMk 1 x, x, rfl, hx⟩ :=
          Additive.toMul.injective (Subtype.ext hxa.symm)
        have hb : b = Additive.ofMul ⟨filtration.unitsMk 1 y, y, rfl, hy⟩ :=
          Additive.toMul.injective (Subtype.ext hyb.symm)
        have hc : filtration.rel ((2 : ℕ+) : ℕ) ⁅x, y⁆ 1 := level_two.2 (by
          change x.base + y.base + -x.base + -y.base = 0
          abel)
        have hg : filtration.gradedBracket a.toMul b.toMul =
            (⟨filtration.unitsMk 2 ⁅x, y⁆, ⁅x, y⁆, rfl, hc⟩ : filtration.gradedPiece 2) :=
          Subtype.ext ((Aux.coe_gradedBracket _ _ hxa hx hyb).trans
            (map_commutatorElement (filtration.unitsMk 2) x y).symm)
        rw [hg]
        refine (coordinates_two _ hc).trans ?_
        rw [ha, hb, coordinates_one x hx, coordinates_one y hy,
          centre_commutatorElement]
      · have hlt : 2 < i + j := by
          by_contra hle
          have := i.pos
          have := j.pos
          rw [not_lt, ← PNat.coe_le_coe, PNat.add_coe] at hle
          exact hij ⟨PNat.eq (by change _ ≤ 2 at hle; change _ = 1; omega),
            PNat.eq (by change _ ≤ 2 at hle; change _ = 1; omega)⟩
        have hz : ∀ {k : ℕ+} (_ : k ≠ 1) (c : Additive (filtration.gradedPiece k)), basePart
            (DirectSum.of (fun n => Additive (filtration.gradedPiece n)) k c 1) = 0 := fun hk c => by
          rw [DirectSum.of_eq_of_ne _ _ _ hk.symm, map_zero]
        rw [coordinates_of hlt, coordinates_apply, coordinates_apply]
        rcases not_and_or.1 hij with hi | hj
        · rw [hz hi]
          simp
          rfl
        · rw [hz hj]
          simp
          rfl

/-- The graded Lie ring is `ℤ³` with the Heisenberg bracket. -/
theorem exists_intCoordinates :
    ∃ e : filtration.AssociatedGraded ≃+ ℤ × ℤ × ℤ,
      (∀ x hx, e (classOf 1 x hx) = (x.base.1, x.base.2, 0)) ∧
      (∀ x hx, e (classOf 2 x hx) = (0, 0, x.centre)) ∧
      ∀ u v, e ⁅u, v⁆ = (0, 0, (e u).1 * (e v).2.1 - (e u).2.1 * (e v).1) :=
  ⟨.ofBijective coordinates coordinates_bijective, coordinates_one, coordinates_two,
    coordinates_lie⟩

/-- With coefficients in a commutative ring `K` the graded Lie algebra is `K³` with the Heisenberg
bracket. -/
theorem exists_coordinates (K : Type*) [CommRing K] :
    ∃ e : K ⊗[ℤ] filtration.AssociatedGraded ≃ₗ[K] K × K × K,
      (∀ x hx, e (1 ⊗ₜ classOf 1 x hx) = (↑x.base.1, ↑x.base.2, 0)) ∧
      (∀ x hx, e (1 ⊗ₜ classOf 2 x hx) = (0, 0, ↑x.centre)) ∧
      ∀ u v, e ⁅u, v⁆ = (0, 0, (e u).1 * (e v).2.1 - (e u).2.1 * (e v).1) := by
  let e : K ⊗[ℤ] filtration.AssociatedGraded ≃ₗ[K] K × K × K :=
    (TensorProduct.AlgebraTensorModule.congr (.refl K K)
      (AddEquiv.ofBijective _ coordinates_bijective).toIntLinearEquiv).trans <|
    (TensorProduct.prodRight ℤ K K ℤ (ℤ × ℤ)).trans <|
    (TensorProduct.AlgebraTensorModule.rid ℤ K K).prodCongr <|
    (TensorProduct.prodRight ℤ K K ℤ ℤ).trans <|
    (TensorProduct.AlgebraTensorModule.rid ℤ K K).prodCongr
      (TensorProduct.AlgebraTensorModule.rid ℤ K K)
  have he : ∀ (r : K) u, e (r ⊗ₜ u) = ((coordinates u).1 • r,
      (coordinates u).2.1 • r, (coordinates u).2.2 • r) := fun _ _ => rfl
  refine ⟨e, fun x hx => ?_, fun x hx => ?_, fun u v => ?_⟩
  · rw [he, coordinates_one x hx]
    simp
  · rw [he, coordinates_two x hx]
    simp
  · induction u using TensorProduct.induction_on with
    | zero => rw [zero_lie, map_zero]; simp; rfl
    | add u u' hu hu' =>
      rw [add_lie, map_add, hu, hu', map_add]
      simp only [Prod.mk_add_mk, add_zero, Prod.fst_add, Prod.snd_add]
      ring_nf
    | tmul r a =>
      induction v using TensorProduct.induction_on with
      | zero =>
        refine (congrArg e (lie_zero (r ⊗ₜ[ℤ] a))).trans ?_
        rw [map_zero]
        simp
        rfl
      | add v v' hv hv' =>
        refine (congrArg e (lie_add (r ⊗ₜ[ℤ] a) v v')).trans ((map_add e _ _).trans ?_)
        rw [hv, hv', map_add]
        simp only [Prod.mk_add_mk, add_zero, Prod.fst_add, Prod.snd_add]
        ring_nf
      | tmul s b =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul, he, he, he, coordinates_lie]
        simp only [zsmul_eq_mul]
        push_cast
        ring_nf

end FurtherTheory.Heisenberg

end
