/-
Lines as relative spherical categories.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.SphericalBasicData
import Canon.Lemmas.FurtherTheorems.RelativeSpherical.Indicator
import Canon.Lemmas.RelativeModular.Pointed
import Canon.Lemmas.TensorCat.PointedFiber
import Canon.Lemmas.TensorCat.PointedSymmetric

/-!
# Lines as relative spherical categories

The lines indexed by an abelian group `A`, with the pivotal structure of a character `κ` whose
values are signs and with degrees given by a homomorphism from `A` to `G`, are relative spherical
for every small symmetric `X` such that finitely many lines have each degree outside `X`. The
modified dimensions are the non-zero multiples of `κ`.

## Main results

* `FurtherNotions.RelativeSpherical.isSmallSymmetric_of_finite`: finite sets of degrees are small.
* `FurtherNotions.RelativeSpherical.scalar_partialTrace`: the partial traces of lines.
* `FurtherNotions.RelativeSpherical.indicator_line`, `FurtherNotions.RelativeSpherical.indicator_line_mem`:
  the second indicator of a line.
* `FurtherNotions.RelativeSpherical.nonempty_basicData_lines`: basic data of lines.
* `FurtherNotions.RelativeSpherical.isRelativeSpherical_lines`: lines are relative spherical.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat RelativeModular

namespace FurtherNotions.RelativeSpherical

open scoped Pointwise in
/-- A finite symmetric set of degrees is small when there are infinitely many degrees. -/
theorem isSmallSymmetric_of_finite {G : Type*} [AddCommGroup G] [Infinite G] {X : Set G}
    (hX : X.Finite) (h : -X = X) : IsSmallSymmetric X := by
  refine ⟨h, fun s hs => Set.infinite_univ (α := G) ?_⟩
  rw [← hs]
  exact s.finite_toSet.biUnion fun _ _ => hX.vadd_set

variable {A : Type} [AddCommGroup A] {k : Type} [Field k] {κ : A → kˣ}
  (hκ : ∀ u v, κ (u + v) = κ u * κ v)

/-- The two partial traces of an endomorphism of a product of lines, on scalars. -/
theorem scalar_partialTrace {x y : Pointed (trivialBicharacter A k)} (f : x ⊗ y ⟶ x ⊗ y) :
    letI := Pointed.pivotalOfCharacter (b := trivialBicharacter A k) κ hκ
    Pointed.scalar (partialTracePlus PivotalCategoryB.pivotalNatIso f) =
        Pointed.scalar f * (κ y.deg : k) ∧
      Pointed.scalar (partialTraceMinus PivotalCategoryB.pivotalNatIso f) =
        Pointed.scalar f * ((κ x.deg)⁻¹ : kˣ) := by
  let _ := Pointed.pivotalOfCharacter (b := trivialBicharacter A k) κ hκ
  rw [PivotalCategoryB.partialTracePlus_eq_ptrRight, PivotalCategoryB.partialTraceMinus_eq_ptrLeft]
  simp [PivotalCategoryB.ptrRight,
    PivotalCategoryB.ptrLeft, Pivotal.rightPartialTrace, Pivotal.leftPartialTrace,
    PivotalCategoryB.leftDualPairing_evaluation, PivotalCategoryB.leftDualPairing_coevaluation,
    mul_comm]

/-- The second indicator of a line that is its own dual is its sign. -/
theorem indicator_line (hκ₂ : ∀ a, κ a * κ a = 1) {a : A} (ha : a + a = 0) :
    letI := Pointed.pivotalOfCharacter (b := trivialBicharacter A k) κ hκ
    FrobeniusSchur.indicator k 2 (⟨a⟩ : Pointed (trivialBicharacter A k)) = κ a := by
  let _ := Pointed.pivotalOfCharacter (b := trivialBicharacter A k) κ hκ
  let V : Pointed (trivialBicharacter A k) := ⟨a⟩
  let e : V ≅ (Vᘁ : Pointed (trivialBicharacter A k)) :=
    Pointed.isoOfUnit 1 (eq_neg_of_add_eq_zero_left ha)
  have h := congrArg Pointed.scalar
    (FurtherTheorems.RelativeSpherical.rightAdjointMate_comp_pivotalIso_inv (k := k)
      (Pointed.isSimple V) e e.inv)
  have hp : Pointed.scalar (PivotalCategoryB.pivotalIso V).inv = ((κ a)⁻¹ : kˣ) := rfl
  rw [Pointed.scalar_comp, Pointed.scalar_rightAdjointMate, hp,
    inv_eq_of_mul_eq_one_left (hκ₂ a)] at h
  simpa [e] using h.symm

/-- The second indicator of a line that is not its own dual with the sign `-1` is `0` or `1`. -/
theorem indicator_line_mem (hκ₂ : ∀ a, κ a * κ a = 1) {a : A} (ha : a + a = 0 → κ a = 1) :
    letI := Pointed.pivotalOfCharacter (b := trivialBicharacter A k) κ hκ
    FrobeniusSchur.indicator k 2 (⟨a⟩ : Pointed (trivialBicharacter A k)) = 0 ∨
      FrobeniusSchur.indicator k 2 (⟨a⟩ : Pointed (trivialBicharacter A k)) = 1 := by
  let _ := Pointed.pivotalOfCharacter (b := trivialBicharacter A k) κ hκ
  by_cases h : a + a = 0
  · exact .inr ((indicator_line hκ hκ₂ h).trans (by rw [ha h, Units.val_one]))
  · exact .inl (FurtherTheorems.RelativeSpherical.indicator_two_eq_zero fun f =>
      Pointed.eq_zero_of_deg_ne f fun e => h (neg_eq_iff_add_eq_zero.1 e))

/-- Different lines, closed under duals, have basic data when none of them is its own dual with the
sign `-1`. -/
theorem nonempty_basicData_lines (hκ₂ : ∀ a, κ a * κ a = 1) {I : Type*} {a : I → A}
    (ha : Function.Injective a) (hneg : ∀ i, ∃ j, a j = -a i)
    (hsign : ∀ i, a i + a i = 0 → κ (a i) = 1) :
    letI := Pointed.pivotalOfCharacter (b := trivialBicharacter A k) κ hκ
    Nonempty (FurtherTheory.BasicData k fun i => (⟨a i⟩ : Pointed (trivialBicharacter A k))) := by
  let _ := Pointed.pivotalOfCharacter (b := trivialBicharacter A k) κ hκ
  refine (FurtherTheorems.RelativeSpherical.nonempty_basicData_iff (fun _ => Pointed.isSimple _)
    (fun i j hij f => Pointed.eq_zero_of_deg_ne f fun h => hij (ha h)) fun i => ?_).2 fun i =>
      indicator_line_mem hκ hκ₂ (hsign i)
  obtain ⟨j, hj⟩ := hneg i
  exact ⟨j, ⟨Pointed.isoOfUnit 1 (by simp [hj])⟩⟩

/-- The lines are relative spherical for every non-zero multiple of a character of signs. -/
theorem isRelativeSpherical_lines (hκ₂ : ∀ a, κ a * κ a = 1) {G : Type} [AddCommGroup G]
    (π : A →+ G) {X : Set G} (hX : IsSmallSymmetric X)
    (hfin : ∀ g, g ∉ X → {a | π a = g}.Finite) {c : k} (hc : c ≠ 0) :
    letI := Pointed.pivotalOfCharacter (b := trivialBicharacter A k) κ hκ
    IsAmbidextrousSpherical k (fun g (x : Pointed (trivialBicharacter A k)) => π x.deg = g) X
      fun x => c * κ x.deg := by
  let _ := Pointed.pivotalOfCharacter (b := trivialBicharacter A k) κ hκ
  have hinv : ∀ a, (κ a)⁻¹ = κ a := fun a => inv_eq_of_mul_eq_one_left (hκ₂ a)
  have hneg : ∀ a, κ (-a) = κ a := fun a => by
    rw [← hinv, inv_eq_of_mul_eq_one_left]
    rw [← hκ, add_neg_cancel]
    exact mul_eq_left.1 ((hκ 0 0).symm.trans (by rw [add_zero]))
  refine .of_ambidextrous (Pointed.isSimple _) hX
    (Pointed.isGrading_degree (trivialBicharacter A k) π) (map_zero π) (fun g _ V hV => ?_)
    (fun g _ V W _ _ _ _ he f => Pointed.eq_zero_of_deg_ne f fun h =>
      he.false (Pointed.isoOfUnit 1 h)) (fun g hg => ?_)
    (fun V _ => mul_ne_zero hc (Units.ne_zero _)) (fun V _ => by rw [Pointed.deg_rightDual, hneg])
    fun V W _ _ f a b ha hb => ?_
  · obtain ⟨b, hb, hl⟩ := Pointed.exists_bicone_self V
    exact ⟨1, fun _ => V, b, hb, hl, fun _ => ⟨hV, Pointed.isSimple _⟩⟩
  · have := (hfin g hg).to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {a | π a = g}
    exact ⟨n, fun i => ⟨(e.symm i).1⟩, fun V hV _ => ⟨e ⟨V.deg, hV⟩,
      ⟨Pointed.isoOfUnit 1 (by simp)⟩⟩⟩
  · have h1 := congrArg Pointed.scalar ha
    have h2 := congrArg Pointed.scalar hb
    rw [(scalar_partialTrace hκ _).1] at h1
    rw [(scalar_partialTrace hκ _).2] at h2
    simp only [Pointed.scalar_smul, Pointed.scalar_id, smul_eq_mul, mul_one] at h1 h2
    subst h1 h2
    rw [hinv]
    ring

end FurtherNotions.RelativeSpherical
