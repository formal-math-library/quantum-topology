/-
Braided categories with the fusion rules of a symplectic group by their parameters.
-/
import Canon.Lemmas.FurtherTheorems.SymplecticFusionRules.ChangedBraiding
import Canon.Lemmas.FurtherTheorems.SymplecticFusionRules.Summands

/-!
# Parameters of the braided categories with the fusion rules of `Sp(2N)`

`FurtherTheorems.SymplecticFusionRules.HasParameters` says that the braiding of an object `X` with
itself has the eigenvalues that belong to a number `q` and a sign `ε`.

* `FurtherTheorems.SymplecticFusionRules.exists_hasParameters`: every category has parameters.
* `FurtherTheorems.SymplecticFusionRules.exists_equivalence`: the parameters determine it.
* `FurtherTheorems.SymplecticFusionRules.exists_category`: every pair with an allowed number occurs.
* `FurtherTheorems.SymplecticFusionRules.existsUnique_parameters`: up to a change of the braiding the
  pairs with `q` in a fundamental domain number the categories.
-/

open CategoryTheory MonoidalCategory Limits TensorCat TubaWenzl

namespace FurtherTheorems.SymplecticFusionRules

universe v u

/-- The scalar of a sign. -/
noncomputable abbrev signScalar (ε : ℤˣ) : ℂ := if ε = 1 then 1 else Complex.I

/-- The scalar of a sign is `1` or `i`. -/
theorem signScalar_cases (ε : ℤˣ) : signScalar ε = 1 ∨ signScalar ε = Complex.I := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [signScalar]

/-- The scalar determines the sign. -/
theorem signScalar_injective : Function.Injective signScalar := by
  intro a b h
  have hI : (1 : ℂ) ≠ Complex.I := fun e => by simpa using congrArg Complex.re e
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
  · rfl
  · exact absurd (by simpa [signScalar] using h) hI
  · exact absurd (by simpa [signScalar] using h.symm) hI
  · rfl

/-- Both values belong to a sign. -/
theorem exists_signScalar {γ : ℂ} (hγ : γ = 1 ∨ γ = Complex.I) : ∃ ε : ℤˣ, signScalar ε = γ := by
  rcases hγ with rfl | rfl
  · exact ⟨1, by simp [signScalar]⟩
  · exact ⟨-1, by simp [signScalar]⟩

/-- The numbers that occur as parameters. -/
abbrev IsAllowed (q : ℂˣ) : Prop := q = 1 ∨ q = -1 ∨ ¬IsOfFinOrder q

/-- An allowed number is a classical value. -/
theorem IsAllowed.isClassicalValue {q : ℂˣ} (h : IsAllowed q) : IsClassicalValue (q : ℂ) := by
  rcases h with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr fun h' => h (Units.isOfFinOrder_val.1 h'))

/-- The numbers in one orbit of inversion and sign. -/
abbrev IsInOrbit (q p : ℂˣ) : Prop := p = q ∨ p = q⁻¹ ∨ p = -q ∨ p = -q⁻¹

/-- The orbit of an allowed number consists of allowed numbers. -/
theorem IsAllowed.of_isInOrbit {q p : ℂˣ} (hq : IsAllowed q) (h : IsInOrbit q p) :
    IsAllowed p := by
  have hneg : ∀ {x : ℂˣ}, IsOfFinOrder (-x) → IsOfFinOrder x := fun {x} hx => by
    have h1 : IsOfFinOrder (-1 : ℂˣ) := isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩
    simpa using h1.mul hx
  rcases hq with rfl | rfl | hq
  · rcases h with rfl | rfl | rfl | rfl <;> simp [IsAllowed]
  · rcases h with rfl | rfl | rfl | rfl <;> simp [IsAllowed, inv_neg]
  · refine Or.inr (Or.inr ?_)
    rcases h with rfl | rfl | rfl | rfl
    · exact hq
    · exact fun h => hq (isOfFinOrder_inv_iff.1 h)
    · exact fun h => hq (hneg h)
    · exact fun h => hq (isOfFinOrder_inv_iff.1 (hneg h))

variable {N : ℕ}

/-- The object stands for the vector representation. -/
abbrev SymplecticCategory.IsVector (𝒞 : SymplecticCategory.{v, u} N) (X : 𝒞.C) : Prop :=
  𝒞.iso.1 (symplecticMarks N).1 = GrothendieckRing.mk X

/-- The square of `X` is the sum of the unit object and two simple objects on which the braiding
acts by the eigenvalues of `q` and the sign `ε`. -/
def HasParameters (𝒞 : SymplecticCategory.{v, u} N) (X : 𝒞.C) (q : ℂˣ) (ε : ℤˣ) : Prop :=
  ∃ Y Z : 𝒞.C, Simple Y ∧ Simple Z ∧ Nonempty (X ⊗ X ≅ 𝟙_ 𝒞.C ⊞ (Y ⊞ Z)) ∧
    (∀ f, rSymbol ℂ X X Y f = (signScalar ε * q) • f) ∧
    (∀ f, rSymbol ℂ X X Z f = (-signScalar ε * (q : ℂ)⁻¹) • f) ∧
    ∀ f, rSymbol ℂ X X (𝟙_ 𝒞.C) f = (signScalar ε * (-(q : ℂ) ^ (2 * N + 1))⁻¹) • f

/-- The marked elements satisfy the rule for the square. -/
theorem symplecticMarks_mul_self (N : ℕ) : (symplecticMarks N).1 * (symplecticMarks N).1 =
    1 + ((symplecticMarks N).2.1 + (symplecticMarks N).2.2) := by
  simp only [symplecticMarks]
  abel

/-- Every category has objects of the marked elements. -/
theorem exists_isMarked (hN : 2 ≤ N) (𝒞 : SymplecticCategory.{v, u} N) :
    ∃ X Y Z : 𝒞.C, 𝒞.IsMarked X Y Z ∧ Simple Y ∧ Simple Z := by
  obtain ⟨𝒞₀, X₀, h₀, hx₀, -⟩ := exists_marked_symplectic.{v, u} hN 1 (Or.inl Units.val_one)
  obtain ⟨h₂, h₁₁⟩ := two_mem_permissibleSymplectic hN
  exact exists_marked (x := symplecticMarks N) 𝒞 h₀ h₂ h₁₁ hx₀

/-- The objects of the two last marked elements are simple. -/
theorem simple_of_isMarked (hN : 2 ≤ N) {𝒞 : SymplecticCategory.{v, u} N} {X Y Z : 𝒞.C}
    (h : 𝒞.IsMarked X Y Z) : Simple Y ∧ Simple Z := by
  obtain ⟨_, Y', Z', h', hY', hZ'⟩ := exists_isMarked hN 𝒞
  have e : Nonempty (Y ≅ Y') := 𝒞.nonempty_iso_of_iso_eq_mk h.2.1 h'.2.1
  have f : Nonempty (Z ≅ Z') := 𝒞.nonempty_iso_of_iso_eq_mk h.2.2 h'.2.2
  exact ⟨Simple.of_iso e.some, Simple.of_iso f.some⟩

/-- Every vector object comes with objects of the other marked elements. -/
theorem SymplecticCategory.IsVector.exists_isMarked (hN : 2 ≤ N) {𝒞 : SymplecticCategory.{v, u} N}
    {X : 𝒞.C} (hX : 𝒞.IsVector X) : ∃ Y Z : 𝒞.C, 𝒞.IsMarked X Y Z := by
  obtain ⟨_, Y, Z, h, -⟩ := SymplecticFusionRules.exists_isMarked hN 𝒞
  exact ⟨Y, Z, hX, h.2⟩

/-- Eigenvalues on the marked objects are parameters. -/
theorem HasParameters.of_hasEigenvalues (hN : 2 ≤ N) {𝒞 : SymplecticCategory.{v, u} N}
    {X Y Z : 𝒞.C} (h : 𝒞.IsMarked X Y Z) {q : ℂˣ} {ε : ℤˣ}
    (he : HasEigenvalues X Y Z (signScalar ε * q) (-signScalar ε * (q : ℂ)⁻¹)
      (signScalar ε * (-(q : ℂ) ^ (2 * N + 1))⁻¹)) : HasParameters 𝒞 X q ε :=
  ⟨Y, Z, (simple_of_isMarked hN h).1, (simple_of_isMarked hN h).2,
    nonempty_square_iso 𝒞 (symplecticMarks_mul_self N) h, fun f => LinearMap.congr_fun he.1.2 f,
    fun f => LinearMap.congr_fun he.2.1.2 f, fun f => LinearMap.congr_fun he.2.2.2 f⟩

/-- Parameters are eigenvalues on the marked objects. -/
theorem HasParameters.hasEigenvalues (hN : 2 ≤ N) {𝒞 : SymplecticCategory.{v, u} N} {X Y Z : 𝒞.C}
    {q : ℂˣ} {ε : ℤˣ} (hp : HasParameters 𝒞 X q ε) (h : 𝒞.IsMarked X Y Z) :
    HasEigenvalues X Y Z (signScalar ε * q) (-signScalar ε * (q : ℂ)⁻¹)
      (signScalar ε * (-(q : ℂ) ^ (2 * N + 1))⁻¹) := by
  obtain ⟨Y', Z', hY', hZ', ⟨i'⟩, h₁, h₂, h₃⟩ := hp
  obtain ⟨hY, hZ⟩ := simple_of_isMarked hN h
  obtain ⟨q₀, γ₀, hq₀, hγ₀, he, -⟩ := exists_symplectic_parameters hN 𝒞 h
  obtain ⟨i⟩ := nonempty_square_iso 𝒞 (symplecticMarks_mul_self N) h
  exact hasEigenvalues_of_square 𝒞 (odd_two_mul_add_one N) hq₀ hγ₀ (signScalar_cases ε) he i i'
    h₁ h₂ h₃

/-- **Every category has parameters.** -/
theorem exists_hasParameters (hN : 2 ≤ N) (𝒞 : SymplecticCategory.{v, u} N) {X : 𝒞.C}
    (hX : 𝒞.IsVector X) : ∃ (q : ℂˣ) (ε : ℤˣ), HasParameters 𝒞 X q ε ∧
      (¬IsOfFinOrder q ∨ (q = 1 ∨ q = -1) ∧ ∃ d : ℤ, IsSelfDualityScalar ℂ X (d : ℂ)) := by
  obtain ⟨Y, Z, h⟩ := hX.exists_isMarked hN
  obtain ⟨q, γ, hq, hγ, he, hd⟩ := exists_symplectic_parameters hN 𝒞 h
  obtain ⟨ε, rfl⟩ := exists_signScalar hγ
  refine ⟨q, ε, .of_hasEigenvalues hN h he, ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : ℤ, signScalar ε ^ 2 = s := by
    rcases hγ with h | h <;> rw [h]
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  rcases hq with e | e | e
  · obtain rfl : q = 1 := Units.ext e
    refine Or.inr ⟨Or.inl rfl, s * (1 - (2 * N + 1)), ?_⟩
    convert hd using 1
    rw [hs, qInt_one_unit]
    push_cast
    rfl
  · obtain rfl : q = -1 := Units.ext e
    refine Or.inr ⟨Or.inr rfl, s * (1 - (2 * N + 1)), ?_⟩
    convert hd using 1
    rw [hs, qInt_neg_one, (odd_two_mul_add_one N).neg_one_pow]
    push_cast
    ring
  · exact Or.inl fun h => e (Units.isOfFinOrder_val.2 h)

/-- **The parameters determine the category**, by an equivalence that keeps the vector object. -/
theorem exists_equivalence (hN : 2 ≤ N) (𝒞 𝒞' : SymplecticCategory.{v, u} N) {X : 𝒞.C} {X' : 𝒞'.C}
    (hX : 𝒞.IsVector X) (hX' : 𝒞'.IsVector X') {q : ℂˣ} {ε : ℤˣ} (h : HasParameters 𝒞 X q ε)
    (h' : HasParameters 𝒞' X' q ε) :
    ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X') := by
  obtain ⟨Y, Z, hm⟩ := hX.exists_isMarked hN
  obtain ⟨Y', Z', hm'⟩ := hX'.exists_isMarked hN
  exact (symplectic_clauses.{v, u} hN).2.2 𝒞 X Y Z 𝒞' X' Y' Z' _ _ _ hm hm'
    (h.hasEigenvalues hN hm) (h'.hasEigenvalues hN hm')

/-- **Every pair of an allowed number and a sign occurs.** -/
theorem exists_category (hN : 2 ≤ N) {q : ℂˣ} (hq : IsAllowed q) (ε : ℤˣ) :
    ∃ (𝒞 : SymplecticCategory.{v, u} N) (X : 𝒞.C), 𝒞.IsVector X ∧ HasParameters 𝒞 X q ε := by
  obtain ⟨𝒞, X, Y, Z, h, he⟩ := (symplectic_clauses.{v, u} hN).2.1 q (-(q : ℂ) ^ (2 * N + 1))
    (signScalar ε) ⟨q.ne_zero, neg_ne_zero.2 (pow_ne_zero _ q.ne_zero), signScalar_cases ε,
      hq.isClassicalValue, Or.inl (by rw [neg_one_mul])⟩
  exact ⟨𝒞, X, h.1, .of_hasEigenvalues hN h he⟩

/-- Parameters of tensor equivalent categories agree up to the sign and the inverse of the
number. -/
theorem parameters_of_isTensorEquivalent (hN : 2 ≤ N) {𝒞 𝒞' : SymplecticCategory.{v, u} N} {X : 𝒞.C}
    {X' : 𝒞'.C} (hX : 𝒞.IsVector X) (hX' : 𝒞'.IsVector X') {q q' : ℂˣ} {ε ε' : ℤˣ}
    (hq : IsAllowed q) (hq' : IsAllowed q') (h : HasParameters 𝒞 X q ε)
    (h' : HasParameters 𝒞' X' q' ε') (ht : IsTensorEquivalent ℂ 𝒞.C 𝒞'.C) :
    ε' = ε ∧ IsInOrbit q q' := by
  obtain ⟨Y, Z, hm⟩ := hX.exists_isMarked hN
  obtain ⟨Y', Z', hm'⟩ := hX'.exists_isMarked hN
  obtain ⟨hε, hor⟩ := (symplectic_isTensorEquivalent_iff hN hm hm' hq.isClassicalValue
    hq'.isClassicalValue (signScalar_cases ε) (signScalar_cases ε') (h.hasEigenvalues hN hm)
    (h'.hasEigenvalues hN hm')).1 ht
  refine ⟨signScalar_injective hε, ?_⟩
  simpa only [IsInOrbit, Units.ext_iff, Units.val_neg, Units.val_inv_eq_inv_val] using hor

/-- The braiding of `X` with itself is that of the category, its inverse, its negative or the
negative of its inverse. -/
abbrev SymplecticCategory.IsChange (𝒞 : SymplecticCategory.{v, u} N) (b : BraidedCategory 𝒞.C)
    (X : 𝒞.C) : Prop :=
  b.braiding X X = 𝒞.braided.braiding X X ∨ b.braiding X X = (𝒞.braided.braiding X X).symm ∨
    (b.braiding X X).hom = -(𝒞.braided.braiding X X).hom ∨
      (b.braiding X X).hom = -(𝒞.braided.braiding X X).inv

/-- For every number in the orbit of the parameter a change of the braiding has it as parameter. -/
theorem exists_isChange (hN : 2 ≤ N) (𝒞 : SymplecticCategory.{v, u} N) {X : 𝒞.C}
    (hX : 𝒞.IsVector X) {q q' : ℂˣ} {ε : ℤˣ} (h : HasParameters 𝒞 X q ε) (hor : IsInOrbit q q') :
    ∃ b : BraidedCategory 𝒞.C, 𝒞.IsChange b X ∧
      HasParameters ({ 𝒞 with braided := b } : SymplecticCategory.{v, u} N) X q' ε := by
  obtain ⟨Y, Z, hm⟩ := hX.exists_isMarked hN
  obtain ⟨𝒞₀, X₀, h₀, hx₀, -⟩ := exists_marked_symplectic.{v, u} hN 1 (Or.inl Units.val_one)
  obtain ⟨g, hg⟩ := exists_odd_grading mem_permissibleSymplectic_of_le 𝒞₀ h₀ hx₀.1 𝒞 hX
  have horb := (orbit_iff q.ne_zero q'.ne_zero (signScalar_cases ε) (signScalar_cases ε)
    (odd_two_mul_add_one N)).2 ⟨rfl, by
      simpa only [IsInOrbit, Units.ext_iff, Units.val_neg, Units.val_inv_eq_inv_val] using hor⟩
  obtain ⟨b, hb, he⟩ := exists_braiding 𝒞 g hg (h.hasEigenvalues hN hm) horb
  exact ⟨b, hb, .of_hasEigenvalues hN (𝒞 := { 𝒞 with braided := b }) hm he⟩

/-- A change of the braiding makes the category braided equivalent to `𝒟`. -/
def SymplecticCategory.IsChangeOf (𝒞 𝒟 : SymplecticCategory.{v, u} N) : Prop :=
  ∃ (b : BraidedCategory 𝒞.C) (X : 𝒞.C), 𝒞.IsVector X ∧ 𝒞.IsChange b X ∧
    IsBraidedEquivalent ℂ ({ 𝒞 with braided := b } : SymplecticCategory.{v, u} N).C 𝒟.C

/-- A change of the braiding keeps the tensor category. -/
theorem SymplecticCategory.IsChangeOf.isTensorEquivalent {𝒞 𝒟 : SymplecticCategory.{v, u} N}
    (h : 𝒞.IsChangeOf 𝒟) : IsTensorEquivalent ℂ 𝒞.C 𝒟.C := by
  obtain ⟨b, -, -, -, F, hF, hFe⟩ := h
  exact ⟨F, hF.toMonoidal, hFe⟩

/-- For every number in the orbit of the parameter a change of the braiding gives the category of
this number. -/
theorem isChangeOf_of_isInOrbit (hN : 2 ≤ N) {𝒞 𝒟 : SymplecticCategory.{v, u} N} {X : 𝒞.C}
    {X' : 𝒟.C} (hX : 𝒞.IsVector X) (hX' : 𝒟.IsVector X') {q q' : ℂˣ} {ε : ℤˣ}
    (h : HasParameters 𝒞 X q ε) (h' : HasParameters 𝒟 X' q' ε) (hor : IsInOrbit q q') :
    𝒞.IsChangeOf 𝒟 := by
  obtain ⟨b, hb, hpb⟩ := exists_isChange hN 𝒞 hX h hor
  obtain ⟨F, hF, hFe, -⟩ := exists_equivalence hN { 𝒞 with braided := b } 𝒟 hX hX' hpb h'
  exact ⟨b, X, hX, hb, F, hF, hFe⟩

/-- **The pairs with the number in a fundamental domain count the categories up to a change of the
braiding.** -/
theorem existsUnique_parameters (hN : 2 ≤ N) {𝒟 : ℂˣ → ℤˣ → SymplecticCategory.{v, u} N}
    (h𝒟 : ∀ q ε, IsAllowed q → ∃ X, (𝒟 q ε).IsVector X ∧ HasParameters (𝒟 q ε) X q ε)
    {E : Set ℂˣ} (hE : ∀ q, ∃! p, p ∈ E ∧ IsInOrbit q p) (𝒞 : SymplecticCategory.{v, u} N) :
    ∃! p : ℂˣ × ℤˣ, (p.1 ∈ E ∧ IsAllowed p.1) ∧ 𝒞.IsChangeOf (𝒟 p.1 p.2) := by
  obtain ⟨X, _, _, hm, -⟩ := exists_isMarked hN 𝒞
  obtain ⟨q, ε, hp, hq⟩ := exists_hasParameters hN 𝒞 hm.1
  obtain ⟨p, ⟨hpE, hor⟩, -⟩ := hE q
  have hpa : IsAllowed p := .of_isInOrbit (by tauto) hor
  obtain ⟨X₁, hX₁, hp₁⟩ := h𝒟 p ε hpa
  have h₁ := isChangeOf_of_isInOrbit hN hm.1 hX₁ hp hp₁ hor
  refine ⟨(p, ε), ⟨⟨hpE, hpa⟩, h₁⟩, ?_⟩
  rintro ⟨p', ε'⟩ ⟨⟨hpE', hpa'⟩, h₂⟩
  obtain ⟨X₂, hX₂, hp₂⟩ := h𝒟 p' ε' hpa'
  obtain ⟨rfl, hor'⟩ := parameters_of_isTensorEquivalent hN hX₁ hX₂ hpa hpa' hp₁ hp₂
    (h₁.isTensorEquivalent.symm.trans h₂.isTensorEquivalent)
  exact Prod.ext ((hE p).unique ⟨hpE', hor'⟩ ⟨hpE, Or.inl rfl⟩) rfl

/-- **A family of categories with all parameters.** -/
theorem exists_family (hN : 2 ≤ N) : ∃ 𝒟 : ℂˣ → ℤˣ → SymplecticCategory.{v, u} N,
    ∀ q ε, IsAllowed q → ∃ X, (𝒟 q ε).IsVector X ∧ HasParameters (𝒟 q ε) X q ε := by
  have h : ∀ (q : ℂˣ) (ε : ℤˣ), ∃ 𝒟 : SymplecticCategory.{v, u} N,
      IsAllowed q → ∃ X, 𝒟.IsVector X ∧ HasParameters 𝒟 X q ε := fun q ε => by
    by_cases hq : IsAllowed q
    · obtain ⟨𝒟, h⟩ := exists_category.{v, u} hN hq ε
      exact ⟨𝒟, fun _ => h⟩
    · obtain ⟨𝒟, -⟩ := exists_category.{v, u} hN (Or.inl rfl) ε
      exact ⟨𝒟, fun h => absurd h hq⟩
  choose 𝒟 h𝒟 using h
  exact ⟨𝒟, h𝒟⟩

end FurtherTheorems.SymplecticFusionRules
