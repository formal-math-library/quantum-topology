/-
The parameters of braided categories with the fusion rules of a symplectic group.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ClassicalExist
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ClassicalUnique
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.LabelledParameters
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ModelFamilies
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.MonoidalClassical

/-!
# Braided categories with the fusion rules of `Sp(2N)`

`FurtherTheorems.SymplecticFusionRules.SymplecticCategory N` is the type of braided categorifications
of the representation ring of the group of symplectic `2N × 2N` matrices.

* `FurtherTheorems.SymplecticFusionRules.exists_symplectic_parameters`: the braiding eigenvalues of the
  vector object are `γ q`, `-γ q⁻¹`, `-γ q ^ (-2N - 1)` with `γ = 1` or `γ = i`, and its
  self-duality scalar is the loop value of these parameters.
* `FurtherTheorems.SymplecticFusionRules.symplectic_clauses`: existence and uniqueness.
* `FurtherTheorems.SymplecticFusionRules.symplectic_isTensorEquivalent_iff`: which parameters give the
  same tensor category.
-/

open CategoryTheory MonoidalCategory TensorCat TubaWenzl

namespace FurtherTheorems.SymplecticFusionRules

universe v u

/-- The marked elements of the representation ring of `Sp(2N, ℂ)`: the classes of the vector
representation and of the two other summands of its square. -/
noncomputable def symplecticMarks (N : ℕ) :
    let R := GrothendieckRing (FDRep.IsPolynomial
      (Matrix.symplecticGroup (Fin N) ℂ).subtype).FullSubcategory
    R × R × R :=
  let ι := (Matrix.symplecticGroup (Fin N) ℂ).subtype
  let V : (FDRep.IsPolynomial ι).FullSubcategory :=
    ⟨FDRep.vector ι, FDRep.isPolynomial_vector ι⟩
  let E : (FDRep.IsPolynomial ι).FullSubcategory :=
    ⟨(FDRep.vector ι).exteriorPower 2, (FDRep.isPolynomial_vector ι).exteriorPower 2⟩
  (GrothendieckRing.mk V, GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E,
    GrothendieckRing.mk E - 1)

set_option linter.checkUnivs false in
/-- A braided category with the fusion rules of `Sp(2N)`. -/
abbrev SymplecticCategory (N : ℕ) :=
  BraidedCategorification.{0, 1, v, u} ℂ (GrothendieckRing.simpleClasses (FDRep.IsPolynomial
    (Matrix.symplecticGroup (Fin N) ℂ).subtype).FullSubcategory)

/-- The three objects match the marked elements. -/
abbrev SymplecticCategory.IsMarked {N : ℕ} (𝒞 : SymplecticCategory.{v, u} N) (X Y Z : 𝒞.C) : Prop :=
  𝒞.iso.1 (symplecticMarks N).1 = GrothendieckRing.mk X ∧
    𝒞.iso.1 (symplecticMarks N).2.1 = GrothendieckRing.mk Y ∧
      𝒞.iso.1 (symplecticMarks N).2.2 = GrothendieckRing.mk Z

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- A linear monoidal functor keeps the self-duality scalar. -/
theorem eq_of_isSelfDualityScalar_map {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ]
    (h1 : 𝟙 (𝟙_ D) ≠ 0) {X : C} {d d' : ℂ} (h : IsSelfDualityScalar ℂ X d)
    (h' : IsSelfDualityScalar ℂ (F.obj X) d') : d = d' := by
  obtain ⟨⟨p⟩, hp⟩ := h
  have e : (ε F ≫ F.map p.coevaluation' ≫ δ F X X) ≫ μ F X X ≫ F.map p.evaluation' ≫ η F =
      d' • 𝟙 (𝟙_ D) := h'.2 (@Functor.Monoidal.mapExactPairing C _ _ D _ _ F _ X X p)
  rw [Category.assoc, Category.assoc, Functor.Monoidal.δ_μ_assoc, ← F.map_comp_assoc, hp,
    F.map_smul, F.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Functor.Monoidal.ε_η] at e
  exact smul_left_injective ℂ h1 e

/-- The self-duality scalar is one of the isomorphism class. -/
theorem isSelfDualityScalar_of_iso {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] {X Y : C} (e : X ≅ Y) {d : ℂ} (h : IsSelfDualityScalar ℂ X d) :
    IsSelfDualityScalar ℂ Y d := by
  obtain ⟨⟨p₀⟩, hp⟩ := h
  refine ⟨⟨@exactPairingCongr C _ _ Y X Y X p₀ e.symm e.symm⟩, fun q => ?_⟩
  have h1 : ((q.coevaluation' ≫ Y ◁ e.inv) ≫ e.inv ▷ X) ≫ X ◁ e.hom ≫ e.hom ▷ Y ≫
      q.evaluation' = d • 𝟙 (𝟙_ C) := hp (@exactPairingCongr C _ _ X Y X Y q e e)
  rw [Category.assoc, Category.assoc, ← whisker_exchange_assoc, whiskerLeft_inv_hom_assoc,
    inv_hom_whiskerRight_assoc] at h1
  exact h1

/-- **The parameters of a braided category with the fusion rules of `Sp(2N)`.** The braiding of the
vector object has the eigenvalues `γ q`, `-γ q⁻¹`, `-γ q ^ (-2N - 1)` with `γ = 1` or `γ = i`, and
its self-duality scalar is the loop value of these parameters. -/
theorem exists_symplectic_parameters {N : ℕ} (hN : 2 ≤ N) (𝒞 : SymplecticCategory.{v, u} N)
    {X Y Z : 𝒞.C} (h : 𝒞.IsMarked X Y Z) :
    ∃ (q : ℂˣ) (γ : ℂ), IsClassicalValue (q : ℂ) ∧ (γ = 1 ∨ γ = Complex.I) ∧
      HasEigenvalues X Y Z (γ * q) (-γ * (q : ℂ)⁻¹) (γ * (-(q : ℂ) ^ (2 * N + 1))⁻¹) ∧
      IsSelfDualityScalar ℂ X (γ ^ 2 * (1 - qInt q (2 * N + 1))) := by
  obtain ⟨𝒞₀, X₀, h₀, hx₀, -⟩ := exists_marked_symplectic.{v, u} hN 1 (Or.inl Units.val_one)
  obtain ⟨h₂, h₁₁⟩ := two_mem_permissibleSymplectic hN
  obtain ⟨L, hL, ⟨e⟩, ⟨e₂⟩, ⟨e₁₁⟩⟩ :=
    𝒞₀.exists_labelling_marks 𝒞 (x := symplecticMarks N) h₀ h₂ h₁₁ hx₀ h
  obtain ⟨q, g, hq, hg, heig, hd⟩ := exists_hasFamilyData_permissibleSymplectic hN 𝒞 L hL
  have hodd := odd_two_mul_add_one N
  rw [neg_one_mul] at heig hd
  replace heig := heig.of_iso e e₂ e₁₁
  replace hd := isSelfDualityScalar_of_iso e hd
  obtain ⟨s, rfl | rfl, hsg⟩ := exists_normalised_sign hg
  · rw [one_mul] at hsg
    exact ⟨q, g, hq, hsg, heig, by rwa [sub_eq_add_neg]⟩
  · rw [neg_one_mul] at hsg
    refine ⟨-q, -g, ?_, hsg, ?_, ?_⟩
    · rw [Units.val_neg]
      exact neg_one_or_not_isOfFinOrder hq
    · convert heig using 1 <;> simp [hodd.neg_pow, inv_neg]
    · rw [qInt_neg, hodd.neg_one_pow, neg_neg, one_mul, neg_sq]
      rwa [sub_eq_add_neg]

/-- Two triples `γ q`, `-γ q⁻¹`, `-γ q ^ (-n)` with `γ = 1` or `γ = i` and odd `n` are in one orbit
of the common sign and the common inversion exactly when the values of `γ` agree and those of `q`
are in one orbit. -/
theorem orbit_iff {q q' γ γ' : ℂ} (hq : q ≠ 0) (hq' : q' ≠ 0) (hγ : γ = 1 ∨ γ = Complex.I)
    (hγ' : γ' = 1 ∨ γ' = Complex.I) {n : ℕ} (hn : Odd n) :
    (γ' * q' = γ * q ∧ -γ' * q'⁻¹ = -γ * q⁻¹ ∧ γ' * (-q' ^ n)⁻¹ = γ * (-q ^ n)⁻¹ ∨
      γ' * q' = (γ * q)⁻¹ ∧ -γ' * q'⁻¹ = (-γ * q⁻¹)⁻¹ ∧ γ' * (-q' ^ n)⁻¹ = (γ * (-q ^ n)⁻¹)⁻¹ ∨
      γ' * q' = -(γ * q) ∧ -γ' * q'⁻¹ = -(-γ * q⁻¹) ∧ γ' * (-q' ^ n)⁻¹ = -(γ * (-q ^ n)⁻¹) ∨
      γ' * q' = -(γ * q)⁻¹ ∧ -γ' * q'⁻¹ = -(-γ * q⁻¹)⁻¹ ∧
        γ' * (-q' ^ n)⁻¹ = -(γ * (-q ^ n)⁻¹)⁻¹) ↔
      γ' = γ ∧ (q' = q ∨ q' = q⁻¹ ∨ q' = -q ∨ q' = -q⁻¹) := by
  have hI := Complex.I_ne_zero
  have hII := Complex.I_mul_I
  have cancel : ∀ {a b : ℂ}, Complex.I * a = Complex.I * b → a = b := fun e =>
    mul_left_cancel₀ hI e
  constructor
  · intro h
    have hg : γ' = γ := by
      have e : γ' ^ 2 = γ ^ 2 ∨ γ' ^ 2 = (γ ^ 2)⁻¹ := by
        have v : ∀ {g z : ℂ}, z ≠ 0 → g ^ 2 = -(g * z * (-g * z⁻¹)) := fun hz => by field_simp
        rw [v (g := γ') hq', v (g := γ) hq, inv_neg, mul_inv (γ * q)]
        rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> rw [h1, h2]
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl (by rw [neg_mul_neg])
        · exact Or.inr (by rw [neg_mul_neg])
      rcases hγ with rfl | rfl <;> rcases hγ' with rfl | rfl <;> first | rfl | norm_num at e
    subst hg
    refine ⟨rfl, ?_⟩
    rcases hγ with rfl | rfl
    · simp only [one_mul] at h
      exact h.imp And.left (Or.imp And.left (Or.imp And.left And.left))
    · rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl (cancel h)
      · exact Or.inr (Or.inr (Or.inr (cancel (by rw [h, mul_inv, Complex.inv_I]; ring))))
      · exact Or.inr (Or.inr (Or.inl (cancel (by rw [h]; ring))))
      · exact Or.inr (Or.inl (cancel (by rw [h, mul_inv, Complex.inv_I]; ring)))
  · rintro ⟨rfl, h⟩
    have hpow : ∀ m : ℕ, (q⁻¹) ^ m = (q ^ m)⁻¹ := fun m => inv_pow q m
    rcases hγ with rfl | rfl
    · rcases h with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl (by simp [inv_neg]))
      · exact Or.inr (Or.inr (Or.inl (by simp [hn.neg_pow, inv_neg])))
      · exact Or.inr (Or.inr (Or.inr (by simp [hn.neg_pow, inv_neg])))
    · rcases h with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (by simp [inv_neg, mul_comm])))
      · exact Or.inr (Or.inr (Or.inl (by simp [hn.neg_pow, inv_neg])))
      · exact Or.inr (Or.inl (by simp [hn.neg_pow, inv_neg, mul_comm]))

/-- The three clauses of the classification for the representation ring of `Sp(2N, ℂ)`. -/
theorem symplectic_clauses {N : ℕ} (hN : 2 ≤ N) :
    (∀ (𝒞 : SymplecticCategory.{v, u} N) (X Y Z : 𝒞.C), 𝒞.IsMarked X Y Z →
      ∃ q r γ : ℂ, (q ≠ 0 ∧ r ≠ 0 ∧ (γ = 1 ∨ γ = Complex.I) ∧ IsClassicalValue q ∧
          (r = -1 * q ^ (2 * N + 1) ∨ Even (2 * N + 1) ∧ r = -(-1 * q ^ (2 * N + 1)))) ∧
        HasEigenvalues X Y Z (γ * q) (-γ * q⁻¹) (γ * r⁻¹)) ∧
    (∀ q r γ : ℂ, (q ≠ 0 ∧ r ≠ 0 ∧ (γ = 1 ∨ γ = Complex.I) ∧ IsClassicalValue q ∧
          (r = -1 * q ^ (2 * N + 1) ∨ Even (2 * N + 1) ∧ r = -(-1 * q ^ (2 * N + 1)))) →
      ∃ (𝒞 : SymplecticCategory.{v, u} N) (X Y Z : 𝒞.C), 𝒞.IsMarked X Y Z ∧
        HasEigenvalues X Y Z (γ * q) (-γ * q⁻¹) (γ * r⁻¹)) ∧
    ∀ (𝒞 : SymplecticCategory.{v, u} N) (X Y Z : 𝒞.C) (𝒞' : SymplecticCategory.{v, u} N)
      (X' Y' Z' : 𝒞'.C) (a b c : ℂ), 𝒞.IsMarked X Y Z → 𝒞'.IsMarked X' Y' Z' →
      HasEigenvalues X Y Z a b c → HasEigenvalues X' Y' Z' a b c →
      ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X') := by
  obtain ⟨h₂, h₁₁⟩ := two_mem_permissibleSymplectic hN
  exact classical_classification (x := symplecticMarks N) (n := 2 * N + 1) (ε := (-1 : ℂ))
    (neg_ne_zero.2 one_ne_zero) mem_permissibleSymplectic_of_le h₂ h₁₁
    (exists_marked_symplectic.{v, u} hN) (exists_hasFamilyData_permissibleSymplectic hN)
    (fun 𝒞 𝒞' X X' h h' q γ hq hγ he he' => classical_equivalence.{1}
      mem_permissibleSymplectic_of_le h₂ h₁₁ (exists_reference_symplectic.{1} hN)
      𝒞 𝒞' X X' h h' q γ hq hγ he he')

/-- A monoidal equivalence of two categorifications of a ring induces an automorphism of the ring
that keeps the distinguished set. -/
theorem exists_ringEquiv_of_monoidal {A : Type*} [Ring A] {B : Set A}
    (𝒞 𝒞' : BraidedCategorification.{0, _, v, u} ℂ B) (F : 𝒞.C ⥤ 𝒞'.C) [F.Monoidal]
    [F.PreservesZeroMorphisms] [F.IsEquivalence] :
    ∃ σ : A ≃+* A, σ '' B = B ∧ ∀ {y : A} {W : 𝒞.C}, 𝒞.iso.1 y = GrothendieckRing.mk W →
      𝒞'.iso.1 (σ y) = GrothendieckRing.mk (F.obj W) := by
  obtain ⟨φ, hφ, hφmk⟩ := exists_ringEquiv_map F
  refine ⟨𝒞.iso.1.trans (φ.trans 𝒞'.iso.1.symm), ?_, fun hy => by simp [hy, hφmk]⟩
  calc _ = 𝒞'.iso.1.symm '' (φ '' (𝒞.iso.1 '' B)) := by
        rw [Set.image_image, Set.image_image]; rfl
    _ = 𝒞'.iso.1.symm '' GrothendieckRing.simpleClasses 𝒞'.C := by rw [𝒞.iso.2, hφ]
    _ = 𝒞'.iso.1.symm '' (𝒞'.iso.1 '' B) := congrArg _ 𝒞'.iso.2.symm
    _ = B := by simp [Set.image_image]

/-- A tensor equivalence of two categories with the fusion rules of `Sp(2N)` takes the vector object
to the vector object. -/
theorem nonempty_iso_of_isTensorEquivalence {N : ℕ} (hN : 2 ≤ N)
    (𝒞 𝒞' : SymplecticCategory.{v, u} N) {X Y Z : 𝒞.C} {X' Y' Z' : 𝒞'.C}
    (h : 𝒞.IsMarked X Y Z) (h' : 𝒞'.IsMarked X' Y' Z') (F : 𝒞.C ⥤ 𝒞'.C) [F.Monoidal]
    (hF : IsTensorFunctor ℂ F) [F.IsEquivalence] : Nonempty (F.obj X ≅ X') := by
  have := hF.1
  obtain ⟨σ, hσ, hval⟩ := exists_ringEquiv_of_monoidal 𝒞 𝒞' F
  refine 𝒞'.nonempty_iso_of_iso_eq_mk (a := (symplecticMarks N).1) ?_ h'.1
  rw [← hval h.1]
  exact congrArg 𝒞'.iso.1 (map_vector_symplectic hN σ hσ).symm

/-- The eigenvalues of the braiding of the vector object with itself fix its self-duality scalar. -/
theorem isSelfDualityScalar_of_hasEigenvalues {N : ℕ} (hN : 2 ≤ N) (𝒞 : SymplecticCategory.{v, u} N)
    {X Y Z : 𝒞.C} (h : 𝒞.IsMarked X Y Z) {q : ℂˣ} {γ : ℂ} (hγ : γ = 1 ∨ γ = Complex.I)
    (he : HasEigenvalues X Y Z (γ * q) (-γ * (q : ℂ)⁻¹) (γ * (-(q : ℂ) ^ (2 * N + 1))⁻¹)) :
    IsSelfDualityScalar ℂ X (γ ^ 2 * (1 - qInt q (2 * N + 1))) := by
  obtain ⟨q', γ', -, hγ', he', hd⟩ := exists_symplectic_parameters hN 𝒞 h
  obtain ⟨e₁, e₂, e₃⟩ := he'.unique he
  obtain ⟨rfl, -⟩ := (orbit_iff q.ne_zero q'.ne_zero hγ hγ' (odd_two_mul_add_one N)).1
    (Or.inl ⟨e₁, e₂, e₃⟩)
  have hγ0 : γ' ≠ 0 := by rcases hγ with rfl | rfl <;> simp
  obtain rfl : q' = q := Units.ext (mul_left_cancel₀ hγ0 e₁)
  exact hd

/-- Where one categorification is labelled with the one-box rule, every one has a parity in which
the object of one box is odd. -/
theorem exists_odd_grading {A : Type*} [Ring A] {B : Set A} {S : Set YoungDiagram}
    (hS : ∀ μ ∈ S, ∀ ν ≤ μ, ν ∈ S) (𝒞₀ : BraidedCategorification.{0, _, v, u} ℂ B)
    {X₀ : YoungDiagram → 𝒞₀.C} (h₀ : IsBoxRuleLabelling S X₀) {y : A}
    (hy : 𝒞₀.iso.1 y = GrothendieckRing.mk (X₀ oneBox))
    (𝒞 : BraidedCategorification.{0, _, v, u} ℂ B) {X : 𝒞.C}
    (hX : 𝒞.iso.1 y = GrothendieckRing.mk X) :
    ∃ γ : Grading (Multiplicative (ZMod 2)) 𝒞.C, γ.component (Multiplicative.ofAdd 1) X := by
  obtain ⟨W, hW, hval⟩ := 𝒞₀.exists_labelling 𝒞 h₀
  obtain ⟨i⟩ : Nonempty (W oneBox ≅ X) := 𝒞.nonempty_iso_of_iso_eq_mk
    (by rw [← hval _ h₀.2.1, ← hy, RingEquiv.symm_apply_apply]) hX
  obtain ⟨γ, hγ⟩ := 𝒞.exists_grading hW (.of_le hS)
  exact ⟨γ, γ.of_iso i hγ⟩

/-- The eigenvalues of a `q` that is not a root of unity are distinct. -/
theorem distinct_of_not_isOfFinOrder {N : ℕ} (hN : 1 ≤ N) {q γ : ℂ} (hγ : γ ≠ 0) (h0 : q ≠ 0)
    (hq : ¬IsOfFinOrder q) : γ * q ≠ -γ * q⁻¹ ∧ γ * q ≠ γ * (-q ^ (2 * N + 1))⁻¹ ∧
      -γ * q⁻¹ ≠ γ * (-q ^ (2 * N + 1))⁻¹ := by
  have hpow : ∀ n, 0 < n → q ^ n ≠ 1 ∧ q ^ n ≠ -1 := fun n hn =>
    ⟨fun e => hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, e⟩), fun e =>
      hq (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * n, by omega, by rw [mul_comm, pow_mul, e]; norm_num⟩)⟩
  refine ⟨fun e => (hpow 2 two_pos).2 ?_, fun e => (hpow (2 * N + 2) (by omega)).2 ?_,
    fun e => (hpow (2 * N) (by omega)).1 ?_⟩ <;> field_simp at e
  · linear_combination e
  · linear_combination e
  · exact mul_right_cancel₀ h0 (by rw [← pow_succ]; linear_combination -e)

/-- **Tensor equivalence of categories with the fusion rules of `Sp(2N)`.** Two such categories are
tensor equivalent exactly when the values of `γ` agree and those of `q` agree up to sign and
inversion. -/
theorem symplectic_isTensorEquivalent_iff {N : ℕ} (hN : 2 ≤ N) {𝒞 𝒞' : SymplecticCategory.{v, u} N}
    {X Y Z : 𝒞.C} {X' Y' Z' : 𝒞'.C} (h : 𝒞.IsMarked X Y Z) (h' : 𝒞'.IsMarked X' Y' Z')
    {q q' : ℂˣ} {γ γ' : ℂ} (hq : IsClassicalValue (q : ℂ)) (hq' : IsClassicalValue (q' : ℂ))
    (hγ : γ = 1 ∨ γ = Complex.I) (hγ' : γ' = 1 ∨ γ' = Complex.I)
    (he : HasEigenvalues X Y Z (γ * q) (-γ * (q : ℂ)⁻¹) (γ * (-(q : ℂ) ^ (2 * N + 1))⁻¹))
    (he' : HasEigenvalues X' Y' Z' (γ' * q') (-γ' * (q' : ℂ)⁻¹)
      (γ' * (-(q' : ℂ) ^ (2 * N + 1))⁻¹)) :
    IsTensorEquivalent ℂ 𝒞.C 𝒞'.C ↔ γ' = γ ∧
      ((q' : ℂ) = q ∨ (q' : ℂ) = (q : ℂ)⁻¹ ∨ (q' : ℂ) = -q ∨ (q' : ℂ) = -(q : ℂ)⁻¹) := by
  obtain ⟨c1, -, c3⟩ := symplectic_clauses.{v, u} hN
  obtain ⟨𝒞₀, X₀, h₀, hx₀, -⟩ := exists_marked_symplectic.{v, u} hN 1 (Or.inl Units.val_one)
  have hmon := symplectic_monoidal.{v, u} N hN ⟨𝒞₀, X₀, h₀, hx₀⟩ c1 c3
  have key := @orbit_iff q q' γ γ' q.ne_zero q'.ne_zero hγ hγ' _ (odd_two_mul_add_one N)
  have key' := @orbit_iff q' q γ' γ q'.ne_zero q.ne_zero hγ' hγ _ (odd_two_mul_add_one N)
  have hγ0 : ∀ {γ : ℂ}, γ = 1 ∨ γ = Complex.I → γ ≠ 0 := by rintro _ (rfl | rfl) <;> simp
  by_cases hf : IsOfFinOrder (q : ℂ)
  · by_cases hf' : IsOfFinOrder (q' : ℂ)
    · have hpm : ∀ {q : ℂˣ}, IsClassicalValue (q : ℂ) → IsOfFinOrder (q : ℂ) →
          ((q : ℂ) = 1 ∨ (q : ℂ) = -1) ∧ qInt q (2 * N + 1) = 2 * N + 1 := fun {q} hq hf => by
        rcases hq with e | e | e
        · obtain rfl : q = 1 := Units.ext e
          exact ⟨Or.inl e, by rw [qInt_one_unit]; push_cast; rfl⟩
        · obtain rfl : q = -1 := Units.ext e
          exact ⟨Or.inr e, by
            rw [qInt_neg_one, (odd_two_mul_add_one N).neg_one_pow]; push_cast; ring⟩
        · exact absurd hf e
      obtain ⟨hq1, hqi⟩ := hpm hq hf
      obtain ⟨hq1', hqi'⟩ := hpm hq' hf'
      refine ⟨fun ⟨F, hF, hT, hE⟩ => ⟨?_, ?_⟩, fun hor => ?_⟩
      · obtain ⟨e⟩ := nonempty_iso_of_isTensorEquivalence hN 𝒞 𝒞' h h' F hT
        have hd := isSelfDualityScalar_of_hasEigenvalues hN 𝒞 h hγ he
        have hd' := isSelfDualityScalar_of_iso e.symm
          (isSelfDualityScalar_of_hasEigenvalues hN 𝒞' h' hγ' he')
        have := hT.1
        have := hT.2.1
        have : Simple (𝟙_ 𝒞'.C) := TensorCat.simple_unit ℂ
        have e₂ := eq_of_isSelfDualityScalar_map F (id_nonzero _) hd hd'
        rw [hqi, hqi'] at e₂
        have e₃ : γ ^ 2 = γ' ^ 2 := by
          have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          exact mul_right_cancel₀ hN0 (by linear_combination (-1 / 2 : ℂ) * e₂)
        rcases hγ with rfl | rfl <;> rcases hγ' with rfl | rfl <;> first | rfl | norm_num at e₃
      · rcases hq1 with e | e <;> rcases hq1' with e' | e' <;> simp [e, e']
      · refine isTensorEquivalent_of_orbit (x := symplecticMarks N)
          (fun 𝒟 U V W 𝒟' U' V' W' a b c k k' e e' => ?_) (fun 𝒟 U hU => ?_) h h' he he'
          (key.2 hor)
        · obtain ⟨F, hF, hE, -⟩ := c3 𝒟 U V W 𝒟' U' V' W' a b c k k' e e'
          exact ⟨F, hF, hE⟩
        · exact exists_odd_grading mem_permissibleSymplectic_of_le 𝒞₀ h₀ hx₀.1 𝒟 hU
    · obtain ⟨d₁, d₂, d₃⟩ :=
        distinct_of_not_isOfFinOrder (N := N) (by omega) (hγ0 hγ') q'.ne_zero hf'
      have := (hmon 𝒞' X' Y' Z' 𝒞 X Y Z _ _ _ _ _ _ h' h he' he d₁ d₂ d₃).trans key'
      have hsymm : ∀ {a b : ℂ}, a = b ∨ a = b⁻¹ ∨ a = -b ∨ a = -b⁻¹ →
          b = a ∨ b = a⁻¹ ∨ b = -a ∨ b = -a⁻¹ := by
        rintro a b (rfl | rfl | rfl | rfl) <;> simp [inv_neg]
      exact ⟨fun e => (this.1 e.symm).imp Eq.symm hsymm,
        fun e => (this.2 (e.imp Eq.symm hsymm)).symm⟩
  · rw [← key]
    obtain ⟨d₁, d₂, d₃⟩ := distinct_of_not_isOfFinOrder (N := N) (by omega) (hγ0 hγ) q.ne_zero hf
    exact hmon 𝒞 X Y Z 𝒞' X' Y' Z' _ _ _ _ _ _ h h' he he' d₁ d₂ d₃

end FurtherTheorems.SymplecticFusionRules
