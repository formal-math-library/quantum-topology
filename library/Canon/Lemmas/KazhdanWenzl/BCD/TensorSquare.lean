import Canon.KazhdanWenzl.SelfDualityScalar
import Canon.Lemmas.KazhdanWenzl.BCD.HomCount
import Canon.Lemmas.KazhdanWenzl.BCD.RotationScalars
import Canon.TensorCat.RSymbol

/-!
# The tensor square with three summands

Let `X`, `A`, `B` be simple objects of a semisimple tensor category over an algebraically closed
field such that the class of `X ⊗ X` is `1 + [A] + [B]`, with `𝟙`, `A`, `B` pairwise
non-isomorphic (`TubaWenzl.HasThreeSummandSquare`).

* `TubaWenzl.HasThreeSummandSquare.finrank_hom`: the multiplicities of the summands.
* `TubaWenzl.HasThreeSummandSquare.nonempty_exactPairing`: `X` is dual to itself.
* `TubaWenzl.HasThreeSummandSquare.exists_eigenDecomposition`: in a braided category in which the
  braiding of `X` with itself acts by `a`, `b`, `l` on `A`, `B`, `𝟙`, every pairing of `X` with
  itself has an eigen decomposition, and its loop value is the self-duality scalar of `X`.
-/

namespace TubaWenzl

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Module

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The simple objects `X`, `A`, `B` with `[X ⊗ X] = 1 + [A] + [B]`, the three summands being
pairwise non-isomorphic. -/
structure HasThreeSummandSquare (X A B : C) : Prop where
  simple : Simple X
  simple_left : Simple A
  simple_right : Simple B
  unit_left : IsEmpty (𝟙_ C ≅ A)
  unit_right : IsEmpty (𝟙_ C ≅ B)
  left_right : IsEmpty (A ≅ B)
  mk_sq : (GrothendieckRing.mk (X ⊗ X) : GrothendieckRing C) =
    1 + GrothendieckRing.mk A + GrothendieckRing.mk B

namespace HasThreeSummandSquare

variable {X A B : C}

/-- The summands can be exchanged. -/
theorem swap (h : HasThreeSummandSquare X A B) : HasThreeSummandSquare X B A :=
  ⟨h.simple, h.simple_right, h.simple_left, h.unit_right, h.unit_left,
    ⟨fun e => h.left_right.false e.symm⟩, by rw [h.mk_sq]; abel⟩

variable (k : Type w) [Field k] [IsAlgClosed k] [Linear k C] [IsTensor k C] [IsSemisimple C]

omit [IsAlgClosed k] in
/-- The multiplicity of an object in the tensor square. -/
theorem finrank_hom (h : HasThreeSummandSquare X A B) (T : C) :
    finrank k (T ⟶ X ⊗ X) =
      finrank k (T ⟶ 𝟙_ C) + finrank k (T ⟶ A) + finrank k (T ⟶ B) := by
  obtain ⟨m, hm⟩ := GrothendieckRing.exists_addMonoidHom_finrank_hom k T
  have h1 := congrArg m h.mk_sq
  rw [← GrothendieckRing.mk_unit, map_add, map_add, hm, hm, hm, hm] at h1
  exact_mod_cast h1

include k in
/-- Inclusions and projections of the three summands. -/
theorem exists_retracts (h : HasThreeSummandSquare X A B) :
    ∃ (sA : A ⟶ X ⊗ X) (rA : X ⊗ X ⟶ A) (sB : B ⟶ X ⊗ X) (rB : X ⊗ X ⟶ B)
      (s : 𝟙_ C ⟶ X ⊗ X) (r : X ⊗ X ⟶ 𝟙_ C),
      sA ≫ rA = 𝟙 A ∧ sB ≫ rB = 𝟙 B ∧ s ≫ r = 𝟙 (𝟙_ C) ∧ sA ≫ rB = 0 ∧ sA ≫ r = 0 ∧
        sB ≫ rA = 0 ∧ sB ≫ r = 0 ∧ s ≫ rA = 0 ∧ s ≫ rB = 0 ∧
        rA ≫ sA + rB ≫ sB + r ≫ s = 𝟙 (X ⊗ X) := by
  have := IsLocallyFinite.hasFiniteBiproducts k C
  let S : Fin 3 → C := ![A, B, 𝟙_ C]
  obtain ⟨e⟩ : Nonempty (X ⊗ X ≅ ⨁ S) := by
    refine GrothendieckRing.nonempty_iso_of_mk_eq k ?_
    change _ = (GrothendieckRing.mk (biproduct.bicone S).pt : GrothendieckRing C)
    rw [h.mk_sq,
      GrothendieckRing.mk_eq_sum_of_bicone (biproduct.bicone S) (biproduct.isBilimit S),
      Fin.sum_univ_three]
    simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      GrothendieckRing.mk_unit]
    abel
  let s := fun i => biproduct.ι S i ≫ e.inv
  let r := fun i => e.hom ≫ biproduct.π S i
  have hsr : ∀ i j, s i ≫ r j = biproduct.ι S i ≫ biproduct.π S j := fun i j => by simp [s, r]
  have hone : ∀ i, s i ≫ r i = 𝟙 _ := fun i => by rw [hsr, biproduct.ι_π_self]
  have hne : ∀ i j, i ≠ j → s i ≫ r j = 0 := fun i j hij => by
    rw [hsr, biproduct.ι_π_ne _ hij]
  refine ⟨s 0, r 0, s 1, r 1, s 2, r 2, hone 0, hone 1, hone 2, hne 0 1 (by decide),
    hne 0 2 (by decide), hne 1 0 (by decide), hne 1 2 (by decide), hne 2 0 (by decide),
    hne 2 1 (by decide), ?_⟩
  have := congrArg (fun f => e.hom ≫ f ≫ e.inv) (biproduct.total (f := S))
  simp only [Fin.sum_univ_three, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
    Category.id_comp, Iso.hom_inv_id] at this
  have htot : r 0 ≫ s 0 + r 1 ≫ s 1 + r 2 ≫ s 2 = 𝟙 (X ⊗ X) := by
    simpa only [s, r, Category.assoc] using this
  exact htot

include k in
/-- The object `X` is dual to itself. -/
theorem nonempty_exactPairing (h : HasThreeSummandSquare X A B) :
    Nonempty (ExactPairing X X) := by
  obtain ⟨-, -, -, -, s, r, -, -, hsr, -⟩ := h.exists_retracts k
  have := h.simple
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  exact nonempty_exactPairing_of_hom k ⟨s, fun h0 => id_nonzero (𝟙_ C) (by rw [← hsr, h0,
    zero_comp])⟩

variable [BraidedCategory C]

/-- **The eigen decomposition of the tensor square.** If the braiding of `X` with itself acts by
`a`, `b`, `l` on the summands `A`, `B`, `𝟙` of `X ⊗ X`, every pairing of `X` with itself has an
eigen decomposition with these eigenvalues, with loop value the self-duality scalar of
`X`; the two idempotents factor through `A` and `B`. -/
theorem exists_eigenDecomposition (h : HasThreeSummandSquare X A B) {a b l : k}
    (ha : rSymbol k X X A = a • LinearMap.id) (hb : rSymbol k X X B = b • LinearMap.id)
    (hl : rSymbol k X X (𝟙_ C) = l • LinearMap.id) [ExactPairing X X] :
    ∃ (d : k) (P Q : X ⊗ X ⟶ X ⊗ X),
      EigenDecomposition X a b l d P Q ∧ IsSelfDualityScalar k X d ∧
        (∃ (r : X ⊗ X ⟶ A) (s : A ⟶ X ⊗ X), r ≫ s = P) ∧
        ∃ (r : X ⊗ X ⟶ B) (s : B ⟶ X ⊗ X), r ≫ s = Q := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasKernels k C
  have := h.simple
  have := h.simple_left
  have := h.simple_right
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  obtain ⟨sA, rA, sB, rB, s, r, hA, hB, hU, hAB, hAU, hBA, hBU, hUA, hUB, hsum⟩ :=
    h.exists_retracts k
  have z : ∀ {S T : C} [Simple S] [Simple T], IsEmpty (S ≅ T) → ∀ f : S ⟶ T, f = 0 :=
    fun {S T} _ _ he f => by
      by_contra hf
      have := isIso_of_hom_simple hf
      exact he.false (asIso f)
  have z' : ∀ {S T : C}, IsEmpty (S ≅ T) → IsEmpty (T ≅ S) := fun he => ⟨fun e => he.false e.symm⟩
  have sc : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 _ := fun f =>
    FSymbol.exists_eq_smul_id_of_simple (k := k) _ f
  have hin : ∀ f : 𝟙_ C ⟶ X ⊗ X, ∃ c : k, f = c • s := fun f => by
    obtain ⟨c, hc⟩ := sc (f ≫ r)
    refine ⟨c, ?_⟩
    rw [← Category.comp_id f, ← hsum, Preadditive.comp_add, Preadditive.comp_add,
      reassoc_of% z h.unit_left (f ≫ rA), reassoc_of% z h.unit_right (f ≫ rB),
      reassoc_of% hc]
    simp
  have hout : ∀ f : X ⊗ X ⟶ 𝟙_ C, ∃ c : k, f = c • r := fun f => by
    obtain ⟨c, hc⟩ := sc (s ≫ f)
    refine ⟨c, ?_⟩
    rw [← Category.id_comp f, ← hsum, Preadditive.add_comp, Preadditive.add_comp,
      Category.assoc, Category.assoc, Category.assoc,
      z (z' h.unit_left) (sA ≫ f), z (z' h.unit_right) (sB ≫ f), hc]
    simp
  obtain ⟨u, hu⟩ := hin (η_ X X)
  obtain ⟨w, hw⟩ := hout (ε_ X X)
  have hzig : ∀ (η : 𝟙_ C ⟶ X ⊗ X) (ε : X ⊗ X ⟶ 𝟙_ C),
      X ◁ η ≫ (α_ X X X).inv ≫ ε ▷ X = (ρ_ X).hom ≫ (λ_ X).inv →
      (ρ_ X).inv ≫ X ◁ η ≫ (α_ X X X).inv ≫ ε ▷ X ≫ (λ_ X).hom = 𝟙 X := fun η ε he => by
    rw [← Category.assoc (α_ X X X).inv, ← Category.assoc (X ◁ η), he]
    simp
  have he' := hzig _ _ (ExactPairing.coevaluation_evaluation X X)
  simp only [hu, hw, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, smul_smul] at he'
  have huw : u * w ≠ 0 := fun h0 => by
    rw [mul_comm, h0, zero_smul] at he'
    exact id_nonzero X he'.symm
  have hd : η_ X X ≫ ε_ X X = (u * w) • 𝟙 (𝟙_ C) := by
    rw [hu, hw]
    simp [hU, smul_smul, mul_comm]
  have hcup : cupcap X = (u * w) • (r ≫ s) := by
    rw [cupcap, hu, hw]
    simp [smul_smul]
  have hR : ∀ {T : C} {c : k}, rSymbol k X X T = c • LinearMap.id → ∀ t : T ⟶ X ⊗ X,
      t ≫ (β_ X X).hom = c • t := fun hc t => by
    simpa [rSymbol] using LinearMap.congr_fun hc t
  refine ⟨u * w, rA ≫ sA, rB ≫ sB, ⟨hd, huw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨⟨‹ExactPairing X X›⟩, fun p => ?_⟩, ⟨rA, sA, rfl⟩, rB, sB, rfl⟩
  · intro h0
    have h1 : (s ≫ cupcap X) ≫ r = 0 := by rw [h0, comp_zero, zero_comp]
    simp [hcup, reassoc_of% hU, hU] at h1
    exact h1.elim (fun h2 => huw (by simpa using h2)) (id_nonzero _)
  · intro h0
    exact id_nonzero A (by simpa [reassoc_of% hA, hA] using congrArg (fun f => sA ≫ f ≫ rA) h0)
  · intro h0
    exact id_nonzero B (by simpa [reassoc_of% hB, hB] using congrArg (fun f => sB ≫ f ≫ rB) h0)
  · simp [reassoc_of% hA]
  · simp [reassoc_of% hB]
  · simp [reassoc_of% hAB]
  · simp [reassoc_of% hBA]
  · rw [hcup, smul_smul, inv_mul_cancel₀ huw, one_smul, hsum]
  · rw [hcup, smul_smul, mul_assoc, inv_mul_cancel₀ huw, mul_one, ← Category.id_comp (β_ X X).hom,
      ← hsum]
    simp [hR ha, hR hb, hR hl]
  · obtain ⟨u', hu'⟩ := hin p.coevaluation'
    obtain ⟨w', hw'⟩ := hout p.evaluation'
    have he := hzig _ _ p.coevaluation_evaluation'
    simp only [hu', hw', MonoidalLinear.whiskerLeft_smul,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul] at he
    have : w' * u' = w * u := by
      have hne : (ρ_ X).inv ≫ X ◁ s ≫ (α_ X X X).inv ≫ r ▷ X ≫ (λ_ X).hom ≠ 0 := fun h0 =>
        id_nonzero X (by rw [← he', h0, smul_zero])
      exact smul_left_injective k hne (he.trans he'.symm)
    rw [hu', hw']
    simp [hU, smul_smul, this, mul_comm]

end HasThreeSummandSquare

end TubaWenzl
