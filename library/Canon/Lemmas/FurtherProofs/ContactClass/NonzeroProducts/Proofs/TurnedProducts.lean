/-
Products that are not zero, read at another vertex of the triangle.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.ChangedData
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.LowerTranslates

/-!
# Products read at another vertex

A triangle whose edges are on three families of circles has no first vertex.  So a cycle of two of
the families and one of the next two have a product that is no boundary exactly when the last cycle
and a cycle of the third pair have one on which a cocycle, the first cycle, does not vanish.

## Main definitions

* `FurtherProofs.ContactClass.IsNonzeroPairing`: products on which a cocycle does not vanish.

## Main results

* `FurtherProofs.ContactClass.hasNonzeroProduct_iff_isNonzeroPairing`: the other vertex.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (triangles)
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped ENNReal TensorProduct

noncomputable section

namespace FurtherProofs.ContactClass

section Algebra

variable {A B C A' C' : Type*}

/-- A linear form on a free module. -/
theorem linearCombination_eq_sum [Fintype A] (f : A → ZMod 2) (a : A →₀ ZMod 2) :
    Finsupp.linearCombination (ZMod 2) f a = ∑ x, a x * f x :=
  (Finsupp.linearCombination_apply _ _).trans (Finsupp.sum_fintype _ _ fun _ => zero_smul _ _)

/-- Functions of the generators that vanish on boundaries are the cycles of the transposed
differential. -/
theorem forall_linearCombination_eq_zero_iff [Finite A'] (σ : A ≃ A')
    {d : (A →₀ ZMod 2) →ₗ[ZMod 2] (A →₀ ZMod 2)} {d' : (A' →₀ ZMod 2) →ₗ[ZMod 2] (A' →₀ ZMod 2)}
    (h : ∀ x y, d (Finsupp.single x 1) y = d' (Finsupp.single (σ y) 1) (σ x)) {a : A →₀ ZMod 2}
    {f : A' → ZMod 2} (hf : ∀ x, f (σ x) = a x) :
    (∀ v, Finsupp.linearCombination (ZMod 2) f (d' v) = 0) ↔ d a = 0 := by
  have := Fintype.ofFinite A'
  have := Fintype.ofEquiv A' σ.symm
  have key : ∀ y, Finsupp.linearCombination (ZMod 2) f (d' (Finsupp.single (σ y) 1)) = d a y :=
    fun y => by
      rw [MinusDual.apply_eq_sum, linearCombination_eq_sum, ← σ.sum_comp]
      exact Finset.sum_congr rfl fun x _ => by rw [hf, h, mul_comm]
  refine ⟨fun h => Finsupp.ext fun y => (key y).symm.trans (h _), fun h v => ?_⟩
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw, add_zero]
  | single x c =>
    obtain ⟨y, rfl⟩ := σ.surjective x
    rw [← Finsupp.smul_single_one, map_smul, map_smul, key, h, Finsupp.zero_apply, smul_zero]

/-- A trilinear form on free modules in the cyclic order. -/
theorem linearCombination_turn [Finite A'] [Finite C'] (σ : A ≃ A') (τ : C ≃ C')
    {T : (A →₀ ZMod 2) ⊗[ZMod 2] (B →₀ ZMod 2) →ₗ[ZMod 2] (C →₀ ZMod 2)}
    {T' : (B →₀ ZMod 2) ⊗[ZMod 2] (C' →₀ ZMod 2) →ₗ[ZMod 2] (A' →₀ ZMod 2)}
    (h : ∀ x y v, T (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v =
      T' (Finsupp.single y 1 ⊗ₜ Finsupp.single (τ v) 1) (σ x)) {a : A →₀ ZMod 2}
    {f : A' → ZMod 2} (hf : ∀ x, f (σ x) = a x) {g : C → ZMod 2} {c : C' →₀ ZMod 2}
    (hc : ∀ v, c (τ v) = g v) (b : B →₀ ZMod 2) :
    Finsupp.linearCombination (ZMod 2) g (T (a ⊗ₜ b)) =
      Finsupp.linearCombination (ZMod 2) f (T' (b ⊗ₜ c)) := by
  have := Fintype.ofFinite A'
  have := Fintype.ofFinite C'
  have := Fintype.ofEquiv A' σ.symm
  have := Fintype.ofEquiv C' τ.symm
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add b b' hb hb' => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hb, hb']
  | single y r =>
    have h₁ := MinusDual.apply_eq_sum
      (T ∘ₗ (TensorProduct.mk (ZMod 2) _ _).flip (Finsupp.single y 1)) a
    have h₂ := MinusDual.apply_eq_sum
      (T' ∘ₗ TensorProduct.mk (ZMod 2) _ _ (Finsupp.single y 1)) c
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply] at h₁ h₂
    rw [← Finsupp.smul_single_one, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul,
      map_smul, map_smul, map_smul]
    simp only [linearCombination_eq_sum, h₁, h₂, ← σ.sum_comp, ← τ.sum_comp, hf, hc, h,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => by ring)

end Algebra

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- For the paths `P`, `Q`, `R` at the vertices of the triangle of the families `i`, `j`, `l` and
the family `K` over it a cycle of the first two families and a cycle of the last two have a product
on which some cocycle of generators in `S` does not vanish. -/
def IsNonzeroPairing (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (P Q R : D.PathOn) (K : D.FamilyOn)
    (S : Set (D.Generator i l)) : Prop :=
  ∃ (x : D.Generator i j →₀ ZMod 2) (z : D.Generator j l →₀ ZMod 2) (f : D.Generator i l → ZMod 2),
    (D.pair i j hij).hatDifferential P x = 0 ∧ (D.pair j l hjl).hatDifferential Q z = 0 ∧
      support f ⊆ S ∧
      (∀ v, Finsupp.linearCombination (ZMod 2) f ((D.pair i l hil).hatDifferential R v) = 0) ∧
      Finsupp.linearCombination (ZMod 2) f (triangleMap (range ∘ D.curve i) (range ∘ D.curve j)
        (range ∘ D.curve l) D.w K (x ⊗ₜ z)) ≠ 0

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}

/-- **Products that are not zero, read at another vertex.** -/
theorem hasNonzeroProduct_iff_isNonzeroPairing (hk : D.k = 1) (hD : D.IsAdmissible)
    {S : Set (D.Generator i j)} (hS : IsClassClosed (D.pair i j hij) S) {P Q R : D.PathOn}
    {K : D.FamilyOn} (hP : Δ.IsRegularPath 3 j l hjl P) (hQ : Δ.IsRegularPath 3 l i hil.symm Q)
    (hR : Δ.IsRegularPath 3 j i hij.symm R) (hK : IsFamilyOver Δ j l i P Q R K) :
    HasNonzeroProduct D i j l S ↔ IsNonzeroPairing hjl hil.symm hij.symm P Q R K
      (swapGenerator ⁻¹' S : Set (D.Generator j i)) := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have : Finite (D.Generator j i) := (D.pair j i hij.symm).finite_generator
  have : Finite (D.Generator l i) := (D.pair l i hil.symm).finite_generator
  obtain ⟨J, rfl, rfl, rfl⟩ := exists_paths_eq hjl hil.symm P Q R
  let m : Fin D.k := ⟨0, by rw [hk]; exact one_pos⟩
  have hc : IsTriangleCount Δ 3 m J univ univ univ fun x y v => triangles m K x y v :=
    fun b => ⟨K, hK, fun _ _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨L, hL, hLc⟩ := hc.turn (isTriangleSetting_of_isRegularPath hk hD hjl hil.symm hij.symm
    hP hQ hR) (by norm_num) ENNReal.ofNat_ne_top 0
  rw [MultiAnalyticData.IsRegularFamily, turnPaths_self, turnPaths_self,
    turnPaths_of_ne J hij.symm] at hL
  have hR' := isRegularPath_reverse hR
  have hQ' := isRegularPath_reverse hQ
  have h₁ : ∀ x y : D.Generator i j, (D.pair i j hij).hatDifferential (fun s => J j i (1 - s))
      (Finsupp.single x 1) y = (D.pair j i hij.symm).hatDifferential (J j i)
        (Finsupp.single (swapGeneratorEquiv y) 1) (swapGeneratorEquiv x) :=
    Duality.hatDifferential_dual_apply (D.pair j i hij.symm) (J j i)
  have h₂ : ∀ x y : D.Generator l i, (D.pair l i hil.symm).hatDifferential (J l i)
      (Finsupp.single x 1) y = (D.pair i l hil).hatDifferential (fun s => J l i (1 - s))
        (Finsupp.single (swapGeneratorEquiv y) 1) (swapGeneratorEquiv x) := fun x y =>
    (Duality.hatDifferential_dual_apply (D.pair l i hil.symm) (J l i) (swapGenerator y)
      (swapGenerator x)).symm
  have hT : ∀ x y v, triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w L
      (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v = triangleMap (range ∘ D.curve j)
        (range ∘ D.curve l) (range ∘ D.curve i) D.w K
          (Finsupp.single y 1 ⊗ₜ Finsupp.single (swapGeneratorEquiv v) 1) (swapGeneratorEquiv x) :=
    fun x y v => by
      rw [triangleMap_single_apply hk m hil, triangleMap_single_apply hk m hij.symm]
      exact hLc x trivial y trivial v trivial 0 le_rfl
  constructor
  · intro h
    obtain ⟨a, b, ha, ha0, hb0, hab⟩ := h.isNonzeroProduct hk hD hS hR' hP hQ' hL
    obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_le_ker_of_notMem hab
    obtain ⟨g, rfl⟩ : ∃ g, φ = Finsupp.linearCombination (ZMod 2) g :=
      ⟨fun v => φ (Finsupp.single v 1), Finsupp.lhom_ext' fun v => LinearMap.ext_ring (by simp)⟩
    let c : D.Generator l i →₀ ZMod 2 := Finsupp.equivFunOnFinite.symm (g ∘ swapGenerator)
    refine ⟨b, c, a ∘ swapGenerator, hb0, (forall_linearCombination_eq_zero_iff
      swapGeneratorEquiv h₂ fun _ => rfl).1 fun v => hφ0 ⟨v, rfl⟩,
      fun x hx => ha (Finsupp.mem_support_iff.2 hx), (forall_linearCombination_eq_zero_iff
        swapGeneratorEquiv h₁ fun _ => rfl).2 ha0, ?_⟩
    rwa [← linearCombination_turn swapGeneratorEquiv swapGeneratorEquiv hT (fun _ => rfl)
      (g := g) (fun _ => rfl) b]
  · rintro ⟨b, c, f, hb0, hc0, hf, hf0, hne⟩
    refine ⟨hij, hjl, hil, Δ, _, _, _, L, hR', hP, hQ', hL,
      Finsupp.equivFunOnFinite.symm (f ∘ swapGenerator), b,
      fun x hx => hf (Finsupp.mem_support_iff.1 hx), (forall_linearCombination_eq_zero_iff
        swapGeneratorEquiv h₁ fun _ => rfl).1 hf0, hb0, ?_⟩
    rintro ⟨v, hv⟩
    rw [← linearCombination_turn swapGeneratorEquiv swapGeneratorEquiv hT
      (a := Finsupp.equivFunOnFinite.symm (f ∘ swapGenerator)) (fun _ => rfl)
      (g := c ∘ swapGenerator) (fun _ => rfl) b] at hne
    refine hne ?_
    rw [← hv]
    exact (forall_linearCombination_eq_zero_iff swapGeneratorEquiv h₂ fun _ => rfl).2 hc0 v

end FurtherProofs.ContactClass

end
