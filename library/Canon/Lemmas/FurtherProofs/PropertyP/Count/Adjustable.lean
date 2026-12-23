/-
Classes of families of equations with insertions which can be brought into general position.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Close
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Adjustment
import Canon.Lemmas.FurtherProofs.PropertyP.Count.GeneralPosition
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.RegularFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Transverse

/-!
# Adjustable families of equations

Small terms are added to the equations of a family, and the conditions of insertions are changed a
little, to bring them into general position.  This can be done in classes of families with the
properties listed here: the equations are Fredholm, the solutions have limits which lose more
dimension than conditions, and the terms and the further paths are enough.

## Main definitions

* `FurtherProofs.PropertyP.boundedSolutions he 𝒜 K`: the bounded solutions of the equations in a
  class of families.
* `FurtherProofs.PropertyP.Insertions.LeDim he P C dim n`: the strata have dimension at least `n`.
* `FurtherProofs.PropertyP.IsAdjustable`: adjustable classes.

## Main result

* `FurtherProofs.PropertyP.IsAdjustable.subset`: parts of adjustable classes.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open MeasureTheory Set Filter Manifold Function Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} (he : IsLocalFrameOn I E ∞ e univ)
  {ι κ ν T : Type*}

/-- The bounded solutions of the equations with parameters in `K` of the families in `𝒜`. -/
def boundedSolutions (𝒜 : Set (T → Perturbation (I := I) e q)) (K : Set T) :
    Set (Fin 4 → M → ℍ[ℝ]) :=
  {A | (∃ b, ∀ i x, ‖A i x‖ ≤ b) ∧ ∃ P ∈ 𝒜, ∃ t ∈ K, IsSolution he (P t) A}

variable [Fintype κ] [Fintype ν]

/-- **The strata have dimension at least `n`**: if some of the conditions hold at a bounded solution
`A`, then the dimension `dim A` less two for each of them is at least `n`. -/
def Insertions.LeDim (P : Perturbation (I := I) e q) (C : Insertions e G ι κ ℂ)
    (dim : (Fin 4 → M → ℍ[ℝ]) → ℤ) (n : ℤ) : Prop :=
  ∀ ⦃A⦄, IsSolution he P A → (∃ b, ∀ i x, ‖A i x‖ ≤ b) →
    ∀ (J : Finset ι) (x : ι → M), C.Holds q A J x → n + 2 * J.card ≤ dim A

variable {he} [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] [Fintype ι]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) {C₁ : ℝ≥0} [ht : Fact (IsTwist e q)]
  (hC₁ : IsEmbedded he q C₁) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  {C : Insertions e G ι κ ℂ} (L : Adjustment C ν) (F : ι → κ → Set M) (W : T → ι → κ → M → ℝ)
  (φ : T → ι → M → ℂ) (ρ : T → ℝ) (K : Set T) (S : Set (FiniteTerm I e q))
  (dim : (Fin 4 → M → ℍ[ℝ]) → ℤ) (𝒜 : Set (T → Perturbation (I := I) e q))

/-- **Adjustable classes.**  The class `𝒜` of families of equations with the parameters in `K` and
insertions is closed under the addition of small multiples of terms in `S`, and these terms and the
further paths and shifts `L` are enough to make the equations and the conditions transverse where
the factor `ρ` does not vanish.  Where `ρ` vanishes, they are in general position. -/
structure IsAdjustable : Prop where
  contDiff : ContDiff ℝ 2 ρ
  isCompact : IsCompact K
  isFamily : C.IsFamily 2 F W φ
  domain_subset (i : ι) : C.domain i ⊆ C.region i
  cutoff_eq_one {t : T} (i : ι) {x : M} : t ∈ K → x ∈ C.domain i → φ t i x = 0 →
    ∀ᶠ y in 𝓝 x, L.cutoff i y = 1
  disjoint_term {R : FiniteTerm I e q} (i : ι) : R ∈ S → Disjoint (C.region i) R.1.support
  disjoint_support {P : T → Perturbation (I := I) e q} (i : ι) (t : T) : P ∈ 𝒜 →
    Disjoint (C.region i) (P t).support
  termFamily_mem {P : T → Perturbation (I := I) e q} {R : Finset (FiniteTerm I e q)} : P ∈ 𝒜 →
    ↑R ⊆ S → ∀ᶠ w in 𝓝 (0 : R → ℝ), (fun t => termFamily P (fun m : R => m.1.1) ρ (w, t)) ∈ 𝒜
  exists_isFredholmFamily {P : T → Perturbation (I := I) e q} : P ∈ 𝒜 →
    ∃ (m : ℕ) (Q : Fin m → Perturbation (I := I) e q) (c : Fin m → T → ℝ)
      (hP : IsPerturbationPath P Q c), (∀ m, ContDiff ℝ 2 (c m)) ∧
        ∀ {A₀ : Fin 4 → M → ℍ[ℝ]} (hA₀ : ∃ b, ∀ i x, ‖A₀ i x‖ ≤ b) {t : T}, t ∈ K →
          IsSolution he (P t) A₀ → ∀ R : Finset (FiniteTerm I e q), ↑R ⊆ S →
            IsFredholmFamily (hP.termFamily (fun m : R => m.1.2) (contDiff.of_le one_le_two)) hN hA₀
              ht.out hC₁ hd (dim A₀)
  dim_eq {A B : Fin 4 → M → ℍ[ℝ]} : A ∈ boundedSolutions he 𝒜 K → B ∈ boundedSolutions he 𝒜 K →
    InClass e q B A → dim A = dim B
  even_dim {A : Fin 4 → M → ℍ[ℝ]} : Nontrivial T → A ∈ boundedSolutions he 𝒜 K → Even (dim A)
  exists_le_dim {P : T → Perturbation (I := I) e q} : P ∈ 𝒜 →
    ∃ m, ∀ A ∈ boundedSolutions he {P} K, m ≤ dim A
  isInGeneralPosition {P : T → Perturbation (I := I) e q} {t : T} : P ∈ 𝒜 → t ∈ K → ρ t = 0 →
    IsInGeneralPosition he (P t) (C.vary (W t) (φ t))
  eq_zero_of_terms {P : T → Perturbation (I := I) e q} {t : T} {A : Fin 4 → M → ℍ[ℝ]}
    {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    {v : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} (hA : IsSolution he (P t) A) :
    P ∈ 𝒜 → t ∈ K → (∃ b, ∀ i x, ‖A i x‖ ≤ b) → IsLinearization he (P t) A D →
      (∀ J, ⟪v, D J⟫ = 0) → (∀ R ∈ S, ⟪v, perturbationForm hA.isConnection R.2⟫ = 0) → v = 0
  surjective_transportSum {A : Fin 4 → M → ℍ[ℝ]} {i : ι} {x : M} :
    A ∈ boundedSolutions he 𝒜 K → dim A ≤ 2 * Fintype.card ι → x ∈ tsupport (L.cutoff i) →
      Surjective fun v : ν → ℝ => transportSum q (L.path i) (fun k => v k • L.weight i k) A x
  exists_limit {P : T → Perturbation (I := I) e q} {R : Finset (FiniteTerm I e q)}
    {w : ℕ → R → ℝ} {p : ℕ → (ι → ν → ℝ) × (ι → ℂ)} {p₀ : (ι → ν → ℝ) × (ι → ℂ)} {t : ℕ → T}
    {A : ℕ → Fin 4 → M → ℍ[ℝ]} {m : ℤ} {J : Finset ι} {x : ℕ → ι → M} :
    P ∈ 𝒜 → ↑R ⊆ S → Tendsto w atTop (𝓝 0) → Tendsto p atTop (𝓝 p₀) → (∀ n, t n ∈ K) →
      (∀ n, IsSolution he (termFamily P (fun m : R => m.1.1) ρ (w n, t n)) (A n)) →
      (∀ n, ∃ b, ∀ i x, ‖A n i x‖ ≤ b) → (∀ n, dim (A n) ≤ m) →
      (∀ n, ∀ i ∈ J, x n i ∈ tsupport (L.cutoff i) ∧
        (L.insertions W φ ρ (p n, t n)).value q (A n) (x n) i = 0) →
      ∃ (ψ : ℕ → ℕ) (t' : T) (x' : ι → M) (B : Fin 4 → M → ℍ[ℝ]), StrictMono ψ ∧ t' ∈ K ∧
        Tendsto (t ∘ ψ) atTop (𝓝 t') ∧ (∀ i ∈ J, Tendsto (fun n => x (ψ n) i) atTop (𝓝 (x' i))) ∧
        IsSolution he (P t') B ∧ (∃ b, ∀ i x, ‖B i x‖ ≤ b) ∧
        (((∀ i ∈ J, (L.insertions W φ ρ (p₀, t')).value q B x' i = 0) ∧ ∃ g : ℕ → M → ℍ[ℝ], ∀ n,
          g n ∈ gaugeGroup I q ∧ ∃ L, IsClose e L (gaugeTransform e (g n) (A (ψ n))) B (2⁻¹ ^ n)) ∨
        ∃ J' ⊆ J, (∀ i ∈ J', (L.insertions W φ ρ (p₀, t')).value q B x' i = 0) ∧
          dim B + 2 * J.card < m + 2 * J'.card)

variable {hN hC₁ hd L F W φ ρ K S dim 𝒜}

/-- **Parts of adjustable classes**, which are closed under the addition of terms. -/
theorem IsAdjustable.subset {𝒜' : Set (T → Perturbation (I := I) e q)}
    (h : IsAdjustable hN hC₁ hd L F W φ ρ K S dim 𝒜) (h𝒜 : 𝒜' ⊆ 𝒜)
    (hmem : ∀ {P} {R : Finset (FiniteTerm I e q)}, P ∈ 𝒜' → ↑R ⊆ S → ∀ᶠ w in 𝓝 (0 : R → ℝ),
      (fun t => termFamily P (fun m : R => m.1.1) ρ (w, t)) ∈ 𝒜') :
    IsAdjustable hN hC₁ hd L F W φ ρ K S dim 𝒜' := by
  have hb : boundedSolutions he 𝒜' K ⊆ boundedSolutions he 𝒜 K := fun A hA =>
    ⟨hA.1, hA.2.imp fun P hP => ⟨h𝒜 hP.1, hP.2⟩⟩
  exact
  { h with
    disjoint_support := fun i t hP => h.disjoint_support i t (h𝒜 hP)
    termFamily_mem := hmem
    exists_isFredholmFamily := fun hP => h.exists_isFredholmFamily (h𝒜 hP)
    dim_eq := fun hA hB => h.dim_eq (hb hA) (hb hB)
    even_dim := fun hT hA => h.even_dim hT (hb hA)
    exists_le_dim := fun hP => h.exists_le_dim (h𝒜 hP)
    isInGeneralPosition := fun hP => h.isInGeneralPosition (h𝒜 hP)
    eq_zero_of_terms := fun hA hP => h.eq_zero_of_terms hA (h𝒜 hP)
    surjective_transportSum := fun hA => h.surjective_transportSum (hb hA)
    exists_limit := fun hP => h.exists_limit (h𝒜 hP) }

end FurtherProofs.PropertyP
