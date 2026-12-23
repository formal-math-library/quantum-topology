/-
The classes of solutions with insertions are finite in number.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.RegularFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.InsertionPath

/-!
# Finitely many classes

If the solutions of an equation with insertions are regular and compact modulo gauge
transformations, then there are finitely many classes of them.

## Main result

* `FurtherProofs.PropertyP.finite_quotient_insertionSetoid`
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {P : Perturbation (I := I) e q} {ι κ Φ : Type*}

section Family

variable [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {C : Insertions e G ι κ Φ}

/-- Insertions are a constant family. -/
theorem Insertions.IsAdmissible.isFamily {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (hC : C.IsAdmissible P) (n : ℕ) : C.IsFamily n (fun i k => tsupport (C.weight i k))
      (fun _ : Λ => C.weight) fun _ => C.place where
  isOpen_region := hC.isOpen_region
  isWeightFamily i :=
    { contMDiff := fun k => (((hC.isTransportWeight i).contMDiff k).of_le
        (mod_cast le_top)).comp contMDiff_snd
      isClosed := fun _ => isClosed_tsupport _
      subset_source := (hC.isTransportWeight i).tsupport_subset
      eq_zero := fun _ _ _ => image_eq_zero_of_notMem_tsupport }
  contMDiff_place i := ((hC.contMDiff_place i).of_le (mod_cast le_top)).comp contMDiff_snd
  point_mem := hC.point_mem

end Family

/-- A perturbation is a constant path. -/
theorem isPerturbationPath_const {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (P : Perturbation (I := I) e q) :
    IsPerturbationPath (fun _ : Λ => P) (fun k : Fin 0 => k.elim0) (fun k => k.elim0) where
  toFun_eq _ _ _ _ := by simp
  contDiff k := k.elim0
  support_ne_top k := k.elim0

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] [Fintype ι]
  [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ] [FiniteDimensional ℂ Φ]
  {C : Insertions e G ι κ Φ} {A₀ : Fin 4 → M → ℍ[ℝ]} (hC : C.IsAdmissible P)
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
  {C₁ : ℝ≥0} [ht : Fact (IsTwist e q)] (hC₁ : IsEmbedded he q C₁)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  (hreg : ∀ z ∈ insertionsNear he P C A₀, IsRegularInsertion he P C z.1 z.2)

include hreg

/-- **The classes of solutions with insertions** are finite in number, if the solutions are regular
and compact modulo gauge transformations. -/
theorem finite_quotient_insertionSetoid {m : ℤ} (h : IsFredholmFamily (Λ := ℝ)
      (isPerturbationPath_const P) hN hA₀ ht.out hC₁ hd m) {τ : M → ℝ} (hτ : IsExhaustion e τ)
    {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) {S : ℝ≥0} (hS : IsSobolevPiece I e univ S)
    (hcompact : ∀ y : ℕ → InsertionSpace he (fun _ : ℝ => P) A₀ (hC.isFamily 1),
      (∀ n, (y n).solution.time = 0) →
        ∃ (z : InsertionSpace he (fun _ : ℝ => P) A₀ (hC.isFamily 1)) (ψ : ℕ → ℕ)
          (g : ℕ → nearGauge e q A₀), StrictMono ψ ∧ Tendsto (fun n => g n • y (ψ n)) atTop (𝓝 z)) :
    Finite (Quotient (insertionSetoid he P C A₀)) := by
  have hmem : ∀ z : InsertionSpace he (fun _ : ℝ => P) A₀ (hC.isFamily 1),
      (z.solution.form, z.point) ∈ insertionsNear he P C A₀ := fun z =>
    ⟨⟨z.solution.isSolution, z.solution.isNear⟩, z.mem_domain, z.value_eq_zero⟩
  have hsurj : ∀ z : InsertionSpace he (fun _ : ℝ => P) A₀ (hC.isFamily 1), Function.Surjective
      (z.solution.linearisation (isPerturbationPath_const P) hN hA₀ ht.out hC₁ hd) := fun z f => by
    obtain ⟨⟨D, l⟩, hl, hinv⟩ := hreg _ (hmem z)
    have h1 : IsLinearization he P z.solution.form (z.solution.linearisation
        (isPerturbationPath_const P) hN hA₀ ht.out hC₁ hd ∘L .inr ℝ ℝ _) := by
      rw [SolutionSpace.linearisation_comp_inr]
      exact isLinearization_sliceDeriv ht.out z.solution.isSolution.isConnection _ hC₁ hd
    obtain ⟨⟨J, ξ⟩, hJ⟩ := hinv.surjective (f, 0)
    exact ⟨(0, J), (DFunLike.congr_fun (h1.eq hd hl.isLinearization) J).trans
      (congrArg Prod.fst hJ)⟩
  obtain ⟨R, -, hR⟩ := InsertionSpace.exists_finset_representatives (hC := hC.isFamily 1)
    (isPerturbationPath_const P) hN hA₀ hC₁ hd hτ hχ hS (fun i _ => hC.disjoint_support i)
    (fun i => ⟨hC.isOpen_domain i, hC.domain_subset i⟩) h.exists_hasGap h.exists_isSmoothJet
    (fun z => (isFredholm_of_comp_inr (h.isFredholm z)).1.finite_ker) hsurj hcompact hC
    fun z _ => hreg _ (hmem z)
  refine Finite.of_surjective (fun r : R => (⟦⟨_, hmem r⟩⟧ : Quotient (insertionSetoid he P C A₀)))
    fun c => ?_
  obtain ⟨z, rfl⟩ := c.exists_rep
  obtain ⟨r, ⟨hr, hg⟩, -⟩ := hR ⟨⟨0, z.1.1, z.2.1.1, z.2.1.2⟩, z.1.2, z.2.2.1, z.2.2.2⟩ rfl
  obtain ⟨h1, h2⟩ := InsertionSpace.exists_smul_eq_iff.1 hg
  exact ⟨⟨r, hr⟩, Quotient.sound ⟨(SolutionSpace.exists_smul_eq_iff.1 h1).2.symm, h2.symm⟩⟩

end FurtherProofs.PropertyP
