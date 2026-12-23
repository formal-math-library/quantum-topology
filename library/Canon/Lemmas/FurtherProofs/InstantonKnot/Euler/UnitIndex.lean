/-
The index of the linearised equation on a bundle with a section of imaginary units.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.FarUnit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.FormIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.ParallelIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SignedTime
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Extension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Dimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndFlow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceShift
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.WeightedEquation

/-!
# The index on bundles with a section of imaginary units

A bundle with a section of imaginary units has a connection for which such a section is parallel and
which is constant far out.  So the index of the linearised equation at a connection with
non-degenerate limits is, modulo two, the index of real one-forms and the sum of the spectral flows
at the ends.

## Main result

* `FurtherProofs.InstantonKnot.IsEndSystem.intCast_index_sliceDeriv`: the index.
-/

open scoped Manifold ContDiff Topology Quaternion NNReal ENNReal
open Set Filter Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)
open FarTopology.InstantonClosed (boundedFlow)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Two numbers which differ by a sum with signs, modulo two. -/
theorem intCast_eq_add_sum {κ : Type*} [Fintype κ] {m n i : ℤ} {s : κ → ℝ} {f : κ → ℤ}
    {p : κ → ZMod 2} (hs : ∀ k, s k * s k = 1) (h : ((m - n : ℤ) : ℝ) = ∑ k, s k * f k)
    (hn : Even (n - i)) (hf : ∀ k, (f k : ZMod 2) = p k) : (m : ZMod 2) = i + ∑ k, p k := by
  have h1 (k : κ) : ∃ e : ℤ, (e : ℝ) = s k ∧ (e : ZMod 2) = 1 := by
    rcases mul_self_eq_one_iff.1 (hs k) with hk | hk
    exacts [⟨1, by simp [hk]⟩, ⟨-1, by simp [hk]⟩]
  choose e he he' using h1
  simp only [← he] at h
  have h2 : m - n = ∑ k, e k * f k := by exact_mod_cast h
  have h3 := congrArg (Int.cast : ℤ → ZMod 2) h2
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hn.two_dvd
  push_cast at h3 h4
  simp only [he', one_mul, hf] at h3
  linear_combination h3 + h4

/-- The shifted Hessian has a part of order zero. -/
private theorem exists_isExtension_hessian_sub_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N]
    [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
    {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) (δ : ℝ) :
    ∃ K, IsExtension pairSymbol K (F.hessian hA.1 - δ • LinearMap.id) := by
  obtain ⟨K, hK⟩ := (0 : SliceTerm F).exists_isExtension_hessian hA
  have h1 : (0 : SliceTerm F).hessian hA = F.hessian hA.1 :=
    add_eq_left.2 (LinearMap.ext fun v => DFunLike.ext _ _ fun y => rfl)
  rw [h1] at hK
  exact ⟨_, hK.sub_smul δ⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace} {s : M → ℍ[ℝ]}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Fintype κ] {τ : M → ℝ}
  {Φ : κ → F.End J} {P : Perturbation F} {R : ℝ} {C : ℝ≥0} {i : ℤ} {p : κ → ZMod 2}
  {b : ∀ k, (Φ k).toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The index on bundles with a section of imaginary units** is, modulo two, the index of real
one-forms and the sum of the spectral flows at the ends. -/
theorem IsEndSystem.intCast_index_sliceDeriv (h : IsEndSystem τ fun k => (Φ k).toEnd)
    (hP : ∀ k, (Φ k).IsSliceTermAfter P.toFun R) (hA : F.IsConnection A)
    (hA' : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)
    (hb : ∀ k, (Φ k).bundle.IsConnection (b k))
    (hAb : ∀ k t y, R < (Φ k).toEnd.sign * t → A ((Φ k).toEnd.map (t, y)) = liftForm (b k y))
    (hker : ∀ k v, (Φ k).term.hessian (hb k) v = 0 → v = 0)
    (hi : HasFormIndex (fun k => (Φ k).toEnd) i) (hs : F.IsUnitSection s)
    (hp : ∀ k a σ (ha : (Φ k).bundle.IsConnection a), (Φ k).bundle.IsParallelUnit a σ →
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ m : ℤ, IsSliceFlow pairSymbol
        ((Φ k).bundle.hessian ha.1 - γ • LinearMap.id) ((Φ k).term.hessian (hb k)) m →
          (m : ZMod 2) = p k) :
    ((P.sliceDeriv hA hA' hC 0).toLinearMap.index : ZMod 2) = i + ∑ k, p k := by
  have : SigmaCompactSpace M := ⟨⟨fun m => {x | τ x ≤ m}, fun m => h.isCompact_le m,
    iUnion_eq_univ_iff.2 fun x => exists_nat_ge (τ x)⟩⟩
  obtain ⟨A₀, u, hA₀, hu, a, σ, ha⟩ := exists_isParallelUnit_map_eq h hs
  have hb₀ := h.exists_norm_le_of_isConnection hA₀ (fun k => (ha k).1) fun k => (ha k).2.2
  obtain ⟨δ₀, hδ₀, hi⟩ := hi
  choose μ hμ hμ' using fun k =>
    QuaternionBundle.exists_isSliceOperator_hessian (ha k).1.1
  have h0 := (eventually_all.2 fun k => hp k _ _ (ha k).1 (ha k).2.1).and
    ((eventually_all.2 fun k => Ioo_mem_nhdsGT (hμ k)).and (Ioo_mem_nhdsGT hδ₀))
  obtain ⟨δ, hpδ, hμδ, hδ⟩ := h0.exists
  -- the time with the slope `-δ`
  have hφ := h.isExponent_signedTime.const_mul (-δ)
  obtain ⟨r, hr⟩ := h.hasSlope_const_mul_signedTime (-δ)
  set R' := max (max R r) 2
  have hR' : 0 < R' := lt_max_of_lt_right two_pos
  have hR₁ {t : ℝ} (ht : R' < t) : R < t := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt ht
  have hR₂ {t : ℝ} (ht : R' < t) : r < t := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt ht
  have hR₃ {t : ℝ} (ht : R' < t) : 2 < t := (le_max_right _ _).trans_lt ht
  obtain ⟨hm₀, -⟩ := (0 : Perturbation F).exists_sliceDeriv_eq hA₀ hC hb₀
  have hn (k : κ) : (Φ k).bundle.hessian (ha k).1.1 + (-δ) • LinearMap.id =
      (Φ k).bundle.hessian (ha k).1.1 - δ • LinearMap.id := by rw [neg_smul, ← sub_eq_add_neg]
  have h1 := h.isEndOperator_weightTerm hR' hA₀ hC hb₀ (fun k => (ha k).1)
    (fun k t y ht => (ha k).2.2 t y (hR₃ ht)) hm₀ hφ (c := fun _ => -δ)
    fun k p hp => hr k p (hR₂ hp)
  have h2 := h.isEndOperator_sliceDeriv hR' (fun k A hA t y ht => hP k A hA t y (hR₁ ht)) hA hC hb
    hA' fun k t y ht => hAb k t y (hR₁ ht)
  obtain ⟨hm, e⟩ := P.exists_sliceDeriv_eq hA hC hA'
  rw [e] at h2 ⊢
  rw [funext hn] at h1
  choose c hc hc' using fun k => hn k ▸ hμ' k (-δ) (neg_ne_zero.2 hδ.1.ne')
    ((abs_neg δ).trans (abs_of_pos hδ.1) |>.trans_lt (hμδ k).2)
  choose d hd hd' using fun k => SliceTerm.exists_isSliceOperator_hessian (hb k) (hker k)
  obtain ⟨q, hq, hq0⟩ := ((eventually_all.2 fun k => Ioo_mem_nhdsGT
    (lt_min (hc k) (hd k))).and self_mem_nhdsWithin).exists
  choose K hK using fun k => exists_isExtension_hessian_sub_smul (ha k).1 δ
  choose K' hK' using fun k => (Φ k).term.exists_isExtension_hessian (hb k)
  have h3 := QuaternionBundle.isParallelSymbol_imaginarySymbol.index_sub_index_eq_sum_boundedFlow
    isDiracSymbol_imaginarySymbol h (fun k => (Φ k).isSliceBundle_imaginaryForms)
      (fun k => (Φ k).isSliceBundle_imaginaryValues) (fun p => congrArg _ (imaginarySymbol_zero p))
      (fun k => (Φ k).bundle.isParallelSymbol_imaginaryPairs) imaginaryPair_imaginarySymbol
      ((PropertyP.isLayered_fieldMulL hm₀ τ).add (PropertyP.isLayered_fieldMulL _ τ))
      ((PropertyP.isLayered_fieldMulL hm τ).add (h.isLayered_valueDeriv hR' (fun k A hA t y ht =>
        hP k A hA t y (hR₁ ht)) hA hC)) h1 h2 hR'
      (fun k => (hc' k).mono (le_of_lt hq0) ((hq k).2.le.trans (min_le_left _ _)))
      (fun k => (hd' k).mono (le_of_lt hq0) ((hq k).2.le.trans (min_le_right _ _))) hq0 hK hK'
  have h4 := (QuaternionBundle.isParallelSymbol_imaginarySymbol.isFredholm_of_isEndOperator
    isDiracSymbol_imaginarySymbol h (fun k => (Φ k).isSliceBundle_imaginaryForms)
      (fun k => (Φ k).isSliceBundle_imaginaryValues)
      ((PropertyP.isLayered_fieldMulL hm₀ τ).add (PropertyP.isLayered_fieldMulL _ τ)) h1 hR'
      (fun k => (hc' k).mono (le_of_lt hq0) ((hq k).2.le.trans (min_le_left _ _))) hq0).1
  have h5 := hu.even_index_sub hA₀ hb₀ hφ hm₀ h4
  rw [(hi δ hδ.1 hδ.2 _ hφ ⟨r, hr⟩).2] at h5
  exact intCast_eq_add_sum (fun k => (Φ k).toEnd.sign_mul_self) h3 h5
    fun k => hpδ k _ ⟨K k, K' k, hK k, hK' k, rfl⟩

end FurtherProofs.InstantonKnot
