/-
Charts that flatten subsets parametrised by real vectors.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.FlatCharts

/-!
# Parametrised subsets of a manifold

A subset of a manifold modelled on `ℂ^d` that near one of its points is an immersed image of `ℝ^d`,
with the topology of the image, is `ℝ^d` in a chart there.  Two such subsets with complementary
tangent spaces at a common point are `ℝ^d` and `iℝ^d` in one chart.

## Main definitions

* `SeidelSmith.IsParametrised T x P A`: the map `P` parametrises `T` near `x`.

## Main results

* `SeidelSmith.IsParametrised.exists_chart`: the chart of one subset.
* `SeidelSmith.IsParametrised.exists_chart_pair`: the chart of two subsets.
-/

open Set Filter Function
open FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Near `x` the subset `T` is parametrised by the map `P`, whose derivative at the origin, in the
chart at `x`, is the injective map `A`. -/
structure IsParametrised (T : Set X) (x : X) (P : (Fin d → ℝ) → X)
    (A : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ)) : Prop where
  apply_zero : P 0 = x
  mem : ∀ v, P v ∈ T
  smooth : ∃ U : Set (Fin d → ℝ), IsOpen U ∧ 0 ∈ U ∧
    ContDiffOn ℝ ∞ (fun v => chartAt (Fin d → ℂ) x (P v)) U ∧
    ∀ v ∈ U, P v ∈ (chartAt (Fin d → ℂ) x).source
  hasFDerivAt : HasFDerivAt (fun v => chartAt (Fin d → ℂ) x (P v)) A 0
  injective : Injective A
  near : ∀ N ∈ 𝓝 (0 : Fin d → ℝ), ∀ᶠ z in 𝓝[T] x, ∃ v ∈ N, P v = z

variable {T T' : Set X} {x : X} {P Q : (Fin d → ℝ) → X}
  {A B : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ)}

/-- Real vectors are those with no imaginary part. -/
theorem range_ofRealPi :
    (LinearMap.range (ofRealPi (d := d) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℂ)) : Set (Fin d → ℂ)) =
      HeegaardFloer.realVectors d := by
  ext w
  refine ⟨?_, fun hw => ⟨rePart w, funext fun k => Complex.ext ?_ ?_⟩⟩
  · rintro ⟨v, rfl⟩ k
    simp [ofRealPi]
  · simp [ofRealPi, rePart]
  · simpa [ofRealPi, rePart] using (hw k).symm

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- A parametrised subset and a smooth family of complementary directions give a chart in which
the subset is `ℝ^d`, with a formula for its inverse. -/
theorem IsParametrised.exists_chart_of_complement (h : IsParametrised T x P A)
    {g : (Fin d → ℝ) → Fin d → ℂ} {U : Set (Fin d → ℝ)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hg0 : g 0 = 0) (hg : ContDiffOn ℝ ∞ g U) (hB : HasFDerivAt g B 0)
    (hAB : ∀ v w, A v + B w = 0 → v = 0 ∧ w = 0) :
    ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X, x ∈ χ.source ∧ χ x = 0 ∧
      (∀ w ∈ χ.target, χ.symm w =
        (chartAt (Fin d → ℂ) x).symm (chartAt (Fin d → ℂ) x (P (rePart w)) + g (imPart w))) ∧
      ∃ O ∈ 𝓝 x, ∀ z ∈ χ.source ∩ O, z ∈ T ↔ χ z ∈ HeegaardFloer.realVectors d := by
  obtain ⟨U₁, hU₁, h01, hs, hc⟩ := h.smooth
  set c := chartAt (Fin d → ℂ) x
  set Φ : (Fin d → ℂ) → Fin d → ℂ := fun w => c (P (rePart w)) + g (imPart w) with hΦ
  have hd : HasFDerivAt Φ (A.comp rePart + B.comp imPart) 0 := by
    have h1 : HasFDerivAt (fun v => c (P v)) A (rePart (0 : Fin d → ℂ)) := by
      rw [map_zero]
      exact h.hasFDerivAt
    have h2 : HasFDerivAt g B (imPart (0 : Fin d → ℂ)) := by
      rw [map_zero]
      exact hB
    exact (h1.comp (0 : Fin d → ℂ) rePart.hasFDerivAt).add
      (h2.comp (0 : Fin d → ℂ) imPart.hasFDerivAt)
  have hinj : Injective (fderiv ℝ Φ 0) := by
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := hAB _ _ hv
    exact funext fun k => Complex.ext (congrFun h1 k) (congrFun h2 k)
  obtain ⟨χ, hχ, hx, hχ0, hχs⟩ := exists_sumChart x (Φ := Φ)
    ((hU₁.preimage (rePart (d := d)).continuous).inter (hU.preimage (imPart (d := d)).continuous))
    ⟨by simpa using h01, by simpa using h0⟩ (by simp [hΦ, h.apply_zero, hg0, c])
    ((hs.comp rePart.contDiff.contDiffOn fun w hw => hw.1).add
      (hg.comp imPart.contDiff.contDiffOn fun w hw => hw.2)) hinj
  refine ⟨χ, hχ, hx, hχ0, hχs, ?_⟩
  obtain ⟨O, hO, hOT⟩ := exists_flatNhds hx hχ0 hχs h.mem
    (mem_of_superset (hU₁.mem_nhds h01) hc) h.near (j := ofRealPi) (π := rePart) rePart_ofRealPi
    fun v => by simp [hΦ, rePart_ofRealPi, imPart_ofRealPi, hg0, c]
  exact ⟨O, hO, fun z hz => (hOT z hz).trans (by rw [← SetLike.mem_coe, range_ofRealPi])⟩

/-- **Flattening one subset.**  Near `x` a parametrised subset is `ℝ^d` in a chart. -/
theorem IsParametrised.exists_chart (h : IsParametrised T x P A) :
    ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X, x ∈ χ.source ∧ χ x = 0 ∧
      ∀ z ∈ χ.source, z ∈ T ↔ χ z ∈ HeegaardFloer.realVectors d := by
  obtain ⟨S, hS⟩ := (LinearMap.range (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℂ))).exists_isCompl
  have hrank : Module.finrank ℝ (Fin d → ℝ) = Module.finrank ℝ S := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hS
    rw [LinearMap.finrank_range_of_inj h.injective] at h1
    have h2 : Module.finrank ℝ (Fin d → ℂ) = 2 * d := by
      rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
      simp
    have h3 : Module.finrank ℝ (Fin d → ℝ) = d := by simp
    omega
  set B : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ) := LinearMap.toContinuousLinearMap
    (S.subtype ∘ₗ (LinearEquiv.ofFinrankEq _ _ hrank : (Fin d → ℝ) ≃ₗ[ℝ] S).toLinearMap) with hB
  obtain ⟨χ, hχ, hx, hχ0, -, O, hO, hOT⟩ := h.exists_chart_of_complement isOpen_univ (mem_univ _)
    (map_zero B) B.contDiff.contDiffOn B.hasFDerivAt fun v w hvw => by
      have hBS : B w ∈ S := Subtype.coe_prop _
      have hA0 : A v = 0 := (Submodule.disjoint_def.1 hS.disjoint) _ ⟨v, rfl⟩ (by
        rw [show A v = -B w from eq_neg_of_add_eq_zero_left hvw]
        exact S.neg_mem hBS)
      rw [hA0, zero_add] at hvw
      refine ⟨h.injective (hA0.trans (map_zero A).symm), ?_⟩
      have h1 : (LinearEquiv.ofFinrankEq (Fin d → ℝ) S hrank) w = 0 := Subtype.ext hvw
      simpa using h1
  obtain ⟨χ', hχ', hx', hsub, heq, h0, -⟩ := exists_ballChart hχ hx hχ0 hO
  exact ⟨χ', hχ', hx', h0, fun z hz => by rw [heq]; exact hOT z (hsub hz)⟩

/-- **Flattening two transverse subsets.**  At a common point two parametrised subsets with
complementary tangent spaces are `ℝ^d` and `iℝ^d` in a chart. -/
theorem IsParametrised.exists_chart_pair (h : IsParametrised T x P A)
    (h' : IsParametrised T' x Q B) (hAB : ∀ v w, A v + B w = 0 → v = 0 ∧ w = 0) :
    ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X, x ∈ χ.source ∧ χ x = 0 ∧
      ∀ z ∈ χ.source, (z ∈ T ↔ χ z ∈ HeegaardFloer.realVectors d) ∧
        (z ∈ T' ↔ Complex.I • χ z ∈ HeegaardFloer.realVectors d) := by
  obtain ⟨U, hU, h0, hs, hc⟩ := h'.smooth
  obtain ⟨χ, hχ, hx, hχ0, hχs, O, hO, hOT⟩ := h.exists_chart_of_complement
    (g := fun v => chartAt (Fin d → ℂ) x (Q v) - chartAt (Fin d → ℂ) x x) hU h0
    (by simp [h'.apply_zero]) (hs.sub contDiffOn_const) (h'.hasFDerivAt.sub_const _) hAB
  obtain ⟨O', hO', hOT'⟩ := exists_flatNhds hx hχ0 hχs h'.mem
    (mem_of_superset (hU.mem_nhds h0) hc) h'.near (j := Complex.I • ofRealPi) (π := imPart)
    (fun v => imPart_I_smul_ofRealPi v) fun v => by
      simp [rePart_I_smul_ofRealPi, imPart_I_smul_ofRealPi, h.apply_zero]
  obtain ⟨χ', hχ', hx', hsub, heq, h0', -⟩ := exists_ballChart hχ hx hχ0 (inter_mem hO hO')
  refine ⟨χ', hχ', hx', h0', fun z hz => ?_⟩
  rw [heq]
  refine ⟨hOT z ⟨(hsub hz).1, (hsub hz).2.1⟩, (hOT' z ⟨(hsub hz).1, (hsub hz).2.2⟩).trans ?_⟩
  rw [← range_ofRealPi]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨-v, ?_⟩
    rw [← hv]
    funext k
    simp [ofRealPi, ← mul_assoc]
  · rintro ⟨v, hv⟩
    refine ⟨-v, ?_⟩
    have h1 : χ z = -(Complex.I • (Complex.I • χ z)) := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    rw [h1, ← hv]
    funext k
    simp [ofRealPi]

end SeidelSmith
