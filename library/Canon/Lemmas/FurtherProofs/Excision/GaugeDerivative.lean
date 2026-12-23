/-
The covariant derivatives of gauge transformations between connections of a Sobolev class.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SobolevSections
import Canon.Lemmas.FurtherProofs.Excision.SobolevGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Automorphism

/-!
# Covariant derivatives of gauge transformations

A gauge transformation `q` which carries the connection `B` to `C` satisfies an equation
`∇q = q b - c q`, where `∇` is the derivative for a smooth connection `B₀`, and `b` and `c` are the
differences of `B` and `C` from `B₀`.  So `∇q` lies in `L²_k` if `b` and `c` do and `k ≥ 3`.

## Main definition

* `FarTopology.Excision.gaugeDeriv`: the covariant derivative.

## Main result

* `FarTopology.Excision.IsGaugeTransformation.exists_tendsto_gaugeDeriv`: it lies in `L²_k`.
-/

open scoped Manifold ContDiff NNReal Quaternion Topology
open Set Filter InstantonWeb
open FarTopology.Excision.ParallelFrame (conjTurn liftsRotation_conjTurn spinCLM spinCLM_apply)
open FurtherProofs.InstantonKnot.Official (fderiv_eq_sum_pderiv fderiv_of_lifts)

noncomputable section

namespace FarTopology.Excision

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {S : Set W}
  {A : BifoldAtlas 4 I W S} {P : BifoldBundle A}

open Classical in
/-- The covariant derivative `dq + [B, q]` for the connection `B` of the gauge transformation `q`,
as a 1-form with values in the bundle of quaternions. -/
def gaugeDeriv (B : FrameOneForm A) (q : A.Index → Coord 4 → ℍ[ℝ]) (i : A.Index) (z : Coord 4)
    (μ : Fin 4) : ℍ[ℝ] :=
  if z ∈ A.domain i then
    pderiv μ (q i) z + (spinValue (B i z μ) * q i z - q i z * spinValue (B i z μ)) else 0

set_option maxSynthPendingDepth 3 in
/-- The form `q ↦ q b - b' q` for two 1-forms `b` and `b'`. -/
private def intertwiner : (Fin 4 → End3) × (Fin 4 → End3) →L[ℝ] ℍ[ℝ] →L[ℝ] Coord 4 →L[ℝ] ℍ[ℝ] :=
  ∑ μ : Fin 4, (ContinuousLinearMap.compL ℝ ℍ[ℝ] ℍ[ℝ] (Coord 4 →L[ℝ] ℍ[ℝ])
    (ContinuousLinearMap.smulRightL ℝ (Coord 4) ℍ[ℝ] (EuclideanSpace.proj μ))).comp
      (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.comp (spinCLM.comp ((ContinuousLinearMap.proj μ).comp
        (ContinuousLinearMap.fst ℝ _ _)))) - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).comp (spinCLM.comp
          ((ContinuousLinearMap.proj μ).comp (ContinuousLinearMap.snd ℝ _ _))))

private theorem intertwiner_apply (b b' : Fin 4 → End3) (q : ℍ[ℝ]) (y : Coord 4) :
    intertwiner (b, b') q y = ∑ μ, y μ • (q * spinValue (b μ) - spinValue (b' μ) * q) := by
  simp only [intertwiner, sum_apply]
  exact Finset.sum_congr rfl fun μ _ => rfl

private theorem intertwiner_apply_single (b b' : Fin 4 → End3) (q : ℍ[ℝ]) (μ : Fin 4) :
    intertwiner (b, b') q (EuclideanSpace.single μ 1) =
      q * spinValue (b μ) - spinValue (b' μ) * q := by
  rw [intertwiner_apply, Finset.sum_eq_single μ (fun ν _ h => by simp [h]) (by simp)]
  simp

/-- The derivative of a gauge transformation which carries the connection `B` to `C`. -/
private theorem IsGaugeTransformation.fderiv_eq {q : A.Index → Coord 4 → ℍ[ℝ]}
    (hq : IsGaugeTransformation P q) {B C : FrameOneForm A}
    (hB : ∀ i z μ, star (B i z μ) = -B i z μ) (h : Carries (fun i z => conjTurn (q i z)) B C)
    {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i) :
    fderiv ℝ (q i) z = intertwiner (B i z, C i z) (q i z) := by
  have hd := (A.isOpen_domain i).mem_nhds hz
  refine ContinuousLinearMap.ext fun y => ?_
  rw [fderiv_eq_sum_pderiv, intertwiner_apply]
  refine Finset.sum_congr rfl fun μ _ => congrArg (y μ • ·) ?_
  exact fderiv_of_lifts (((hq.contDiffOn i).contDiffAt hd).differentiableAt one_ne_zero)
    (by filter_upwards [hd] with r hr using liftsRotation_conjTurn (hq.norm_eq hr)) (hB i z μ)
      (h i z hz μ)

set_option maxSynthPendingDepth 3 in
/-- **The covariant derivative of a gauge transformation** between two connections of class `L²_k`
is of class `L²_k`. -/
theorem IsGaugeTransformation.exists_tendsto_gaugeDeriv {𝒮 : A.Index → Set (Coord 4) → Prop}
    (h𝒮 : IsNormFamily A.domain 𝒮) {k : ℕ} (hk : 3 ≤ k) {q : A.Index → Coord 4 → ℍ[ℝ]}
    (hq : IsGaugeTransformation P q) {B₀ B C : FrameOneForm A} (hB₀ : P.IsConnection B₀)
    (hbD : ∀ i D, 𝒮 i D → ∀ j, ∃ b : ℝ, ∀ z ∈ D, ‖iteratedFDeriv ℝ j (B₀ i) z‖ ≤ b)
    (h : Carries (fun i z => conjTurn (q i z)) B C) {φ ψ : ℕ → FrameOneForm A}
    (hφ : ∀ n, P.IsOneForm (φ n)) (hψ : ∀ n, P.IsOneForm (ψ n))
    (hφD : ∀ n i D, 𝒮 i D → normSq 0 k D (φ n i) < ⊤)
    (hψD : ∀ n i D, 𝒮 i D → normSq 0 k D (ψ n i) < ⊤)
    (hφB : ∀ i z, Tendsto (fun n => φ n i z) atTop (𝓝 ((B - B₀) i z)))
    (hψC : ∀ i z, Tendsto (fun n => ψ n i z) atTop (𝓝 ((C - B₀) i z)))
    (hφk : ∀ i D, 𝒮 i D →
      Tendsto (fun n : ℕ × ℕ => normSq 0 k D (φ n.1 i - φ n.2 i)) atTop (𝓝 0))
    (hψk : ∀ i D, 𝒮 i D →
      Tendsto (fun n : ℕ × ℕ => normSq 0 k D (ψ n.1 i - ψ n.2 i)) atTop (𝓝 0)) :
    ∃ η : ℕ → A.Index → Coord 4 → Fin 4 → ℍ[ℝ], (∀ n i, ContDiffOn ℝ ∞ (η n i) (A.domain i)) ∧
      (∀ n i z, φ n i z = 0 → ψ n i z = 0 → η n i z = 0) ∧
      (∀ i z, Tendsto (fun n => η n i z) atTop (𝓝 (gaugeDeriv B₀ q i z))) ∧
      ∀ i D, 𝒮 i D → Tendsto (fun n : ℕ × ℕ => normSq 0 k D (η n.1 i - η n.2 i)) atTop (𝓝 0) := by
  have hB (i z μ) : star (B i z μ) = -B i z μ := by
    have h1 : Tendsto (fun n => B₀ i z μ + φ n i z μ) atTop (𝓝 (B i z μ)) := by
      simpa using ((((continuous_apply μ).tendsto _).comp (hφB i z)).const_add (B₀ i z μ))
    refine tendsto_nhds_unique ((continuous_star.tendsto _).comp h1) (h1.neg.congr fun n => ?_)
    rw [Function.comp_apply, star_add, hB₀.2.2.1, (hφ n).2.2.1, neg_add]
  have hs {i : A.Index} {a b : Coord 4 → Fin 4 → End3} (ha : ContDiffOn ℝ ∞ a (A.domain i))
      (hb : ContDiffOn ℝ ∞ b (A.domain i)) :
      ContDiffOn ℝ ∞ (fun z => intertwiner (a z, b z)) (A.domain i) :=
    intertwiner.contDiff.comp_contDiffOn (ha.prodMk hb)
  have hf (i : A.Index) : ContDiffOn ℝ ∞ (B₀ i) (A.domain i) := contDiffOn_pi.2 fun μ => hB₀.1 i μ
  have hφs (n i) : ContDiffOn ℝ ∞ (φ n i) (A.domain i) := contDiffOn_pi.2 fun μ => (hφ n).1 i μ
  have hψs (n i) : ContDiffOn ℝ ∞ (ψ n i) (A.domain i) := contDiffOn_pi.2 fun μ => (hψ n).1 i μ
  -- norms of the coefficients
  have hle {i D} (hD : 𝒮 i D) : ∃ K : ℝ≥0, ∀ a b : Coord 4 → Fin 4 → End3,
      ContDiffOn ℝ ∞ a (A.domain i) → ContDiffOn ℝ ∞ b (A.domain i) →
        normSq 0 k D (fun z => intertwiner (a z, b z)) ≤ K * (normSq 0 k D a + normSq 0 k D b) := by
    have hi := h𝒮.isOpen i
    have hDi := h𝒮.subset hD
    have hDm := h𝒮.measurableSet hD
    obtain ⟨c₁, h1⟩ := CovariantNorm.exists_normSq_comp_le hi hDi hDm
      (intertwiner.comp (.inl ℝ _ _)) k
    obtain ⟨c₂, h2⟩ := CovariantNorm.exists_normSq_comp_le hi hDi hDm
      (intertwiner.comp (.inr ℝ _ _)) k
    refine ⟨4 * (c₁ + c₂), fun a b ha hb => ?_⟩
    have h3 : (fun z => intertwiner (a z, b z)) = (fun z => intertwiner.comp (.inl ℝ _ _) (a z)) +
        fun z => intertwiner.comp (.inr ℝ _ _) (b z) := by
      funext z
      change _ = intertwiner (a z, 0) + intertwiner (0, b z)
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [h3]
    refine (normSq_add_le hi hDi hDm 0 k ((intertwiner.comp (.inl ℝ _ _)).contDiff.comp_contDiffOn
      ha) ((intertwiner.comp (.inr ℝ _ _)).contDiff.comp_contDiffOn hb)).trans ?_
    push_cast
    rw [mul_assoc]
    gcongr
    calc _ ≤ c₁ * normSq 0 k D a + c₂ * normSq 0 k D b := add_le_add (h1 a ha) (h2 b hb)
      _ ≤ (c₁ + c₂) * normSq 0 k D a + (c₁ + c₂) * normSq 0 k D b := by
        gcongr
        exacts [le_self_add, le_add_self]
      _ = _ := (mul_add _ _ _).symm
  have hd (i) (z) (hz : z ∈ A.domain i) : fderiv ℝ (q i) z =
      (intertwiner (B₀ i z, B₀ i z) + intertwiner ((B - B₀) i z, (C - B₀) i z)) (q i z) := by
    rw [hq.fderiv_eq hB h hz, ← map_add, Prod.mk_add_mk]
    simp
  have hb (i D) (hD : 𝒮 i D) (j : ℕ) :
      ∃ b : ℝ, ∀ z ∈ D, ‖iteratedFDeriv ℝ j (fun z => intertwiner (B₀ i z, B₀ i z)) z‖ ≤ b := by
    obtain ⟨b, hb⟩ := hbD i D hD j
    set T := intertwiner.comp ((ContinuousLinearMap.id ℝ (Fin 4 → End3)).prod (.id ℝ _))
    exact ⟨‖T‖ * b, fun z hz => (T.norm_iteratedFDeriv_comp_left ((hf i).contDiffAt
      ((A.isOpen_domain i).mem_nhds (h𝒮.subset hD hz))) (n := j) (mod_cast le_top)).trans
        (mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg T))⟩
  obtain ⟨p, hp, hpt, hpk⟩ := h𝒮.exists_tendsto_apply hk hq.contDiffOn
    (fun i z hz => (hq.norm_eq hz).le) (fun i => hs (hf i) (hf i)) hb hd
      (v := fun n i z => intertwiner (φ n i z, ψ n i z)) (fun n i => hs (hφs n i) (hψs n i))
        (fun n i z hz => by
          beta_reduce
          rw [(hφ n).2.1 i z hz, (hψ n).2.1 i z hz]
          exact map_zero intertwiner)
        (fun n i D hD => by
          obtain ⟨K, hK⟩ := hle hD
          exact (hK _ _ (hφs n i) (hψs n i)).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
            (ENNReal.add_lt_top.2 ⟨hφD n i D hD, hψD n i D hD⟩)))
        (fun i z => (intertwiner.continuous.tendsto _).comp ((hφB i z).prodMk_nhds (hψC i z)))
        (fun i D hD => by
          obtain ⟨K, hK⟩ := hle hD
          have h1 := ENNReal.Tendsto.const_mul (a := K) ((hφk i D hD).add (hψk i D hD))
            (.inr ENNReal.coe_ne_top)
          rw [add_zero, mul_zero] at h1
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
            (fun _ => zero_le) fun n => ?_
          refine le_trans (le_of_eq ?_) (hK _ _ ((hφs n.1 i).sub (hφs n.2 i))
            ((hψs n.1 i).sub (hψs n.2 i)))
          refine congrArg (normSq 0 k D) (funext fun z => ?_)
          exact (map_sub intertwiner (φ n.1 i z, ψ n.1 i z) (φ n.2 i z, ψ n.2 i z)).symm)
  let T : (Coord 4 →L[ℝ] ℍ[ℝ]) →L[ℝ] Fin 4 → ℍ[ℝ] := ContinuousLinearMap.pi fun μ =>
    ContinuousLinearMap.apply ℝ ℍ[ℝ] (EuclideanSpace.single μ 1)
  have hsp (n i) : ContDiffOn ℝ ∞ (fun z => intertwiner (φ n i z, ψ n i z) (p n i z))
      (A.domain i) := (hs (hφs n i) (hψs n i)).clm_apply (hp n i).contDiffOn
  refine ⟨fun n i z => T (intertwiner (φ n i z, ψ n i z) (p n i z)), fun n i =>
    T.contDiff.comp_contDiffOn (hsp n i), fun n i z h1 h2 => ?_, fun i z => ?_, fun i D hD => ?_⟩
  · beta_reduce
    rw [h1, h2, Prod.mk_zero_zero, map_zero, zero_apply, map_zero]
  · refine ((T.continuous.tendsto _).comp (hpt i z)).trans_eq (congrArg 𝓝 (funext fun μ => ?_))
    change intertwiner _ (q i z) (EuclideanSpace.single μ 1) = _
    by_cases hz : z ∈ A.domain i
    · have h2 := congr($(hd i z hz) (EuclideanSpace.single μ 1))
      rw [add_apply, add_apply, intertwiner_apply_single] at h2
      rw [gaugeDeriv, if_pos hz]
      change _ = fderiv ℝ (q i) z (EuclideanSpace.single μ 1) + _
      rw [h2]
      abel
    · have h2 : (B - B₀) i z = 0 := tendsto_nhds_unique (hφB i z)
        (tendsto_const_nhds.congr fun n => ((hφ n).2.1 i z hz).symm)
      have h3 : (C - B₀) i z = 0 := tendsto_nhds_unique (hψC i z)
        (tendsto_const_nhds.congr fun n => ((hψ n).2.1 i z hz).symm)
      rw [gaugeDeriv, if_neg hz, h2, h3, Prod.mk_zero_zero, map_zero]
      rfl
  · obtain ⟨c, hc⟩ := CovariantNorm.exists_normSq_comp_le (h𝒮.isOpen i) (h𝒮.subset hD)
      (h𝒮.measurableSet hD) T k
    have h1 := ENNReal.Tendsto.const_mul (a := c) (hpk i D hD) (.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => le_trans (le_of_eq ?_) (hc _ ((hsp n.1 i).sub (hsp n.2 i)))
    exact congrArg (normSq 0 k D) (funext fun z => (map_sub T _ _).symm)

end FarTopology.Excision
