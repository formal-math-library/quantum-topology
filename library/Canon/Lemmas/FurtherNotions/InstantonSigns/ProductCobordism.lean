/-
The orientations of a product cobordism of a link with an arc.
-/
import Canon.Lemmas.GaugeAnalysis.InstantonChain.Sections
import Canon.Lemmas.InstantonFloer.EndFraming
import Canon.Lemmas.InstantonFloer.PerturbationSpace
import Canon.Lemmas.InstantonFloer.SobolevSections.OrbifoldSmooth
import Canon.Lemmas.InstantonFloer.TangentFieldExists
import Canon.Lemmas.FurtherNotions.InstantonSigns.Between
import Canon.Lemmas.FurtherNotions.InstantonSigns.EndOrientations
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TrajectoryTerms

/-!
# The two I-orientations of a product cobordism

Over the product cobordism of a link with an arc the base point of the auxiliary data gives a
connection which is equal to the base point on the two ends.  The perturbation of the ends is cut
off between them.  So the linearised operator is an elliptic operator over the cylinder over an
orbifold, which changes with the time, and it has exactly two orientations.

## Main results

* `SingularInstanton.SobolevData.IsEquivalent.hasSigns`: equivalent spaces of sections.
* `SingularInstanton.IsTame.hasSigns_cobordismOperator`: the linearised operator has framings with
  relative signs.
* `SingularInstanton.CobordismData.ncard_orientations`: **two I-orientations**.
-/

open scoped Manifold Quaternion BoundedContinuousFunction Topology
open Filter Set SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

/-- The terms of connections which change along a line. -/
private theorem exists_path_smul {N : SliceDatum (𝓡 3)} (S : SliceTerm N.bundle)
    {a : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : N.bundle.IsConnection a) {κ : ℝ → ℝ}
    (hκ : Continuous κ) {C : ℝ} (hC : ∀ t, κ t ∈ Icc 0 C) : ∃ Λ : ℝ →ᵇ N.ZeroTerm,
      ∀ {t b} (h : N.bundle.IsConnection b), b = κ t • a → Λ t = S.limitTerm h := by
  have hc (r : ℝ) : N.bundle.IsConnection (r • a) :=
    ⟨ha.1.const_smul r, fun x i => by simp [ha.2 x i]⟩
  obtain ⟨K, hK⟩ := (isCompact_range ha.1.continuous_norm).bddAbove
  have hl : Continuous fun r => S.limitTerm (hc r) := continuous_iff_continuousAt.2 fun r => by
    refine S.tendsto_limitTerm hc (hc r) (Metric.tendstoUniformly_iff.2 fun ε hε => ?_)
    have h1 : Tendsto (fun s => |r - s| * K) (𝓝 r) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [h1.eventually_lt_const hε] with s hs x
    rw [dist_eq_norm, Pi.smul_apply, Pi.smul_apply, ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hK (mem_range_self x)) (abs_nonneg _)).trans_lt hs
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 C) hl.continuousOn
  exact ⟨.ofNormedAddCommGroup _ (hl.comp hκ) B fun t => hB _ (hC t), by
    rintro t _ h rfl
    rfl⟩

open FurtherProofs.InstantonKnot (readForm)

/-- The connections between the model connection and another one. -/
private theorem IsSphere.add_smul_sub_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] [CompactSpace (OrbifoldSpace.Cover I X)] {T : MetricFrame I X 3}
    {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G : Gram} {M θ : Form} {R : Gram} {r : X → ℍ[ℝ]}
    (h : IsSphere V G M R F r) (hθ : θ ∈ configurationSpace V G M) (κ : ℝ) :
    M + κ • (θ - M) ∈ configurationSpace V G M ∧
      toForm V R r F (M + κ • (θ - M) - M) = κ • toForm V R r F (θ - M) := by
  have hc := (h.isConnection_toForm hθ).1.const_smul κ
  have h0 (x : X) (hx : r x ∈ V) : κ • toForm V R r F (θ - M) x =
      readForm R r (M + κ • (θ - M) - M) x := by
    rw [toForm_apply _ hx, add_sub_cancel_left]
    exact PiLp.ext fun i => by simp [readForm, Finset.smul_sum, smul_comm κ]
  have h1 : M + κ • (θ - M) ∈ configurationSpace V G M := by
    refine h.isOrbifoldSmooth_of_isSmooth (f := fun x => WithLp.toLp 2 (0,
      κ • toForm V R r F (θ - M) x)) (MetricBundle.isSmooth_prod.2
        ⟨MetricBundle.isSmooth_zero, hc⟩) hθ.1 (fun i => ?_) (fun q hq => ⟨rfl, fun i => ?_⟩)
          fun x hx => ?_
    · rw [add_sub_cancel_left]
      exact (hθ.2.1 i).const_smul κ
    · have h2 : (θ i q - M i q).re = 0 := (hθ.2.2.1 q hq).2 i
      rw [add_sub_cancel_left]
      change (κ • (θ i q - M i q)).re = 0
      rw [Quaternion.re_smul, h2, smul_zero]
    · rw [h0 x hx]
      rfl
  exact ⟨h1, h.form_eq_of_eqOn (h.isConnection_toForm h1).1 hc fun x hx =>
    (toForm_apply _ hx).trans (h0 x hx).symm⟩

end FurtherProofs.Orbifold

namespace SingularInstanton

open FurtherProofs.Orbifold

/-- Operators with signs between equivalent spaces of sections. -/
theorem SobolevData.IsEquivalent.hasSigns {S S' : SobolevData} {D : PairPath → PairPath}
    (h : S.IsEquivalent S') (h0 : ∀ φ ∈ S.testSections, ∀ p : ℝ × EuclideanSpace ℝ (Fin 4),
      toQuaternion p.2 ∉ S.slice p.1 → valueAt (D φ) p = 0) (hD : S'.HasSigns D) :
    S.HasSigns D where
  isLinear := hD.isLinear.mono fun ε hε => by
    rwa [h.extend_eq (fun _ _ => rfl) h0, h.domain_eq (fun _ _ => rfl) h0, h.values_eq]
  hasSteadySigns hb hb' := by
    rw [h.isFraming_iff (fun _ _ => rfl) h0] at hb hb'
    exact (hD.hasSteadySigns hb hb').imp fun s hs =>
      (h.hasRelSign_iff (fun _ _ => rfl) h0 _ _ s).2 hs

section Cutoffs

/-- The function of the time by which the perturbation of the ends is multiplied. -/
private def endsCutoff : ℝ →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun t => endCutoff (-t) + endCutoff (t - 1)) (by
    have := Real.smoothTransition.continuous
    unfold endCutoff
    fun_prop) 2 fun t => by
    have h (s : ℝ) : ‖endCutoff s‖ ≤ 1 :=
      (Real.norm_of_nonneg (Real.smoothTransition.nonneg _)).trans_le
        (Real.smoothTransition.le_one _)
    exact (norm_add_le _ _).trans (by linarith [h (-t), h (t - 1)])

/-- The part of the base point in the connection at a time. -/
private def endsTransition (t : ℝ) : ℝ := Real.smoothTransition (-t) + Real.smoothTransition (t - 1)

private theorem contDiff_endsTransition : ContDiff ℝ (⊤ : ℕ∞) endsTransition :=
  (Real.smoothTransition.contDiff.comp contDiff_neg).add
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

private theorem endsTransition_mem (t : ℝ) : endsTransition t ∈ Icc (0 : ℝ) 2 :=
  ⟨add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (add_le_add (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)).trans_eq
      (by norm_num)⟩

private theorem endCutoff_eq_zero {s : ℝ} (hs : s ≤ 1 / 2) : endCutoff s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem ends_eq_one {t : ℝ} (ht : t ≤ -1 ∨ 2 ≤ t) :
    endsTransition t = 1 ∧ endsCutoff t = 1 := by
  have h (s : ℝ) (hs : 1 ≤ s) : endCutoff s = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  change Real.smoothTransition (-t) + Real.smoothTransition (t - 1) = 1 ∧
    endCutoff (-t) + endCutoff (t - 1) = 1
  rcases ht with ht | ht
  · rw [Real.smoothTransition.one_of_one_le (by linarith), h _ (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), endCutoff_eq_zero (by linarith)]
    simp
  · rw [Real.smoothTransition.one_of_one_le (x := t - 1) (by linarith), h (t - 1) (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), endCutoff_eq_zero (by linarith)]
    simp

/-- The perturbation of a product cobordism. -/
private theorem endPerturbation_eq {V : Set ℍ[ℝ]} {G : Gram} {f : Form → ℝ}
    (h0 : ∀ B, variation V (fun _ => 0) B = 0) (t : ℝ) (B : Form) :
    endPerturbation V V G G f (fun _ => 0) f (fun _ => 0) t B =
      endsCutoff t • starTwo G (variation V f B) := by
  have hs (c : ℝ) (β : Form) : starTwo G (c • β) = c • starTwo G β := by
    funext k x
    simp [starTwo, Finset.smul_sum, smul_comm c]
  have hc : endsCutoff t = endCutoff (-t) + endCutoff (t - 1) := rfl
  rw [endPerturbation, hc, h0, smul_zero, smul_zero, add_zero, add_zero]
  split_ifs with h1 h2
  · rw [hs, endCutoff_eq_zero (s := t - 1) (by linarith), add_zero]
  · rw [hs, endCutoff_eq_zero (s := -t) (by linarith), zero_add]
  · rw [endCutoff_eq_zero (s := t - 1) (by linarith), endCutoff_eq_zero (s := -t) (by linarith),
      add_zero, zero_smul]

/-- The linearised operator for a part of a perturbation. -/
private theorem cobordismOperator_smul {W : ℝ → Set ℍ[ℝ]} {G : Gram4} {P Q : ℝ → Form → Form}
    {ρ : ℝ → ℝ} (h : ∀ t B, P t B = ρ t • Q t B) (A u : PairPath) (t : ℝ) :
    cobordismOperator W G P A u t =
      (1 - ρ t) • cobordismOperator W G 0 A u t + ρ t • cobordismOperator W G Q A u t := by
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
    by_cases hx : x ∈ W t <;>
      simp [cobordismOperator, restrict, hx, h, deriv_fun_const_smul_field] <;> module

private theorem exists_between {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (ρ : ℝ →ᵇ ℝ)
    (x y : ℝ →ᵇ X →L[ℝ] X) : ∃ c : ℝ →ᵇ X →L[ℝ] X,
      (∀ t, c t = (1 - ρ t) • x t + ρ t • y t) ∧ ∀ {t}, ρ t = 1 → c t = y t := by
  refine ⟨(1 - ρ) • x + ρ • y, fun _ => rfl, fun {t} ht => ?_⟩
  change (1 - ρ t) • x t + ρ t • y t = y t
  rw [ht, sub_self, zero_smul, one_smul, zero_add]

end Cutoffs

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M θ : Form}

set_option maxSynthPendingDepth 3 in
/-- Operators which are the linearised operator for the perturbation on the ends, and that without a
perturbation between them. -/
private theorem IsTame.hasSigns_between {G : Gram} {f : Form → ℝ}
    (hf : IsTame Γ.complement G M f) (hG : IsOrbifoldMetric Γ G) (hM : IsSingularModel Γ M)
    (hθ : θ ∈ configurationSpace Γ.complement G M) (J : TangentField Γ.link)
    {D : PairPath → PairPath} (hD : ∀ φ ∈ (cylinderData Γ.complement G).testSections, ∀ t,
      D φ t = (1 - endsCutoff t) • transitionOperator Γ.complement G (fun _ => 0)
        (unitField G J.toFun) (fun t => M + endsTransition t • (θ - M)) (fun _ => 0) φ t +
          endsCutoff t • transitionOperator Γ.complement G f (unitField G J.toFun)
            (fun t => M + endsTransition t • (θ - M)) (fun _ => 0) φ t) :
    (cylinderData Γ.complement G).HasSigns D ∧
      ∃ b, (cylinderData Γ.complement G).IsFraming D b := by
  obtain ⟨N, R, r, v, S, _, h, hT, hS, hv⟩ := hf.exists_sliceDatum hG hM J
  obtain ⟨𝒮, h𝒮⟩ := h.exists_weightedSpaces
  have hc := h.isConnection_toForm hθ
  have hκ := contDiff_endsTransition
  obtain ⟨Λ₀, h0⟩ := exists_path_smul S hc hκ.continuous endsTransition_mem
  obtain ⟨Λ₁, h1⟩ := exists_path_smul N.term hc hκ.continuous endsTransition_mem
  have hB (t : ℝ) := h.add_smul_sub_mem hθ (endsTransition t)
  have hp : N.bundle.IsConnectionPath fun t =>
      toForm Γ.complement R r N.bundle (M + endsTransition t • (θ - M) - M) := by
    simp only [hB]
    exact ⟨hc.path.isSmooth.smul (hκ.contMDiff.comp contMDiff_fst), fun t x i => by
      simp [hc.2 x i]⟩
  have hw := h.isReading.smoothOn_unitField (fun x hx => mem_sphere_zero_iff_norm.2 hx.1) J
  obtain ⟨c, h2, h3⟩ := exists_between endsCutoff Λ₀ Λ₁
  have hl : 𝒮.IsLine D c := h𝒮.isLine_between h hS hT hw hv (fun t => (hB t).1) hp
    (fun t => h0 _ (hB t).2) (fun t => h1 _ (hB t).2) h2 hD
  have h4 {t : ℝ} (ht : t ≤ -1 ∨ 2 ≤ t) : N.term.limitTerm hc = c t :=
    ((h3 (ends_eq_one ht).2).trans (h1 hc (by rw [(ends_eq_one ht).1, one_smul]))).symm
  have hi := N.term.inner_limitTerm hc
  exact hl.hasSigns (tendsto_const_nhds.congr' ((eventually_le_atBot (-1)).mono fun t ht =>
    h4 (.inl ht))) (tendsto_const_nhds.congr' ((eventually_ge_atTop 2).mono fun t ht =>
      h4 (.inr ht))) hi hi

/-- The connection which is equal to `θ` on the ends. -/
private theorem reference_const (t : ℝ) : reference (fun _ => (0, M)) M M θ θ t =
    (0, M + endsTransition t • (θ - M)) := by
  rw [reference, endsTransition, Prod.mk_add_mk, add_zero, add_smul]

/-- **The linearised operator over a product cobordism** has framings with relative signs, for the
perturbation of the ends and a connection which is equal to `θ` on the ends. -/
theorem IsTame.hasSigns_cobordismOperator {G : Gram} {f : Form → ℝ}
    (hf : IsTame Γ.complement G M f) (hd : HasDifferentiableGradient Γ.complement G M f)
    (hG : IsOrbifoldMetric Γ G) (hM : IsSingularModel Γ M)
    (hθ : θ ∈ configurationSpace Γ.complement G M) :
    let S := cobordismSpaces (fun _ => Γ.complement) fun _ x => productGram (G x)
    let D := cobordismOperator (fun _ => Γ.complement) (fun _ x => productGram (G x))
      (endPerturbation Γ.complement Γ.complement G G f (fun _ => 0) f fun _ => 0)
        (reference (fun _ => (0, M)) M M θ θ)
    S.HasSigns D ∧ ∃ b, S.IsFraming D b := by
  intro S D
  obtain ⟨J⟩ := nonempty_tangentField Γ.link
  have hU := Γ.isClosed_singularSet.isOpen_compl
  have hV := Γ.complement_eq_inter
  have hp : ∀ x ∈ Γ.complement, (G x).PosDef :=
    fun _ => GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric hG
  have hs := GaugeAnalysis.InstantonChain.smoothOn_of_isOrbifoldMetric hG
  have he := EndFraming.isEquivalent_cobordismSpaces hp (G := fun x => productGram (G x))
    fun _ _ => rfl
  have h0 : ∀ φ ∈ S.testSections, ∀ p : ℝ × EuclideanSpace ℝ (Fin 4),
      toQuaternion p.2 ∉ Γ.complement → valueAt (D φ) p = 0 := fun φ _ p hp => by
    refine Prod.ext ?_ (funext fun a => ?_) <;> simp [D, valueAt, cobordismOperator, restrict, hp]
  have hO : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ Γ.complement} := by
    have h1 : {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ Γ.complement} =
        {p | p.2 ≠ 0} ∩ (fun p => ‖p.2‖⁻¹ • p.2) ⁻¹' Γ.singularSetᶜ := Set.ext fun p =>
      ⟨fun h => ⟨fun h0 => by simpa [h0] using h.1, h.2⟩, fun h => ⟨norm_smul_inv_norm h.1, h.2⟩⟩
    rw [h1]
    exact ((continuous_snd.norm.continuousOn.inv₀ fun p hp => norm_ne_zero_iff.2 hp).smul
      continuous_snd.continuousOn).isOpen_inter_preimage (isOpen_ne.preimage continuous_snd) hU
  have hv := variation_const hU hV 0
  have hB : ∀ t, M + endsTransition t • (θ - M) ∈ configurationSpace Γ.complement G M := by
    obtain ⟨ζ, T, F, R, -, h⟩ := hG.exists_isSphere hM
    exact fun t => (h.add_smul_sub_mem hθ _).1
  have key {g : Form → ℝ} {φ : PairPath} (hg : ∀ r, ∀ x ∈ Γ.complement, ∀ a, DifferentiableAt ℝ
      (fun s : ℝ => variation Γ.complement g
        (M + endsTransition r • (θ - M) + s • (φ r).2) a x) 0) (t : ℝ) :
      cobordismOperator (fun _ => Γ.complement) (fun _ x => productGram (G x))
          (fun _ B => starTwo G (variation Γ.complement g B))
            (reference (fun _ => (0, M)) M M θ θ) φ t =
        transitionOperator Γ.complement G g (unitField G J.toFun)
          (fun t => M + endsTransition t • (θ - M)) (fun _ => 0) φ t := by
    rw [show reference (fun _ => (0, M)) M M θ θ = _ from funext reference_const]
    refine (EndFraming.cobordismOperator_path hO (fun x hx => hx.1) (fun x hx => (hp x hx).1)
      (fun x hx => (hp x hx).det_pos) (G := fun x => productGram (G x)) (fun _ _ => rfl) _ φ
        hg t).trans ?_
    simp [transitionOperator]
  have h1 := hf.hasSigns_between hG hM hθ J (D := D) fun φ hφ t => by
    refine (cobordismOperator_smul (endPerturbation_eq hv) _ φ t).trans ?_
    rw [← key (g := f), ← key (g := fun _ => 0)]
    · have h2 : (fun (_ : ℝ) B => starTwo G (variation Γ.complement (fun _ => 0) B)) = 0 :=
        funext fun _ => funext fun B => by
          rw [hv]
          funext k x
          simp [starTwo]
      rw [h2]
    · exact fun r x _ a => by simp [hv]
    · exact fun r x hx a => (hd _ (hB r)).2 _ (isOrbifoldSmooth_of_mem_testPairs hU hV hs
        (fun x hx => (hp x hx).det_pos) hM.1 (by rwa [← testSections_cylinderData (G := G)]) r)
          a x hx
  exact ⟨he.hasSigns h0 h1.1, h1.2.imp fun b hb => (he.isFraming_iff (fun _ _ => rfl) h0 b).2 hb⟩

/-- **A product cobordism has exactly two I-orientations.** -/
theorem CobordismData.ncard_orientations {S : Set (ℝ × ℍ[ℝ])} {a : AuxData Γ M}
    (c : CobordismData S a a) (ha : IsTame Γ.complement a.metric M a.perturbation)
    (hW : ∀ t, c.complement t = Γ.complement)
    (hG : c.metric = fun _ x => productGram (a.metric x)) (hM : c.model = fun _ => (0, M))
    (h₁ : c.secondary₁ = fun _ => 0) (h₀ : c.secondary₀ = fun _ => 0) :
    c.orientations.ncard = 2 := by
  obtain ⟨-, -, h1, -, h2, h3, h4⟩ := a.isAdmissible
  obtain ⟨h, b, hb⟩ := ha.hasSigns_cobordismOperator h2 h1 h3 h4
  rw [orientations, baseConnection, perturbation, funext hW, hG, hM, h₁, h₀]
  exact h.ncard_orientations hb

end SingularInstanton
