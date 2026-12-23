/-
A class of weight zero in the first cohomology with compact supports of the punctured line.
-/
import Canon.Lemmas.FurtherTheory.CompactSupportWeights.Basic
import Canon.Lemmas.Grassmannian.NonsingularPair
import Canon.Lemmas.FurtherNotions.WeightFiltration.Vanishing
import Canon.Lemmas.SingularCohomology.One
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The punctured line has a class of weight zero

The one-point compactification of `ℂ^*` is a sphere with two points glued, and the loop through
the point at infinity gives a class of degree one with compact supports.  A regular map of a
smooth projective variety to it lifts to the normalisation, so the class dies on every one of
them: it has weight `0`, below its degree.  For projective varieties the filtration lies inside
the vanishing filtration of closed subsets of products of Grassmannians.

## Main results

* `FurtherTheory.PuncturedLine.exists_ne_zero_mem_weight_zero`.
* `FurtherTheory.map_compactSupportWeightFiltration_le`.
-/

open CategoryTheory MvPolynomial AlgebraicTopology AlgebraicGeometry Module Set Filter
open StatementNotions.SchemePoints
open scoped Topology

namespace FurtherTheory

attribute [local instance] Grassmannian.classicalTopology

noncomputable section

/-- A map to the points of an affine scheme is continuous when the values of all regular functions
along it are. -/
theorem continuous_of_evalHom {X : Over (Spec (CommRingCat.of ℂ))}
    (hU : IsAffineOpen (⊤ : X.left.Opens)) {T : Type*} [TopologicalSpace T]
    (ψ : T → analyticPoints X) (hmem : ∀ a, ψ a ∈ pointsIn (⊤ : X.left.Opens))
    (hψ : ∀ g : Γ(X.left, ⊤), Continuous fun a => evalHom (ψ a) (hmem a) g) : Continuous ψ := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨V, f, O, hO, rfl⟩
  rw [isOpen_iff_mem_nhds]
  rintro a₀ ⟨ha₀, hf₀⟩
  obtain ⟨g, hgV, hg₀⟩ := hU.exists_basicOpen_le (V := V)
    ⟨basePoint (ψ a₀), mem_pointsIn_iff.1 ha₀⟩ (mem_pointsIn_iff.1 (hmem a₀))
  have := hU.isLocalization_basicOpen g
  obtain ⟨m, r, hr⟩ := IsLocalization.Away.surj g (X.left.presheaf.map (homOfLE hgV).op f)
  let γ : T → ℂ := fun a => evalHom (ψ a) (hmem a) g
  let ρ : T → ℂ := fun a => evalHom (ψ a) (hmem a) r
  have hbasic : ∀ a, γ a ≠ 0 → ψ a ∈ pointsIn (X.left.basicOpen g) := fun a h =>
    (mem_pointsIn_basicOpen hU _ _ (hmem a)).2 h
  have hval : ∀ a (ha : γ a ≠ 0) (h : ψ a ∈ pointsIn V), evalHom (ψ a) h f = ρ a / γ a ^ m := by
    intro a ha h
    have h1 := congrArg (evalHom (ψ a) (hbasic a ha)) hr
    have hres : ∀ q, evalHom (ψ a) (hbasic a ha)
        (algebraMap Γ(X.left, ⊤) Γ(X.left, X.left.basicOpen g) q) = evalHom (ψ a) (hmem a) q :=
      fun q => evalHom_res (X.left.basicOpen_le g) (ψ a) (hbasic a ha) q
    rw [map_mul, map_pow, hres, hres, evalHom_res] at h1
    rw [eq_div_iff (pow_ne_zero _ ha)]
    exact h1
  have hγ₀ : γ a₀ ≠ 0 := (mem_pointsIn_basicOpen hU _ _ (hmem a₀)).1 (mem_pointsIn_iff.2 hg₀)
  have hf₁ : ρ a₀ / γ a₀ ^ m ∈ O := by
    rw [← hval a₀ hγ₀ ha₀]
    exact hf₀
  have hO' : ∀ᶠ a in 𝓝 a₀, ρ a / γ a ^ m ∈ O :=
    ((hψ r).continuousAt.div ((hψ g).pow m).continuousAt
      (pow_ne_zero _ hγ₀)).preimage_mem_nhds (hO.mem_nhds hf₁)
  filter_upwards [(hψ g).continuousAt.eventually_ne hγ₀, hO'] with a ha haO
  refine ⟨pointsIn_mono hgV (hbasic a ha), ?_⟩
  rw [eval_eq_evalHom, hval a ha]
  exact haO

/-- Around each point of a nonsingular variety, inside any neighbourhood, there is a chart by a
convex open set, whose points are given by differentiable coframes. -/
theorem exists_chart_inside {n a b : ℕ}
    {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    (hS : Grassmannian.IsNonsingularPair S) (y : S) {N : Set S} (hN : IsOpen N) (hy : y ∈ N) :
    ∃ (K : Submodule ℂ (Fin a ⊕ Fin b → Fin n → ℂ)) (B : Set K)
      (h : K → Fin a ⊕ Fin b → Fin n → ℂ) (χ : B → S),
      IsOpen B ∧ Convex ℝ B ∧ DifferentiableOn ℂ h B ∧ Continuous χ ∧
        (∀ k : B, (χ k).1.1.IsCoframe (Grassmannian.rowForm (h k ∘ Sum.inl)) ∧
          (χ k).1.2.IsCoframe (Grassmannian.rowForm (h k ∘ Sum.inr))) ∧
        (∀ k, χ k ∈ N) ∧ ∃ W, IsOpen W ∧ y ∈ W ∧ W ⊆ range χ := by
  obtain ⟨N₁, σ₁, hN₁, hy₁, hσ₁, hco₁⟩ := Grassmannian.exists_section_coframe y.1.1
  obtain ⟨N₂, σ₂, hN₂, hy₂, hσ₂, hco₂⟩ := Grassmannian.exists_section_coframe y.1.2
  replace hco₁ : ∀ W ∈ N₁, W.IsCoframe (Grassmannian.rowForm (σ₁ W)) := fun W hW =>
    (Grassmannian.rowForm_eq_rowForms (σ₁ W)).symm ▸ hco₁ W hW
  replace hco₂ : ∀ W ∈ N₂, W.IsCoframe (Grassmannian.rowForm (σ₂ W)) := fun W hW =>
    (Grassmannian.rowForm_eq_rowForms (σ₂ W)).symm ▸ hco₂ W hW
  let σ : S → Fin a ⊕ Fin b → Fin n → ℂ := fun z => Sum.elim (σ₁ z.1.1) (σ₂ z.1.2)
  have hσ : Continuous σ := by
    refine continuous_pi fun i => ?_
    rcases i with i | i
    · exact (continuous_apply i).comp (hσ₁.comp (continuous_fst.comp continuous_subtype_val))
    · exact (continuous_apply i).comp (hσ₂.comp (continuous_snd.comp continuous_subtype_val))
  let N' : Set S := {z | z.1.1 ∈ N₁ ∧ z.1.2 ∈ N₂}
  have hN' : IsOpen N' := (hN₁.preimage (continuous_fst.comp continuous_subtype_val)).inter
    (hN₂.preimage (continuous_snd.comp continuous_subtype_val))
  have hσS : ∀ z ∈ N', σ z ∈ Grassmannian.coframeSpace S := fun z hz =>
    ⟨z.1, z.2, hco₁ _ hz.1, hco₂ _ hz.2⟩
  -- the point with given rows
  let π : Grassmannian.coframeSpace S → S := fun A =>
    ⟨Classical.choose A.2, (Classical.choose_spec A.2).1⟩
  have hπ : ∀ A : Grassmannian.coframeSpace S,
      (π A).1.1.IsCoframe (Grassmannian.rowForm (A.1 ∘ Sum.inl)) ∧
        (π A).1.2.IsCoframe (Grassmannian.rowForm (A.1 ∘ Sum.inr)) :=
    fun A => (Classical.choose_spec A.2).2
  have hπc : Continuous π :=
    ((Grassmannian.continuous_of_isCoframe
      (A := fun A : Grassmannian.coframeSpace S => Matrix.of (A.1 ∘ Sum.inl))
      (continuous_pi fun i => (continuous_apply (Sum.inl i)).comp continuous_subtype_val)
      fun A => Grassmannian.rowForm_eq_rowForms (A.1 ∘ Sum.inl) ▸ (hπ A).1).prodMk
      (Grassmannian.continuous_of_isCoframe
        (A := fun A : Grassmannian.coframeSpace S => Matrix.of (A.1 ∘ Sum.inr))
        (continuous_pi fun i => (continuous_apply (Sum.inr i)).comp continuous_subtype_val)
        fun A => Grassmannian.rowForm_eq_rowForms (A.1 ∘ Sum.inr) ▸ (hπ A).2)).subtype_mk _
  have hπσ : ∀ z (hz : z ∈ N'), π ⟨σ z, hσS z hz⟩ = z := fun z hz =>
    Subtype.ext (Prod.ext (Grassmannian.ext ((hπ _).1.symm.trans (hco₁ _ hz.1)))
      (Grassmannian.ext ((hπ _).2.symm.trans (hco₂ _ hz.2))))
  obtain ⟨Ω, hΩ, hΩN⟩ := isOpen_induced_iff.1 (hN.preimage hπc)
  have hyN' : y ∈ N' := ⟨hy₁, hy₂⟩
  have hAΩ : σ y ∈ Ω := by
    have : (⟨σ y, hσS y hyN'⟩ : Grassmannian.coframeSpace S) ∈ π ⁻¹' N := by
      rw [mem_preimage, hπσ y hyN']
      exact hy
    rwa [← hΩN] at this
  obtain ⟨U, r, g, hU, hAU, hg, hsurj, hSU⟩ := hS (σ y) (hσS y hyN')
  have hgA : ContDiffAt ℂ 1 g (σ y) := hg.contDiffAt (hU.mem_nhds hAU)
  obtain ⟨K, P, e, he⟩ :=
    Grassmannian.exists_equiv_prod_ker (fderiv ℂ g (σ y)) (hsurj (σ y) hAU)
  let Φ : (Fin a ⊕ Fin b → Fin n → ℂ) → (Fin r → ℂ) × K := fun x => (g x, P x)
  have hΦ : ContDiffAt ℂ 1 Φ (σ y) := hgA.prodMk P.contDiff.contDiffAt
  have hΦ' : HasFDerivAt Φ (e : (Fin a ⊕ Fin b → Fin n → ℂ) →L[ℂ] (Fin r → ℂ) × K) (σ y) := by
    rw [he]; exact ((hgA.differentiableAt one_ne_zero).hasFDerivAt).prodMk P.hasFDerivAt
  let T := hΦ.toOpenPartialHomeomorph Φ hΦ' one_ne_zero
  have hsrc : σ y ∈ T.source := hΦ.mem_toOpenPartialHomeomorph_source hΦ' one_ne_zero
  have hgA0 : g (σ y) = 0 := ((Set.ext_iff.1 hSU (σ y)).1 ⟨hσS y hyN', hAU⟩).2
  have hTU : ∀ᶠ w in 𝓝 (Φ (σ y)), w ∈ T.target ∧ T.symm w ∈ U ∩ Ω := by
    refine Filter.inter_mem (T.open_target.mem_nhds (T.map_source hsrc))
      ((T.continuousAt_symm (T.map_source hsrc)).preimage_mem_nhds ?_)
    rw [show T.symm (T (σ y)) = σ y from T.left_inv hsrc]
    exact (hU.inter hΩ).mem_nhds ⟨hAU, hAΩ⟩
  have hsymm : ∀ᶠ w in 𝓝 (Φ (σ y)), ContDiffAt ℂ 1 T.symm w :=
    (hΦ.to_localInverse hΦ' one_ne_zero).eventually (by simp)
  have hins : Continuous fun k : K => ((0 : Fin r → ℂ), k) := by fun_prop
  have h0 : ((0 : Fin r → ℂ), P (σ y)) = Φ (σ y) := by rw [← hgA0]
  obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff_ball.1
    ((hins.tendsto' (P (σ y)) (Φ (σ y)) h0).eventually (hsymm.and hTU))
  let B : Set K := Metric.ball (P (σ y)) ε
  have hmaps : ∀ k ∈ B, T.symm (0, k) ∈ Grassmannian.coframeSpace S := fun k hk =>
    ((Set.ext_iff.1 hSU _).2 ⟨(hB k hk).2.2.1,
      congrArg Prod.fst (T.right_inv (hB k hk).2.1)⟩).1
  have hdiff : DifferentiableOn ℂ (fun k => T.symm (0, k)) B := fun k hk =>
    (((hB k hk).1.differentiableAt one_ne_zero).comp k
      ((differentiableAt_const _).prodMk differentiableAt_id)).differentiableWithinAt
  have hcen : σ y ∈ P ⁻¹' B := Set.mem_preimage.2 (Metric.mem_ball_self hε)
  have hmem : y ∈ N' ∩ σ ⁻¹' (U ∩ T.source ∩ P ⁻¹' B) :=
    Set.mem_inter hyN' (Set.mem_preimage.2 (Set.mem_inter (Set.mem_inter hAU hsrc) hcen))
  have hopen : IsOpen (N' ∩ σ ⁻¹' (U ∩ T.source ∩ P ⁻¹' B)) :=
    hN'.inter (((hU.inter T.open_source).inter
      (Metric.isOpen_ball.preimage P.continuous)).preimage hσ)
  refine ⟨K, B, fun k => T.symm (0, k), fun k => π ⟨_, hmaps k k.2⟩, Metric.isOpen_ball,
    convex_ball _ _, hdiff,
    hπc.comp (hdiff.continuousOn.domRestrict.subtype_mk fun k => hmaps k k.2),
    fun k => hπ ⟨_, hmaps k k.2⟩, fun k => ?_, _, hopen, hmem, ?_⟩
  · have : (⟨_, hmaps k k.2⟩ : Grassmannian.coframeSpace S) ∈ Subtype.val ⁻¹' Ω :=
      (hB k k.2).2.2.2
    rwa [hΩN] at this
  · rintro z ⟨hz, ⟨hzU, hzT⟩, hzB⟩
    refine ⟨⟨P (σ z), hzB⟩, ?_⟩
    have hg0 : g (σ z) = 0 := ((Set.ext_iff.1 hSU (σ z)).1 ⟨hσS z hz, hzU⟩).2
    have hT : ((0 : Fin r → ℂ), P (σ z)) = T (σ z) := by
      rw [← hg0]; rfl
    have : (⟨_, hmaps _ hzB⟩ : Grassmannian.coframeSpace S) = ⟨σ z, hσS z hz⟩ := by
      refine Subtype.ext ?_
      show T.symm (0, P (σ z)) = σ z
      rw [hT, T.left_inv hzT]
    show π ⟨_, hmaps _ hzB⟩ = z
    rw [this, hπσ z hz]

/-- Off the common zeros of differentiable functions a convex open set is connected, and dense
unless the functions vanish on all of it. -/
theorem isPreconnected_diff_zeros {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*}
    {B : Set E} (hB : IsOpen B) (hconv : Convex ℝ B) {F : ι → E → ℂ}
    (hF : ∀ i, DifferentiableOn ℂ (F i) B) :
    IsPreconnected {k ∈ B | ∃ i, F i k ≠ 0} ∧
      ((∀ i, EqOn (F i) 0 B) ∨ B ⊆ closure {k ∈ B | ∃ i, F i k ≠ 0}) := by
  refine ⟨isPreconnected_of_forall_pair ?_, ?_⟩
  · rintro p ⟨hp, i, hi⟩ q ⟨hq, j, hj⟩
    -- a combination of the two functions that vanishes at neither end
    obtain ⟨ψ, hψd, hψp, hψq, hψ⟩ : ∃ ψ : E → ℂ, DifferentiableOn ℂ ψ B ∧ ψ p ≠ 0 ∧ ψ q ≠ 0 ∧
        ∀ k, ψ k ≠ 0 → ∃ i, F i k ≠ 0 := by
      by_cases hiq : F i q ≠ 0
      · exact ⟨F i, hF i, hi, hiq, fun k hk => ⟨i, hk⟩⟩
      by_cases hjp : F j p ≠ 0
      · exact ⟨F j, hF j, hjp, hj, fun k hk => ⟨j, hk⟩⟩
      push Not at hiq hjp
      refine ⟨fun k => F i k + F j k, (hF i).add (hF j), by simp [hjp, hi], by simp [hiq, hj],
        fun k hk => ?_⟩
      by_contra! h
      exact hk (by simp [h])
    let l : ℂ → E := fun z => p + z • (q - p)
    have hl : Differentiable ℂ l := by fun_prop
    have hl0 : l 0 = p := by simp [l]
    have hl1 : l 1 = q := by simp [l]
    let D : Set ℂ := l ⁻¹' B
    have hD : IsOpen D := hB.preimage hl.continuous
    have hDc : Convex ℝ D := by
      intro z hz w hw s t hs ht hst
      have := hconv hz hw hs ht hst
      show l (s • z + t • w) ∈ B
      convert this using 1
      simp only [l, smul_add, add_smul, smul_assoc]
      rw [add_add_add_comm, ← add_smul, hst, one_smul]
    have h0 : (0 : ℂ) ∈ D := show l 0 ∈ B by rwa [hl0]
    have h1 : (1 : ℂ) ∈ D := show l 1 ∈ B by rwa [hl1]
    have han : AnalyticOnNhd ℂ (ψ ∘ l) D :=
      (hψd.comp hl.differentiableOn (mapsTo_preimage l B)).analyticOnNhd hD
    have hseg : IsCompact (segment ℝ (0 : ℂ) 1) := by
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    obtain ⟨ε, hε, hεD⟩ :=
      hseg.exists_cthickening_subset_open hD (hDc.segment_subset h0 h1)
    let Q := Metric.cthickening ε (segment ℝ (0 : ℂ) 1)
    have hQ : IsCompact Q := hseg.cthickening
    have hfin : {z ∈ Q | (ψ ∘ l) z = 0}.Finite := by
      have hloc : ∀ z ∈ Q, ∃ O ∈ 𝓝 z, ∀ w ∈ O, (ψ ∘ l) w = 0 → w = z := fun z hz => by
        rcases (han z (hεD hz)).eventually_eq_zero_or_eventually_ne_zero with h | h
        · refine absurd ?_ hψp
          have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hDc.isPreconnected (hεD hz)
            h h0
          simpa [hl0] using this
        · rw [eventually_nhdsWithin_iff] at h
          exact ⟨_, h, fun w hw hw0 => by_contra fun hne => hw hne hw0⟩
      choose! O hO hOz using hloc
      obtain ⟨t, htQ, ht⟩ := hQ.elim_nhds_subcover O hO
      refine t.finite_toSet.subset fun z hz => ?_
      obtain ⟨x, hx, hxz⟩ := mem_iUnion₂.1 (ht hz.1)
      rw [hOz x (htQ x hx) z hxz hz.2]
      exact hx
    obtain ⟨s, ⟨hs0, hsε⟩, hsbad⟩ := (Ioc_infinite hε).exists_notMem_finset
      ((hfin.image fun z => z.im / (2 * z.re)).union
        (hfin.image fun z => z.im / (2 * (1 - z.re)))).toFinset
    simp only [Set.Finite.mem_toFinset, mem_union, mem_image, not_or] at hsbad
    let w : ℂ := ⟨1 / 2, s⟩
    have hQs : segment ℝ 0 w ∪ segment ℝ w 1 ⊆ Q := by
      have hr : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → |z.im| ≤ ε → z ∈ Q := by
        intro z hz him
        refine Metric.mem_cthickening_of_dist_le z (z.re : ℂ) ε _ ?_ ?_
        · rw [segment_eq_image]
          exact ⟨z.re, hz, by simp⟩
        · rw [Complex.dist_eq, show z - (z.re : ℂ) = (z.im : ℂ) * Complex.I by
            apply Complex.ext <;> simp, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
          exact him
      have hw' : w ∈ Q := hr w ⟨by norm_num [w], by norm_num [w]⟩ (by simp [w, abs_of_pos hs0, hsε])
      have hQc : Convex ℝ Q := (convex_segment _ _).cthickening ε
      exact union_subset (hQc.segment_subset (hr 0 (by simp) (by simpa using hε.le)) hw')
        (hQc.segment_subset hw' (hr 1 (by simp) (by simpa using hε.le)))
    have hzero : ∀ z ∈ segment ℝ 0 w ∪ segment ℝ w 1, (ψ ∘ l) z ≠ 0 := by
      intro z hz h
      have hzQ : z ∈ {z ∈ Q | (ψ ∘ l) z = 0} := ⟨hQs hz, h⟩
      rcases hz with hz | hz <;> rw [segment_eq_image] at hz <;>
        obtain ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩ := hz
      · rcases eq_or_lt_of_le hτ0 with rfl | hτ
        · exact hψp (by simpa [hl0] using h)
        · refine hsbad.1 ⟨_, hzQ, ?_⟩
          simp [w]
          field_simp
      · rcases eq_or_lt_of_le hτ1 with rfl | hτ
        · exact hψq (by simpa [hl1] using h)
        · refine hsbad.2 ⟨_, hzQ, ?_⟩
          have : (1 : ℝ) - τ ≠ 0 := by linarith
          simp [w]
          field_simp
          ring_nf
          linear_combination mul_inv_cancel₀ this
    refine ⟨l '' (segment ℝ 0 w ∪ segment ℝ w 1), ?_, ⟨0, Or.inl (left_mem_segment ℝ _ _), hl0⟩,
      ⟨1, Or.inr (right_mem_segment ℝ _ _), hl1⟩, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨hεD (hQs hz), hψ _ (hzero z hz)⟩
    · exact ((convex_segment _ _).isPreconnected.union w (right_mem_segment ℝ _ _)
        (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected).image l
          hl.continuous.continuousOn
  · by_contra! h
    obtain ⟨⟨i, hi⟩, hnd⟩ := h
    obtain ⟨k, hk, hk'⟩ := not_subset.1 hnd
    refine hi (Grassmannian.eqOn_zero_of_convex hB hconv (hF i)
      (O := B ∩ (closure {k ∈ B | ∃ i, F i k ≠ 0})ᶜ) (hB.inter isClosed_closure.isOpen_compl)
      inter_subset_left ⟨k, hk, hk'⟩ fun z hz => by_contra fun hne => ?_)
    exact hz.2 (subset_closure ⟨hz.1, i, hne⟩)

namespace PuncturedLine

/-! ### The punctured line and its points -/

/-- The ring of functions `ℂ[x, y]/(x y - 1)` of the punctured line. -/
abbrev Coord : Type :=
  MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {(X 0 * X 1 - 1 : MvPolynomial (Fin 2) ℂ)}

/-- The structure map of the punctured line. -/
abbrev structureMap : Spec (CommRingCat.of Coord) ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ Coord))

instance locallyOfFiniteType_structureMap : LocallyOfFiniteType structureMap :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.2 inferInstance)

/-- The complex points of the punctured line. -/
abbrev Points : Type := analyticPoints (Over.mk structureMap)

instance t2Space_points : T2Space Points :=
  haveI : IsSeparated (Over.mk structureMap).hom := inferInstanceAs (IsSeparated structureMap)
  t2Space_analyticPoints (X := Over.mk structureMap)

/-- The punctured line is affine. -/
theorem isAffineOpen_top_punctured : IsAffineOpen (⊤ : (Over.mk structureMap).left.Opens) :=
  isAffineOpen_top (Spec (CommRingCat.of Coord))

/-- The functions on the punctured line are polynomials in the coordinate and its inverse. -/
def presentation : MvPolynomial (Fin 2) ℂ →+* Γ(Spec (CommRingCat.of Coord), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of Coord)).inv.hom.comp (Ideal.Quotient.mk _)

theorem surjective_presentation : Function.Surjective presentation :=
  (Scheme.ΓSpecIso (CommRingCat.of Coord)).commRingCatIsoToRingEquiv.symm.surjective.comp
    Ideal.Quotient.mk_surjective

theorem presentation_comp_C :
    presentation.comp MvPolynomial.C = constHom (X := Over.mk structureMap) ⊤ := by
  have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ Coord))
  refine RingHom.ext fun c => ?_
  have h' := congrArg (fun f => f.hom c) h
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h'
  refine Eq.trans ?_ (h'.trans ?_)
  · rfl
  · show _ = ((Scheme.ΓSpecIso (.of ℂ)).inv ≫
      structureMap.appLE ⊤ ⊤ (le_preimage_top (X := Over.mk structureMap) _)).hom c
    exact congrArg (fun f => f.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))
      (Scheme.Hom.appLE_eq_app (f := structureMap) (U := ⊤)).symm

/-- Every point lies in the whole line. -/
theorem mem_top (p : Points) : p ∈ pointsIn (X := Over.mk structureMap) ⊤ :=
  mem_pointsIn_iff.2 trivial

/-- The coordinate `x` of a point. -/
def coord (p : Points) : ℂ := coordinates presentation ⟨p, mem_top p⟩ 0

theorem continuous_coord : Continuous coord :=
  (continuous_evalHom _).comp (continuous_id.subtype_mk _)

theorem coordinates_mul (p : Points) :
    coord p * coordinates presentation ⟨p, mem_top p⟩ 1 = 1 := by
  have h := evalHom_presentation presentation_comp_C ⟨p, mem_top p⟩
    (X 0 * X 1 - 1 : MvPolynomial (Fin 2) ℂ)
  have h0 : presentation (X 0 * X 1 - 1 : MvPolynomial (Fin 2) ℂ) = 0 := by
    rw [presentation, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (mem_singleton _)), map_zero]
  rw [h0, map_zero] at h
  simp only [map_sub, map_mul, eval_X, map_one] at h
  exact sub_eq_zero.1 h.symm

theorem coord_ne_zero (p : Points) : coord p ≠ 0 := fun h => by
  simpa [h] using coordinates_mul p

/-- The evaluation at a non-zero number. -/
def evalAt (z : {z : ℂ // z ≠ 0}) : Γ(Spec (CommRingCat.of Coord), ⊤) →+* ℂ :=
  RingHom.liftOfSurjective presentation surjective_presentation
    ⟨MvPolynomial.eval ![z.1, z.1⁻¹], fun q hq => by
      rw [RingHom.mem_ker, presentation, RingHom.comp_apply] at hq
      have hq' := Ideal.Quotient.eq_zero_iff_mem.1
        ((map_eq_zero_iff _ (Scheme.ΓSpecIso
          (CommRingCat.of Coord)).commRingCatIsoToRingEquiv.symm.injective).1 hq)
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hq'
      simp [mul_inv_cancel₀ z.2]⟩

theorem evalAt_presentation (z : {z : ℂ // z ≠ 0}) (P : MvPolynomial (Fin 2) ℂ) :
    evalAt z (presentation P) = MvPolynomial.eval ![z.1, z.1⁻¹] P :=
  RingHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv surjective_presentation)
    _ P

theorem evalAt_comp_constHom (z : {z : ℂ // z ≠ 0}) :
    (evalAt z).comp (constHom (X := Over.mk structureMap) ⊤) = RingHom.id ℂ := by
  refine RingHom.ext fun c => ?_
  rw [← presentation_comp_C]
  exact (evalAt_presentation z _).trans (MvPolynomial.eval_C c)

/-- The point with a given non-zero coordinate. -/
def point (z : {z : ℂ // z ≠ 0}) : Points :=
  pointOfHom (X := Over.mk structureMap) isAffineOpen_top_punctured (evalAt z)
    (evalAt_comp_constHom z)

theorem evalHom_point (z : {z : ℂ // z ≠ 0}) :
    evalHom (X := Over.mk structureMap) (point z) (mem_top _) = evalAt z :=
  evalHom_pointOfHom (X := Over.mk structureMap) isAffineOpen_top_punctured _ _ _

theorem coord_point (z : {z : ℂ // z ≠ 0}) : coord (point z) = z := by
  show evalHom (X := Over.mk structureMap) (point z) _ (presentation (X 0)) = _
  rw [evalHom_point, evalAt_presentation]
  simp

theorem point_coord (p : Points) : point ⟨coord p, coord_ne_zero p⟩ = p := by
  have he : evalAt ⟨coord p, coord_ne_zero p⟩ =
      evalHom (X := Over.mk structureMap) p (mem_top p) := by
    refine RingHom.ext fun f => ?_
    obtain ⟨P, rfl⟩ := surjective_presentation f
    refine (evalAt_presentation _ P).trans
      (Eq.trans ?_ (evalHom_presentation presentation_comp_C ⟨p, mem_top p⟩ P).symm)
    congr 1
    refine congrArg MvPolynomial.eval (funext fun i => ?_)
    fin_cases i
    · rfl
    · exact inv_eq_of_mul_eq_one_right (coordinates_mul p)
  refine toHom_injective ?_
  show Spec.map (CommRingCat.ofHom (evalAt _)) ≫ _ = _
  rw [he]
  exact eq_specMap_evalHom (X := Over.mk structureMap) isAffineOpen_top_punctured p (mem_top p)

theorem continuous_point : Continuous point := by
  refine continuous_of_evalHom (X := Over.mk structureMap) isAffineOpen_top_punctured point
    (fun _ => mem_top _) fun g => ?_
  obtain ⟨P, rfl⟩ := surjective_presentation g
  suffices h : Continuous fun a : {z : ℂ // z ≠ 0} => MvPolynomial.eval ![a.1, a.1⁻¹] P from
    h.congr fun a => by rw [evalHom_point]; exact (evalAt_presentation a P).symm
  refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_subtype_val
  · exact continuous_subtype_val.inv₀ Subtype.prop

/-- The complex points are the non-zero numbers. -/
def homeomorph : Points ≃ₜ {z : ℂ // z ≠ 0} where
  toFun p := ⟨coord p, coord_ne_zero p⟩
  invFun := point
  left_inv := point_coord
  right_inv z := Subtype.ext (coord_point z)
  continuous_toFun := continuous_coord.subtype_mk _
  continuous_invFun := continuous_point

/-! ### The class of the loop through infinity -/

/-- The position `‖x‖/(1 + ‖x‖)` of a point between `0` and `∞`. -/
def position (p : Points) : ℝ := ‖coord p‖ / (1 + ‖coord p‖)

theorem continuous_position : Continuous position :=
  continuous_coord.norm.div (continuous_const.add continuous_coord.norm) fun p => by positivity

theorem position_mem (p : Points) : position p ∈ Ioo (0 : ℝ) 1 := by
  have h : 0 < ‖coord p‖ := norm_pos_iff.2 (coord_ne_zero p)
  refine ⟨by rw [position]; positivity, ?_⟩
  rw [position, div_lt_one (by positivity)]
  linarith

/-- The points with positions in a closed interval inside `(0, 1)` form a compact set. -/
theorem isCompact_position_preimage {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    IsCompact (position ⁻¹' Icc a b) := by
  rcases le_or_gt 1 a with ha1 | ha1
  · rw [show position ⁻¹' Icc a b = ∅ from eq_empty_of_forall_notMem fun p hp =>
      absurd (hp.1.trans_lt (position_mem p).2) (not_lt.2 ha1)]
    exact isCompact_empty
  let A : Set ℂ := {z | ‖z‖ ∈ Icc (a / (1 - a)) (b / (1 - b))}
  have hA : IsCompact A := (isCompact_closedBall (0 : ℂ) (b / (1 - b))).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun z hz => mem_closedBall_zero_iff.2 hz.2
  have hA' : IsCompact {z : {z : ℂ // z ≠ 0} | z.1 ∈ A} := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert hA
    ext z
    refine ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hz => ⟨⟨z, fun h => ?_⟩, hz, rfl⟩⟩
    have hz' := hz.1
    rw [h, norm_zero] at hz'
    have : 0 < a / (1 - a) := div_pos ha (by linarith)
    linarith
  refine (homeomorph.isCompact_preimage.2 hA').of_isClosed_subset
    (isClosed_Icc.preimage continuous_position) fun p hp => ?_
  have hp' := position_mem p
  have h0 : 0 < 1 + ‖coord p‖ := by positivity
  obtain ⟨h1, h2⟩ : a ≤ ‖coord p‖ / (1 + ‖coord p‖) ∧ ‖coord p‖ / (1 + ‖coord p‖) ≤ b := hp
  rw [le_div_iff₀ h0] at h1
  rw [div_le_iff₀ h0] at h2
  constructor
  · show a / (1 - a) ≤ ‖coord p‖
    rw [div_le_iff₀ (by linarith)]
    linarith
  · show ‖coord p‖ ≤ b / (1 - b)
    rw [le_div_iff₀ (by linarith)]
    linarith

/-- Away from a compact set the position is near `0` or near `1`. -/
theorem eventually_position (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ p in coclosedCompact Points, position p < δ ∨ 1 - δ < position p := by
  refine hasBasis_coclosedCompact.eventually_iff.2 ⟨position ⁻¹' Icc δ (1 - δ),
    ⟨isClosed_Icc.preimage continuous_position, isCompact_position_preimage hδ (by linarith)⟩,
    fun p hp => ?_⟩
  by_contra! h
  exact hp ⟨h.1, h.2⟩

/-- The winding of the loop through infinity. -/
def winding : C(OnePoint Points, Circle) :=
  OnePoint.continuousMapMk
    ⟨fun p => Circle.exp (2 * Real.pi * position p),
      Circle.exp.continuous.comp (continuous_const.mul continuous_position)⟩ 1 <| by
    intro s hs
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1
      ((Circle.exp.continuous.comp (continuous_const.mul continuous_id)).tendsto'
        (x := (0 : ℝ)) (y := (1 : Circle)) (by simp) hs)
    refine (eventually_position η hη).mono fun p hp => ?_
    have h01 := position_mem p
    rcases hp with hp | hp
    · exact hball (show position p ∈ Metric.ball (0 : ℝ) η by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [h01.1])
    · have : position p - 1 ∈ Metric.ball (0 : ℝ) η := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [h01.2]
      have h := hball this
      simp only [mem_preimage, Function.comp_apply] at h
      show Circle.exp (2 * Real.pi * position p) ∈ s
      rwa [show 2 * Real.pi * position p = 2 * Real.pi * (position p - 1) + 2 * Real.pi by ring,
        Circle.exp_add, Circle.exp_two_pi, mul_one]

theorem winding_coe (p : Points) : winding p = Circle.exp (2 * Real.pi * position p) := rfl

theorem winding_infty : winding OnePoint.infty = 1 := rfl

/-- The loop `u ↦ u/(1 - u)` along the positive numbers through infinity. -/
def path (u : ℝ) : OnePoint Points :=
  if h : 0 < u ∧ u < 1 then
    ↑(point ⟨((u / (1 - u) : ℝ) : ℂ), Complex.ofReal_ne_zero.2
      (div_pos h.1 (by linarith [h.2])).ne'⟩)
  else OnePoint.infty

theorem position_path {u : ℝ} (h : 0 < u ∧ u < 1) :
    ∃ p : Points, path u = p ∧ position p = u := by
  refine ⟨_, dif_pos h, ?_⟩
  have h1 : 0 < 1 - u := by linarith [h.2]
  rw [position, coord_point]
  show ‖((u / (1 - u) : ℝ) : ℂ)‖ / (1 + ‖((u / (1 - u) : ℝ) : ℂ)‖) = u
  rw [Complex.norm_real, Real.norm_of_nonneg (div_pos h.1 h1).le]
  field_simp
  ring

theorem continuous_path : Continuous path := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  by_cases h : 0 < u ∧ u < 1
  · refine ContinuousOn.continuousAt ?_ ((isOpen_Ioi.inter isOpen_Iio).mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun v : ↥(Ioi (0 : ℝ) ∩ Iio 1) => ((v.1 / (1 - v.1) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.div
        (continuous_const.sub continuous_subtype_val)
        fun v => ne_of_gt (sub_pos.2 v.2.2))
    refine (OnePoint.continuous_coe.comp (continuous_point.comp (hc.subtype_mk
      fun v => Complex.ofReal_ne_zero.2 (div_pos v.2.1 (sub_pos.2 v.2.2)).ne'))).congr fun v => ?_
    simp only [Function.comp_apply, Set.domRestrict_apply, path]
    rw [dif_pos (show 0 < v.1 ∧ v.1 < 1 from ⟨v.2.1, v.2.2⟩)]
  · have hu : path u = OnePoint.infty := dif_neg h
    rw [ContinuousAt, hu, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨-, hK⟩
    have hKc : IsClosed (position '' K) := (hK.image continuous_position).isClosed
    have hmem : u ∉ position '' K := by
      rintro ⟨p, -, hp⟩
      exact h (hp ▸ position_mem p)
    filter_upwards [hKc.isOpen_compl.mem_nhds hmem] with v hv
    by_cases hv' : 0 < v ∧ v < 1
    · obtain ⟨p, hp, hpos⟩ := position_path hv'
      exact Or.inl ⟨p, fun hpK => hv ⟨p, hpK, hpos⟩, hp.symm⟩
    · exact Or.inr (dif_neg hv')

/-- The loop through infinity winds once. -/
theorem exists_winding_comp_eq_id : ∃ c : C(Circle, OnePoint Points), winding.comp c =
    ContinuousMap.id Circle := by
  have h01 : path 0 = path 1 := by
    rw [path, path, dif_neg (by norm_num), dif_neg (by norm_num)]
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let q : C(AddCircle (1 : ℝ), OnePoint Points) :=
    ⟨AddCircle.liftIco 1 0 path, AddCircle.liftIco_zero_continuous h01 continuous_path.continuousOn⟩
  refine ⟨q.comp (e.symm : C(_, _)), ?_⟩
  ext w : 1
  obtain ⟨a, rfl⟩ := e.surjective w
  obtain ⟨u, hu, rfl⟩ := AddCircle.eq_coe_Ico a
  show winding (AddCircle.liftIco 1 0 path (e.symm (e u))) = e u
  rw [e.symm_apply_apply, AddCircle.liftIco_zero_coe_apply hu, AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk, div_one]
  rcases eq_or_lt_of_le hu.1 with h | h
  · subst h
    rw [path, dif_neg (by norm_num), winding_infty]
    simp
  · obtain ⟨p, hp, hpos⟩ := position_path ⟨h, hu.2⟩
    rw [hp, winding_coe, hpos]

/-- The class of the loop through infinity. -/
def loopClass : singularCohomologyB ℚ (OnePoint Points) ℚ 1 :=
  singularCohomologyB.map ℚ ℚ 1 winding ((singularCohomologyOneCircle ℚ ℚ).symm 1)

theorem loopClass_ne_zero : loopClass ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_winding_comp_eq_id
  intro h
  have h' := congrArg (singularCohomologyB.map ℚ ℚ 1 c) h
  rw [loopClass, map_zero, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hc,
    singularCohomologyB.map_id, LinearMap.id_apply, LinearEquiv.map_eq_zero_iff] at h'
  exact one_ne_zero h'

/-- A map that lifts to the line kills the class. -/
theorem map_loopClass_eq_zero {T : Type} [TopologicalSpace T] (g : C(T, OnePoint Points))
    (L : C(T, ℝ)) (hL : ∀ y, Circle.exp (L y) = winding (g y)) :
    singularCohomologyB.map ℚ ℚ 1 g loopClass = 0 := by
  have hcomp : winding.comp g = Circle.exp.comp L := by
    ext y : 1
    exact (hL y).symm
  have := subsingleton_singularCohomology_one ℚ ℝ ℚ
  rw [loopClass, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hcomp,
    singularCohomologyB.map_comp, LinearMap.comp_apply,
    Subsingleton.elim (singularCohomologyB.map ℚ ℚ 1 Circle.exp _) 0, map_zero]

/-- The class of the loop has compact support. -/
theorem exists_compactSupportToOnePoint_eq_loopClass :
    ∃ c, compactSupportToOnePoint Points 1 c = loopClass := by
  let K : TopologicalSpace.Compacts Points :=
    ⟨position ⁻¹' Icc (1 / 2) (1 / 2), isCompact_position_preimage (by norm_num) (by norm_num)⟩
  refine exists_compactSupportToOnePoint_eq 1 K _ (map_loopClass_eq_zero _
    ⟨fun y => Complex.arg (winding y.1 : ℂ), continuous_iff_continuousAt.2 fun y => ?_⟩
    fun y => Circle.exp_arg _)
  refine (Complex.continuousAt_arg ?_).comp
    (continuous_subtype_val.comp (winding.continuous.comp continuous_subtype_val)).continuousAt
  obtain ⟨y, hy⟩ := y
  induction y using OnePoint.rec with
  | infty => simp [winding_infty, Complex.one_mem_slitPlane]
  | coe p =>
    have hp : position p ≠ 1 / 2 := fun h =>
      hy ⟨p, show position p ∈ Icc (1 / 2 : ℝ) (1 / 2) from ⟨h.ge, h.le⟩, rfl⟩
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun h => hp ?_, Circle.coe_ne_zero _⟩
    have h01 := position_mem p
    have h1 : winding p = Circle.exp Real.pi := by
      rw [← Circle.exp_arg (winding p), h]
    rw [winding_coe, Circle.exp_eq_exp] at h1
    obtain ⟨m, hm⟩ := h1
    have hm' : position p = 1 / 2 + m := by
      have := Real.pi_pos
      field_simp at hm ⊢
      linarith
    have h2 : (m : ℝ) < 1 := by linarith [h01.2]
    have h3 : (-1 : ℝ) < m := by linarith [h01.1]
    have : m = 0 := le_antisymm (by exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast h2))
      (by exact_mod_cast Int.add_one_le_iff.2 (show (-1 : ℤ) < m by exact_mod_cast h3))
    rw [hm', this]
    simp

/-! ### The class dies on smooth projective varieties -/

/-- The position on the one-point compactification, `0` at infinity. -/
def position' (x : OnePoint Points) : ℝ := x.elim 0 position

theorem eventually_position' (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 (OnePoint.infty : OnePoint Points), position' x < δ ∨ 1 - δ < position' x := by
  rw [OnePoint.nhds_infty_eq, eventually_sup, eventually_map, eventually_pure]
  exact ⟨eventually_position δ hδ, Or.inl hδ⟩

/-- The winding lifts along a continuous map of a smooth projective variety whose points over
infinity form a Zariski closed set: near such a point the others lie on one of the two sides. -/
theorem exists_lift (S : Grassmannian.SmoothProjectiveVariety) (g : C(S.points, OnePoint Points))
    (hZ : Grassmannian.IsZariskiClosedPair (Subtype.val '' (g ⁻¹' {OnePoint.infty}))) :
    ∃ L : C(S.points, ℝ), ∀ y, Circle.exp (L y) = winding (g y) := by
  classical
  obtain ⟨P, hP⟩ := hZ
  let U : Set S.points := {y | g y ≠ OnePoint.infty}
  have hU : IsOpen U :=
    (isClosed_singleton (x := OnePoint.infty)).isOpen_compl.preimage g.continuous
  let φ : S.points → ℝ := fun y => position' (g y)
  have hφ : ∀ y ∈ U, ContinuousAt φ y := fun y hy => by
    obtain ⟨p, hp⟩ := OnePoint.ne_infty_iff_exists.1 hy
    have hpos : ContinuousAt position' (p : OnePoint Points) :=
      OnePoint.continuousAt_coe.2 continuous_position.continuousAt
    exact ContinuousAt.comp (hp ▸ hpos) g.continuous.continuousAt
  let high : Set S.points := closure {y | 1 / 2 < φ y}
  let L : S.points → ℝ := fun y => if y ∈ U then φ y else if y ∈ high then 1 else 0
  have hLwind : ∀ y, Circle.exp (2 * Real.pi * L y) = winding (g y) := fun y => by
    by_cases hy : y ∈ U
    · obtain ⟨p, hp⟩ := OnePoint.ne_infty_iff_exists.1 hy
      simp only [L, if_pos hy, φ]
      rw [← hp, winding_coe]
      rfl
    · simp only [L, if_neg hy]
      rw [show g y = OnePoint.infty from not_not.1 hy, winding_infty]
      split_ifs <;> simp
  refine ⟨⟨fun y => 2 * Real.pi * L y, continuous_const.mul (continuous_iff_continuousAt.2
    fun y => ?_)⟩, hLwind⟩
  by_cases hy : y ∈ U
  · exact (hφ y hy).congr (eventually_of_mem (hU.mem_nhds hy) fun z hz => (if_pos hz).symm)
  refine Metric.continuousAt_iff'.2 fun δ hδ => ?_
  let η := min δ (1 / 2)
  have hη : 0 < η := lt_min hδ (by norm_num)
  have hN : {z | φ z < η ∨ 1 - η < φ z} ∈ 𝓝 y :=
    g.continuous.continuousAt.preimage_mem_nhds
      ((not_not.1 hy : g y = OnePoint.infty) ▸ eventually_position' η hη)
  obtain ⟨N, hNφ, hN, hyN⟩ := mem_nhds_iff.1 hN
  obtain ⟨K, B, h, χ, hB, hBconv, hdiff, hχ, hco, hχN, W, hW, hyW, hWB⟩ :=
    exists_chart_inside S.isNonsingular y hN hyN
  let F : P → K → ℂ := fun q k => MvPolynomial.eval
    (Grassmannian.pairCoord (Grassmannian.rowForm (h k ∘ Sum.inl))
      (Grassmannian.rowForm (h k ∘ Sum.inr))) q.1
  have hFd : ∀ q, DifferentiableOn ℂ (F q) B := fun q =>
    (Grassmannian.differentiable_pairCoord_eval q.1).comp_differentiableOn hdiff
  have hiff : ∀ k : B, χ k ∈ U ↔ ∃ q, F q k ≠ 0 := fun k => by
    constructor
    · intro hk
      by_contra! hF0
      obtain ⟨z, hz, hze⟩ := (hP (χ k).1 _ _ (hco k).1 (hco k).2).2 fun p hp => hF0 ⟨p, hp⟩
      rw [Subtype.val_injective hze] at hz
      exact hk hz
    · rintro ⟨q, hq⟩ hk
      exact hq ((hP (χ k).1 _ _ (hco k).1 (hco k).2).1 ⟨χ k, hk, rfl⟩ q.1 q.2)
  obtain ⟨hpre, hdense⟩ := isPreconnected_diff_zeros hB hBconv hFd
  let V : Set B := Subtype.val ⁻¹' {k ∈ B | ∃ q, F q k ≠ 0}
  have hVpre : IsPreconnected V := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rwa [image_preimage_eq_of_subset fun k hk => ⟨⟨k, hk.1⟩, rfl⟩]
  have hVU : MapsTo χ V U := fun k hk => (hiff k).2 hk.2
  have hcont : ContinuousOn (fun k => φ (χ k)) V := fun k hk =>
    ((hφ _ (hVU hk)).comp hχ.continuousAt).continuousWithinAt
  -- on the chart the points off infinity lie all on one side
  have hside : (∀ k ∈ V, φ (χ k) < η) ∨ ∀ k ∈ V, 1 - η < φ (χ k) := by
    by_contra! hno
    obtain ⟨⟨k, hk, hk'⟩, k', hk'V, hk''⟩ := hno
    have hη2 : η ≤ 1 / 2 := min_le_right _ _
    have h1 := (hNφ (hχN k)).resolve_left (not_lt.2 hk')
    have h2 := (hNφ (hχN k')).resolve_right (not_lt.2 hk'')
    obtain ⟨m, hm, hm'⟩ := hVpre.intermediate_value hk'V hk hcont
      (show (1 / 2 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
    rcases hNφ (hχN m) with h3 | h3 <;> linarith
  have hhigh : ∀ z ∈ W, z ∉ U → (∀ k ∈ V, φ (χ k) < η) → z ∉ high := fun z hz _ hlow hh => by
    obtain ⟨x, hxW, hx⟩ := mem_closure_iff.1 hh W hW hz
    obtain ⟨k, rfl⟩ := hWB hxW
    have hη2 : η ≤ 1 / 2 := min_le_right _ _
    by_cases hk : χ k ∈ U
    · have := hlow k ⟨k.2, (hiff k).1 hk⟩
      linarith [show (1 / 2 : ℝ) < φ (χ k) from hx]
    · have : φ (χ k) = 0 := by
        show position' (g (χ k)) = 0
        rw [show g (χ k) = OnePoint.infty from not_not.1 hk]
        rfl
      linarith [show (1 / 2 : ℝ) < φ (χ k) from hx]
  refine eventually_of_mem (hW.mem_nhds hyW) fun z hzW => ?_
  have hη1 : η ≤ δ := min_le_left _ _
  obtain ⟨k, rfl⟩ := hWB hzW
  rw [Real.dist_eq]
  rcases hside with hlow | hupp
  · have hy0 : L y = 0 := (if_neg hy).trans (if_neg (hhigh y hyW hy hlow))
    by_cases hk : χ k ∈ U
    · obtain ⟨p, hp⟩ := OnePoint.ne_infty_iff_exists.1 hk
      have h01 := position_mem p
      have hφk : φ (χ k) = position p := by simp only [φ, ← hp]; rfl
      have := hlow k ⟨k.2, (hiff k).1 hk⟩
      rw [hy0, show L (χ k) = φ (χ k) from if_pos hk, abs_lt]
      constructor <;> linarith [h01.1]
    · rw [hy0, show L (χ k) = 0 from (if_neg hk).trans (if_neg (hhigh _ hzW hk hlow))]
      simpa using hδ
  · rcases hdense with hall | hdense
    · -- nothing off infinity near `y`
      have hVe : ∀ k', χ k' ∉ U := fun k' hk' => by
        obtain ⟨q, hq⟩ := (hiff k').1 hk'
        exact hq (hall q k'.2)
      have hlow : ∀ k' ∈ V, φ (χ k') < η := fun k' hk' => absurd (hVU hk') (hVe k')
      rw [show L y = 0 from (if_neg hy).trans (if_neg (hhigh y hyW hy hlow)),
        show L (χ k) = 0 from (if_neg (hVe k)).trans (if_neg (hhigh _ hzW (hVe k) hlow))]
      simpa using hδ
    · have hclos : ∀ k' : B, χ k' ∈ high := fun k' => by
        have hη2 : η ≤ 1 / 2 := min_le_right _ _
        have hk' : k' ∈ closure V := by
          rw [closure_subtype, image_preimage_eq_of_subset fun x hx => ⟨⟨x, hx.1⟩, rfl⟩]
          exact hdense k'.2
        refine closure_mono ?_ (map_mem_closure hχ hk' (t := χ '' V) fun x hx => ⟨x, hx, rfl⟩)
        rintro _ ⟨x, hx, rfl⟩
        show (1 / 2 : ℝ) < φ (χ x)
        linarith [hupp x hx]
      obtain ⟨k₀, hk₀⟩ := hWB hyW
      have hy1 : L y = 1 := (if_neg hy).trans (if_pos (hk₀ ▸ hclos k₀))
      by_cases hk : χ k ∈ U
      · obtain ⟨p, hp⟩ := OnePoint.ne_infty_iff_exists.1 hk
        have h01 := position_mem p
        have hφk : φ (χ k) = position p := by simp only [φ, ← hp]; rfl
        have := hupp k ⟨k.2, (hiff k).1 hk⟩
        rw [hy1, show L (χ k) = φ (χ k) from if_pos hk, abs_lt]
        constructor <;> linarith [h01.2]
      · rw [hy1, show L (χ k) = 1 from (if_neg hk).trans (if_pos (hclos k))]
        simpa using hδ

/-- The first cohomology with compact supports of the punctured line has a non-zero class of
weight `0`. -/
theorem exists_ne_zero_mem_weight_zero :
    ∃ c, compactSupportToOnePoint Points 1 c ≠ 0 ∧ c ≠ 0 ∧
      c ∈ compactSupportWeightFiltration structureMap 1 0 := by
  obtain ⟨c, hc⟩ := exists_compactSupportToOnePoint_eq_loopClass
  refine ⟨c, hc ▸ loopClass_ne_zero, fun h => loopClass_ne_zero (by rw [← hc, h, map_zero]),
    (mem_compactSupportWeightFiltration_iff structureMap).2 fun r hr D g hg => ?_⟩
  rw [hc]
  rcases r with _ | r
  · have : IsEmpty D.Realisation := ⟨Quot.ind fun u => u.1.elim0⟩
    exact @Subsingleton.elim _ (subsingleton_singularCohomology_of_isEmpty _ 1) _ _
  obtain rfl : r = 0 := by omega
  have hl : ∀ p, ∃ L : C((D.obj p).points, ℝ), ∀ x t,
      Circle.exp (L x) = winding (g (Quot.mk D.Glue ⟨p, x, t⟩)) := fun p => by
    obtain ⟨ε, hε, hgε⟩ := hg p
    let s : C((D.obj p).points, D.Realisation) :=
      ⟨fun x => Quot.mk _ ⟨p, x, stdSimplex.vertex 0⟩, continuous_quot_mk.comp
        (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const))⟩
    have hgs : ⇑(g.comp s) = ε := funext fun x => hgε x _
    obtain ⟨L, hL⟩ := exists_lift (D.obj p) (g.comp s) (by rw [hgs]; exact hε.1)
    exact ⟨L, fun x t => by rw [hgε x t, hL x]; exact congrArg winding (hgε x _)⟩
  choose L hL using hl
  refine map_loopClass_eq_zero g ⟨Quot.lift (fun u => L u.1 u.2.1)
      (fun u v h => by obtain ⟨p, hp, -⟩ := h; exact absurd hp (by omega)),
    continuous_quot_lift _ (continuous_sigma fun p => (L p).continuous.comp continuous_fst)⟩ ?_
  intro u
  induction u using Quot.ind with | mk u => ?_
  exact hL u.1 u.2.1 u.2.2

end PuncturedLine

/-! ### Projective varieties -/

/-- The weight filtration of a closed subset of a product of two Grassmannians, in the form of its
vanishing filtration. -/
abbrev Grassmannian.weightFiltration {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {a b : ℕ} (Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b))
    (hZ : Grassmannian.IsZariskiClosedPair Z) (i : ℕ) :
    IncreasingFiltration ℚ (singularCohomologyB ℚ Z ℚ i) :=
  FurtherNotions.vanishingFiltration Z hZ i

variable {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) [IsSeparated π] [LocallyOfFiniteType π]
  [QuasiCompact π]

/-- Along a map of a closed subset `Z` of a product of two Grassmannians to the one-point
compactification that carries regular maps of smooth projective varieties to regular ones, the
weights with compact supports go into the steps of the vanishing filtration of `Z`. -/
theorem map_compactSupportWeightFiltration_le [T2Space (analyticPoints (Over.mk π))] {V : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {a b : ℕ}
    (Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)) (hZ : Grassmannian.IsZariskiClosedPair Z)
    (g : C(Z, OnePoint (analyticPoints (Over.mk π))))
    (hg : ∀ (S : Grassmannian.SmoothProjectiveVariety) (f : S.points → Z),
      Grassmannian.IsRegularPairMap S.points Z f → Continuous f → IsRegularToOnePoint π S (g ∘ f))
    (i k : ℕ) :
    (compactSupportWeightFiltration π i k).map
        (singularCohomologyB.map ℚ ℚ i g ∘ₗ compactSupportToOnePoint _ i) ≤
      FurtherNotions.vanishingFiltration Z hZ i k := by
  rintro _ ⟨c, hc, rfl⟩
  refine (Submodule.mem_iInf _).2 fun r => (Submodule.mem_iInf _).2 fun hr =>
    (Submodule.mem_iInf _).2 fun D => LinearMap.mem_ker.2 ?_
  let o : pointPair := ⟨(⟨⊤, inferInstance, inferInstance, fun p => by
      rw [rankAtStalk_eq_zero_of_subsingleton]; rfl⟩,
    ⟨⊤, inferInstance, inferInstance, fun p => by
      rw [rankAtStalk_eq_zero_of_subsingleton]; rfl⟩), trivial⟩
  let D' : Grassmannian.SmoothTruncation pointPair r :=
    { D with
      toBase := fun p _ => o
      isRegular_toBase := fun p _ => ⟨fun _ => 1, fun _ => 1,
        fun φ ψ _ _ => ⟨⟨Fin.elim0, by simp⟩, ⟨Fin.elim0, by simp⟩⟩,
        fun z φ ψ φ' ψ' _ _ _ _ => ⟨fun v v' => by simp [Grassmannian.pluckerCoord],
          fun w w' => by simp [Grassmannian.pluckerCoord]⟩⟩
      continuous_toBase := fun _ => continuous_const
      toBase_face := fun _ _ _ _ => rfl }
  have h := (mem_compactSupportWeightFiltration_iff π).1 hc r hr D' (g.comp D.realisationMap)
    fun p => ⟨g ∘ D.toBase p, hg _ _ (D.isRegular_toBase p) (D.continuous_toBase p),
      fun _ _ => rfl⟩
  simp only [LinearMap.comp_apply]
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  exact h

end

end FurtherTheory
