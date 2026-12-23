/-
A projection of a neighbourhood to a Legendrian graph's surface along the Reeb field.
-/
import Canon.Lemmas.ContactOpenBook.Bounds
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.LegendrianBouquet
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Projecting to a graph along the Reeb field

Near a bouquet of Legendrian loops there is a function that vanishes on the bouquet and grows along
the Reeb field.  Moving back by its value along the Reeb field gives a map that fixes the bouquet
and kills the Reeb field there.

## Main results

* `FurtherProofs.ContactClass.exists_graph_projection`: the map for a set with such functions
  near its points.
* `FurtherProofs.ContactClass.IsLegendrianBouquet.exists_projection`: the map for a bouquet.
-/

open scoped ContDiff Topology
open Set Filter ContactOpenBook ContactOpenBook.Ambient

noncomputable section

namespace FurtherProofs.ContactClass

/-- An immersion has near a point a smooth left inverse. -/
theorem exists_smooth_leftInverse {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : F → E} {z₀ : F} (hX : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ X z)
    (hX' : Function.Injective (fderiv ℝ X z₀)) :
    ∃ ζ : E → F, (∀ᶠ y in 𝓝 (X z₀), ContDiffAt ℝ ∞ ζ y) ∧ ∀ᶠ z in 𝓝 z₀, ζ (X z) = z := by
  obtain ⟨L, hL⟩ := (fderiv ℝ X z₀ : F →ₗ[ℝ] E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hX')
  let L' : E →L[ℝ] F := L.toContinuousLinearMap
  have hg : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ (L' ∘ X) z := hX.mono fun z hz =>
    L'.contDiff.contDiffAt.comp z hz
  have hgd : HasFDerivAt (L' ∘ X) ((ContinuousLinearEquiv.refl ℝ F : F ≃L[ℝ] F) : F →L[ℝ] F)
      z₀ := by
    refine (L'.hasFDerivAt.comp z₀
      (hX.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).congr_fderiv ?_
    ext v
    exact LinearMap.congr_fun hL v
  set Θ := hg.self_of_nhds.toOpenPartialHomeomorph (L' ∘ X) hgd (by simp)
  have hΘ : z₀ ∈ Θ.source := hg.self_of_nhds.mem_toOpenPartialHomeomorph_source hgd (by simp)
  have h1 : ∀ᶠ z in 𝓝 z₀, fderiv ℝ (L' ∘ X) z ∈ range ((↑) : (F ≃L[ℝ] F) → F →L[ℝ] F) :=
    (hg.self_of_nhds.continuousAt_fderiv (by simp)).eventually
      ((ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := F) (F := F)).mem_nhds ⟨_, hgd.fderiv.symm⟩)
  have h2 : ∀ᶠ x in 𝓝 ((L' ∘ X) z₀), ContDiffAt ℝ ∞ Θ.symm x := by
    filter_upwards [(Θ.tendsto_symm hΘ).eventually (hg.and h1),
      Θ.open_target.mem_nhds (Θ.map_source hΘ)] with x hx hx'
    obtain ⟨e, he⟩ := hx.2
    refine Θ.contDiffAt_symm hx' (f₀' := e) ?_ hx.1
    rw [he]
    exact (hx.1.differentiableAt (by simp)).hasFDerivAt
  exact ⟨Θ.symm ∘ L', (L'.continuous.continuousAt.eventually h2).mono fun y hy =>
    hy.comp y L'.contDiff.contDiffAt, Θ.eventually_left_inverse hΘ⟩

variable {N : ℕ} (A : Ambient N)

/-- Near a point of an immersed disc or arc that is tangent to the contact plane there is a function
that vanishes on it and grows along the Reeb field. -/
theorem exists_local_height {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {X : F → Space N} {z₀ : F} (hXA : X z₀ ∈ A.carrier)
    (hX : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ X z) (hX' : Function.Injective (fderiv ℝ X z₀))
    (hXa : ∀ v, A.a (X z₀) (fderiv ℝ X z₀ v) = 0) :
    ∃ f : Space N → ℝ, (∀ᶠ y in 𝓝 (X z₀), ContDiffAt ℝ ∞ f y) ∧ (∀ᶠ z in 𝓝 z₀, f (X z) = 0) ∧
      0 < fderiv ℝ f (X z₀) (A.reeb (X z₀)) := by
  obtain ⟨ζ, hζ, hζX⟩ := exists_smooth_leftInverse hX hX'
  have h0 : ζ (X z₀) = z₀ := hζX.self_of_nhds
  have h1 : Tendsto ζ (𝓝 (X z₀)) (𝓝 z₀) := by
    have := hζ.self_of_nhds.continuousAt.tendsto
    rwa [h0] at this
  refine ⟨fun y => A.a (X z₀) (y - X (ζ y)), ?_, hζX.mono fun z hz => by simp [hz], ?_⟩
  · filter_upwards [hζ, h1.eventually hX] with y hy hy'
    exact (A.a (X z₀)).contDiff.contDiffAt.comp y (contDiffAt_id.sub (hy'.comp y hy))
  · have h2 : HasFDerivAt X (fderiv ℝ X z₀) (ζ (X z₀)) := by
      rw [h0]
      exact (hX.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h3 := ((A.a (X z₀)).hasFDerivAt (x := X z₀ - X (ζ (X z₀)))).comp (X z₀)
      ((hasFDerivAt_id (X z₀)).sub
        (h2.comp (X z₀) (hζ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt))
    have h4 : fderiv ℝ (fun y => A.a (X z₀) (y - X (ζ y))) (X z₀) (A.reeb (X z₀)) = 1 := by
      refine (congrArg (· (A.reeb (X z₀))) h3.fderiv).trans ?_
      simp [hXa, (A.reeb_spec hXA).2.1]
    rw [h4]
    exact one_pos

/-- Functions that vanish on a compact set and grow along the Reeb field can be glued.  Near the
point `w` the function vanishes where the given function at `w` does. -/
theorem exists_reeb_height {G W : Set (Space N)} (hG : IsCompact G) (hGA : G ⊆ A.carrier)
    {w : Space N} (h : ∀ p ∈ G, ∃ f : Space N → ℝ, (∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ f y) ∧
      (∀ᶠ y in 𝓝 p, y ∈ G → f y = 0) ∧ (p = w → ∀ y ∈ W, f y = 0) ∧
      0 < fderiv ℝ f p (A.reeb p)) :
    ∃ z : Space N → ℝ, ContDiff ℝ ∞ z ∧ (∀ y ∈ G, z y = 0) ∧ (∀ᶠ y in 𝓝 w, y ∈ W → z y = 0) ∧
      ∀ y ∈ G, 0 < fderiv ℝ z y (A.reeb y) := by
  suffices h2 : ∃ z : Space N → ℝ, ContDiff ℝ ∞ z ∧ (∀ y ∈ G, z y = 0) ∧
      (∀ᶠ y in 𝓝 w, y ∈ W → z y = 0) ∧ (∀ y ∈ G, 0 ≤ fderiv ℝ z y (A.reeb y)) ∧
        ∀ y ∈ G, y ∈ G → 0 < fderiv ℝ z y (A.reeb y) by
    obtain ⟨z, h3, h4, hw, -, h5⟩ := h2
    exact ⟨z, h3, h4, hw, fun y hy => h5 y hy hy⟩
  refine hG.induction_on (p := fun t => ∃ z : Space N → ℝ, ContDiff ℝ ∞ z ∧ (∀ y ∈ G, z y = 0) ∧
      (∀ᶠ y in 𝓝 w, y ∈ W → z y = 0) ∧ (∀ y ∈ G, 0 ≤ fderiv ℝ z y (A.reeb y)) ∧
        ∀ y ∈ t, y ∈ G → 0 < fderiv ℝ z y (A.reeb y))
    ⟨0, contDiff_const, fun _ _ => rfl, .of_forall fun _ _ => rfl,
      fun y _ => by simp [fderiv_zero], fun y hy => hy.elim⟩
    (fun t t' htt' ⟨z, h3, h4, hw, h5, h6⟩ => ⟨z, h3, h4, hw, h5, fun y hy => h6 y (htt' hy)⟩) ?_ ?_
  · rintro t t' ⟨z, h3, h4, hw, h5, h6⟩ ⟨z', h3', h4', hw', h5', h6'⟩
    have h7 : ∀ y, fderiv ℝ (z + z') y (A.reeb y) =
        fderiv ℝ z y (A.reeb y) + fderiv ℝ z' y (A.reeb y) := fun y => by
      rw [fderiv_add (h3.differentiable (by simp) y) (h3'.differentiable (by simp) y)]
      rfl
    refine ⟨z + z', h3.add h3', fun y hy => ?_, ?_, fun y hy => ?_, fun y hy hyG => ?_⟩
    · rw [Pi.add_apply, h4 y hy, h4' y hy, add_zero]
    · filter_upwards [hw, hw'] with y hy hy' h8
      rw [Pi.add_apply, hy h8, hy' h8, add_zero]
    · rw [h7]
      exact add_nonneg (h5 y hy) (h5' y hy)
    · rw [h7]
      rcases hy with hy | hy
      exacts [add_pos_of_pos_of_nonneg (h6 y hy hyG) (h5' y hyG),
        add_pos_of_nonneg_of_pos (h5 y hyG) (h6' y hy hyG)]
  · intro p hp
    obtain ⟨f, hf, hf0, hfw, hfp⟩ := h p hp
    have h3 : ∀ᶠ y in 𝓝 p, 0 < fderiv ℝ f y (A.reeb y) :=
      ((hf.self_of_nhds.continuousAt_fderiv (by simp)).clm_apply
        ((A.contDiffOn_reeb.continuousOn.continuousAt
          (A.isOpen_nhd.mem_nhds (A.subset_nhd (hGA hp)))))).eventually_const_lt hfp
    have hne : ∀ᶠ y in 𝓝 p, p ≠ w → y ≠ w := by
      by_cases hpw : p = w
      · exact .of_forall fun _ h => (h hpw).elim
      · exact Eventually.mono (isOpen_ne.mem_nhds hpw) fun _ h _ => h
    obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff_ball.1 (hf.and (hf0.and (h3.and hne)))
    let b : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
    have hsub : tsupport b ⊆ Metric.ball p r := by
      rw [b.tsupport_eq]
      exact Metric.closedBall_subset_ball (by simp only [b]; exact half_lt_self hr)
    have h5 : ∀ y ∈ G, y ∈ Metric.ball p r →
        fderiv ℝ (fun y => b y * f y) y (A.reeb y) = b y * fderiv ℝ f y (A.reeb y) := by
      intro y hy hyr
      rw [fderiv_fun_mul (b.contDiff.differentiable (n := ∞) (by simp) y)
        ((h4 y hyr).1.differentiableAt (by simp)), (h4 y hyr).2.1 hy]
      simp
    have h6 : ∀ y, y ∉ Metric.ball p r → ∀ᶠ x in 𝓝 y, b x * f x = 0 := fun y hy => by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hsub h)] with x hx
      rw [hx, Pi.zero_apply, zero_mul]
    refine ⟨Metric.ball p (r / 4), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p
      (by positivity)), fun y => b y * f y, contDiff_iff_contDiffAt.2 fun y => ?_,
      fun y hy => ?_, ?_, fun y hy => ?_, fun y hy hyG => ?_⟩
    · by_cases hy : y ∈ Metric.ball p r
      · exact b.contDiff.contDiffAt.mul (h4 y hy).1
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (h6 y hy)
    · by_cases hyr : y ∈ Metric.ball p r
      · simp [(h4 y hyr).2.1 hy]
      · exact (h6 y hyr).self_of_nhds
    · by_cases hpw : p = w
      · exact .of_forall fun y hy => by simp only [hfw hpw y hy, mul_zero]
      · exact (h6 w fun hwr => (h4 w hwr).2.2.2 hpw rfl).mono fun _ h _ => h
    · by_cases hyr : y ∈ Metric.ball p r
      · rw [h5 y hy hyr]
        exact mul_nonneg b.nonneg (h4 y hyr).2.2.1.le
      · have h7 : (fun y => b y * f y) =ᶠ[𝓝 y] fun _ => 0 := h6 y hyr
        rw [h7.fderiv_eq]
        simp
    · have hyr : y ∈ Metric.ball p r := Metric.ball_subset_ball (div_le_self hr.le (by norm_num)) hy
      rw [h5 y hyG hyr]
      exact mul_pos (b.pos_of_mem_ball (Metric.ball_subset_ball (by simp only [b]; linarith) hy))
        (h4 y hyr).2.2.1

/-- **Projecting to a graph along the Reeb field.**  Near the point `w` the projection fixes the
points of the manifold where the given function at `w` vanishes. -/
theorem exists_graph_projection {G W : Set (Space N)} (hG : IsCompact G) (hGA : G ⊆ A.carrier)
    {w : Space N} (h : ∀ p ∈ G, ∃ f : Space N → ℝ, (∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ f y) ∧
      (∀ᶠ y in 𝓝 p, y ∈ G → f y = 0) ∧ (p = w → ∀ y ∈ W, f y = 0) ∧
      0 < fderiv ℝ f p (A.reeb p)) :
    ∃ (V : Set (Space N)) (pr : Space N → Space N), IsOpen V ∧ G ⊆ V ∧ ContDiffOn ℝ ∞ pr V ∧
      MapsTo pr V A.carrier ∧ (∀ y ∈ G, pr y = y) ∧
      (∀ᶠ y in 𝓝 w, y ∈ W → y ∈ A.carrier → pr y = y) ∧
      ∀ y ∈ G, fderiv ℝ pr y (A.reeb y) = 0 := by
  obtain ⟨z, hz, hz0, hzw, hz1⟩ := exists_reeb_height A hG hGA h
  have hs : ContDiffOn ℝ ∞ (fun y => fderiv ℝ z y (A.reeb y)) A.nhd :=
    (hz.fderiv_right (m := ∞) (by simp)).contDiffOn.clm_apply A.contDiffOn_reeb
  set W := A.nhd ∩ (fun y => fderiv ℝ z y (A.reeb y)) ⁻¹' {0}ᶜ with hWdef
  have hW : IsOpen W := hs.continuousOn.isOpen_inter_preimage A.isOpen_nhd isOpen_compl_singleton
  have hGW : G ⊆ W := fun y hy => ⟨A.subset_nhd (hGA hy), (hz1 y hy).ne'⟩
  let R : Space N → Space N := fun y => (fderiv ℝ z y (A.reeb y))⁻¹ • A.reeb y
  have hR : ContDiffOn ℝ ∞ R W := ((hs.mono inter_subset_left).inv fun y hy => hy.2).smul
    (A.contDiffOn_reeb.mono inter_subset_left)
  let ψ : Space N → Space N := fun y => y - z y • R y
  have hψ : ContDiffOn ℝ ∞ ψ W := contDiffOn_id.sub (hz.contDiffOn.smul hR)
  have hψG : ∀ y ∈ G, ψ y = y := fun y hy => by simp only [ψ, hz0 y hy, zero_smul, sub_zero]
  refine ⟨W ∩ ψ ⁻¹' A.dom, A.Φ ∘ ψ, hψ.continuousOn.isOpen_inter_preimage hW A.isOpen_dom,
    fun y hy => ⟨hGW hy, ?_⟩, A.contDiffOn_Φ.comp (hψ.mono inter_subset_left) fun y hy => hy.2,
    fun y hy => A.mapsTo_Φ hy.2, fun y hy => ?_, hzw.mono fun y hy hyW hyA => ?_, fun y hy => ?_⟩
  · rw [mem_preimage, hψG y hy]
    exact A.subset_dom (hGA hy)
  · rw [Function.comp_apply, hψG y hy, A.Φ_eq y (hGA hy)]
  · simp only [ψ, Function.comp_apply, hy hyW, zero_smul, sub_zero, A.Φ_eq y hyA]
  · have h1 : HasFDerivAt ψ _ y := (hasFDerivAt_id y).sub
      ((hz.differentiable (by simp) y).hasFDerivAt.smul
        (((hR y (hGW hy)).contDiffAt (hW.mem_nhds (hGW hy))).differentiableAt
          (by simp)).hasFDerivAt)
    have h2 : DifferentiableAt ℝ A.Φ (ψ y) := by
      rw [hψG y hy]
      exact ((A.contDiffOn_Φ y (A.subset_dom (hGA hy))).contDiffAt
        (A.isOpen_dom.mem_nhds (A.subset_dom (hGA hy)))).differentiableAt (by simp)
    rw [fderiv_comp y h2 h1.differentiableAt, h1.fderiv]
    simp [hz0 y hy, R, smul_smul, mul_inv_cancel₀ (hz1 y hy).ne']

/-- A property of the points of a bouquet near a point follows from the property near each
parameter. -/
theorem eventually_of_bouquet {E κ : Type*} [TopologicalSpace E] [T2Space E] [Finite κ]
    {c : κ → ℝ → E} (hc : ∀ i, Continuous (c i)) {p : E} {Q : E → Prop}
    (h : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, c i u = p → ∀ᶠ v in 𝓝[Icc 0 1] u, Q (c i v)) :
    ∀ᶠ y in 𝓝 p, ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, c i u = y → Q y := by
  refine eventually_all.2 fun i => (isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun y u => u ∈ Icc (0 : ℝ) 1 → c i u = y → Q y) fun u hu => ?_).mono
      fun y hy u hu => hy u hu hu
  by_cases hup : c i u = p
  · filter_upwards [(continuous_snd.tendsto (p, u)).eventually
      (eventually_nhdsWithin_iff.1 (h i u hu hup))] with x hx hx' hxy
    exact hxy ▸ hx hx'
  · have h1 : Tendsto (fun x : E × ℝ => (c i x.2, x.1)) (𝓝 (p, u)) (𝓝 (c i u, p)) :=
      (((hc i).comp continuous_snd).prodMk continuous_fst).tendsto (p, u)
    filter_upwards [h1.eventually ((isClosed_diagonal.isOpen_compl).mem_nhds
      (show (c i u, p) ∈ (diagonal E)ᶜ from hup))] with x hx _ hxy
    exact (hx hxy).elim

/-- **Projecting to a bouquet along the Reeb field.**  Near a bouquet of Legendrian loops that leave
the common point in a disc tangent to the contact plane there is a smooth map to the manifold that
fixes the bouquet and the disc near its centre and kills the Reeb field on the bouquet. -/
theorem IsLegendrianBouquet.exists_projection {A : Ambient N} {κ : Type*} [Finite κ] [Nonempty κ]
    {c : κ → ℝ → Space N} {w : Space N} {X : ℂ → Space N} {a : κ × Bool → ℂ}
    (h : IsLegendrianBouquet A c w X a) :
    ∃ (V : Set (Space N)) (pr : Space N → Space N), IsOpen V ∧ (∀ i, c i '' Icc 0 1 ⊆ V) ∧
      ContDiffOn ℝ ∞ pr V ∧ MapsTo pr V A.carrier ∧ (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, pr (c i u) = c i u) ∧
      (∀ᶠ z in 𝓝 0, X z ∈ A.carrier → pr (X z) = X z) ∧
      ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, fderiv ℝ pr (c i u) (A.reeb (c i u)) = 0 := by
  have hG : IsCompact (⋃ i, c i '' Icc (0 : ℝ) 1) :=
    isCompact_iUnion fun i => isCompact_Icc.image (h.contDiff i).continuous
  have hGA : (⋃ i, c i '' Icc (0 : ℝ) 1) ⊆ A.carrier :=
    iUnion_subset fun i => image_subset_iff.2 fun u _ => h.mem_carrier i u
  obtain ⟨f, hf, hf0, hfp⟩ := exists_local_height A (X := X) (z₀ := 0)
    (by rw [h.disc_zero, ← h.apply_zero (Classical.arbitrary κ)]; exact h.mem_carrier _ _)
    h.contDiffAt h.injective_fderiv (by rw [h.disc_zero]; exact h.a_fderiv)
  rw [h.disc_zero] at hf hfp
  obtain ⟨V, pr, hV, hGV, hpr, hprA, hpr1, hprw, hpr2⟩ := exists_graph_projection A hG hGA
    (w := w) (W := {y | f y = 0}) (by
    intro p hp
    by_cases hpw : p = w
    · subst hpw
      refine ⟨f, hf, (eventually_of_bouquet (Q := fun y => f y = 0)
        (fun i => (h.contDiff i).continuous)
        fun i u hu hui => nhdsWithin_le_nhds ?_).mono fun y hy hyG => ?_, fun _ _ h => h, hfp⟩
      · have h2 : ∀ q : κ × Bool, ∀ᶠ t : ℝ in 𝓝 0, f (X (t * a q)) = 0 := fun q => by
          have h3 : Tendsto (fun t : ℝ => (t : ℂ) * a q) (𝓝 0) (𝓝 0) := by
            simpa using (Complex.continuous_ofReal.mul_const (a q)).tendsto 0
          exact h3.eventually hf0
        rcases h.eq_zero_or_one hu hui with rfl | rfl
        · filter_upwards [h2 (i, false), h.eq_ray i] with v hv hv'
          rwa [hv'.1]
        · have h3 : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 0) := by
            simpa using (continuous_sub_left (1 : ℝ)).tendsto 1
          filter_upwards [h3.eventually (h2 (i, true)), h3.eventually (h.eq_ray i)] with v hv hv'
          rwa [← hv'.2, sub_sub_cancel] at hv
      · obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hyG
        exact hy i u hu rfl
    · obtain ⟨i, u₀, hu₀, rfl⟩ := mem_iUnion.1 hp
      have hu₀' : u₀ ∈ Ioo (0 : ℝ) 1 := ⟨hu₀.1.lt_of_ne' fun h2 => hpw (h2 ▸ h.apply_zero i),
        hu₀.2.lt_of_ne fun h2 => hpw (h2 ▸ h.apply_one i)⟩
      obtain ⟨f, hf, hf0, hfp⟩ := exists_local_height A (X := c i) (z₀ := u₀) (h.mem_carrier i u₀)
        (Eventually.of_forall fun u => (h.contDiff i).contDiffAt) (h.injective_fderiv_apply i hu₀)
        fun v => by rw [h.fderiv_apply, map_smul, h.a_deriv i u₀ hu₀, smul_zero]
      refine ⟨f, hf, (eventually_of_bouquet (Q := fun y => f y = 0)
        (fun i => (h.contDiff i).continuous) fun k v hv hkv => nhdsWithin_le_nhds ?_).mono
          fun y hy hyG => ?_, fun h => (hpw h).elim, hfp⟩
      · obtain ⟨rfl, rfl⟩ := h.eq_of_eq i k u₀ hu₀' v hv hkv.symm
        exact hf0
      · obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hyG
        exact hy i u hu rfl)
  have hmem : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, c i u ∈ ⋃ i, c i '' Icc (0 : ℝ) 1 := fun i u hu =>
    mem_iUnion.2 ⟨i, u, hu, rfl⟩
  refine ⟨V, pr, hV, fun i => (subset_iUnion _ i).trans hGV, hpr, hprA,
    fun i u hu => hpr1 _ (hmem i u hu), ?_, fun i u hu => hpr2 _ (hmem i u hu)⟩
  have hX := h.contDiffAt.self_of_nhds.continuousAt.tendsto
  rw [h.disc_zero] at hX
  filter_upwards [hX.eventually hprw, hf0] with z h1 h2 using h1 h2

end FurtherProofs.ContactClass
