/-
Crossing potentials on a simply connected space over a surface, and their values along curves.
-/
import Canon.Lemmas.Goldman.Loops.LocalPotential
import Canon.Lemmas.Goldman.Loops.GenericSegment
import Canon.Lemmas.Covering.Continuation

/-!
# Crossing potentials

A local homeomorphism `q : E → S` from a simply connected space to an oriented surface has a
potential for the crossings with an immersed closed curve, for every weight; two potentials
differ by a constant off the curve, and along a curve with transversal crossings the difference
of the values at the ends is the sum of the jumps.  So that sum depends only on the two ends.

* `Goldman.IsPotentialOn.sub_eq_sum`: the sum of the jumps along a curve.
* `Goldman.IsPotentialOn.eventually_sub_eq`, `Goldman.IsPotentialOn.exists_forall_sub_eq`:
  uniqueness.
* `Goldman.exists_isPotentialOn_univ`: existence.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real
open Diagram (planeDet)

noncomputable section

namespace Goldman

/-- A function on an interval which is constant near every point outside a finite set and jumps
by `J τ` at the points `τ` of the set changes over the interval by the sum of the jumps. -/
theorem sub_eq_sum_of_jumps {V : Type*} [AddCommGroup V] (T : Finset ℝ) {f J : ℝ → V} {a b : ℝ}
    (hab : a ≤ b) (hT : ∀ τ ∈ T, τ ∈ Ioo a b)
    (hconst : ∀ τ ∈ Icc a b, τ ∉ T → ∀ᶠ x in 𝓝[Icc a b] τ, f x = f τ)
    (hjump : ∀ τ ∈ T, ∀ᶠ x in 𝓝[<] τ, ∀ᶠ y in 𝓝[>] τ, f y - f x = J τ) :
    f b - f a = ∑ τ ∈ T, J τ := by
  classical
  induction T using Finset.induction_on_max generalizing b with
  | empty =>
    have h : IsLocallyConstant fun x : Icc a b => f x := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      exact preimage_coe_mem_nhds_subtype.2 (hconst x x.2 (Finset.notMem_empty _))
    have hpre : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
    rw [Finset.sum_empty, sub_eq_zero]
    exact h.apply_eq_of_preconnectedSpace ⟨b, right_mem_Icc.2 hab⟩ ⟨a, left_mem_Icc.2 hab⟩
  | insert m T hlt ih =>
    obtain ⟨ham, hmb⟩ := hT m (Finset.mem_insert_self m T)
    have h1 : ∀ᶠ x in 𝓝[<] m, a < x ∧ ∀ τ ∈ T, τ < x :=
      (((eventually_gt_nhds ham).and ((Finset.eventually_all T).2 fun τ hτ =>
        eventually_gt_nhds (hlt τ hτ))).filter_mono nhdsWithin_le_nhds)
    obtain ⟨x, ⟨⟨hax, hTx⟩, hxy⟩, hxm⟩ :=
      ((h1.and (hjump m (Finset.mem_insert_self m T))).and self_mem_nhdsWithin).exists
    obtain ⟨y, ⟨hy, hyb⟩, hmy⟩ :=
      ((hxy.and ((eventually_lt_nhds hmb).filter_mono nhdsWithin_le_nhds)).and
        self_mem_nhdsWithin).exists
    have hxb : x ≤ b := (le_of_lt hxm).trans hmb.le
    have e1 : f x - f a = ∑ τ ∈ T, J τ := by
      refine ih hax.le (fun τ hτ => ⟨(hT τ (Finset.mem_insert_of_mem hτ)).1, hTx τ hτ⟩)
        (fun τ hτ hτT => ?_) fun τ hτ => hjump τ (Finset.mem_insert_of_mem hτ)
      refine (hconst τ ⟨hτ.1, hτ.2.trans hxb⟩ ?_).filter_mono
        (nhdsWithin_mono _ (Icc_subset_Icc le_rfl hxb))
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h => absurd (h ▸ hτ.2) (not_le.2 hxm), hτT⟩
    have e2 : f b - f y = 0 := by
      have h : IsLocallyConstant fun x : Icc y b => f x := by
        rw [IsLocallyConstant.iff_eventually_eq]
        rintro ⟨τ, hτy, hτb⟩
        have hsub : Icc y b ⊆ Icc a b := Icc_subset_Icc (ham.trans hmy).le le_rfl
        show {x : Icc y b | f x = f τ} ∈ 𝓝 (⟨τ, hτy, hτb⟩ : Icc y b)
        refine (preimage_coe_mem_nhds_subtype (t := {x | f x = f τ})).2
          ((hconst τ (hsub ⟨hτy, hτb⟩) ?_).filter_mono (nhdsWithin_mono _ hsub))
        rw [Finset.mem_insert, not_or]
        exact ⟨ne_of_gt (lt_of_lt_of_le hmy hτy),
          fun h => absurd (hlt τ h) (not_lt.2 (le_of_lt (lt_of_lt_of_le hmy hτy)))⟩
      have hpre : PreconnectedSpace (Icc y b) := Subtype.preconnectedSpace isPreconnected_Icc
      exact sub_eq_zero.2 (h.apply_eq_of_preconnectedSpace ⟨b, right_mem_Icc.2 hyb.le⟩
        ⟨y, left_mem_Icc.2 hyb.le⟩)
    rw [Finset.sum_insert fun h => lt_irrefl m (hlt m h), ← e1, ← hy, ← sub_add_sub_cancel (f b)
      (f y) (f a), e2, zero_add, sub_add_sub_cancel]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {E : Type*} [TopologicalSpace E] {V : Type*} [AddCommGroup V]
  {o : Manifold.Orientation (𝓡 2) S} {q : E → S} {β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯}
  {F F' : E → Circle → V} {U : Set E} {P P' : E → V}

/-- Pulling a potential back along a map over the surface. -/
theorem IsPotentialOn.comp {E' : Type*} [TopologicalSpace E'] {q' : E' → S}
    {F' : E' → Circle → V} (h : IsPotentialOn o q β F univ P) {T : E' → E} (hT : Continuous T)
    (hqT : ∀ z, q (T z) = q' z) (hF : ∀ z t, F (T z) t = F' z t) :
    IsPotentialOn o q' β F' univ (P ∘ T) where
  eventually_eq z _ hz :=
    hT.continuousAt.eventually (h.eventually_eq (T z) (mem_univ _) (by rwa [hqT]))
  jump g τ _ hgc hgR htr := by
    have e : q ∘ (T ∘ g) = q' ∘ g := funext fun s => hqT (g s)
    have htr' : IsTransverseAt q β (T ∘ g) τ := by
      refine ⟨e ▸ htr.1, fun t ht => ?_⟩
      rw [e]
      exact htr.2 t (by rwa [Function.comp_apply, hqT] at ht)
    have hj : crossingJump o q β F (T ∘ g) τ = crossingJump o q' β F' g τ := by
      unfold crossingJump
      rw [e, Function.comp_apply, hqT]
      exact finsum_congr fun t => finsum_congr fun _ => by rw [hF]
    rw [← hj]
    exact h.jump (T ∘ g) τ (mem_univ _) (hT.continuousAt.comp hgc)
      (by rwa [Function.comp_apply, hqT]) htr'

/-- The difference of two potentials of the same weight is a potential of the weight zero. -/
theorem IsPotentialOn.sub (h : IsPotentialOn o q β F U P) (h' : IsPotentialOn o q β F U P') :
    IsPotentialOn o q β (0 : E → Circle → V) U (P - P') where
  eventually_eq z hz hR := by
    filter_upwards [h.eventually_eq z hz hR, h'.eventually_eq z hz hR] with y h1 h2
    simp [h1, h2]
  jump g τ hg hgc hgR htr := by
    have h0 : crossingJump o q β (0 : E → Circle → V) g τ = 0 := by simp [crossingJump]
    filter_upwards [h.jump g τ hg hgc hgR htr, h'.jump g τ hg hgc hgR htr] with a ha ha'
    filter_upwards [ha, ha'] with b hb hb'
    rw [h0, Pi.sub_apply, Pi.sub_apply,
      show P (g b) - P' (g b) - (P (g a) - P' (g a)) =
        P (g b) - P (g a) - (P' (g b) - P' (g a)) by abel, hb, hb', sub_self]

variable [T2Space S]

/-- The parameters at which a curve with transversal crossings meets `β` are finitely many. -/
theorem finite_crossings (o : Manifold.Orientation (𝓡 2) S) (hβ : ∀ t, circleVelocity β t ≠ 0)
    (hq : Continuous q) {g : ℝ → E} {a b : ℝ} (hg : ContinuousOn g (Icc a b))
    (ha : q (g a) ∉ range β) (hb : q (g b) ∉ range β)
    (htr : ∀ τ ∈ Ioo a b, q (g τ) ∈ range β → IsTransverseAt q β g τ) :
    {τ ∈ Ioo a b | q (g τ) ∈ range β}.Finite := by
  have e : {τ ∈ Ioo a b | q (g τ) ∈ range β} = {τ ∈ Icc a b | q (g τ) ∈ range β} := by
    ext τ
    refine ⟨fun h => ⟨Ioo_subset_Icc_self h.1, h.2⟩, fun ⟨⟨h1, h2⟩, h3⟩ =>
      ⟨⟨lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_⟩, h3⟩⟩
    · rintro rfl; exact ha h3
    · rintro rfl; exact hb h3
  have hc : IsCompact {τ ∈ Icc a b | q (g τ) ∈ range β} :=
    isCompact_Icc.of_isClosed_subset ((hq.comp_continuousOn hg).preimage_isClosed_of_isClosed
      isClosed_Icc (isCompact_range β.contMDiff.continuous).isClosed) inter_subset_left
  rw [e]
  refine hc.finite ?_
  rw [isDiscrete_iff_nhdsNE]
  intro τ hτ
  rw [← e] at hτ ⊢
  obtain ⟨hg', hdet⟩ := htr τ hτ.1 hτ.2
  rw [inf_principal_eq_bot]
  filter_upwards [eventually_notMem_range o hβ hg' hdet] with x hx hxT
  exact hx hxT.2

/-- **The sum of the jumps.**  Along a curve in the domain of a potential with transversal
crossings and ends off `β` the potential changes by the sum of the jumps. -/
theorem IsPotentialOn.sub_eq_sum (hP : IsPotentialOn o q β F U P) (hβ : ∀ t, circleVelocity β t ≠ 0)
    (hq : Continuous q) {g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hU : ∀ τ ∈ Icc a b, g τ ∈ U) (ha : q (g a) ∉ range β) (hb : q (g b) ∉ range β)
    (htr : ∀ τ ∈ Ioo a b, q (g τ) ∈ range β → IsTransverseAt q β g τ) :
    P (g b) - P (g a) =
      ∑ᶠ τ ∈ {τ ∈ Ioo a b | q (g τ) ∈ range β}, crossingJump o q β F g τ := by
  have hfin := finite_crossings o hβ hq hg ha hb htr
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine sub_eq_sum_of_jumps (f := fun τ => P (g τ)) hfin.toFinset hab
    (fun τ hτ => (hfin.mem_toFinset.1 hτ).1) (fun τ hτ hτT => ?_) fun τ hτ => ?_
  · refine (hg τ hτ).eventually (hP.eventually_eq (g τ) (hU τ hτ) fun hR => hτT ?_)
    refine hfin.mem_toFinset.2 ⟨⟨lt_of_le_of_ne hτ.1 ?_, lt_of_le_of_ne hτ.2 ?_⟩, hR⟩
    · rintro rfl; exact ha hR
    · rintro rfl; exact hb hR
  · obtain ⟨hτI, hR⟩ := hfin.mem_toFinset.1 hτ
    exact hP.jump g τ (hU τ (Ioo_subset_Icc_self hτI))
      ((hg τ (Ioo_subset_Icc_self hτI)).continuousAt (Icc_mem_nhds hτI.1 hτI.2)) hR (htr τ hτI hR)

omit [T2Space S] in
/-- The points off `β` are dense. -/
theorem exists_mem_notMem_range (hq : IsLocalHomeomorph q) (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯)
    {N : Set E}
    (hN : IsOpen N) (hne : N.Nonempty) : ∃ y ∈ N, q y ∉ range β := by
  obtain ⟨x, hx⟩ := hne
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) (q x) with hφ
  set M := φ '' (q '' N ∩ φ.source) with hM
  have hMo : IsOpen M :=
    φ.isOpen_image_of_subset_source ((hq.isOpenMap N hN).inter φ.open_source) inter_subset_right
  obtain ⟨b, ⟨y, ⟨⟨z, hz, rfl⟩, hzs⟩, rfl⟩, hb⟩ := exists_notMem_image
    (Z := fun u => φ (β (Circle.exp u))) (O := {u | β (Circle.exp u) ∈ φ.source})
    (fun u hu => (hasDerivAt_chart_comp
      ((β.contMDiff.comp contMDiff_circleExp).mdifferentiableAt (by simp)) hu).differentiableAt)
    hMo ⟨φ (q x), q x, ⟨⟨x, hx, rfl⟩, mem_chart_source _ _⟩, rfl⟩
  refine ⟨z, hz, fun ⟨t, ht⟩ => hb ?_⟩
  obtain ⟨u, rfl⟩ := Circle.exp_surjective t
  exact ⟨u, by rwa [mem_ofPred_eq, ht], congrArg φ ht⟩

/-- **Uniqueness near a point.**  Two potentials of the same weight differ by a constant near each
point, at the points off `β`. -/
theorem IsPotentialOn.eventually_sub_eq (hP : IsPotentialOn o q β F U P)
    (hP' : IsPotentialOn o q β F U P') (hβ : ∀ t, circleVelocity β t ≠ 0) (hq : IsLocalHomeomorph q)
    (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∃ c : V, ∀ᶠ y in 𝓝 x, q y ∉ range β → P y - P' y = c := by
  have hd := hP.sub hP'
  obtain ⟨e, hxe, he⟩ := hq x
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) (q x) with hφ
  set M := φ.target ∩ φ.symm ⁻¹' (e.target ∩ e.symm ⁻¹' U) with hM
  have hMo : IsOpen M := φ.isOpen_inter_preimage_symm (e.isOpen_inter_preimage_symm hU)
  have hexq : e x = q x := congrFun he.symm x
  have hxM : φ (q x) ∈ M := by
    refine ⟨φ.map_source (mem_chart_source _ _), ?_⟩
    rw [mem_preimage, φ.left_inv (mem_chart_source _ _), ← hexq]
    exact ⟨e.map_source hxe, by rw [mem_preimage, e.left_inv hxe]; exact hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hMo _ hxM
  set B := Metric.ball (φ (q x)) r with hB
  set G : EuclideanSpace ℝ (Fin 2) → E := fun p => e.symm (φ.symm p) with hG
  have hGc : ContinuousOn G B := e.continuousOn_symm.comp
    (φ.continuousOn_symm.mono fun p hp => (hball hp).1) fun p hp => (hball hp).2.1
  have hqG : ∀ p ∈ B, q (G p) = φ.symm p := fun p hp => by
    exact (congrFun he _).trans (e.right_inv (hball hp).2.1)
  have hGU : ∀ p ∈ B, G p ∈ U := fun p hp => (hball hp).2.2
  set Z : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => φ (β (Circle.exp u)) with hZ
  set O : Set ℝ := {u | β (Circle.exp u) ∈ φ.source} with hO
  have hZd : ∀ u ∈ O, HasDerivAt Z (tangentCoordChange (𝓡 2) (β (Circle.exp u)) (q x)
      (β (Circle.exp u)) (circleVelocity β (Circle.exp u))) u := fun u hu => by
    have h := hasDerivAt_chart_comp (g := fun σ => β (1 * Circle.exp σ)) (τ := u) (p := q x)
      ((β.contMDiff.comp (contMDiff_const.mul contMDiff_circleExp)).mdifferentiableAt (by simp))
      (by simpa [hO] using hu)
    rw [pathVelocity_mul_circleExp] at h
    simp only [one_mul] at h
    exact h
  -- the values at two points off `β` agree
  have key : ∀ a ∈ B, ∀ b₀ ∈ B, φ.symm a ∉ range β → φ.symm b₀ ∉ range β →
      (P - P') (G a) = (P - P') (G b₀) := by
    intro a ha b₀ hb₀ haR hb₀R
    have hN : {b | b ∈ B ∧ φ.symm b ∉ range β ∧ (P - P') (G b) = (P - P') (G b₀)} ∈ 𝓝 b₀ := by
      have hBn : B ∈ 𝓝 b₀ := Metric.isOpen_ball.mem_nhds hb₀
      have h1 : ∀ᶠ b in 𝓝 b₀, (P - P') (G b) = (P - P') (G b₀) :=
        (hGc.continuousAt hBn).eventually
          (hd.eventually_eq (G b₀) (hGU _ hb₀) (by rwa [hqG _ hb₀]))
      have h2 : ∀ᶠ b in 𝓝 b₀, φ.symm b ∉ range β :=
        (φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds (hball hb₀).1)).eventually
          ((isCompact_range β.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hb₀R)
      exact inter_mem hBn (inter_mem h2 h1)
    obtain ⟨b, hbN, hseg⟩ := exists_transversal_segment (fun u hu => (hZd u hu).differentiableAt) a
      isOpen_interior ⟨b₀, mem_interior_iff_mem_nhds.2 hN⟩
    obtain ⟨hbB, hbR, hbd⟩ := interior_subset hbN
    set ℓ : ℝ → EuclideanSpace ℝ (Fin 2) := fun σ => a + σ • (b - a) with hℓ
    have hℓB : ∀ σ ∈ Icc (0 : ℝ) 1, ℓ σ ∈ B := fun σ hσ =>
      (convex_ball _ _).add_smul_sub_mem ha hbB hσ
    have hℓc : Continuous ℓ := by fun_prop
    have h0 : ℓ 0 = a := by simp [hℓ]
    have h1 : ℓ 1 = b := by simp [hℓ]
    have hsum := hd.sub_eq_sum hβ hq.continuous zero_le_one
      (hGc.comp hℓc.continuousOn hℓB) (fun σ hσ => hGU _ (hℓB σ hσ))
      (by rw [Function.comp_apply, h0, hqG a ha]; exact haR)
      (by rw [Function.comp_apply, h1, hqG b hbB]; exact hbR) (by
        intro σ hσ hR
        have hσI := Ioo_subset_Icc_self hσ
        have hev : q ∘ (G ∘ ℓ) =ᶠ[𝓝 σ] φ.symm ∘ ℓ := by
          filter_upwards [hℓc.continuousAt.preimage_mem_nhds
            (Metric.isOpen_ball.mem_nhds (hℓB σ hσI))] with s hs
          exact hqG _ hs
        have hsm : MDifferentiableAt 𝓘(ℝ) (𝓡 2) (φ.symm ∘ ℓ) σ := by
          refine MDifferentiableAt.comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) σ ?_ ?_
          · exact ((contMDiffOn_chart_symm (n := ∞) _ (hball (hℓB σ hσI)).1).contMDiffAt
              (φ.open_target.mem_nhds (hball (hℓB σ hσI)).1)).mdifferentiableAt (by simp)
          · exact mdifferentiableAt_iff_differentiableAt.2 (by fun_prop)
        refine ⟨hsm.congr_of_eventuallyEq hev, fun t ht hdet => ?_⟩
        rw [pathVelocity_congr hev] at hdet
        rw [Function.comp_apply, hqG _ (hℓB σ hσI)] at ht
        obtain ⟨u, rfl⟩ := Circle.exp_surjective t
        have hu : u ∈ O := by rw [hO, mem_ofPred_eq, ht]; exact φ.map_target (hball (hℓB σ hσI)).1
        have hZu : Z u = a + σ • (b - a) := by
          rw [hZ]
          simp only [ht]
          exact φ.right_inv (hball (hℓB σ hσI)).1
        refine hseg u hu σ hσ.1.ne' hZu ?_
        have hpre : ∀ᶠ s in 𝓝 σ, ℓ s = φ (φ.symm (ℓ s)) := by
          filter_upwards [hℓc.continuousAt.preimage_mem_nhds
            (Metric.isOpen_ball.mem_nhds (hℓB σ hσI))] with s hs
          exact (φ.right_inv (hball hs).1).symm
        have hv : HasDerivAt ℓ (b - a) σ := by
          simpa [hℓ] using ((hasDerivAt_id σ).smul_const (b - a)).const_add a
        have hv' := hasDerivAt_chart_comp (p := q x) hsm (φ.map_target (hball (hℓB σ hσI)).1)
        have hvv : tangentCoordChange (𝓡 2) (φ.symm (ℓ σ)) (q x) (φ.symm (ℓ σ))
            (pathVelocity (𝓡 2) (φ.symm ∘ ℓ) σ) = b - a :=
          (hv'.congr_of_eventuallyEq hpre).unique hv
        rw [← hvv, (hZd u hu).deriv, show β (Circle.exp u) = φ.symm (ℓ σ) from ht, planeDet_map,
          hdet, mul_zero])
    simp only [crossingJump, Pi.zero_apply, smul_zero, finsum_zero, Function.comp_apply, h0, h1]
      at hsum
    rw [← hbd]
    exact (sub_eq_zero.1 hsum).symm
  -- every point near `x` is in the sheet
  set W := e.source ∩ e ⁻¹' (φ.source ∩ φ ⁻¹' B) with hW
  have hWo : IsOpen W := e.isOpen_inter_preimage (φ.isOpen_inter_preimage Metric.isOpen_ball)
  have hxW : x ∈ W := ⟨hxe, by
    rw [mem_preimage, hexq]; exact ⟨mem_chart_source _ _, Metric.mem_ball_self hr⟩⟩
  obtain ⟨y₀, hy₀W, hy₀⟩ := exists_mem_notMem_range hq β hWo ⟨x, hxW⟩
  refine ⟨P y₀ - P' y₀, ?_⟩
  filter_upwards [hWo.mem_nhds hxW] with y hy hyR
  have hsheet : ∀ z ∈ W, G (φ (q z)) = z ∧ φ.symm (φ (q z)) = q z ∧ φ (q z) ∈ B := fun z hz => by
    have hez : e z = q z := congrFun he.symm z
    obtain ⟨hzs, hzB⟩ := hz.2
    rw [hez] at hzs
    rw [mem_preimage, hez] at hzB
    refine ⟨?_, φ.left_inv hzs, hzB⟩
    simp only [hG, φ.left_inv hzs]
    rw [← hez, e.left_inv hz.1]
  obtain ⟨e1, e2, e3⟩ := hsheet y hy
  obtain ⟨f1, f2, f3⟩ := hsheet y₀ hy₀W
  have := key _ e3 _ f3 (by rwa [e2]) (by rwa [f2])
  rwa [e1, f1] at this

/-- **Uniqueness.**  On a preconnected space two potentials of the same weight differ by a
constant at the points off `β`. -/
theorem IsPotentialOn.exists_forall_sub_eq [PreconnectedSpace E]
    (hP : IsPotentialOn o q β F univ P) (hP' : IsPotentialOn o q β F univ P')
    (hβ : ∀ t, circleVelocity β t ≠ 0) (hq : IsLocalHomeomorph q) :
    ∃ c : V, ∀ y, q y ∉ range β → P y - P' y = c := by
  rcases isEmpty_or_nonempty E with hE | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun y => isEmptyElim y⟩
  choose c hc using fun x => hP.eventually_sub_eq hP' hβ hq isOpen_univ (mem_univ x)
  have hloc : IsLocallyConstant c := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [eventually_eventually_nhds.2 (hc x)] with y hy
    obtain ⟨N, hN, hNo, hyN⟩ := eventually_nhds_iff.1 (hy.and (hc y))
    obtain ⟨z, hzN, hz⟩ := exists_mem_notMem_range hq β hNo ⟨y, hyN⟩
    rw [← (hN z hzN).1 hz, (hN z hzN).2 hz]
  refine ⟨c x₀, fun y hy => ?_⟩
  rw [(hc y).self_of_nhds hy, hloc.apply_eq_of_preconnectedSpace y x₀]

/-- **Existence.**  Over a simply connected space every weight has a potential. -/
theorem exists_isPotentialOn_univ [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (o : Manifold.Orientation (𝓡 2) S) (hβ : ∀ t, circleVelocity β t ≠ 0)
    (hq : IsLocalHomeomorph q) (hF : IsWeight q β F) :
    ∃ P : E → V, IsPotentialOn o q β F univ P := by
  classical
  choose U h hU hxU hh using exists_isPotentialOn_nhds o hβ hq.continuous hF
  let _ : SMul (Multiplicative V) (Option V) := ⟨fun g v => v.map (g.toAdd + ·)⟩
  let _ : MulAction (Multiplicative V) (Option V) :=
    { one_smul := fun v => match v with
        | none => rfl
        | some v => congrArg some (zero_add v)
      mul_smul := fun g g' v => match v with
        | none => rfl
        | some v => congrArg some (add_assoc g.toAdd g'.toAdd v) }
  have hsmul : ∀ (g : Multiplicative V) (v : V), g • some v = some (g.toAdd + v) := fun _ _ => rfl
  let f : E → E → Option V := fun i y => if q y ∈ range β then none else some (h i y)
  obtain ⟨dev, hdev⟩ := exists_forall_eventually_eq_smul (G := Multiplicative V) (f := f)
    hU (fun x => ⟨x, hxU x⟩)
    (fun i j x hx => by
      obtain ⟨c, hc⟩ := ((hh j).mono inter_subset_right).eventually_sub_eq
        ((hh i).mono inter_subset_left) hβ hq ((hU i).inter (hU j)) hx
      refine ⟨Multiplicative.ofAdd c, ?_⟩
      filter_upwards [hc] with y hy
      by_cases hR : q y ∈ range β
      · simp only [f, if_pos hR]; rfl
      · simp only [f, if_neg hR, hsmul, toAdd_ofAdd]
        rw [← hy hR, sub_add_cancel])
    (fun i x hx g hg => by
      obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 hg
      obtain ⟨y, hyN, hy⟩ := exists_mem_notMem_range hq β hNo ⟨x, hxN⟩
      have := hN y hyN
      simp only [f, if_neg hy, hsmul, Option.some.injEq, add_eq_right] at this
      exact this)
  refine ⟨fun y => (dev y).getD 0, ⟨fun z _ hz => ?_, fun g τ _ hgc hgR htr => ?_⟩⟩
  · obtain ⟨k, hk⟩ := hdev z z (hxU z)
    have hoff : ∀ᶠ y in 𝓝 z, q y ∉ range β := hq.continuous.continuousAt.eventually
      ((isCompact_range β.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hz)
    filter_upwards [hk, hoff, (hh z).eventually_eq z (hxU z) hz] with y hy hyR hhy
    simp only [hy, hk.self_of_nhds, f, if_neg hyR, if_neg hz, hsmul, hhy]
  · obtain ⟨k, hk⟩ := hdev (g τ) (g τ) (hxU _)
    have hk' : ∀ᶠ s in 𝓝 τ, q (g s) ∉ range β →
        (dev (g s)).getD 0 = k.toAdd + h (g τ) (g s) := by
      filter_upwards [hgc.eventually hk] with s hs hsR
      simp only [hs, f, if_neg hsR, hsmul, Option.getD_some]
    have hoff := eventually_notMem_range o hβ htr.1 htr.2
    filter_upwards [(hh (g τ)).jump g τ (hxU _) hgc hgR htr,
      hk'.filter_mono nhdsWithin_le_nhds,
      hoff.filter_mono (nhdsWithin_mono _ fun a ha => ne_of_lt ha)] with a ha hka haR
    filter_upwards [ha, hk'.filter_mono nhdsWithin_le_nhds,
      hoff.filter_mono (nhdsWithin_mono _ fun b hb => ne_of_gt hb)] with b hb hkb hbR
    rw [hka haR, hkb hbR, add_sub_add_left_eq_sub]
    exact hb

end Goldman

end
