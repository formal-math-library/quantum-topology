/-
Frames of slides moved into general position against fixed circles.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.DiffeotopyOrientation
import Canon.Lemmas.FloerApplications.Signs.Slide.Squeeze
import Canon.Lemmas.FloerApplications.Signs.Slide.SlideFarData
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCore
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.HS.SlideBaseExists
import Canon.Lemmas.FloerAnalysis.ISO.AmbientTransfer
import Canon.Lemmas.Sutured.DiagramOfField.TransverseOff

/-!
# Frames against fixed circles

A frame of a slide that avoids a closed set `K` is carried to one by every isotopy of the surface
that fixes `K`.  So it can be moved, fixing `K`, until the arc between the old and the kept circle
and the corners of the thin family miss given circles and the circles before the slide cross them:
the corners are dragged, the arc is squeezed off, and the bands about the cores are pushed by a
short time to a height of transverse translates.

## Main definitions

* `FarFloer.Signs.SlideFrame.map`: the frame carried by an isotopy.

## Main results

* `FloerTheory.BorderedUniqueness.Glue.exists_ambientIsotopy_mapsTo`: finitely many points dragged
  into an open set.
* `FloerTheory.BorderedUniqueness.Glue.exists_ambientIsotopy_transverse_short`: circles made
  transverse in an arbitrarily short time.
* `FloerTheory.BorderedUniqueness.Glue.exists_frame_position`: the frame in general position.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter Function MeasureTheory HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.Isotopy (AmbientIsotopy IsBandFamily exists_cutFamily_of_circles
  union_eq_circleSet)
open FarFloer.Signs (SlideFrame thinCorners cornerAngles)

noncomputable section

namespace FarFloer.Signs.SlideFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {K : Set S}

/-- The frame carried by an isotopy that fixes the avoided set. -/
def map (B : SlideFrame S d K) (A : AmbientIsotopy 𝓘(ℝ, ℂ) K) : SlideFrame S d K where
  kept := B.kept
  slid := B.slid
  kept_ne := B.kept_ne
  shape := B.shape
  δ := B.δ
  small := B.small
  chart := A.map 1 ∘ B.chart
  domain := B.domain
  window := B.window
  isDisc := ⟨B.isDisc.isOpen, (A.map 1).contMDiff.comp_contMDiffOn B.isDisc.contMDiffOn,
    (A.map 1).injective.comp_injOn B.isDisc.injOn, fun z hz =>
      BP.det_mfderiv_comp_pos
        ((B.isDisc.contMDiffOn.contMDiffAt (B.isDisc.isOpen.mem_nhds hz)).mdifferentiableAt
          (by simp))
        ((A.map 1).mdifferentiable (by simp) _) (B.isDisc.det_pos z hz)
        (isOrientationPreservingOn_of_diffeotopy A.map A.contMDiff_map A.map_zero 1 _
          (mem_univ _))⟩
  isOpen_window := B.isOpen_window
  window_subset := B.window_subset
  enlarge_subset := B.enlarge_subset
  disjoint_avoid := by
    rw [image_comp, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hK
    exact disjoint_left.1 B.disjoint_avoid hx
      ((A.map 1).injective (A.map_eq_self 1 _ hK) ▸ hK)
  shell l := A.map 1 ∘ B.shell l
  isBandFamily_shell :=
    { isBand := fun l =>
        ⟨(A.map 1).contMDiff.comp (B.isBandFamily_shell.isBand l).contMDiff,
          fun s t => congrArg (A.map 1) ((B.isBandFamily_shell.isBand l).periodic s t),
          fun p hp => ((B.isBandFamily_shell.isBand l).isLocalDiffeomorphAt p hp).comp _ _
            ((A.map 1).isLocalDiffeomorph _),
          fun p q hp hq h => (B.isBandFamily_shell.isBand l).injective p q hp hq
            ((A.map 1).injective h)⟩
      eq_of_apply_eq := fun i j p q hp hq h =>
        B.isBandFamily_shell.eq_of_apply_eq i j p q hp hq ((A.map 1).injective h)
      notMem := fun i p hp h => B.isBandFamily_shell.notMem i p hp
        ((A.map 1).injective (A.map_eq_self 1 _ h) ▸ h) }
  shell_kept := congrArg (A.map 1 ∘ ·) B.shell_kept
  shell_slid := congrArg (A.map 1 ∘ ·) B.shell_slid
  shell_window l h1 h2 p hp := by
    rintro ⟨z, hz, e⟩
    exact B.shell_window l h1 h2 p hp ⟨z, hz, (A.map 1).injective e⟩
  coreCurve l := A.map 1 ∘ B.coreCurve l
  isSmoothEmbedding_coreCurve l :=
    haveI : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
    (B.isSmoothEmbedding_coreCurve l).diffeomorph_comp (A.map 1)
  range_coreCurve l := by
    rw [range_comp, B.range_coreCurve, ← range_comp]
    rfl

/-- The corners are carried along. -/
theorem thinCorners_map [CompactSpace S] (B : SlideFrame S d K)
    (A : AmbientIsotopy 𝓘(ℝ, ℂ) K) : thinCorners (B.map A) = A.map 1 '' thinCorners B := by
  simp only [thinCorners, image_iUnion, image_image]
  rfl

/-- The corners are off the avoided set and off the arc of the slide. -/
theorem disjoint_thinCorners [CompactSpace S] (B : SlideFrame S d K) :
    Disjoint (thinCorners B)
      (K ∪ B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) := by
  refine disjoint_left.2 fun x hx h => ?_
  obtain ⟨l, θ, hθ, rfl⟩ := mem_iUnion.1 hx
  rcases h with h | ⟨z, hz, e⟩
  · exact B.isBandFamily_shell.notMem l (θ, 0) (by simp) h
  have hzw := segment_subset_window B hz
  by_cases hs : l = B.slid
  · simp [cornerAngles, hs] at hθ
  by_cases hk : l = B.kept
  swap
  · exact B.shell_window l hk hs (θ, 0) (by simp) ⟨z, hzw, e⟩
  subst hk
  simp only [cornerAngles, if_neg B.kept_ne, ↓reduceIte] at hθ
  set R := (B.shape.keptRight - B.shape.keptLeft) / 2
  set k := (B.shape.keptLeft + B.shape.keptRight) / 2
  have hR : 0 < R := by have := B.shape.kept_lt; positivity
  have hw : roundPoint k R B.δ (θ, heightClamp 0) ∈ B.window := by
    obtain ⟨a, b⟩ := abs_le.1 (abs_roundRadius_sub_le hR B.δ_pos (abs_heightClamp_le 0))
    obtain ⟨-, s1, s2, s3, s4, s5⟩ := B.small
    have := B.δ_pos
    refine roundPoint_mem (B.range_roundCurve_subset_window ?_ ?_ ?_)
    · simp only [R] at a b ⊢; linarith
    · refine Or.inl (Or.inr ⟨?_, ?_⟩) <;> simp only [k, R] at a b ⊢ <;> linarith
    · refine Or.inr ⟨?_, ?_⟩ <;> simp only [k, R] at a b ⊢ <;> linarith
  rw [B.shell_kept] at e
  simp only [roundBand] at e
  obtain rfl := B.isDisc.injOn (B.window_subset hzw) (B.window_subset hw) e
  have him := ((mem_segment_iff B).1 hz).2
  simp [roundPoint, Complex.exp_im, (roundRadius_pos (δ := B.δ) hR _).ne'] at him
  rcases hθ with rfl | rfl <;> simp at him

end FarFloer.Signs.SlideFrame

namespace FloerTheory.BorderedUniqueness.Glue

/-- **Points dragged into an open set.**  When it meets every component of the open set `W` less
finitely many points, an isotopy fixing the outside of `W` carries given points of `W` into it. -/
theorem exists_ambientIsotopy_mapsTo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {W O : Set M} (hW : IsOpen W) {T : Set M} (hT : T.Finite)
    (hTW : T ⊆ W)
    (hO : ∀ F : Set M, F.Finite → ∀ x ∈ W \ F, (O ∩ connectedComponentIn (W \ F) x).Nonempty) :
    ∃ A : AmbientIsotopy 𝓘(ℝ, E) Wᶜ, A.map 1 '' T ⊆ O := by
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨.refl, by simp⟩
  | @insert x T hxT hT ih =>
    obtain ⟨A, hA⟩ := ih ((subset_insert _ _).trans hTW)
    set F := A.map 1 '' T
    have hx : A.map 1 x ∈ W \ F := by
      refine ⟨by_contra fun h => h ?_, fun ⟨y, hy, e⟩ => hxT ((A.map 1).injective e ▸ hy)⟩
      have e : A.map 1 x = x := (A.map 1).injective (A.map_eq_self 1 _ h)
      rw [e]
      exact hTW (mem_insert x T)
    obtain ⟨y, hyO, hyC⟩ := hO F (hT.image _) _ hx
    set C := connectedComponentIn (W \ F) (A.map 1 x)
    have hCo : IsOpen C := (hW.sdiff (hT.image _).isClosed).connectedComponentIn
    have hj : JoinedIn C (A.map 1 x) y :=
      (hCo.isConnected_iff_isPathConnected.1
        ⟨⟨_, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩).joinedIn _
          (mem_connectedComponentIn hx) _ hyC
    obtain ⟨Δ⟩ := Isotopy.exists_drag (I := 𝓘(ℝ, E)) hCo hj.somePath hj.somePath_mem
    let D : AmbientIsotopy 𝓘(ℝ, E) Wᶜ :=
      { map := Δ.map
        contMDiff_map := Δ.contMDiff_map
        contMDiff_symm := Δ.contMDiff_symm
        map_zero := Δ.map_zero
        map_eq_self := fun t z hz =>
          Δ.map_of_notMem t z fun h => hz (connectedComponentIn_subset _ _ h).1 }
    obtain ⟨B, hB⟩ := A.exists_trans subset_rfl D
    refine ⟨B, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [(hB z).1]
    rcases hz with rfl | hz
    · rwa [show D.map 1 (A.map 1 z) = y from Δ.map_one]
    · rw [show D.map 1 (A.map 1 z) = A.map 1 z from Δ.map_of_notMem 1 _ fun h =>
        (connectedComponentIn_subset _ _ h).2 (mem_image_of_mem _ hz)]
      exact hA (mem_image_of_mem _ hz)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {K : Set S}

/-- **Transverse in a short time.**  An isotopy fixing `K` makes disjoint circles off `K`
transverse to given ones at arbitrarily small times. -/
theorem exists_ambientIsotopy_transverse_short (hK : IsClosed K) {c : Fin d → Circle → S}
    (hc : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k))
    (hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hcK : ∀ k, Disjoint (range (c k)) K) {ι : Type*} [Finite ι] {b : ι → Circle → S}
    (hb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j)) :
    ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) K, ∀ ε > (0 : ℝ), ∃ τ ∈ Icc (0 : ℝ) ε, ∀ k j s t,
      b j s = A.map τ (c k t) → (conj (velocity (b j) s) * velocity (A.map τ ∘ c k) t).im ≠ 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hfam := Diag.isCurveFamily_of_isSmoothEmbedding hc hcd
  set γ : Fin d → ℝ → S := fun k θ => c k (Circle.exp θ) with hγ
  have hrange : ∀ k, range (γ k) = range (c k) := fun k =>
    Circle.exp_surjective.range_comp (c k)
  obtain ⟨G, hG, hG0, hGK, hGsame⟩ := Isotopy.exists_isBand (γ := γ)
    (fun k => (hc k).contMDiff.comp contMDiff_circleExp)
    (fun k θ => by simp only [hγ, Circle.periodic_exp θ])
    (fun k s => by
      rw [RegionIndex.curveVelocity_comp_exp (hfam.contMDiff k)]
      exact hfam.velocity_ne_zero k _)
    (fun k s t h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hfam.injective k h)
      exact ⟨m, by linarith⟩)
    (fun i j hij => by
      show Disjoint (range (γ i)) (range (γ j))
      rw [hrange, hrange]
      exact hcd hij)
    hK (fun k => by rw [hrange]; exact hcK k)
  set χ : ℝ → ℝ := fun y => Real.smoothTransition (2 - 16 * y ^ 2)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  obtain ⟨Φ, hΦ⟩ := Sutured.exists_bandPush hG hGsame (f := fun _ q => 1 / 8 * χ q.2)
    (fun _ => contDiff_const.mul (hχ.comp contDiff_snd)) (fun _ _ _ => rfl)
    (r := 1 / 2) (by norm_num) fun _ q hq => by
      have hq2 : 1 / 4 ≤ q.2 ^ 2 := by
        rw [← sq_abs]; nlinarith
      simp [χ, Real.smoothTransition.zero_of_nonpos (show 2 - 16 * q.2 ^ 2 ≤ 0 by linarith)]
  have hfix : K ⊆ (⋃ i, G i '' ((Icc 0 (2 * π) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∩
      closure {q : ℝ × ℝ | 1 / 8 * χ q.2 ≠ 0}))ᶜ := fun x hxK hx => by
    obtain ⟨i, p, ⟨⟨-, hp⟩, -⟩, rfl⟩ := mem_iUnion.1 hx
    exact hGK i p ((abs_le.2 hp).trans_lt (by norm_num)) hxK
  refine ⟨Φ.restrict hfix, fun ε hε => ?_⟩
  -- a short time to a height of transverse translates
  have hae := eventually_all.2 fun k => eventually_all.2 fun j =>
    (hG k).ae_transverse_graph_add (g := fun _ => (0 : ℝ)) contDiff_const (fun _ => rfl)
      ((hb j).contMDiff.comp contMDiff_circleExp)
  have hm : 0 < min ε 1 / 8 := by positivity
  obtain ⟨h, hh, hgood⟩ : (Ioo (0 : ℝ) (min ε 1 / 8) ∩ {h : ℝ | ∀ k j, ∀ t θ, |(0 : ℝ) + h| < 1 →
      (b j ∘ Circle.exp) t = G k (θ, 0 + h) →
        signedArea (curveVelocity (b j ∘ Circle.exp) t)
          (curveVelocity (fun u => G k (u, 0 + h)) θ) ≠ 0}).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) ?_
    erw [measure_inter_conull (ae_iff.1 hae)]
    simp [Real.volume_Ioo, hm]
  have hh1 : h < 1 / 8 := hh.2.trans_le (by have := min_le_right ε 1; linarith)
  refine ⟨8 * h, ⟨by linarith [hh.1], by linarith [hh.2, min_le_left ε 1]⟩, fun k j s t hst => ?_⟩
  set e := Φ.map (8 * h)
  change b j s = e (c k t) at hst
  change (conj (velocity (b j) s) * velocity (⇑e ∘ c k) t).im ≠ 0
  have habs : |h| < 1 := abs_lt.2 ⟨by linarith [hh.1], by linarith⟩
  have hmove : ∀ θ, e (c k (Circle.exp θ)) = G k (θ, h) := fun θ => by
    rw [← show G k (θ, 0) = c k (Circle.exp θ) from hG0 k θ,
      hΦ k θ 0 (1 / 8) (fun u hu => ?_) _ ⟨by linarith [hh.1], by linarith⟩]
    · ring_nf
    · have hu2 : (0 + u * (1 / 8)) ^ 2 ≤ 1 / 16 := by nlinarith [hu.1, hu.2]
      refine ⟨abs_lt_of_sq_lt_sq (by linarith) zero_le_one, ?_⟩
      simp only [χ, Real.smoothTransition.one_of_one_le
        (show 1 ≤ 2 - 16 * (0 + u * (1 / 8)) ^ 2 by linarith), mul_one]
  have hemb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (⇑e ∘ c k) :=
    (hc k).diffeomorph_comp e
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
  obtain ⟨τ, rfl⟩ := Circle.exp_surjective s
  have h1 := hgood k j τ θ (by rwa [zero_add]) (by
    rw [zero_add, comp_apply, hst]; exact hmove θ)
  rw [← RegionIndex.curveVelocity_comp_exp
      (((hb j).contMDiff.comp contMDiff_circleExp).of_le (by simp)) τ,
    ← RegionIndex.curveVelocity_comp_exp
      ((hemb.contMDiff.comp contMDiff_circleExp).of_le (by simp)) θ]
  rw [show (fun u => (⇑e ∘ c k) (Circle.exp u)) = fun u => G k (u, h) from funext hmove]
  simpa [signedArea, Complex.mul_im, sub_eq_add_neg, add_comm, comp_def] using h1

/-- **A frame in general position.**  Moved by an isotopy that fixes the avoided set, the arc and
the corners miss given circles and the circles before the slide cross them. -/
theorem exists_frame_position (B : SlideFrame S d K) (hK : IsClosed K) {m : ℕ}
    {b : Fin m → Circle → S} (hb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j))
    (hbd : Pairwise fun i j => Disjoint (range (b i)) (range (b j))) :
    ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) K,
      Disjoint ((B.map A).chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft)
        (circleSet b) ∧
      Disjoint (thinCorners (B.map A)) (circleSet b) ∧
      ∀ j l s t, b j s = (B.map A).coreCurve l t →
        (conj (velocity (b j) s) * velocity ((B.map A).coreCurve l) t).im ≠ 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles hb hbd
  have hFu : F.union = circleSet b := union_eq_circleSet (congrArg range (funext hF))
  have hbc : IsClosed (circleSet b) := hFu ▸ F.isClosed_union
  have hbdense : Dense (circleSet b)ᶜ := hFu ▸ F.dense_compl_union
  -- the corners are dragged off the circles
  obtain ⟨A₁, hA₁⟩ := exists_ambientIsotopy_mapsTo (E := ℂ) (O := (circleSet b)ᶜ) hK.isOpen_compl
    FarFloer.Signs.finite_thinCorners
    (fun x hx h => disjoint_left.1 B.disjoint_thinCorners hx (Or.inl h))
    fun F' hF' x hx => by
      rw [inter_comm]
      exact hbdense.inter_open_nonempty _
        (hK.isOpen_compl.sdiff hF'.isClosed).connectedComponentIn
        ⟨x, mem_connectedComponentIn hx⟩
  set A₁' : AmbientIsotopy 𝓘(ℝ, ℂ) K := A₁.restrict (compl_compl K).ge
  set B₁ := B.map A₁'
  -- the arc is squeezed off them
  have hseg : segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ B.window :=
    FarFloer.Signs.segment_subset_window B
  obtain ⟨N, hN, hsegN, hNwin, hNK⟩ := FarFloer.Signs.exists_isOpen_segment B₁.isDisc
    B₁.isOpen_window B₁.isOpen_window hseg hseg B₁.window_subset B₁.disjoint_avoid
    FarFloer.Signs.finite_thinCorners.isClosed
    ((B₁.disjoint_thinCorners).mono_right subset_union_right)
  obtain ⟨U, W, Φ, -, hsegU, -, -, hWN, hdis⟩ :=
    FarFloer.Signs.exists_ambientIsotopy_off_segment B₁.isDisc hN hsegN
      ((hNwin.trans inter_subset_left).trans B₁.window_subset) hbc hbdense
  have hfix : K ∪ thinCorners B₁ ⊆ (B₁.chart '' W)ᶜ := fun x hx hxW =>
    disjoint_left.1 hNK (image_mono hWN hxW) hx
  obtain ⟨A₂, hA₂⟩ := A₁'.exists_trans subset_union_left (Φ.inv.restrict hfix)
  have hA₂' : ∀ z, A₂.map 1 z = (Φ.map 1).symm (A₁.map 1 z) := fun z => (hA₂ z).1
  set B₂ := B.map A₂
  set seg₂ := B₂.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft
  have hseg₂ : Disjoint seg₂ (circleSet b) := disjoint_left.2 fun x hx hxb => by
    obtain ⟨z, hz, rfl⟩ := hx
    refine disjoint_left.1 hdis (mem_image_of_mem _ (subset_closure (hsegU hz))) ⟨_, hxb, ?_⟩
    show Φ.map 1 (A₂.map 1 (B.chart z)) = _
    rw [hA₂']
    exact (Φ.map 1).apply_symm_apply _
  have hcor₂ : Disjoint (thinCorners B₂) (circleSet b) := by
    rw [SlideFrame.thinCorners_map, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩
    have hx₁ : A₁.map 1 x ∈ thinCorners B₁ := by
      rw [SlideFrame.thinCorners_map]
      exact mem_image_of_mem _ hx
    rw [hA₂', show (Φ.map 1).symm (A₁.map 1 x) = A₁.map 1 x from
      Φ.inv.map_eq_self 1 _ (hfix (Or.inr hx₁))]
    exact hA₁ (mem_image_of_mem _ hx)
  -- a short push to transversality keeps both off
  have hcd : Pairwise fun i j => Disjoint (range (B₂.coreCurve i)) (range (B₂.coreCurve j)) :=
    fun i j hij => by
      simp only [B₂.range_coreCurve, disjoint_left]
      rintro _ ⟨θ, rfl⟩ ⟨θ', h⟩
      exact hij (B₂.isBandFamily_shell.eq_of_apply_eq i j _ _ (by simp) (by simp) h.symm)
  have hcK : ∀ l, Disjoint (range (B₂.coreCurve l)) K := fun l => by
    rw [B₂.range_coreCurve, disjoint_left]
    rintro _ ⟨θ, rfl⟩
    exact B₂.isBandFamily_shell.notMem l (θ, 0) (by simp)
  obtain ⟨A₃, hA₃⟩ := exists_ambientIsotopy_transverse_short hK
    B₂.isSmoothEmbedding_coreCurve hcd hcK hb
  have hseg_c : IsCompact seg₂ := by
    refine IsCompact.image_of_continuousOn ?_ (B₂.isDisc.contMDiffOn.continuousOn.mono
      (hseg.trans B₂.window_subset))
    rw [← convexHull_pair]
    exact (Set.toFinite _).isCompact_convexHull ℝ
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ z ∈ seg₂ ∪ thinCorners B₂, A₃.map τ z ∉ circleSet b := by
    refine (hseg_c.union
      FarFloer.Signs.finite_thinCorners.isCompact).eventually_forall_of_forall_eventually
        fun z hz => (hbc.isOpen_compl.preimage A₃.contMDiff_map.continuous).eventually_mem ?_
    show A₃.map 0 z ∈ (circleSet b)ᶜ
    rw [A₃.map_zero]
    exact hz.elim (fun h => disjoint_left.1 hseg₂ h) fun h => disjoint_left.1 hcor₂ h
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨τ, ⟨hτ0, hτε⟩, htr⟩ := hA₃ (ε / 2) (half_pos hε)
  have hkeep : ∀ z ∈ seg₂ ∪ thinCorners B₂, A₃.map τ z ∉ circleSet b :=
    hsmall (by rw [dist_zero_right, Real.norm_of_nonneg hτ0]; linarith)
  let Aτ : AmbientIsotopy 𝓘(ℝ, ℂ) K :=
    { map := fun t => A₃.map (τ * t)
      contMDiff_map := A₃.contMDiff_map.comp
        (f := fun p : ℝ × S => (τ * p.1, p.2))
        (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
      contMDiff_symm := A₃.contMDiff_symm.comp
        (f := fun p : ℝ × S => (τ * p.1, p.2))
        (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
      map_zero := fun z => by rw [mul_zero]; exact A₃.map_zero z
      map_eq_self := fun t z hz => A₃.map_eq_self _ z hz }
  obtain ⟨A, hA⟩ := A₂.exists_trans subset_rfl Aτ
  have hA' : ∀ z, A.map 1 z = A₃.map τ (A₂.map 1 z) := fun z => (hA z).1.trans (by simp [Aτ])
  have hcore : ∀ l, (B.map A).coreCurve l = A₃.map τ ∘ B₂.coreCurve l := fun l =>
    funext fun u => hA' _
  refine ⟨A, disjoint_left.2 ?_, disjoint_left.2 ?_, fun j l s t h => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [show (B.map A).chart z = A₃.map τ (B₂.chart z) from hA' _]
    exact hkeep _ (Or.inl (mem_image_of_mem _ hz))
  · rw [SlideFrame.thinCorners_map]
    rintro _ ⟨x, hx, rfl⟩
    rw [hA']
    exact hkeep _ (Or.inr (by rw [SlideFrame.thinCorners_map]; exact mem_image_of_mem _ hx))
  · rw [hcore] at h ⊢
    exact htr l j s t h

end FloerTheory.BorderedUniqueness.Glue

end
