/-
Frames about the middles of the strips of a free page.
-/
import Canon.Lemmas.FloerAnalysis.BP.GeneratorSplit
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SurfaceCollar
import Canon.Lemmas.FloerAnalysis.Stab.CrossFunction
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.FreePage
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.SmallWindows
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Room

/-!
# Frames of free pages

At the middle of a strip of a page a lower and an upper circle cross.  There is a window about the
crossing in which they are the axes, and two opposite corners of it are in the region of the
basepoint.  So paths in this region to the corners and to the edge of the page form a frame with the
windows, which the circles follow.  Two diagrams on one surface with the same free page have the
frame in common.

## Main results

* `FurtherProofs.ContactClass.IsPage.exists_isWindow`: the window at the middle of a strip.
* `FurtherProofs.ContactClass.HasFreePage.exists_isFrame`: the frame.
-/

open Set Filter Function Metric Topology FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open HeegaardFloer.CurveFamily
open Complex (I)
open scoped ComplexConjugate Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- Smooth straightened coordinates are a window. -/
theorem isWindow_of_isStraightening {p : S} {Ψ : OpenPartialHomeomorph S ℂ}
    (h : IsStraightening ⊤ p Ψ) : IsWindow Ψ where
  target_eq := h.target_eq
  contMDiffOn := h.contMDiffOn.of_le (by simp)
  contMDiffOn_symm := h.target_eq ▸ h.contMDiffOn_symm.of_le (by simp)
  isOrientationPreservingOn w hw := by
    have hw' : w ∈ Ψ.target := h.target_eq ▸ hw
    have hs := Ψ.map_target hw'
    have h1 := det_mfderiv_pos_of_leftInverse (g := Ψ.symm) (f := Ψ) (x := Ψ.symm w)
      ((h.contMDiffOn_symm.contMDiffAt (Ψ.open_target.mem_nhds (Ψ.map_source hs))).mdifferentiableAt
        (by simp))
      ((h.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hs)).mdifferentiableAt (by simp))
      (eventually_of_mem (Ψ.open_source.mem_nhds hs) fun x hx => Ψ.left_inv hx)
      (h.det_mfderiv_pos hs)
    rwa [Ψ.right_inv hw'] at h1

variable {d : ℕ} {a b : Fin d → Circle → S} {A B : Fin d → Set S} {z : S} {J : Set (Fin d)}
  {Q : Set S} {G : Fin d → ℂ → S}

omit [RiemannSurface S] in
/-- Curves that miss the page can be added to the upper curves. -/
theorem IsPage.union (h : IsPage A B z J Q G) {E : Set S} (hE : Disjoint E Q) :
    IsPage A (fun i => B i ∪ E) z J Q G :=
  { h with
    upper := fun i hi => by
      rw [union_inter_distrib_right, hE.inter_eq, union_empty, h.upper i hi]
    other := fun i hi => by
      rw [← union_assoc]
      exact (h.other i hi).union_left hE }

/-- **The window at the middle of a strip.**  The circles are its axes, and two opposite corners are
in the region of the basepoint. -/
theorem IsPage.exists_isWindow (h : IsPage A B z J Q G) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b)
    (hsa : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hsb : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hA : ⋃ k, A k = ⋃ k, range (a k)) (hB : ⋃ k, B k = ⋃ k, range (b k))
    (hz : z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k)) {i : Fin d} (hi : i ∈ J) {U : Set S}
    (hU : U ∈ 𝓝 (G i (1 / 2))) :
    ∃ Ψ : OpenPartialHomeomorph S ℂ, IsWindow Ψ ∧ BP.IsDisc Ψ.symm (ball 0 1) ∧
      Ψ.source ⊆ Q ∩ U ∧ Ψ.symm 0 = G i (1 / 2) ∧
      (∀ x ∈ Ψ.source, (x ∈ ⋃ k, range (a k) ↔ (Ψ x).im = 0) ∧
        (x ∈ ⋃ k, range (b k) ↔ (Ψ x).re = 0)) ∧
      ∀ ε : ℂ, ε = 1 ∨ ε = -1 →
        JoinedIn (Q \ ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))) z (corner Ψ ε) := by
  classical
  have hhalf : (1 / 2 : ℂ) ∈ openStrip := by norm_num [openStrip]
  have : Nonempty (Fin d) := ⟨i⟩
  have hpQ : G i (1 / 2) ∈ Q :=
    (h.mem_iff i hi _ (openStrip_subset_closedStrip hhalf)).2 hhalf.1
  obtain ⟨k, v, hv⟩ := mem_iUnion.1 (hA ▸ (h.mem_lower_iff hi hhalf).2 (by norm_num))
  obtain ⟨l, u, hu⟩ := mem_iUnion.1 (hB ▸ (h.mem_upper_iff hi hhalf).2 (by norm_num))
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨-, -, Ψ, -, -, -, -, hΨ, hsrc, -, -, hax⟩ := exists_straightening_crossing (n := ⊤)
    (by simp) ha hb hab hsa hsb (hv.trans hu.symm) (hv ▸ inter_mem (h.isOpen.mem_nhds hpQ) hU)
  rw [hv] at hΨ
  have hwin := isWindow_of_isStraightening hΨ
  refine ⟨Ψ, hwin, ⟨isOpen_ball, hΨ.target_eq ▸ hΨ.contMDiffOn_symm, hΨ.target_eq ▸ Ψ.symm.injOn,
    hwin.isOrientationPreservingOn⟩, hsrc, by rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source], hax, ?_⟩
  -- the region of the basepoint
  set R : Set S := (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ Qᶜ) with hR
  have hRQ : Rᶜ = Q \ ((⋃ k, range (a k)) ∪ ⋃ k, range (b k)) := by
    rw [hR, ← union_assoc, compl_union, compl_compl, inter_comm, sdiff_eq]
  have hzR : z ∈ Rᶜ := hRQ ▸ ⟨h.basepoint_mem, hz⟩
  have hRo : IsOpen Rᶜ := ((DomainBoundary.isClosed_curves ha).union
    ((DomainBoundary.isClosed_curves hb).union h.isOpen.isClosed_compl)).isOpen_compl
  set f : S → ℤ := fun x => if x ∈ connectedComponentIn Rᶜ z then 0 else 1 with hfdef
  have hf : ∀ x ∉ R, ∀ y ∈ connectedComponentIn Rᶜ x, f y = f x := fun x hx y hy => by
    have h1 : y ∈ connectedComponentIn Rᶜ z ↔ x ∈ connectedComponentIn Rᶜ z :=
      ⟨fun h => connectedComponentIn_eq h ▸ connectedComponentIn_eq hy ▸
        mem_connectedComponentIn hx, fun h => connectedComponentIn_eq h ▸ hy⟩
    simp only [hfdef, h1]
  have hfz : f z = 0 := if_pos (mem_connectedComponentIn hzR)
  have hax' : ∀ x ∈ Ψ.source, (x ∈ ⋃ k, range (a k) ↔ (Ψ x).im = 0) ∧
      (x ∈ (⋃ k, range (b k)) ∪ Qᶜ ↔ (Ψ x).re = 0) := fun x hx =>
    ⟨(hax x hx).1, (or_iff_left (not_not.2 (hsrc hx).1)).trans (hax x hx).2⟩
  have h' := h.union (disjoint_compl_left (a := Q))
  have hB' : ⋃ k, B k ∪ Qᶜ = (⋃ k, range (b k)) ∪ Qᶜ := by rw [← iUnion_union, hB]
  obtain ⟨h0, h2⟩ := quarters_eq_zero isOpen_openStrip
    ((h.continuousOn i hi).mono openStrip_subset_closedStrip)
    ((h.injOn i hi).mono openStrip_subset_closedStrip) hhalf (by simp) hΨ hax' hf
    (fun w hw => hA ▸ h.mem_lower_iff hi hw) (fun w hw => hB' ▸ h'.mem_upper_iff hi hw)
    (h.hasLocalDegree i hi) fun w hw hw' =>
      (h'.apply_eq (by rwa [hA, hB']) hi ⟨openStrip_subset_closedStrip hw, hw.1, hw'⟩).trans hfz
  have hcor : ∀ ε : ℂ, ε = 1 ∨ ε = -1 → f (corner Ψ ε) = 0 := by
    rintro ε (rfl | rfl)
    · rwa [quadrantPoint, CornerChart.onUniv_symm_apply, ZMod.val_zero, pow_zero, mul_comm] at h0
    · rwa [quadrantPoint, CornerChart.onUniv_symm_apply, show (2 : ZMod 4).val = 2 from rfl,
        Complex.I_sq, mul_comm] at h2
  have := ChartedSpace.locallyPathConnectedSpace ℂ S
  intro ε hε
  have hmem : corner Ψ ε ∈ connectedComponentIn Rᶜ z := by
    by_contra h3
    simpa [hfdef, h3] using hcor ε hε
  exact ((hRo.connectedComponentIn.isConnected_iff_isPathConnected.1
    (isConnected_connectedComponentIn_iff.2 hzR)).joinedIn z (mem_connectedComponentIn hzR) _
      hmem).mono ((connectedComponentIn_subset _ _).trans hRQ.subset)

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- An axis of a window is a graph. -/
private theorem isGraphOn_zero {Ψ : OpenPartialHomeomorph S ℂ} (hΨ : Ψ.target = ball 0 1) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) {C : Set S} (hC : ∀ p ∈ Ψ.source, p ∈ C ↔ (conj ζ * Ψ p).im = 0) :
    IsGraphOn Ψ ζ (7 / 10) C fun _ => 0 where
  contDiffAt _ _ := contDiffAt_const
  abs_lt _ _ := by norm_num
  mem_iff x hx y hy := by
    have h1 : ζ * (x + y * I) ∈ Ψ.target := hΨ ▸ mem_ball_of_abs_le hζ (abs_le.2 hx) (abs_le.2 hy)
    rw [hC _ (Ψ.map_target h1), Ψ.right_inv h1, ← mul_assoc, Complex.conj_mul', hζ]
    simp

end Surface

section Curves

variable {S M κ : Type*} [TopologicalSpace S] [TopologicalSpace M] {ι : S → M} {d : ℕ}

/-- Curves that a page describes by strips, read in the manifold. -/
private theorem iUnion_range_inter_closure [T2Space M] (hι : IsEmbedding ι)
    {c : Fin d → Circle → S} (hc : ∀ i, Continuous (c i)) {Q : Set M} (hQ : Q ⊆ range ι)
    (hcl : ∀ i, range (c i) ∩ closure (ι ⁻¹' Q) ⊆ closure (range (c i) ∩ ι ⁻¹' Q))
    {c' : Fin d → Set S} (hc' : range c' = range (range ∘ c)) {j : κ → Fin d} {F : Fin d → ℂ → S}
    {G : κ → ℂ → M} {T : Set ℂ} (hF : ∀ k, ∀ w ∈ T, ι (F (j k) w) = G k w)
    (hin : ∀ i ∈ range j, c' i ∩ ι ⁻¹' Q = F i '' T ∩ ι ⁻¹' Q)
    (hoff : ∀ i ∉ range j, Disjoint (c' i) (ι ⁻¹' Q)) :
    (⋃ i, range (ι ∘ c i)) ∩ closure Q = closure ((⋃ k, G k '' T) ∩ Q) := by
  have hU : ⋃ i, c' i = ⋃ i, range (c i) := by
    rw [← sUnion_range, hc', sUnion_range]
    rfl
  apply subset_antisymm
  · rintro _ ⟨hx, hxQ⟩
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hx
    have h1 : c i u ∈ closure (ι ⁻¹' Q) := by
      rwa [hι.closure_eq_preimage_closure_image, image_preimage_eq_of_subset hQ]
    refine closure_mono ?_ (image_closure_subset_closure_image hι.continuous
      (mem_image_of_mem ι (hcl i ⟨mem_range_self u, h1⟩)))
    rintro _ ⟨p, ⟨hp, hpQ⟩, rfl⟩
    refine ⟨?_, hpQ⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hU.superset (mem_iUnion.2 ⟨i, hp⟩))
    by_cases hlj : l ∈ range j
    · obtain ⟨⟨w, hw, rfl⟩, -⟩ := (hin l hlj).subset ⟨hl, hpQ⟩
      obtain ⟨k, rfl⟩ := hlj
      exact mem_iUnion.2 ⟨k, w, hw, (hF k w hw).symm⟩
    · exact absurd hpQ (disjoint_left.1 (hoff l hlj) hl)
  · refine closure_minimal ?_ ((isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hι.continuous.comp (hc i))).isClosed).inter isClosed_closure)
    rintro _ ⟨hx, hxQ⟩
    obtain ⟨k, w, hw, rfl⟩ := mem_iUnion.1 hx
    refine ⟨?_, subset_closure hxQ⟩
    rw [← hF k w hw] at hxQ ⊢
    obtain ⟨h1, -⟩ := (hin _ (mem_range_self k)).superset ⟨⟨w, hw, rfl⟩, hxQ⟩
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 (hU.subset (mem_iUnion.2 ⟨_, h1⟩))
    exact mem_iUnion.2 ⟨i, u, congrArg ι hu⟩

end Curves

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {κ : Type*} {D D' : AnalyticDiagram o} {Q : Set M}
  {G : κ → ℂ → M}

/-- **The lower circles on a page** are given by the strips. -/
theorem HasPage.iUnion_lower_inter (h : HasPage D Q G) :
    (⋃ i, range (D.inclusion ∘ D.lower i)) ∩ closure Q =
      closure ((⋃ k, G k '' {w ∈ closedStrip | w.im = 2 * w.re - 1}) ∩ Q) := by
  obtain ⟨a, b, j, F, ha, -, -, hF, hP⟩ := h.exists_isPage
  obtain ⟨hA, -, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  exact iUnion_range_inter_closure D.isDiagram.complexStructure.isEmbedding hA.continuous
    h.subset_range h.lower_inter ha (fun k w hw => hF k w hw.1) hP.lower
    fun i hi => (hP.other i hi).mono_left subset_union_left

/-- **The upper circles on a page** are given by the strips. -/
theorem HasPage.iUnion_upper_inter (h : HasPage D Q G) :
    (⋃ i, range (D.inclusion ∘ D.upper i)) ∩ closure Q = closure ((⋃ k, G k '' midLine) ∩ Q) := by
  obtain ⟨a, b, j, F, -, hb, -, hF, hP⟩ := h.exists_isPage
  obtain ⟨-, hB, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  exact iUnion_range_inter_closure D.isDiagram.complexStructure.isEmbedding hB.continuous
    h.subset_range h.upper_inter hb (fun k w hw => hF k w hw.1) hP.upper
    fun i hi => (hP.other i hi).mono_left subset_union_right

/-- Diagrams with the same lower handlebody are on the same surface. -/
theorem range_inclusion_eq (h : D'.lowerBody = D.lowerBody) :
    range D'.inclusion = range D.inclusion := by
  have hu : ∀ E : AnalyticDiagram o, E.upperBody = (interior E.lowerBody)ᶜ := fun E => by
    rw [MOV.interior_fst_eq E.isDiagram.complexStructure.isHeegaardSplitting, compl_compl]
  rw [D.isDiagram.complexStructure.range_eq, D'.isDiagram.complexStructure.range_eq, hu D, hu D', h]

/-- Circles that follow a frame in a page have room when they do not disconnect the rest of the
surface and leave the page. -/
private theorem followsFreely_preimage (hr : range D'.inclusion = range D.inclusion)
    (hQ : Q ⊆ range D.inclusion) {Z : Set D.Surface} {Ψ : κ → OpenPartialHomeomorph D.Surface ℂ}
    (hΨ : ∀ k, (Ψ k).symm '' closedBall 0 (99 / 100) ⊆ interior (closure (D.inclusion ⁻¹' Q)))
    (hZ : Z ⊆ closure (D.inclusion ⁻¹' Q))
    (hne : (Z ∩ closure (closure (D.inclusion ⁻¹' Q))ᶜ).Nonempty) {d : ℕ}
    {c : Fin d → Circle → D'.Surface}
    (hconn : IsPreconnected (closure (D'.inclusion ⁻¹' Q) ∪ ⋃ i, range (c i))ᶜ)
    (hsub : ∀ i, ¬range (c i) ⊆ closure (D'.inclusion ⁻¹' Q)) {ζ : ℂ}
    (hf : Follows Z Ψ ζ (D.inclusion ⁻¹' ⋃ i, range (D'.inclusion ∘ c i))) :
    FollowsFreely Z Ψ ζ (range fun i => D.inclusion ⁻¹' range (D'.inclusion ∘ c i)) := by
  have hι := D.isDiagram.complexStructure.isEmbedding
  have hι' := D'.isDiagram.complexStructure.isEmbedding
  have hC : closure (D.inclusion ⁻¹' Q) = D.inclusion ⁻¹' closure Q := by
    rw [hι.closure_eq_preimage_closure_image, image_preimage_eq_of_subset hQ]
  have hC' : closure (D'.inclusion ⁻¹' Q) = D'.inclusion ⁻¹' closure Q := by
    rw [hι'.closure_eq_preimage_closure_image, image_preimage_eq_of_subset (hr ▸ hQ)]
  have hU : ⋃₀ (range fun i => D.inclusion ⁻¹' range (D'.inclusion ∘ c i)) =
      D.inclusion ⁻¹' ⋃ i, range (D'.inclusion ∘ c i) := by
    rw [sUnion_range, preimage_iUnion]
  refine ⟨hU ▸ hf, _, isClosed_closure, hZ, hΨ, ?_, ?_, hne⟩
  · rw [hU, hC, ← preimage_union, ← preimage_compl, ← hι.isInducing.isPreconnected_image,
      image_preimage_eq_inter_range, ← hr, ← image_preimage_eq_inter_range,
      hι'.isInducing.isPreconnected_image, preimage_compl, preimage_union, ← hC', preimage_iUnion]
    simpa only [range_comp, preimage_image_eq _ hι'.injective] using hconn
  · rintro _ ⟨i, rfl⟩ h
    rw [hC] at h
    have h1 := (preimage_subset_preimage_iff ((range_comp_subset_range _ _).trans hr.subset)).1 h
    refine hsub i ?_
    rw [hC', ← image_subset_iff, ← range_comp]
    exact h1

/-- **The frame of a free page.**  Two diagrams on one surface with the same free page have a frame
in common, whose windows are about the middles of the strips.  Its connected set shrinks to the
basepoint and meets the squares in the corners only. -/
theorem HasFreePage.exists_isFrame (h : HasFreePage D Q G) (h' : HasFreePage D' Q G)
    (hb : D'.lowerBody = D.lowerBody) :
    ∃ (Z : Set D.Surface) (Ψ : κ → OpenPartialHomeomorph D.Surface ℂ),
      IsFrame Z Ψ ∧ D.basepoint ∈ Z ∧
      FollowsFreely Z Ψ 1 (range fun i => range (D.lower i)) ∧
      FollowsFreely Z Ψ I (range fun i => range (D.upper i)) ∧
      FollowsFreely Z Ψ 1 (range fun i => D.inclusion ⁻¹' range (D'.inclusion ∘ D'.lower i)) ∧
      FollowsFreely Z Ψ I (range fun i => D.inclusion ⁻¹' range (D'.inclusion ∘ D'.upper i)) ∧
      (∀ (x : D.Generator) k, (∃ p ∈ SymmetricProductSpace.points x.1,
        D.inclusion p ∈ D.inclusion '' square (Ψ k)) ↔
          ∃ p ∈ SymmetricProductSpace.points x.1, D.inclusion p = G k (1 / 2)) ∧
      (∀ (x : D'.Generator) k, (∃ p ∈ SymmetricProductSpace.points x.1,
        D'.inclusion p ∈ D.inclusion '' square (Ψ k)) ↔
          ∃ p ∈ SymmetricProductSpace.points x.1, D'.inclusion p = G k (1 / 2)) ∧
      ShrinksTo Z {D.basepoint} ∧ (∀ k, BP.IsDisc (Ψ k).symm (ball 0 1)) ∧
      (∀ k, Z ∩ square (Ψ k) ⊆ {corner (Ψ k) 1, corner (Ψ k) (-1)}) ∧
      Pairwise fun k l => Disjoint (square (Ψ k)) (square (Ψ l)) := by
  have hc := D.isDiagram.complexStructure
  obtain ⟨hA, hB, hAB⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨a, b, j, F, ha, hb', hj, hF, hP⟩ := h.exists_isPage
  have hzq := h.exists_joinedIn
  have hz := hzq.choose_spec.2.source_mem
  have : Finite κ := Finite.of_injective j hj
  have hhalf : (1 / 2 : ℂ) ∈ closedStrip := by norm_num [closedStrip]
  -- windows about the middles of the strips
  have hmid : Injective fun k => F (j k) (1 / 2) := fun k l hkl => hj
    (hP.disjoint.elim_set (mem_range_self k) (mem_range_self l) _ ⟨_, hhalf, rfl⟩
      ⟨_, hhalf, hkl.symm⟩)
  obtain ⟨U, hU, hUd⟩ := (finite_range fun k => F (j k) (1 / 2)).t2_separation
  choose Ψ₀ hΨ₀ hdisc hsrc₀ h0₀ hax₀ hcor using fun k => hP.exists_isWindow hA hB hAB
    (fun i => (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp hc.isEmbedding
      hc.contMDiff hc.injective_mfderiv (fun _ => rfl) (D.isDiagram.lower_isSmoothEmbedding i)).1)
    (fun i => (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp hc.isEmbedding
      hc.contMDiff hc.injective_mfderiv (fun _ => rfl) (D.isDiagram.upper_isSmoothEmbedding i)).1)
    (by rw [← sUnion_range, ha, sUnion_range]; rfl) (by rw [← sUnion_range, hb', sUnion_range]; rfl)
    hz.2 (mem_range_self k) ((hU (F (j k) (1 / 2))).2.mem_nhds (hU _).1)
  set A := ⋃ i, range (D.lower i)
  set B := ⋃ i, range (D.upper i)
  set C := closure (D.inclusion ⁻¹' Q)
  have hQC : D.inclusion ⁻¹' Q ⊆ interior C := interior_maximal subset_closure hP.isOpen
  -- the connected set
  obtain ⟨L, hLc, hLp, hzL, hsL, hLC, hLq, hLz⟩ := exists_isCompact_shrinksTo
    (C := C) (E := A ∪ B) isClosed_closure
    ((DomainBoundary.isClosed_curves hA).union (DomainBoundary.isClosed_curves hB))
    (w := D.basepoint) ⟨hQC hP.basepoint_mem, hz.2⟩
    (F := (range fun k => corner (Ψ₀ k) 1) ∪ range fun k => corner (Ψ₀ k) (-1))
    ((finite_range _).union (finite_range _)) (by
      rintro x (⟨k, rfl⟩ | ⟨k, rfl⟩)
      exacts [(hcor k 1 (Or.inl rfl)).mono (sdiff_subset_sdiff_left hQC),
        (hcor k (-1) (Or.inr rfl)).mono (sdiff_subset_sdiff_left hQC)]) hzq
  obtain ⟨r, hr, Z, Ψ, hZ, hdisc', hsymm, hLZ, hZL, hZax, hZs, hsd⟩ := IsFrame.exists_shrinksTo
    (L := L) (Ψ := Ψ₀) ⟨hLc.isClosed, hLp, hΨ₀, fun k => ⟨hsL (Or.inl (mem_range_self k)),
      hsL (Or.inr (mem_range_self k))⟩⟩ hdisc (fun k l hkl =>
        (hUd (mem_range_self k) (mem_range_self l) (hmid.ne hkl)).mono
          ((hsrc₀ k).trans inter_subset_right) ((hsrc₀ l).trans inter_subset_right)) fun k hk => by
    have h0 : (0 : ℂ) ∈ (Ψ₀ k).target := (hΨ₀ k).target_eq ▸ mem_ball_self one_pos
    exact (hLC hk).2 (Or.inl ((hax₀ k _ ((Ψ₀ k).map_target h0)).1.2 (by
      rw [(Ψ₀ k).right_inv h0, Complex.zero_im])))
  -- the small windows
  have hΨ := hZ.isWindow
  have hin : ∀ k, ∀ x ∈ (Ψ k).source, x ∈ (Ψ₀ k).source ∧ Ψ₀ k x = r * Ψ k x := fun k x hx => by
    have h1 : (r : ℂ) * Ψ k x ∈ (Ψ₀ k).target := by
      have h2 := mem_ball_zero_iff.1 ((hΨ k).target_eq ▸ (Ψ k).map_source hx)
      rw [(hΨ₀ k).target_eq, mem_ball_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
      nlinarith [hr.1, hr.2]
    have h2 : (Ψ₀ k).symm (r * Ψ k x) = x := by rw [← hsymm, (Ψ k).left_inv hx]
    exact ⟨h2 ▸ (Ψ₀ k).map_target h1, (congrArg (Ψ₀ k) h2).symm.trans ((Ψ₀ k).right_inv h1)⟩
  have hsrc : ∀ k, (Ψ k).source ⊆ D.inclusion ⁻¹' Q := fun k x hx => (hsrc₀ k (hin k x hx).1).1
  have h0 : ∀ k, (Ψ k).symm 0 = F (j k) (1 / 2) := fun k => by rw [hsymm, mul_zero, h0₀]
  have hax : ∀ k, ∀ x ∈ (Ψ k).source, (x ∈ A ↔ (Ψ k x).im = 0) ∧ (x ∈ B ↔ (Ψ k x).re = 0) :=
    fun k x hx => by
      have h1 := hax₀ k x (hin k x hx).1
      rwa [(hin k x hx).2, Complex.im_ofReal_mul, Complex.re_ofReal_mul,
        mul_eq_zero_iff_left hr.1.ne', mul_eq_zero_iff_left hr.1.ne'] at h1
  have hZC : Z ⊆ C \ (A ∪ B) := fun x hx => (hZax x hx).elim (fun h => hLC h) fun ⟨k, h1, h2, h3⟩ =>
    ⟨subset_closure (hsrc₀ k h1).1, fun h => h.elim (fun h => h3 ((hax₀ k x h1).1.1 h)) fun h =>
      h2 ((hax₀ k x h1).2.1 h)⟩
  have hne : (Z ∩ closure Cᶜ).Nonempty := hLq.mono (inter_subset_inter_left _ hLZ)
  have hΨC : ∀ k, (Ψ k).symm '' closedBall 0 (99 / 100) ⊆ interior C := fun k => by
    rintro _ ⟨w, hw, rfl⟩
    refine hQC (hsrc k ((Ψ k).map_target ?_))
    rw [(hΨ k).target_eq]
    exact closedBall_subset_ball (by norm_num) hw
  have hfA : Follows Z Ψ 1 A := ⟨disjoint_left.2 fun x hx hA => (hZC hx).2 (Or.inl hA), fun k =>
    ⟨_, _, by norm_num, le_rfl, isGraphOn_zero (hΨ k).target_eq norm_one fun p hp => by
      simpa using (hax k p hp).1⟩⟩
  have hfB : Follows Z Ψ I B := ⟨disjoint_left.2 fun x hx hB => (hZC hx).2 (Or.inr hB), fun k =>
    ⟨_, _, by norm_num, le_rfl, isGraphOn_zero (hΨ k).target_eq Complex.norm_I fun p hp => by
      simpa using (hax k p hp).2⟩⟩
  have hmem : ∀ {T : Set M} {c : Fin (D.genus + 1 - 1) → Circle → D.Surface},
      T ∩ closure Q = (⋃ i, range (D.inclusion ∘ c i)) ∩ closure Q →
        ∀ p ∈ C, D.inclusion p ∈ T ↔ p ∈ ⋃ i, range (c i) := fun {T c} hT p hp => by
    have h1 : D.inclusion p ∈ closure Q := closure_mono (image_preimage_subset _ _)
      (image_closure_subset_closure_image hc.contMDiff.continuous (mem_image_of_mem _ hp))
    have h2 := Set.ext_iff.1 hT (D.inclusion p)
    rw [mem_inter_iff, mem_inter_iff, and_iff_left h1, and_iff_left h1] at h2
    rw [h2]
    simp only [range_comp, ← image_iUnion, hc.isEmbedding.injective.mem_set_image]
  have key : ∀ E : AnalyticDiagram o, HasFreePage E Q G → range E.inclusion = range D.inclusion →
      FollowsFreely Z Ψ 1 (range fun i => D.inclusion ⁻¹' range (E.inclusion ∘ E.lower i)) ∧
      FollowsFreely Z Ψ I (range fun i => D.inclusion ⁻¹' range (E.inclusion ∘ E.upper i)) ∧
      ∀ (x : E.Generator) k, (∃ p ∈ SymmetricProductSpace.points x.1,
        E.inclusion p ∈ D.inclusion '' square (Ψ k)) ↔
          ∃ p ∈ SymmetricProductSpace.points x.1, E.inclusion p = G k (1 / 2) := fun E hE hr => by
    have hEA := hmem (hE.iUnion_lower_inter.trans h.iUnion_lower_inter.symm)
    have hEB := hmem (hE.iUnion_upper_inter.trans h.iUnion_upper_inter.symm)
    refine ⟨followsFreely_preimage hr h.subset_range hΨC (fun x hx => (hZC hx).1) hne
      hE.isPreconnected_lower hE.lower_notSubset
      (hfA.congr norm_one (fun x hx => (hZC hx).1) (fun k => (hΨC k).trans interior_subset) hEA),
      followsFreely_preimage hr h.subset_range hΨC (fun x hx => (hZC hx).1) hne
      hE.isPreconnected_upper hE.upper_notSubset
      (hfB.congr Complex.norm_I (fun x hx => (hZC hx).1) (fun k => (hΨC k).trans interior_subset)
        hEB), fun x k => exists_congr fun p => and_congr_right fun hp => ⟨?_, fun he => ?_⟩⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, he⟩
      have hw1 : w ∈ (Ψ k).target := by
        have h1 := mem_ball_of_abs_le norm_one (hw.1.trans (by norm_num)) (hw.2.trans (by norm_num))
        rwa [one_mul, Complex.re_add_im, ← (hΨ k).target_eq] at h1
      have hs := (Ψ k).map_target hw1
      obtain ⟨i, u, rfl⟩ := BP.mem_iUnion_of_mem_points x.2.1 hp
      obtain ⟨l, v, hv⟩ := BP.mem_iUnion_of_mem_points x.2.2 hp
      have h1 := (hax k _ hs).1.1 ((hEA _ (subset_closure (hsrc k hs))).1
        (he ▸ mem_iUnion.2 ⟨i, mem_range_self u⟩))
      have h2 := (hax k _ hs).2.1 ((hEB _ (subset_closure (hsrc k hs))).1
        (he ▸ mem_iUnion.2 ⟨l, v, congrArg _ hv⟩))
      rw [(Ψ k).right_inv hw1] at h1 h2
      rw [← he, show w = 0 from Complex.ext h2 h1, h0 k, hF k _ hhalf]
    · exact ⟨_, ⟨0, by simp, rfl⟩, by rw [h0 k, hF k _ hhalf, he]⟩
  obtain ⟨k1, k2, k3⟩ := key D h rfl
  obtain ⟨k1', k2', k3'⟩ := key D' h' (range_inclusion_eq hb)
  simp only [range_comp, preimage_image_eq _ hc.isEmbedding.injective] at k1 k2
  exact ⟨Z, Ψ, hZ, hLZ hzL, k1, k2, k1', k2', k3, k3', hZL.trans hLz hLZ, hdisc', hZs, hsd⟩

end FurtherProofs.ContactClass

end
