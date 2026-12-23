import Canon.Bridge.Proofs.MullerBasisProof.Bigon.CornerArcs
import Canon.Bridge.Proofs.MullerBasisProof.Corners.AroundCusp
import Canon.Bridge.Proofs.Surface.IdealTriangulationExceptional
import Canon.Lemmas.Links.Proofs.Skein.ParallelArc
import Canon.Lemmas.Skein.CornerChartEnds
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.SimpleDiagram
import Canon.Lemmas.Surface.EdgeGluingComponents
import Canon.Lemmas.Surface.FlatComparison.Diffeomorph
import Canon.Lemmas.Surface.PuncturedBorderedClopen

/-!
# Arcs parallel to a corner arc are corner arcs

On a punctured bordered surface an embedded arc that is parallel to a corner arc and does not cut
off a half-disc is a corner arc at the same puncture.
-/

open Set Function Topology
open Canon.Skein (endTime endTime_mem)
open Skein Skein.HalfPlaneBoundary Skein.MullerSmoothing
open Surface Surface.IdealRealization Surface.IdealTriangulation
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Published.Links.MullerDiagram

universe u v

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The embedded arcs parallel to the path `κ` that are not trivial are corner arcs at one
puncture. -/
def HasCornerChart (κ : ℝ → M) : Prop :=
  ∃ ψ : EuclideanHalfSpace 2 → M, IsCornerChart (𝓡∂ 2) ψ ∧
    ∀ g : ℝ → M, IsProperArc g → ¬ IsTrivialArc (𝓡∂ 2) (g '' Icc 0 1) → AreParallel g κ →
      IsCornerCurveAt (𝓡∂ 2) ψ (g '' Icc 0 1)

end

/-! ### Glued ideal triangles -/

section Cusp

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)]

omit [Nonempty F] in
/-- Being around a cusp is kept when the ends slide in the boundary. -/
theorem isAroundCusp_of_slide (hsurj : ∀ e : E, ∃ f k, side f k = e) {b : BoundarySide side}
    {g k : ℝ → IdealRealization side} (h : IsAroundCusp b k) {G : ℝ × ℝ → IdealRealization side}
    (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1)) (h₀ : ∀ t ∈ Icc (0 : ℝ) 1, G (0, t) = g t)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, G (1, t) = k t)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, G (s, 0) ∈ (𝓡∂ 2).boundary (IdealRealization side) ∧
      G (s, 1) ∈ (𝓡∂ 2).boundary (IdealRealization side)) : IsAroundCusp b g := by
  obtain ⟨c₀, n, a, l, γ, k₁, k₂, hfan, hbn, hγ, e₁, e₂, hh⟩ := h
  let pr : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t
  have hpr : Continuous pr := continuous_subtype_val.comp continuous_projIcc
  have hprI : ∀ t, pr t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hpe : ∀ t ∈ Icc (0 : ℝ) 1, pr t = t := fun t ht => by simp only [pr, projIcc_of_mem _ ht]
  let G' : C(ℝ × ℝ, IdealRealization side) := ⟨fun p => G (pr p.1, pr p.2),
    hG.comp_continuous ((hpr.comp continuous_fst).prodMk (hpr.comp continuous_snd))
      fun p => ⟨hprI _, hprI _⟩⟩
  have h0 : pr 0 = 0 := hpe 0 (by simp)
  have h1 : pr 1 = 1 := hpe 1 (by simp)
  let mkPath : ∀ f : ℝ → ℝ × ℝ, Continuous f → Path (G' (f 0)) (G' (f 1)) := fun f hf =>
    ⟨⟨fun t : I => G' (f t), G'.continuous.comp (hf.comp continuous_subtype_val)⟩, by simp, by simp⟩
  let p := mkPath (fun t => (0, t)) (by fun_prop)
  let lp := mkPath (fun t => (t, 0)) (by fun_prop)
  let q := mkPath (fun t => (1, t)) (by fun_prop)
  let r := (mkPath (fun t => (1 - t, 1)) (by fun_prop)).cast (x' := G' (1, 1)) (y' := G' (0, 1))
    (by simp) (by simp)
  have hsq : p.Homotopic (lp.trans (q.trans r)) :=
    homotopic_of_square G' p lp q r (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hp : ∀ t : I, p t = g t := fun t => by
    show G (pr 0, pr t) = g t
    rw [h0, hpe _ t.2, h₀ _ t.2]
  have hq : ∀ t : I, q t = k t := fun t => by
    show G (pr 1, pr t) = k t
    rw [h1, hpe _ t.2, h₁ _ t.2]
  have hqk : q.toContinuousMap = k₂ := ContinuousMap.ext fun s => (hq s).trans (e₂ s).symm
  -- the path around the fan has the ends of `q`
  have hends : ∀ s : I, s ∈ ({0, 1} : Set I) → k₁ s = q s := fun s hs => by
    obtain ⟨H⟩ := hh
    exact (H.eq_fst 1 hs).symm.trans ((H.apply_one s).trans (congrArg (· s) hqk).symm)
  let fan : Path (G' (1, 0)) (G' (1, 1)) :=
    ⟨k₁, (hends 0 (by simp)).trans q.source, (hends 1 (by simp)).trans q.target⟩
  have hfq : fan.Homotopic q := by
    have : k₁.HomotopicRel q.toContinuousMap {0, 1} := hqk ▸ hh
    exact this
  have hffan : IsFanPath side n a l fan.extend := hγ.congr fun t ht => by
    rw [Path.extend_apply _ ht]
    exact e₁ ⟨t, ht⟩
  have hsideL : ∀ {f' : F} {k' : Fin 3} (hb' : IsBoundarySide side f' k'),
      G' (1, 0) ∈ ClosurePattern.sideSet ⟨(f', k'), hb'⟩ →
      ∀ u, G' (u, 0) ∈ ClosurePattern.sideSet ⟨(f', k'), hb'⟩ := fun hb' hmem u => by
    rw [← ClosurePattern.connectedComponentIn_boundary_eq_sideSet hsurj hmem]
    exact (isPreconnected_range (G'.continuous.comp (Continuous.prodMk_left 0))
      ).subset_connectedComponentIn ⟨1, rfl⟩ (range_subset_iff.2 fun v => by
        show G (pr v, pr 0) ∈ _
        rw [h0]
        exact (hb _ (hprI v)).1) ⟨u, rfl⟩
  have hsideR : ∀ {f' : F} {k' : Fin 3} (hb' : IsBoundarySide side f' k'),
      G' (1, 1) ∈ ClosurePattern.sideSet ⟨(f', k'), hb'⟩ →
      ∀ u, G' (u, 1) ∈ ClosurePattern.sideSet ⟨(f', k'), hb'⟩ := fun hb' hmem u => by
    rw [← ClosurePattern.connectedComponentIn_boundary_eq_sideSet hsurj hmem]
    exact (isPreconnected_range (G'.continuous.comp (Continuous.prodMk_left 1))
      ).subset_connectedComponentIn ⟨1, rfl⟩ (range_subset_iff.2 fun v => by
        show G (pr v, pr 1) ∈ _
        rw [h1]
        exact (hb _ (hprI v)).2) ⟨u, rfl⟩
  obtain ⟨t', x, hx, -, hx0, hx1⟩ := id hffan
  have hfirst : G' (1, 0) ∈ ClosurePattern.sideSet ⟨(a 0, l 0), hfan.first⟩ :=
    ⟨x 0 0, hx0, by
      rw [← hx.eq_mk 0 (Nat.zero_le _) 0 ⟨hx.start.le, (hx.time_mem (i := 0 + 1) (by omega)).1⟩,
        Path.extend_zero]⟩
  have hlast : G' (1, 1) ∈ ClosurePattern.sideSet ⟨(a (n - 1), l (n - 1) + 2), hfan.last⟩ :=
    ⟨x (n - 1) 1, by rw [add_two_add_two]; exact hx1, by
      rw [← hx.eq_mk (n - 1) le_rfl 1 ⟨(hx.time_mem (i := n - 1) (by omega)).2, hx.finish.ge⟩,
        Path.extend_one]⟩
  obtain ⟨w, hwc, hw0, hw⟩ := exists_lift_sideSet hsurj hfan.first lp
    fun s => hsideL hfan.first hfirst s
  obtain ⟨w', hwc', hw0', hw'⟩ := exists_lift_sideSet hsurj hfan.last r
    fun s => hsideR hfan.last hlast (1 - s)
  refine ⟨c₀, n, a, l, (lp.trans (fan.trans r)).extend, (lp.trans (fan.trans r)).toContinuousMap,
    p.toContinuousMap, hfan, hbn, ?_, fun s => (Path.extend_extends' _ s).symm, hp, ?_⟩
  · refine (hffan.trans_right hs.out hfan.last hwc' ?_ hw').trans_left hs.out hfan.first hwc hw0 hw
    simpa only [add_two_add_two] using hw0'
  · exact ((Path.Homotopic.refl lp).hcomp (hfq.hcomp (Path.Homotopic.refl r))).trans hsq.symm

/-- Corner arcs of a surface glued from ideal triangles. -/
theorem hasCornerChart_idealRealization (hsurj : ∀ e : E, ∃ f k, side f k = e)
    {κ : ℝ → IdealRealization side} (hκ : IsProperArc κ)
    (h : ∃ ψ, IsCornerCurveAt (𝓡∂ 2) ψ (κ '' Icc 0 1)) : HasCornerChart κ := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨b, d, hd, -⟩ := exists_isAroundCusp_of_isCornerCurveAt hsurj (γ := fun _ : Fin 1 => κ)
    (j := 0) hψ hκ.continuousOn hκ.injOn hκ.mem_boundary_iff
  obtain ⟨χ, hχ⟩ := exists_isCuspCorner b.2 (by norm_num : (0 : ℝ) < 1 / 16) le_rfl
  refine ⟨χ, hχ.isCornerChart b.2 (by norm_num) le_rfl, fun g hg _ hgκ => ?_⟩
  obtain ⟨r, H, hH, h₀, h₁, hb⟩ := hgκ
  have hslide : IsAroundCusp b (arcEnd (fun _ : Fin 1 => g) (0, xor d r)) := by
    refine isAroundCusp_of_slide hsurj hd
      (G := fun p => H (p.1, if xor d r then 1 - p.2 else p.2)) ?_ (fun t ht => ?_) (fun t ht => ?_)
      fun s hs => ?_
    · exact hH.comp (continuous_fst.prodMk ((continuous_turn _).comp continuous_snd)).continuousOn
        fun p hp => ⟨hp.1, turn_mem hp.2⟩
    · exact h₀ _ (turn_mem ht)
    · refine (h₁ _ (turn_mem ht)).trans ?_
      cases d <;> cases r <;> simp [arcEnd]
    · obtain ⟨b₀, e₀⟩ := exists_turn_endTime (xor d r) false
      obtain ⟨b₁, e₁⟩ := exists_turn_endTime (xor d r) true
      exact ⟨e₀ ▸ hb b₀ s hs, e₁ ▸ hb b₁ s hs⟩
  exact hslide.isCornerCurveAt hχ (by norm_num) le_rfl hg.continuousOn hg.injOn hg.mem_boundary_iff

end Cusp

/-! ### The monogon and the bigon -/

/-- Every proper arc of the half-plane is trivial. -/
theorem isTrivialArc_halfPlane {g : ℝ → EuclideanHalfSpace 2} (hg : IsProperArc g) :
    IsTrivialArc (𝓡∂ 2) (g '' Icc 0 1) := by
  have := MullerBigon.t2Space_halfPlane
  have := MullerBigon.secondCountableTopology_halfPlane
  have : ContractibleSpace (EuclideanHalfSpace 2) :=
    (EuclideanHalfSpace.convex (n := 2)).contractibleSpace ⟨0, by simp⟩
  have hline : IsEmbedding bpt :=
    Function.LeftInverse.isEmbedding (f := fun x : EuclideanHalfSpace 2 => x.1 1)
      bpt_val_one (continuous_coord 1) continuous_bpt
  have hend : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 → bpt ((g t).1 1) = g t := fun t ht h =>
    (eq_bpt ((Surface.HalfSpace.mem_boundary_iff _).1 ((hg.mem_boundary_iff t ht).2 h))).symm
  let γ : Path (g 0) (g 1) :=
    ⟨⟨fun t => g t, continuousOn_iff_continuous_domRestrict.1 hg.continuousOn⟩, by simp, by simp⟩
  let ρ : Path (g 0) (g 1) :=
    { toFun := fun t => bpt ((1 - (t : ℝ)) * (g 0).1 1 + (t : ℝ) * (g 1).1 1)
      continuous_toFun := continuous_bpt.comp (by fun_prop)
      source' := by simpa using hend 0 (by simp) (.inl rfl)
      target' := by simpa using hend 1 (by simp) (.inr rfl) }
  have hr : range γ = g '' Icc 0 1 := by
    ext y
    exact ⟨fun ⟨t, ht⟩ => ⟨t, t.2, ht⟩, fun ⟨t, ht, he⟩ => ⟨⟨t, ht⟩, he⟩⟩
  rw [← hr]
  exact isTrivialArc_of_homotopic_boundary (γ := γ) (ρ := ρ)
    (fun s t e => Subtype.ext (hg.injOn s.2 t.2 e))
    (fun t => (hg.mem_boundary_iff t t.2).trans (by simp)) hline
    (fun s => (Surface.HalfSpace.mem_boundary_iff _).2 (bpt_val_zero s))
    (range_subset_iff.2 fun t => mem_range_self _) (SimplyConnectedSpace.paths_homotopic γ ρ)

/-- Corner arcs of the half-plane without the origin. -/
theorem hasCornerChart_puncturedHalfPlane (κ : ℝ → puncturedHalfPlane) : HasCornerChart κ :=
  ⟨PuncturedHalfPlane.incl, PuncturedHalfPlane.isCornerChart_incl, fun _ hg hnt _ =>
    MullerBigon.isCornerCurveAt_incl hg.continuousOn hg.injOn hg.mem_boundary_iff fun h =>
      hnt (MullerBigon.isTrivialArc_of_re_neg_iff hg.continuousOn hg.injOn hg.mem_boundary_iff h)⟩

/-! ### Unions of components -/

section Summand

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 2) M'] {j : M' → M}

omit [ChartedSpace (EuclideanHalfSpace 2) M] [ChartedSpace (EuclideanHalfSpace 2) M'] in
/-- A continuous map of a connected set that meets an open and closed summand lifts to it. -/
theorem exists_lift_of_isClopen {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {f : X → M} (hf : ContinuousOn f s) (hj : IsEmbedding j) (hcl : IsClopen (range j)) {x₀ : X}
    (hx₀ : x₀ ∈ s) (h : f x₀ ∈ range j) :
    ∃ f' : X → M', ContinuousOn f' s ∧ ∀ x ∈ s, j (f' x) = f x := by
  have hall : ∀ x ∈ s, f x ∈ range j := fun x hx =>
    (hs.image f hf).subset_isClopen hcl ⟨_, mem_image_of_mem f hx₀, h⟩ (mem_image_of_mem f hx)
  have : Nonempty M' := ⟨h.choose⟩
  choose! f' hf' using hall
  exact ⟨f', hj.isInducing.continuousOn_iff.2 (hf.congr hf'), hf'⟩

/-- A lift of a proper arc is a proper arc. -/
theorem IsProperArc.of_lift (hb : ∀ x, j x ∈ (𝓡∂ 2).boundary M ↔ x ∈ (𝓡∂ 2).boundary M')
    {g : ℝ → M} (hg : IsProperArc g) {g' : ℝ → M'} (hc : ContinuousOn g' (Icc 0 1))
    (he : ∀ t ∈ Icc (0 : ℝ) 1, j (g' t) = g t) : IsProperArc g' :=
  ⟨hc, fun s hs t ht e => hg.injOn hs ht (by rw [← he s hs, ← he t ht, e]), fun t ht => by
    rw [← hb, he t ht]
    exact hg.mem_boundary_iff t ht⟩

/-- Corner arcs of a surface from those of a union of components. -/
theorem hasCornerChart_of_summand (hj : IsEmbedding j) (hcl : IsClopen (range j))
    (hb : ∀ x, j x ∈ (𝓡∂ 2).boundary M ↔ x ∈ (𝓡∂ 2).boundary M') {κ : ℝ → M} (hκ : IsProperArc κ)
    (h0 : κ 0 ∈ range j) (h : ∃ ψ, IsCornerCurveAt (𝓡∂ 2) ψ (κ '' Icc 0 1))
    (H : ∀ κ' : ℝ → M', IsProperArc κ' → (∃ ψ, IsCornerCurveAt (𝓡∂ 2) ψ (κ' '' Icc 0 1)) →
      HasCornerChart κ') : HasCornerChart κ := by
  have himg : ∀ {f : ℝ → M} {f' : ℝ → M'}, (∀ t ∈ Icc (0 : ℝ) 1, j (f' t) = f t) →
      f '' Icc 0 1 = j '' (f' '' Icc 0 1) := fun he => by
    rw [image_image]
    exact image_congr fun t ht => (he t ht).symm
  obtain ⟨κ', hκc, hκe⟩ := exists_lift_of_isClopen isPreconnected_Icc hκ.continuousOn hj hcl
    (left_mem_Icc.2 zero_le_one) h0
  rw [himg hκe, exists_isCornerCurveAt_image_iff hj hcl hb] at h
  obtain ⟨ψ, hψ, hall⟩ := H κ' (hκ.of_lift hb hκc hκe) h
  refine ⟨j ∘ ψ, hψ.image_summand hj hcl hb, fun g hg hnt ⟨r, G, hG, h₀, h₁, hGb⟩ => ?_⟩
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by simp
  obtain ⟨G', hGc, hGe⟩ := exists_lift_of_isClopen (isPreconnected_Icc.prod isPreconnected_Icc) hG
    hj hcl h10 (by
      rw [h₁ 0 (by simp), ← hκe _ (turn_mem (by simp))]
      exact mem_range_self _)
  have hg'e : ∀ t ∈ Icc (0 : ℝ) 1, j (G' (0, t)) = g t := fun t ht =>
    (hGe _ ⟨by simp, ht⟩).trans (h₀ t ht)
  have hg'c : ContinuousOn (fun t => G' (0, t)) (Icc (0 : ℝ) 1) :=
    hGc.comp (Continuous.prodMk_right 0).continuousOn fun t ht => ⟨by simp, ht⟩
  rw [himg hg'e, isTrivialArc_image_iff hj hcl hb] at hnt
  rw [himg hg'e, isCornerCurveAt_image_iff hj hcl hb]
  refine hall _ (hg.of_lift hb hg'c hg'e) hnt ⟨r, G', hGc, fun t _ => rfl, fun t ht => ?_,
    fun b s hs => (hb _).1 ?_⟩
  · refine hj.injective ?_
    rw [hGe _ ⟨by simp, ht⟩, h₁ t ht, hκe _ (turn_mem ht)]
  · rw [hGe _ ⟨hs, endTime_mem b⟩]
    exact hGb b s hs

end Summand

/-- **Corner arcs of a punctured bordered surface.**  The embedded arcs parallel to a corner arc
that are not trivial are corner arcs at one puncture. -/
theorem hasCornerChart_of_isPuncturedBordered {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (hS : IsPuncturedBordered o) {κ : ℝ → S}
    (hκ : IsProperArc κ) (h : ∃ ψ, IsCornerCurveAt (𝓡∂ 2) ψ (κ '' Icc 0 1)) :
    HasCornerChart κ := by
  have hx : κ 0 ∈ (𝓡∂ 2).boundary S := (hκ.mem_boundary_iff 0 (by simp)).2 (.inl rfl)
  have hclo := Surface.isClopen_connectedComponent (κ 0)
  let C : TopologicalSpace.Opens S := ⟨connectedComponent (κ 0), hclo.isOpen⟩
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hC := hS.restrictOpens_of_isClosed C hclo.isClosed ⟨κ 0, mem_connectedComponent, hx⟩
  have hbC : ∀ z : C, (z : S) ∈ (𝓡∂ 2).boundary S ↔ z ∈ (𝓡∂ 2).boundary C := fun z =>
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.symm
  -- a model of the component
  have key : ∀ {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 2) M']
      [IsManifold (𝓡∂ 2) ∞ M'] (Φ : M' ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ C),
      (∀ κ' : ℝ → M', IsProperArc κ' → (∃ ψ, IsCornerCurveAt (𝓡∂ 2) ψ (κ' '' Icc 0 1)) →
        HasCornerChart κ') → HasCornerChart κ := by
    intro M' _ _ _ Φ H
    have hr : range (fun z => (Φ z : S)) = connectedComponent (κ 0) := by
      rw [show (fun z => (Φ z : S)) = Subtype.val ∘ Φ from rfl, range_comp,
        show range Φ = univ from Φ.surjective.range_eq, image_univ, Subtype.range_coe]
      rfl
    refine hasCornerChart_of_summand (j := fun z => (Φ z : S))
      (IsEmbedding.subtypeVal.comp Φ.toHomeomorph.isEmbedding) (hr ▸ hclo) (fun z => ?_) hκ
      (hr ▸ mem_connectedComponent) h H
    rw [hbC, ← (Φ.isLocalDiffeomorph).preimage_boundary (by simp)]
    rfl
  rcases hC.exists_idealTriangulation_isSmooth_or_halfPlane ⟨⟨κ 0, mem_connectedComponent⟩,
      (hbC _).1 hx⟩ (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation) with
    ⟨F, E, lam, hlam⟩ | ⟨Φ, -⟩ | ⟨V, Φ, hV, -⟩
  · have : Fact (SideLeTwo lam.side) := ⟨lam.sideLeTwo⟩
    have := lam.finite_faces
    obtain ⟨Θ, -, -⟩ := hlam.exists_diffeomorph_idealRealization_faceMap
    refine key Θ fun κ' hκ' h' => ?_
    have : Nonempty F := (IdealRealization.exists_rep (κ' 0)).nonempty
    exact hasCornerChart_idealRealization lam.side_surjective hκ' h'
  · exact key Φ.symm fun κ' _ ⟨_, ψ, hψ, _⟩ =>
      ⟨ψ, hψ, fun g hg hnt _ => absurd (isTrivialArc_halfPlane hg) hnt⟩
  · obtain rfl : V = puncturedHalfPlane := SetLike.coe_injective hV
    exact key Φ.symm fun κ' _ _ => hasCornerChart_puncturedHalfPlane κ'

end Published.Links.MullerDiagram

end
