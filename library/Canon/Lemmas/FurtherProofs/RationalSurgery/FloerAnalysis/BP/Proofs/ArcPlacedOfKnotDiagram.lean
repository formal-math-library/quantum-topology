/-
A Heegaard diagram of a knot with any number of pairs of basepoints is arc placed.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Lemmas.FloerAnalysis.BP.Proofs.HalfDiscShadow
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotDiagramPlaced
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.Proofs.SurfaceSplitting

/-!
# Knot diagrams are arc placed

The interior of the lower handlebody of a diagram of a knot is the low side of a node.  The half
disc of each arc of the knot gives its interval of angles and its shadow, and the directions in
which the knot crosses the surface tell which end of the interval is at `w`.

## Main results

* `FloerAnalysis.BP.isArcPlaced_of_isKnotDiagram`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP
open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3} {g : ℕ} {H₁ H₂ : Set M.carrier}

/-- The interior of the lower handlebody of a splitting along a smoothly embedded surface is a
side. -/
theorem isSide_interior_fst [ConnectedSpace M.carrier] {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] (h : Manifold3.IsHeegaardSplitting g H₁ H₂)
    {ι : S → M.carrier} (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : IsEmbedding ι)
    (hd : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p)) (hr : range ι = H₁ ∩ H₂) :
    IsSide (interior H₁) := by
  obtain ⟨N, -, -, hN⟩ := Bridge.exists_node_of_isSmoothHeegaardSplitting
    (Grid.isSmoothHeegaardSplitting_of_isEmbedding h hι hemb hd hr)
  have hlow : N.middle.lowSide = interior H₁ := by
    rw [interior_fst_eq h, ← hN, compl_compl]
  exact ⟨N, hlow ▸ Relation.ReflTransGen.refl⟩

/-- Two angles of one point of an embedded knot have the same nearby points. -/
private theorem toCircle_add {K : Knot.Link (𝓡 3) M.carrier 1} (hK : IsEmbedding (K.toCircle 0))
    {θ s : ℝ} (h : K.toCircle 0 (Circle.exp θ) = K 0 s) (u : ℝ) :
    K.toCircle 0 (Circle.exp (θ + u)) = K 0 (s + u) := by
  rw [← K.toCircle_exp 0 s] at h
  rw [← K.toCircle_exp 0 (s + u), Circle.exp_add, Circle.exp_add, hK.injective h]

/-- A diagram of a knot is arc placed at the interior of its lower handlebody, once its circles
bound discs off the knot in the two handlebodies. -/
theorem isArcPlaced_of_isKnotDiagram [ConnectedSpace M.carrier] {D : PointedDiagram}
    {z : Fin D.k → D.Surface} {K : Knot.Link (𝓡 3) M.carrier 1} {ι : D.Surface → M.carrier}
    (hD : HeegaardFloer.IsComplexHeegaardDiagram (Manifold.Orientation.ofOther M.orientation)
      D.genus D.k H₁ H₂ (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι)
    (hK : Manifold3.IsKnotDiagram D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) (ι ∘ z) K)
    (hlower : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier),
      range F ⊆ H₁ \ range (K.toCircle 0) ∧
        ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = ι (D.lower i u))
    (hupper : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier),
      range F ⊆ H₂ \ range (K.toCircle 0) ∧
        ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = ι (D.upper i u)) :
    IsArcPlaced D (range z) (K.toCircle 0) (interior H₁) ι := by
  obtain ⟨hpl, hout, hin, hinter⟩ := isPlaced_of_isKnotDiagram hD hK hlower hupper
  have h := hD.complexStructure
  have hs := h.isHeegaardSplitting
  obtain ⟨hcl, -⟩ := closure_interior_fst hs
  have hU : interior H₁ = H₂ᶜ := interior_fst_eq hs
  have hKe : IsEmbedding (K.toCircle 0) := (K.isSmoothEmbedding_toCircle 0).isEmbedding
  have hcar : K.carrier = range (K.toCircle 0) := by
    rw [Knot.Link.carrier_eq_iUnion_range_toCircle]
    ext q
    simp [Fin.exists_fin_one]
  have hmark : ∀ {θ : ℝ}, K.toCircle 0 (Circle.exp θ) ∈ H₁ →
      K.toCircle 0 (Circle.exp θ) ∈ H₂ →
      (∃ j, K.toCircle 0 (Circle.exp θ) = ι (D.w j)) ∨
        ∃ j, K.toCircle 0 (Circle.exp θ) = ι (z j) := fun {θ} h1 h2 => by
    rcases hK.carrier_inter.le ⟨hcar.ge (mem_range_self _), h1, h2⟩ with ⟨j, hj⟩ | ⟨j, hj⟩
    exacts [Or.inl ⟨j, hj.symm⟩, Or.inr ⟨j, hj.symm⟩]
  -- the knot next to the basepoints
  have hcrossw : ∀ {θ : ℝ} {j}, K.toCircle 0 (Circle.exp θ) = ι (D.w j) →
      ∀ᶠ u in 𝓝[>] (0 : ℝ), K.toCircle 0 (Circle.exp (θ - u)) ∉ H₂ ∧
        K.toCircle 0 (Circle.exp (θ + u)) ∉ H₁ := fun {θ j} hθ => by
    obtain ⟨s, t, ε, hε, hs', -, hu⟩ := hK.crosses j
    filter_upwards [Ioo_mem_nhdsGT hε] with u hu'
    rw [sub_eq_add_neg, toCircle_add hKe (hθ.trans hs'.symm) (-u),
      toCircle_add hKe (hθ.trans hs'.symm) u, ← sub_eq_add_neg]
    exact ⟨(hu u hu').1, (hu u hu').2.1⟩
  have hcrossz : ∀ {θ : ℝ} {j}, K.toCircle 0 (Circle.exp θ) = ι (z j) →
      ∀ᶠ u in 𝓝[>] (0 : ℝ), K.toCircle 0 (Circle.exp (θ - u)) ∉ H₁ ∧
        K.toCircle 0 (Circle.exp (θ + u)) ∉ H₂ := fun {θ j} hθ => by
    obtain ⟨s, t, ε, hε, -, ht', hu⟩ := hK.crosses j
    filter_upwards [Ioo_mem_nhdsGT hε] with u hu'
    rw [sub_eq_add_neg, toCircle_add hKe (hθ.trans ht'.symm) (-u),
      toCircle_add hKe (hθ.trans ht'.symm) u, ← sub_eq_add_neg]
    exact (hu u hu').2.2
  have hinside : ∀ {θ θ' : ℝ}, θ < θ' →
      ∀ᶠ u in 𝓝[>] (0 : ℝ), θ + u ∈ Icc θ θ' ∧ θ' - u ∈ Icc θ θ' := fun {θ θ'} hlt => by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hlt)] with u hu'
    exact ⟨⟨by linarith [hu'.1], by linarith [hu'.2]⟩, by linarith [hu'.2], by linarith [hu'.1]⟩
  have hcirc : ∀ (c : Fin D.d → Circle → D.Surface),
      ι '' ⋃ j, range (c j) = Manifold3.circleSet
        fun i => ι ∘ c (Fin.cast D.genus_add_k_sub_one i) := fun c => by
    ext q
    simp only [Manifold3.circleSet, image_iUnion, mem_iUnion, range_comp]
    exact ⟨fun ⟨j, hj⟩ => ⟨Fin.cast D.genus_add_k_sub_one.symm j, by simpa using hj⟩,
      fun ⟨i, hi⟩ => ⟨_, hi⟩⟩
  refine { toIsPlaced := hpl
           isSide := isSide_interior_fst hs h.contMDiff h.isEmbedding h.injective_mfderiv
             h.range_eq
           crossesOut := hout
           crossesIn := hin
           inter_eq := hinter
           lower_arc := fun i => ?_
           upper_arc := fun i => ?_ }
  · obtain ⟨F, hF, -, hFB, hFK, hcov⟩ := hK.lower_arcs
    have hwi := hK.carrier_inter.ge (Or.inl (mem_range_self i))
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov ⟨hwi.1, hwi.2.1⟩)
    obtain ⟨θ, θ', hlt, hends, hendsB, hA, hB, hsh⟩ := exists_hasShadow_of_halfDisc
      (avoid := ⋃ j, range (D.lower j)) hKe h.isEmbedding h.range_eq.ge (hF j).1
      ((hF j).2.trans sdiff_subset)
      (by rw [hcirc]; exact disjoint_left.2 fun q hq => ((hF j).2 hq).2)
      (fun x => hFB j x) (fun x => by rw [← hcar]; exact hFK j x)
    have hfirst : ∀ l, K.toCircle 0 (Circle.exp θ) ≠ ι (D.w l) := fun l hl => by
      obtain ⟨u, hu, hu'⟩ := ((hcrossw hl).and (hinside hlt)).exists
      exact hu.2 (hA _ hu'.1)
    obtain ⟨x, hx⟩ := hj
    refine ⟨θ, θ', hlt, ?_, ?_, fun s hs => hU ▸ hB s hs, hcl.symm ▸ hsh⟩
    · obtain ⟨l, hl⟩ := (hmark (hA θ (left_mem_Icc.2 hlt.le)) hendsB.1).resolve_left
        fun ⟨l, hl⟩ => hfirst l hl
      exact hl ▸ mem_image_of_mem ι (mem_range_self l)
    · rcases hends x (hcar.le (hx ▸ hwi.1)) (hx ▸ hwi.2.2) with e1 | e1
      · exact absurd (e1.symm.trans hx) (hfirst i)
      · exact e1.symm.trans hx
  · obtain ⟨F, hF, -, hFB, hFK, hcov⟩ := hK.upper_arcs
    have hwi := hK.carrier_inter.ge (Or.inl (mem_range_self i))
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov ⟨hwi.1, hwi.2.2⟩)
    obtain ⟨θ, θ', hlt, hends, hendsB, hA, hB, hsh⟩ := exists_hasShadow_of_halfDisc
      (avoid := ⋃ j, range (D.upper j)) hKe h.isEmbedding
      (show H₂ ∩ H₁ ⊆ range ι by rw [inter_comm]; exact h.range_eq.ge) (hF j).1
      ((hF j).2.trans sdiff_subset)
      (by rw [hcirc]; exact disjoint_left.2 fun q hq => ((hF j).2 hq).2)
      (fun x => hFB j x) (fun x => by rw [← hcar]; exact hFK j x)
    have hlast : ∀ l, K.toCircle 0 (Circle.exp θ') ≠ ι (D.w l) := fun l hl => by
      obtain ⟨u, hu, hu'⟩ := ((hcrossw hl).and (hinside hlt)).exists
      exact hu.1 (hA _ hu'.2)
    obtain ⟨x, hx⟩ := hj
    refine ⟨θ, θ', hlt, ?_, ?_, fun s hs => hcl.symm ▸ hB s hs,
      (show (interior H₁)ᶜ = H₂ by rw [hU, compl_compl]).symm ▸ hsh⟩
    · obtain ⟨l, hl⟩ := (hmark hendsB.2 (hA θ' (right_mem_Icc.2 hlt.le))).resolve_left
        fun ⟨l, hl⟩ => hlast l hl
      exact hl ▸ mem_image_of_mem ι (mem_range_self l)
    · rcases hends x (hcar.le (hx ▸ hwi.1)) (hx ▸ hwi.2.1) with e1 | e1
      · exact e1.symm.trans hx
      · exact absurd (e1.symm.trans hx) (hlast i)

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
