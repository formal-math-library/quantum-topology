/-
The least generator of the cores from ribbons about loops.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.DualCircles
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.FrameLoops
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.PlainCore
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.PlainFamily
import Canon.Lemmas.FurtherProofs.ContactClass.SurfacePage.Proofs.ThinPage
import Canon.Lemmas.FurtherProofs.ContactClass.SurfacePage.RibbonReach

/-!
# The least generator from ribbons about loops

Loops on the surface of a surgery on a binding cross the lower circles and the circles of a disc
family at their middles.  A thin ribbon about the loops is a free page at each vertex whose upper
circles are those of the disc family, wound off the ribbon.  So if the class on the middles is not
zero at the vertices with this free page, then the least generator of the cores has the structure of
this class and is a cycle that is no boundary.

## Main results

* `FurtherProofs.ContactClass.BookFrame.IsDiscFamily.eventually_hasLeastClass`: for thin ribbons.
* `FurtherProofs.ContactClass.BookFrame.IsFrame.hasLeastClass`: for a frame.
-/

open Set Filter Function HeegaardFloer Manifold3 Manifold3.TunnelFilling FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame Topology
open FurtherProofs.FloerNaturality
open scoped Manifold ContDiff Real ENNReal ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {V : Fin (B.number + 1) → Circle → B.Surface} {T : Fin B.number → ℝ × ℝ → B.Surface}
  {h x : Fin B.number → ℝ}

/-- The surface of a pointed diagram is that of each analytic diagram with the same body outside, up
to the complex structure. -/
theorem exists_diffeomorph_of_lowerBody {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} (hD : 0 < D.genus + 1 - 1) {g : ℕ}
    (hg : 0 < g + 1 - 1) {H : Set Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {ι : S → Y} {α β : Fin (g + 1 - 1) → Circle → S} {w : S}
    (h : IsComplexHeegaardDiagram o g 1 D.lowerBody H (fun i => ι ∘ α i) (fun i => ι ∘ β i)
      (fun _ => ι w) ι) :
    ∃ e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface,
      IsOrientationPreservingOn e univ ∧ ∀ x, D.inclusion (e x) = ι x := by
  have hs := D.isDiagram.complexStructure
  have : ConnectedSpace Y := hs.isHeegaardSplitting.connectedSpace
  let M : Canon.ClosedOrientedManifold 3 := { carrier := Y, orientation := o.toOther }
  have : Nonempty S := ⟨w⟩
  exact MOV.exists_diffeomorph_of_isPlaced_isSide
    (BP.isSide_interior_fst (M := M) hs.isHeegaardSplitting hs.contMDiff hs.isEmbedding
      hs.injective_mfderiv hs.range_eq)
    (MOV.isPlaced_of_isComplexHeegaardDiagram (M := M)
      (D := PointedDiagram.ofComplex (a := α) (b := β) (w' := fun _ => w) h hg
        (fun _ _ => ⟨rfl, rfl⟩) fun _ => rfl) h)
    (MOV.isPlaced_of_isComplexHeegaardDiagram (M := M) (D := AnalyticBridge.pointed D hD)
      D.isDiagram)

/-- **The least generator from ribbons about loops.** -/
theorem BookFrame.IsDiscFamily.eventually_hasLeastClass [Fact (1 ≤ (3 : ℝ≥0∞))] [NeZero B.number]
    (hV : IsDiscFamily F V T h x)
    (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ) (hF : B.IsFrame F) {N : ℕ}
    (htip : HasTipsBeside F (Fin.last B.number) N) (hN : 0 < N) {A : C(B.Surface, Circle)}
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p)))
    (hA : IsFrameAngle F (Fin.last B.number) A) {c : Fin (B.number + 1) → Circle}
    (hc : IsLeastTuple F A c) {n : ℕ} (hn : 2 ≤ n) {s₁ : ℝ} (hs₁ : s₁ ∈ Ioo (F.s₀ - π) 0)
    {g : Fin B.number → ℝ → B.Surface} {χ : ℂ → B.Surface} {a : Fin B.number × Bool → ℂ}
    (hg : IsLoopSystem (E := ℂ) g (F.band F.μ (s₁, returnHeight n (1 + 1 / 2))) χ a T)
    (hgu : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ i, g k u ∈ range (F.lower i) ↔ i = k.castSucc ∧ u = 1 / 2) ∧
      (∀ i, g k u ∈ range (V i) ↔ i = k.castSucc ∧ u = 1 / 2) ∧ g k u ∉ range F.long ∧
      (A (g k u) : ℂ).im < 0)
    {U : Set B.Surface} {ε r : ℝ} {f : B.Surface → ℝ}
    (hf : IsSurfaceRibbon (E := ℂ) T (⋃ k, g k '' Icc 0 1) U ε r f) (hr : 0 < r) (hε : 0 < ε)
    (s : X.SpinClass) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      (∀ v : FloerVertex (reversedBased X.orientation
        (B.inclusion (F.band F.μ (s₁, returnHeight n (1 + 1 / 2))))) Flavour.hat s,
        v.diagram.lowerBody = tunnelExterior (backTube B.tube) B.tunnel →
        v.diagram.upperBody = tunnelBody (backTube B.tube) B.tunnel →
        HasFreePage v.diagram (B.inclusion '' {x ∈ U | f x < τ})
          (fun k => B.inclusion ∘ ribbonStrip (T k) 2 τ) →
        ∃ e, IsVertexClassOn v (middles v.diagram fun k => B.inclusion ∘ ribbonStrip (T k) 2 τ) e ∧
          e ≠ 0) →
      HasLeastClass F c n s := by
  have hπ := Real.pi_pos
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  obtain ⟨⟨hb1, hb2⟩, -⟩ := bumpPoint_height (n := n) (j := 1) hn
  rw [Nat.cast_one] at hb1 hb2
  set t := returnHeight n (1 + 1 / 2)
  have ht1 : |t| < 1 := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hlow := fun k u hu => (hgu k u hu).1
  have hup := fun k u hu => (hgu k u hu).2.1
  obtain ⟨W, hW, hgW, hplain⟩ := hV.exists_isPlainFamily hF (t := t) (s₁ := s₁) ⟨hb1.le, hb2⟩
    ⟨by linarith [hs₁.1], hs₁.2⟩ hg.apply_half hlow hup fun k u hu => (hgu k u hu).2.2.1
  have hΓW : ⋃ k, g k '' Icc 0 1 ⊆ W := iUnion_subset fun k => by
    rintro _ ⟨u, hu, rfl⟩
    exact hgW k u hu
  have ha := hV.isDualFamily_lower hlow
  have hb := hV.isDualFamily_upper hup
  have harc : Disjoint (heightArc F t s₁) (circleSet F.lower ∪ circleSet V) :=
    disjoint_union_right.2 ⟨hA.disjoint_heightArc ht1 hs₁.2, hV.disjoint_heightArc ⟨hb1.le, hb2⟩⟩
  filter_upwards [hg.eventually_isFreePage hf hr hε ha hb (fun _ => two_pos) fun k =>
      hasLocalDegree_of_signedArea_pos (hV.isLocalDiffeomorphAt k) (hV.signedArea_pos k),
    hf.eventually_mem hε isClosed_univ hW (inter_subset_right.trans hΓW),
    hg.eventually_exists_isPreconnected (ha.isLoopCut hg) (hb.isLoopCut hg) hf hr hε
      (isCompact_heightArc F t s₁).isClosed harc, Ioo_mem_nhdsGT hε] with τ hfree hsub hJ hτ hC
  have hclo : closure {x ∈ U | f x < τ} = {x ∈ U | f x ≤ τ} := hf.closure_eq hτ.1 hτ.2.le
  obtain ⟨G, hG⟩ : ∃ G : Fin (B.number + 1) → ℂ → B.Surface,
      ∀ k, G k.castSucc = ribbonStrip (T k) 2 τ :=
    ⟨Fin.snoc (α := fun _ => ℂ → B.Surface) (fun k => ribbonStrip (T k) 2 τ) fun _ => g 0 0,
      fun k => Fin.snoc_castSucc ..⟩
  have hpage := hfree G hG
  have hΓ : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, g k u ∈ closure {x ∈ U | f x < τ} := fun k u hu => by
    have h1 : g k u ∈ ⋃ k, g k '' Icc 0 1 := mem_iUnion.2 ⟨k, u, hu, rfl⟩
    exact subset_closure ⟨hf.subset h1, ((hf.eq_zero_iff _ (hf.subset h1)).2 h1).trans_lt hτ.1⟩
  refine hF.hasLeastClass_of_plain hρ htip hN hAρ hA hc hn (hplain _
    (hclo ▸ fun x hx => hsub x ⟨hx.1, mem_univ x⟩ hx.2)
    isClosed_closure (hg.apply_zero 0 ▸ hΓ 0 0 (by simp)) hpage.isPreconnected_upper) hs₁.1
    (fun i => hV.boundsSingularDisc hF i)
    (hclo ▸ fun q hq => hJ q ⟨hq.1.1, hq.2⟩ hq.1.2)
    (G := fun k => B.inclusion ∘ ribbonStrip (T k) 2 τ) (fun j hj => ?_)
    fun φ hφ v h₁ h₂ h₃ h₄ => hC v h₁ h₂ ?_
  · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 (hT.index_eq ▸ hj)
    have hu : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    refine ⟨k, g k (1 / 2), ⟨hΓ k _ hu, (hup k _ hu _).2 ⟨rfl, rfl⟩⟩, ?_, (hgu k _ hu).2.2.2⟩
    rw [hg.apply_half]
    simp [ribbonStrip]
  -- the page at the vertex
  have hd : 0 < v.diagram.genus := by
    obtain ⟨i, -⟩ := h₃.ge (mem_range_self 0)
    exact i.pos
  obtain ⟨e, he, heι⟩ := exists_diffeomorph_of_lowerBody (D := v.diagram) (g := B.number + 1) hd
    B.number.succ_pos (h₁ ▸ hF.isComplexHeegaardDiagram_core (w := F.bumpPoint 2 1) fun h =>
      F.bumpPoint_notMem one_lt_two (h.imp_left .inl))
  have hz : v.diagram.basepoint = e (F.band F.μ (s₁, t)) :=
    v.diagram.isDiagram.complexStructure.isEmbedding.injective (by
      rw [heι]
      exact v.inclusion_basepoint)
  simpa only [hG] using (hpage.moved φ hφ).hasFreePage (Fin.castSucc_injective _) F.lower_disjoint e
    he heι hz h₃ h₄

/-- The least generator of a frame, from the classes at the vertices with a free page. -/
theorem BookFrame.IsFrame.hasLeastClass [Fact (1 ≤ (3 : ℝ≥0∞))] [NeZero B.number]
    (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ) (hF : B.IsFrame F) {N : ℕ}
    (htip : HasTipsBeside F (Fin.last B.number) N) (hN : 0 < N) {A : C(B.Surface, Circle)}
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p)))
    (hA : IsFrameAngle F (Fin.last B.number) A) {c : Fin (B.number + 1) → Circle}
    (hc : IsLeastTuple F A c) {n : ℕ} (hn : 2 ≤ n) (s : X.SpinClass)
    (hC : ∀ (V : Fin (B.number + 1) → Circle → B.Surface) (T : Fin B.number → ℝ × ℝ → B.Surface)
      (h x : Fin B.number → ℝ), IsDiscFamily F V T h x →
      ∃ Z : Set B.Surface, IsClosed Z ∧ Disjoint Z (range (F.lower (Fin.last B.number))) ∧
        ∀ᶠ s₁ in 𝓝[<] (0 : ℝ), ∀ (g : Fin B.number → ℝ → B.Surface) (χ : ℂ → B.Surface)
          (a : Fin B.number × Bool → ℂ),
          IsLoopSystem (E := ℂ) g (F.band F.μ (s₁, returnHeight n (1 + 1 / 2))) χ a T →
          (∀ k, ∀ u ∈ Icc (0 : ℝ) 1,
            (∀ i, g k u ∈ range (F.lower i) ↔ i = k.castSucc ∧ u = 1 / 2) ∧
            (∀ i, g k u ∈ range (V i) ↔ i = k.castSucc ∧ u = 1 / 2) ∧ g k u ∉ range F.long ∧
            (A (g k u) : ℂ).im < 0 ∧ (g k u ∉ Z ∨ ∃ s ∈ Ioo (-(π / 2)) (π / 2),
              B.inclusion (g k u) = B.tunnel k (sidePoint (h k) (Circle.exp s)))) →
          ∃ N ∈ 𝓝ˢ (⋃ k, g k '' Icc 0 1), ∀ U ⊆ N, ∀ (ε r : ℝ) (f : B.Surface → ℝ), 0 < ε → 0 < r →
            IsSurfaceRibbon (E := ℂ) T (⋃ k, g k '' Icc 0 1) U ε r f → ∀ᶠ τ in 𝓝[>] (0 : ℝ),
            ∀ v : FloerVertex (reversedBased X.orientation
              (B.inclusion (F.band F.μ (s₁, returnHeight n (1 + 1 / 2))))) Flavour.hat s,
              v.diagram.lowerBody = tunnelExterior (backTube B.tube) B.tunnel →
              v.diagram.upperBody = tunnelBody (backTube B.tube) B.tunnel →
              HasFreePage v.diagram (B.inclusion '' {x ∈ U | f x < τ})
                (fun k => B.inclusion ∘ ribbonStrip (T k) 2 τ) →
              ∃ e, IsVertexClassOn v
                (middles v.diagram fun k => B.inclusion ∘ ribbonStrip (T k) 2 τ) e ∧ e ≠ 0) :
    HasLeastClass F c n s := by
  have hπ := Real.pi_pos
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have : T2Space B.Surface := B.toLevel.toHomeomorph.symm.t2Space
  obtain ⟨V, T, h, x, hV⟩ := hF.exists_isDiscFamily
  obtain ⟨Z, hZ, hZl, hC⟩ := hC V T h x hV
  obtain ⟨⟨hb1, hb2⟩, -⟩ := bumpPoint_height (n := n) (j := 1) hn
  rw [Nat.cast_one] at hb1 hb2
  have hs₀ : F.s₀ < π := by
    rw [hF.s₀_eq]
    exact B.isUpperBands.angle_mem.2
  obtain ⟨s₁, ⟨g, χ, a, hg, hgu⟩, hC, hs₁⟩ := ((hV.exists_isLoopSystem hF hA hAρ
    (t := returnHeight n (1 + 1 / 2)) ⟨by linarith, by linarith⟩ hZ hZl).and
      (hC.and (Ioo_mem_nhdsLT (by linarith : F.s₀ - π < 0)))).exists
  obtain ⟨M, hM, hC⟩ := hC g χ a hg hgu
  obtain ⟨U, ε, r, f, hU, hε, hr, -, hf⟩ := hg.exists_isSurfaceRibbon
    (by simp [Complex.finrank_real_complex]) hM one_pos
  obtain ⟨τ, h₁, h₂⟩ := ((hV.eventually_hasLeastClass hρ hF htip hN hAρ hA hc hn hs₁ hg
    (fun k u hu => ⟨(hgu k u hu).1, (hgu k u hu).2.1, (hgu k u hu).2.2.1, (hgu k u hu).2.2.2.1⟩)
    hf hr hε s).and (hC U hU ε r f hε hr hf)).exists
  exact h₁ h₂

end FurtherProofs.ContactClass

end
