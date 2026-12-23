/-
The diagram of a side of a three-manifold with a one-handle.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Transport
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.PlacedMoves
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Successor
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.FlatCut
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.NeckTube
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.TubedFamilies
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.NeckSplitting
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.PlacedSplitting

/-!
# The diagram of a side with a one-handle

A one-handle joins two components of a link in a three-manifold.  Its feet are a basepoint and a
further point of a diagram of the link.  The side of the diagram is completed by half of the handle
to a side of the new manifold, and the diagram with a tube is placed there.

## Main results

* `FurtherNotions.KnotFloer.exists_isFlowMovable_neckSide`: the side.
* `FurtherNotions.KnotFloer.exists_isNeckSurface`: the diagram.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KnotFloer

open FurtherProofs.RibbonDiagrams FurtherProofs.InvolutiveCobordism FloerAnalysis
open FloerAnalysis.MOV Canon Bridge.Stable FloerAnalysis.Link

variable {M N : Canon.ClosedOrientedManifold 3} {l : ℕ}
  {i : N.carrier → M.carrier} {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N.carrier}
  {b : Bool → EuclideanSpace ℝ (Fin 3) → M.carrier} {a : Bool → Fin (l + 1)}
  {L : Knot.Link (𝓡 3) M.carrier (l + 1)} {L' : Knot.Link (𝓡 3) N.carrier l}

/-- A side is a splitting set of a Morse function. -/
theorem exists_isSplittingSet_of_isSide {U : Set M.carrier} (hU : IsSide U) :
    ∃ f, IsMorseFunction (𝓡 3) f ∧ IsSplittingSet f U := by
  obtain ⟨N₀, hN₀⟩ := hU
  induction hN₀ with
  | refl =>
    obtain ⟨f, hf, hs, -⟩ := N₀.middle.exists_isMorseFunction_isSplittingSet
    exact ⟨f, hf, hs⟩
  | tail _ hs ih =>
    obtain ⟨ψ, Y, -, hψ, rfl⟩ := hs
    obtain ⟨f, hf, X, k, hs, rfl⟩ := ih
    refine ⟨_, FurtherTheory.FloerNaturality.isMorseFunction_comp_symm (hψ.timeDiffeo 1) hf, _, _,
      FurtherTheory.FloerNaturality.isSplitting_pushField (hψ.timeDiffeo 1) hf.1 hs, ?_⟩
    exact ((hψ.timeDiffeo 1).toHomeomorph.image_eq_preimage_symm {x | k x < 0}).symm

/-- **The side with half of a neck.**  A side which is a half-space in both balls of a neck is
completed by half of the neck to a side of the next genus. -/
theorem exists_isFlowMovable_neckSide [ConnectedSpace M.carrier] [ConnectedSpace N.carrier]
    (h : IsLinkNeck i G b a L L') {U : Set M.carrier} (hU : IsSide U)
    (hb : ∀ c, ∀ y ∈ ball 0 1, b c y ∈ U ↔ y 0 < 0) :
    ∃ (N₁ : SplittingNode M) (N₂ : SplittingNode N), IsFlowMovable 3 N₁.middle.lowSide U ∧
      IsFlowMovable 3 N₂.middle.lowSide (neckSide i G U) ∧ N₂.genus = N₁.genus + 1 := by
  obtain ⟨f₀, hf₀, hs₀⟩ := exists_isSplittingSet_of_isSide hU
  obtain ⟨f, k, X, c, r, hr, hf, hs, rfl, hlin⟩ := exists_isSplitting_eq_coord_balls hf₀ hs₀
    h.contMDiffOn_ball h.injOn_ball h.bijective_mfderiv_ball h.disjoint_ball hb
  obtain ⟨f', hf', hg', hV⟩ := exists_isSplittingSet_of_isNeck (h.scale hr).toIsNeck hr.1 hf hs
    (c := c) fun j y hy => by
      have h1 : r • y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le]
        exact mul_lt_of_lt_one_right hr.1 (mem_ball_zero_iff.1 hy)
      exact hlin j _ h1
  have hset : {x | (x ∉ (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => G (r * p.1, p.2)) ''
      ({0} ×ˢ univ) ∧ k (i x) < 0) ∨ ∃ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        x = G (r * 0, v) ∧ v.1 0 < 0} = neckSide i G {x | k x < 0} := by
    have h1 : (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => G (r * p.1, p.2)) ''
        ({0} ×ˢ univ) = G '' ({0} ×ˢ univ) := image_congr fun p hp => by
      rw [show p.1 = 0 from hp.1, mul_zero, ← show p.1 = 0 from hp.1]
    rw [h1, mul_zero]
    rfl
  obtain ⟨H₁, m₁, h₁, hg₁⟩ := IsSplittingSet.exists_middleSurface hf ⟨X, k, hs, rfl⟩
  obtain ⟨H₂, m₂, h₂, hg₂⟩ := IsSplittingSet.exists_middleSurface hf' hV
  refine ⟨⟨H₁, m₁⟩, ⟨H₂, m₂⟩, IsFlowMovable.symm h₁, hset ▸ IsFlowMovable.symm h₂, ?_⟩
  have h3 : ((⟨H₁, m₁⟩ : SplittingNode M).genus : ℤ) = H₁.toLinearZeroFlow.genus :=
    SplittingNode.coe_genus _
  have h4 : ((⟨H₂, m₂⟩ : SplittingNode N).genus : ℤ) = H₂.toLinearZeroFlow.genus :=
    SplittingNode.coe_genus _
  omega

/-- The ends of a shadow are in one component. -/
theorem mem_connectedComponentIn_of_hasShadow {S : Type*} [TopologicalSpace S]
    {K : Circle → M.carrier} {A : Set M.carrier} {e : S → M.carrier} (he : Injective e)
    {avoid : Set S} {θ θ' : ℝ} (h : BP.HasShadow K A e avoid θ θ') {x y : S}
    (hx : K (Circle.exp θ) = e x) (hy : K (Circle.exp θ') = e y) :
    y ∈ connectedComponentIn avoidᶜ x := by
  obtain ⟨σ, H, hσ, -, hav, h0, h1, -⟩ := h
  have h2 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h3 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hσx : σ 0 = x := he (by rw [← (h0 0 h2).1, (h1 0 h2).1, hx])
  have hσy : σ 1 = y := he (by rw [← (h0 1 h3).1, (h1 0 h2).2, hy])
  have h4 : σ '' Icc 0 1 ⊆ avoidᶜ := image_subset_iff.2 hav
  exact (isPreconnected_Icc.image σ hσ).subset_connectedComponentIn ⟨0, h2, hσx⟩ h4 ⟨1, h3, hσy⟩

/-- **The side with half of the neck, and the diagram with a tube on its surface.** -/
theorem exists_isNeckSurface [ConnectedSpace M.carrier] [ConnectedSpace N.carrier]
    (h : IsLinkNeck i G b a L L')
    (hor : ∀ x ∉ G '' ({0} ×ˢ univ), (_root_.Manifold.Orientation.ofOther N.orientation).PreservesAt
      (_root_.Manifold.Orientation.ofOther M.orientation) i x)
    {n : ℕ} {P : LinkPointed (n + 1)} {comp : Fin (n + 1) → Fin (l + 1)} {U : Set M.carrier}
    {e : P.D.Surface → M.carrier} (hP : P.IsPlacedFor L comp U e) {m : Bool → Fin (n + 1)}
    (hm : ∀ j, comp (m j) = a j) (hflat : HasFlatFeet P U e b m) :
    ∃ (E : PointedDiagram) (f : OpenPartialHomeomorph P.D.Surface E.Surface)
      (d : Bool → ℂ → P.D.Surface) (ν : ℝ × Circle → E.Surface) (V : Set N.carrier)
      (e' : E.Surface → N.carrier), IsTube f d ν ∧ d true 0 = P.w (m true) ∧
      d false 0 = P.z (m false) ∧ (∀ c, ∀ y ∈ ball (0 : ℂ) 1, e (d c y) = b c !₂[0, y.re, y.im]) ∧
      (range fun i => range (E.lower i)) = (range fun i => range (f ∘ P.D.lower i)) ∧
      (range fun i => range (E.upper i)) = (range fun i => range (f ∘ P.D.upper i)) ∧
      range E.w = f '' (range P.w \ {P.w (m true)}) ∧ MOV.IsSide V ∧
      MOV.IsPlaced E L'.carrier V e' ∧ IsNeckSurface i G f ν U e V e' := by
  obtain ⟨N₁, N₂, h₁, h₂, hg⟩ := exists_isFlowMovable_neckSide h hP.isSide hflat.ball_mem
  have hU : IsFlatSide U := (isFlatSide_lowSide N₁).of_isFlowMovable h₁
  have hgen : P.D.genus = N₁.genus := genus_eq_of_isPlaced h₁ hP.toIsPlaced
  obtain ⟨S, i₁, i₂, i₃, i₄, e', hS, hemb, hsm, himm, hr, hor'⟩ := exists_surface h₂
  have := hS.compactSpace
  have := hemb.t2Space
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have := HeegaardFloer.SmoothEmbedding.isManifold_real P.D.Surface
  have hinj := hP.isEmbedding.injective
  obtain ⟨f, d, ν, hf, hd, hN⟩ := exists_isTube_isNeckSurface hU h.toIsNeck hor hflat.ball_mem
    hP.isEmbedding hP.contMDiff hP.injective_mfderiv hP.range_eq hP.oriented hemb hsm himm hr hor'
  have hd0 : ∀ c, e (d c 0) = b c 0 := fun c =>
    (hd c 0 (mem_ball_self one_pos)).trans (by rw [planePoint_zero])
  have hdw : d true 0 = P.w (m true) := hinj ((hd0 true).trans hflat.apply_w.symm)
  have hdz : d false 0 = P.z (m false) := hinj ((hd0 false).trans hflat.apply_z.symm)
  have hbL : ∀ c, b c 0 ∈ L.carrier := fun c =>
    (h.ball_mem_link c 0 (mem_ball_self one_pos)).2 ⟨rfl, rfl⟩
  have hoff : ∀ x, e x ∈ L.carrier →
      x ∉ ⋃ i, range (P.D.lower i) ∧ x ∉ ⋃ i, range (P.D.upper i) := fun x hx => by
    refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> obtain ⟨i, u, rfl⟩ := mem_iUnion.1 h'
    · obtain ⟨F, hF, hFu⟩ := hP.lower_null i
      exact (hF ⟨⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩, hFu _ u rfl⟩).2 hx
    · obtain ⟨F, hF, hFu⟩ := hP.upper_null i
      exact (hF ⟨⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩, hFu _ u rfl⟩).2 hx
  have hdlo : ∀ c, d c 0 ∉ ⋃ i, range (P.D.lower i) := fun c => (hoff _ (hd0 c ▸ hbL c)).1
  have hdup : ∀ c, d c 0 ∉ ⋃ i, range (P.D.upper i) := fun c => (hoff _ (hd0 c ▸ hbL c)).2
  obtain ⟨σ, hσ, hc, -⟩ := hP.exists_successor
  have haa : a false ≠ a true := fun he => Bool.false_ne_true (h.injective_component he)
  have hne {c : Fin (n + 1)} (hc : comp c = a false) : c ≠ m true := by
    rintro rfl
    exact haa (hc.symm.trans (hm true))
  have hwz : ∀ m, P.w m ≠ d false 0 := fun m => hdz ▸ hP.w_ne_z m _
  have hlo := hf.isPointedFamily (isPointedFamily_of_range_eq (INV.isPointedFamily_lower P.D)
    P.w_injective P.range_w) hdlo P.w_injective hdw.symm hwz (hne (hm false)) (by
      obtain ⟨θ, θ', -, hz, hw, -, hs⟩ := hP.lower_arc (m false)
      exact hdz ▸ mem_connectedComponentIn_of_hasShadow hinj hs hz hw)
  have hup := hf.isPointedFamily (isPointedFamily_of_range_eq (INV.isPointedFamily_upper P.D)
    P.w_injective P.range_w) hdup P.w_injective hdw.symm hwz (b := σ.symm (m false))
    (hne (by rw [← hc, σ.apply_symm_apply, hm])) (by
      obtain ⟨θ, θ', -, hz, hw, -, hs⟩ := hσ (σ.symm (m false))
      rw [σ.apply_symm_apply] at hz
      have h1 := mem_connectedComponentIn_of_hasShadow hinj hs hw hz
      rw [hdz, ← connectedComponentIn_eq h1]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h1⟩))
  have hsrc : ∀ x, (∀ c, x ≠ d c 0) → x ∈ f.source := fun x hx => by
    rw [hf.source_eq]
    rintro ⟨c, hc⟩
    exact hx c hc.symm
  have hlos : ∀ i u, P.D.lower i u ∈ f.source := fun i u => hsrc _ fun c hc =>
    hdlo c (hc ▸ mem_iUnion.2 ⟨i, u, rfl⟩)
  have hups : ∀ i u, P.D.upper i u ∈ f.source := fun i u => hsrc _ fun c hc =>
    hdup c (hc ▸ mem_iUnion.2 ⟨i, u, rfl⟩)
  have hws : ∀ j, P.w ((m true).succAbove j) ∈ f.source := fun j => hsrc _ fun c hc => by
    cases c
    · exact hwz _ hc
    · exact (m true).succAbove_ne j (P.w_injective (hc.trans hdw))
  let E : PointedDiagram :=
    { genus := P.D.genus + 1
      k := n
      d := P.D.d
      d_add_one := by
        have h3 := P.D.d_add_one
        have h4 := P.k_eq
        omega
      d_pos := P.D.d_pos
      Surface := S
      isOfType := by rw [hgen, ← hg]; exact hS
      lower := fun i => f ∘ P.D.lower i
      upper := fun i => f ∘ P.D.upper i
      w := fun j => f (P.w ((m true).succAbove j))
      lower_isSmoothEmbedding := hlo.isSmoothEmbedding
      upper_isSmoothEmbedding := hup.isSmoothEmbedding
      lower_disjoint := hlo.disjoint
      upper_disjoint := hup.disjoint
      transverse := hf.crosses (fun i => (P.D.lower_isSmoothEmbedding i).contMDiff)
        (fun i => (P.D.upper_isSmoothEmbedding i).contMDiff) hlos hups P.D.transverse
      w_injective := fun j j' hjj => (m true).succAbove_right_injective
        (P.w_injective (f.injOn (hws j) (hws j') hjj))
      w_notMem := fun m hm => hm.elim (hlo.notMem m) (hup.notMem m)
      lower_component := hlo.component
      upper_component := hup.component }
  refine ⟨E, f, d, ν, neckSide i G U, e', hf, hdw, hdz, hd, rfl, rfl, ?_, ⟨N₂, h₂⟩, ?_, hN⟩
  · show range (f ∘ P.w ∘ (m true).succAbove) = _
    rw [range_comp, range_comp, Fin.range_succAbove, image_compl_eq_range_sdiff_image P.w_injective,
      image_singleton]
  · obtain ⟨k, hk, hik⟩ := h.exists_smoothInverse
    have hfk : ∀ x ∈ f.source, k (e x) = e' (f x) := fun x hx => by
      rw [← (hN.apply_source x hx).2, (hik _ (hN.apply_source x hx).1).2]
    have hcen : ∀ x ∉ L.carrier, x ∉ range fun c => b c 0 := by
      rintro _ hx ⟨c, rfl⟩
      exact hx (hbL c)
    have hkL : ∀ x ∉ L.carrier, k x ∉ L'.carrier := fun x hx hkx => by
      obtain ⟨h3, h4, h5⟩ := hk x (hcen x hx)
      rw [h.carrier_eq] at hkx
      have h6 : L.carrierᶜ ∈ 𝓝 (i (k x)) :=
        FloerAnalysis.Link.isClosed_carrier.isOpen_compl.mem_nhds (h5.symm ▸ hx)
      obtain ⟨y, hy, hy', -⟩ := mem_closure_iff_nhds.1 hkx _
        ((h.isLocalDiffeomorphOn ⟨k x, h4⟩).contMDiffAt.continuousAt h6)
      exact hy hy'
    have hdisc : ∀ (F : C(closedBall (0 : ℂ) 1, M.carrier)) (A : Set M.carrier) (B : Set N.carrier),
        range F ⊆ A \ L.carrier → (∀ x ∈ A, x ∉ range (fun c => b c 0) → k x ∈ B) →
        ∀ γ : Circle → P.D.Surface, (∀ u, γ u ∈ f.source) →
        (∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ u)) →
        ∃ F' : C(closedBall (0 : ℂ) 1, N.carrier), range F' ⊆ B \ L'.carrier ∧
          ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F' ζ = e' (f (γ u)) :=
      fun F A B hF hAB γ hγ hFγ => by
      have hF' : ∀ ζ, F ζ ∈ A \ L.carrier := fun ζ => hF (mem_range_self ζ)
      refine ⟨⟨fun ζ => k (F ζ), continuous_iff_continuousAt.2 fun ζ =>
        (hk _ (hcen _ (hF' ζ).2)).1.continuousAt.comp F.continuous.continuousAt⟩, ?_,
        fun ζ u hu => ?_⟩
      · rintro _ ⟨ζ, rfl⟩
        exact ⟨hAB _ (hF' ζ).1 (hcen _ (hF' ζ).2), hkL _ (hF' ζ).2⟩
      · show k (F ζ) = _
        rw [hFγ ζ u hu, hfk _ (hγ u)]
    exact
      { isEmbedding := hemb
        contMDiff := hsm
        injective_mfderiv := himm
        range_eq := hr
        oriented := hor'
        lower_null := fun j => by
          obtain ⟨F, hF, hFu⟩ := hP.lower_null j
          refine hdisc F _ _ hF (fun x hx hxc => ?_) _ (hlos j) hFu
          obtain ⟨-, h4, h5⟩ := hk x hxc
          rw [← h5, mem_closure_iff_frequently,
            ← h.isLocalDiffeomorphOn.isLocalHomeomorphOn.map_nhds_eq h4, frequently_map] at hx
          exact mem_closure_iff_frequently.2
            ((hx.and_eventually (h.isClosed_middle.isOpen_compl.eventually_mem h4)).mono
              fun y hy => (mem_neckSide_iff hy.2).2 hy.1)
        upper_null := fun j => by
          obtain ⟨F, hF, hFu⟩ := hP.upper_null j
          refine hdisc F _ _ hF (fun x hx hxc => ?_) _ (hups j) hFu
          obtain ⟨-, h4, h5⟩ := hk x hxc
          rw [mem_compl_iff, mem_neckSide_iff h4, h5]
          exact hx }

end FurtherNotions.KnotFloer
end
