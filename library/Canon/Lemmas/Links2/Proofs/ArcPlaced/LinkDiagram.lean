import Canon.Lemmas.FloerAnalysis.BP.CircleDiffeotopy
import Canon.Lemmas.FloerAnalysis.Grid.DiagramDiffeomorph
import Canon.Lemmas.FloerAnalysis.LINK.DiagramUnnumbered
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.AxesExist
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Squeeze
import Canon.Lemmas.Links2.Proofs.ArcPlaced.HalfDisc
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.LinkPlaced
import Canon.Lemmas.Links2.Proofs.ArcPlaced.HeegaardDiagram
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# Placed diagrams of links are the official diagrams of links

The proofs about link Floer homology ask of a numbered diagram only that it is placed for the link,
`FloerAnalysis.Link.LinkPointed.IsPlacedFor`: its circles bound discs off the link and the arcs of
the link have shadows off the circles, both up to homotopy.  The official notion
`Manifold3.IsLinkDiagram` asks for embedded discs on a Heegaard splitting.  When every component of
the link carries a pair of basepoints the two notions agree, up to the pairing of the points `z`
with the points `w` on their component, which a placed diagram takes along the lower arcs.

The arcs of a placed link are moved to disjoint normal charts about axes on the surface, where they
bound embedded half discs, and the diagram of the moved link is carried back by the isotopy.

## Main results

* `Published2.Links.ArcPlaced.isDiagramOfLink_of_isPlacedFor`
* `Published2.Links.ArcPlaced.isDiagramOfLink_iff`
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Link
open scoped Manifold ContDiff

namespace Published2.Links.ArcPlaced

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {L L' : Knot.Link (𝓡 3) M.carrier r}

/-- Isotopic links of a closed three-manifold differ by a diffeomorphism which preserves every
orientation. -/
theorem exists_diffeomorph_of_isotopicB (h : L.IsotopicB L') :
    ∃ Φ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier,
      (∀ o : Manifold.Orientation (𝓡 3) M.carrier, o.Preserves o Φ) ∧ L.mapDiffeo Φ = L' := by
  obtain ⟨G, hG, rfl, rfl⟩ := h
  have hsheet : ∀ i, BP.sheet (fun t u => (G t).toCircle i u) = fun p => G p.1 i p.2 :=
    fun i => funext fun p => (G p.1).toCircle_exp i p.2
  have hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (BP.sheet fun t u => (G t).toCircle i u) :=
    fun i => by
      rw [hsheet, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hG i
  have hne : ∀ i t θ, mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun θ' => BP.sheet (fun t u => (G t).toCircle i u) (t, θ')) θ (1 : ℝ) ≠ 0 :=
    fun i t θ h0 => by
      rw [hsheet] at h0
      exact (G t).mfderiv_ne_zero i θ (ContinuousLinearMap.ext_ring h0)
  have hinj : ∀ t i j u v, (G t).toCircle i u = (G t).toCircle j v → i = j ∧ u = v := by
    intro t i j u v huv
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 ((G t).pairwise_disjoint_range_toCircle hij) ⟨u, rfl⟩ ⟨v, huv.symm⟩
    exact ⟨rfl, (G t).injective_toCircle i huv⟩
  obtain ⟨Φ, hΦ, -, h0, -, h1⟩ := BP.exists_diffeotopy_of_movingCircles (I := 𝓡 3)
    isClosed_empty isCompact_univ (subset_univ _) hF hne hinj fun _ _ _ => id
  refine ⟨Φ 1, fun o => o.preserves_of_diffeomorph_family Φ hΦ (Diffeomorph.ext h0) 1,
    Knot.Link.ext fun i t => ?_⟩
  have := h1 i 1 (Circle.exp t)
  rwa [Real.smoothTransition.one_of_one_le le_rfl, Knot.Link.toCircle_exp,
    Knot.Link.toCircle_exp] at this

/-- **Half discs in a side.**  Arcs with normal charts in disjoint open sets bound disjoint embedded
half discs off a set which misses the shadows of the charts. -/
theorem exists_halfDiscs {T : Canon.ClosedOrientedManifold 2} {u : T.carrier × ℝ → M.carrier}
    {A C R : Set M.carrier} {σ : Fin k → EuclideanSpace ℝ (Fin 2) → T.carrier}
    {V a : Fin k → Set M.carrier} (hc : ∀ i, HasChartWithin u A (σ i) (V i) (a i))
    (hV : Pairwise fun i j => Disjoint (V i) (V j)) (hC : C ⊆ (interior A)ᶜ)
    (hσC : ∀ i, ∀ x ∈ Icc (-1 : ℝ) 1, u (σ i !₂[x, 0], 0) ∉ C)
    (hR : ∀ q ∈ A, q ∈ R ↔ ∃ i, q ∈ a i) :
    ∃ D : Fin k → Metric.closedBall (0 : ℂ) 1 → M.carrier,
      (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ A \ C) ∧
      (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
      (∀ i (x : Metric.closedBall (0 : ℂ) 1),
        D i x ∈ (interior A)ᶜ ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (∀ i (x : Metric.closedBall (0 : ℂ) 1), D i x ∈ R ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
      R ∩ A ⊆ ⋃ i, range (D i) := by
  choose η ψ hψ hψV using hc
  choose D hD hDA hDH hDa haD using fun i =>
    (isPushedArc_of_isNormalChart (hψ i) (hσC i)).exists_disc hC
  have hDV : ∀ i, range (D i) ⊆ V i := fun i => (hDA i).trans
    (sdiff_subset.trans (inter_subset_right.trans (hψV i)))
  have haV : ∀ i, a i ⊆ V i := fun i => (haD i).trans (hDV i)
  refine ⟨D, fun i => ⟨hD i, (hDA i).trans (sdiff_subset_sdiff_left inter_subset_left)⟩,
    fun i j hij => (hV hij).mono (hDV i) (hDV j), hDH, fun i x => ?_, fun q hq => ?_⟩
  · rw [hR _ (hDA i (mem_range_self x)).1.1, ← hDa]
    refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ⟨i, h⟩⟩
    by_contra hi
    exact disjoint_left.1 (hV (show j ≠ i from fun h => hi (h ▸ hj))) (haV j hj)
      (hDV i (mem_range_self x))
  · obtain ⟨i, hi⟩ := (hR q hq.2).1 hq.1
    exact mem_iUnion.2 ⟨i, haD i hi⟩

/-- When each piece off `A` holds one of the points `w` and `v i` lies in the piece of `w' i`, where
`w'` lists the points `w` anew, then each piece holds one of the points `v`. -/
theorem existsUnique_mem_component {S : Type*} [TopologicalSpace S] {A : Set S} {n : ℕ}
    {w : Fin n → S} {v w' : Fin k → S} (hw' : Injective w') (hr : range w' = range w)
    (hv : ∀ i, v i ∈ connectedComponentIn Aᶜ (w' i)) {p : S}
    (hp : ∃! m, w m ∈ connectedComponentIn Aᶜ p) : ∃! m, v m ∈ connectedComponentIn Aᶜ p := by
  have hmem : ∀ i, v i ∈ connectedComponentIn Aᶜ p ↔ w' i ∈ connectedComponentIn Aᶜ p := fun i => by
    have hi := connectedComponentIn_nonempty_iff.1 ⟨_, hv i⟩
    refine ⟨fun h => ?_, fun h => connectedComponentIn_eq h ▸ hv i⟩
    rw [connectedComponentIn_eq h, ← connectedComponentIn_eq (hv i)]
    exact mem_connectedComponentIn hi
  obtain ⟨m, hm, hu⟩ := hp
  obtain ⟨i, hi⟩ := hr.ge (mem_range_self m)
  refine ⟨i, (hmem i).2 (hi ▸ hm), fun j hj => hw' ?_⟩
  obtain ⟨l, hl⟩ := hr.le (mem_range_self j)
  have hl' : w l ∈ connectedComponentIn Aᶜ p := hl ▸ (hmem j).1 hj
  rw [hi, ← hl, hu l hl']

variable {P : LinkPointed k} {comp : Fin k → Fin r} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier}

/-- The two ends of an axis off a set are in one piece off it. -/
theorem mem_component_of_isAxes {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {x y : Fin k → S} {A : Set S} {ξ : Fin k → ℂ → S} (hξ : IsAxes x y A ξ) (i : Fin k) :
    x i ∈ connectedComponentIn Aᶜ (y i) ∧ y i ∈ connectedComponentIn Aᶜ (x i) := by
  obtain ⟨O, hO, hsub⟩ := hξ.isDisc i
  have hpre : IsPreconnected (ξ i '' axisSeg) :=
    (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn).image _
      (hO.contMDiffOn.continuousOn.mono hsub)
  have hx : x i ∈ ξ i '' axisSeg :=
    ⟨((-1 : ℝ) : ℂ), mem_image_of_mem _ (by simp), by simpa using hξ.left i⟩
  have hy : y i ∈ ξ i '' axisSeg :=
    ⟨((1 : ℝ) : ℂ), mem_image_of_mem _ (by simp), by simpa using hξ.right i⟩
  have hA : ξ i '' axisSeg ⊆ Aᶜ := fun q hq hqA => disjoint_left.1 (hξ.avoids i) hq hqA
  exact ⟨hpre.subset_connectedComponentIn hy hA hx, hpre.subset_connectedComponentIn hx hA hy⟩

/-- **Placed diagrams of links are official.**  Let a numbered diagram be placed for a link, every
component of which carries a pair of basepoints.  Then it is a diagram of the link. -/
theorem isDiagramOfLink_of_isPlacedFor (h : P.IsPlacedFor L comp U e) (hcomp : Surjective comp) :
    P.IsDiagramOfLink (Manifold.Orientation.ofOther M.orientation) L comp := by
  obtain ⟨ξ, hξ⟩ := h.exists_lowerAxes
  obtain ⟨π, η, -, hη⟩ := h.exists_upperAxes
  obtain ⟨T, d, u, hu, hu', hlev⟩ := h.exists_bicollars
  obtain ⟨σ, hσ, hσi, hσξ⟩ := LinkPointed.exists_axisPlanes (d := d) hξ
  obtain ⟨τ, hτ, hτi, hτη⟩ := LinkPointed.exists_axisPlanes (d := d) hη
  obtain ⟨V, hV, hξV, -, hVd⟩ := LinkPointed.exists_axisNeighbourhoods h.isEmbedding hξ isOpen_univ
    (subset_univ _)
  obtain ⟨V', hV', hηV, -, hV'd⟩ := LinkPointed.exists_axisNeighbourhoods h.isEmbedding hη
    isOpen_univ (subset_univ _)
  obtain ⟨L₁, θ, θ', φ, φ', hiso, hpl, -, hθ, hφ, hc, hc'⟩ := h.exists_chartedLink hξ hη hu hu'
    hlev hσ hσi hσξ hτ hτi hτη hV hV' hξV hηV
  -- the closed sides and the circles
  have hlow : (interior (closure U))ᶜ = Uᶜ := by
    refine congrArg _ (Subset.antisymm (fun q hq => by_contra fun hqU => ?_)
      (interior_maximal subset_closure (BP.isOpen_of_isSide h.isSide)))
    obtain ⟨p, rfl⟩ := h.range_eq.ge ⟨interior_subset hq, fun hi => hqU (interior_subset hi)⟩
    exact (h.notMem_interior p).1 hq
  have hupp : (interior Uᶜ)ᶜ = closure U := by rw [interior_compl, compl_compl]
  have hcirc : ∀ {c : Fin P.D.d → Circle → P.D.Surface} {q : M.carrier},
      q ∈ Manifold3.circleSet (fun i => e ∘ c (Fin.cast P.genus_add_sub_one i)) →
      ∃ p ∈ ⋃ j, range (c j), e p = q := by
    intro c q hq
    obtain ⟨i, v, rfl⟩ := mem_iUnion.1 hq
    exact ⟨_, mem_iUnion.2 ⟨_, v, rfl⟩, rfl⟩
  have hseg : ∀ {x : ℝ}, x ∈ Icc (-1 : ℝ) 1 → (x : ℂ) ∈ axisSeg := fun hx => mem_image_of_mem _ hx
  have harc : ∀ {α β : Fin k → ℝ} {q : M.carrier}, (∃ i, q ∈ arcSet L₁ comp α β i) →
      q ∈ L₁.carrier := fun ⟨i, s, _, hs⟩ => mem_iUnion.2 ⟨comp i, s, hs⟩
  have hmem := fun {q} hq => hpl.mem_arcSet_of_mem hcomp hθ hφ (q := q) hq
  -- the half discs
  have hdl := exists_halfDiscs (R := L₁.carrier)
    (C := Manifold3.circleSet fun i => e ∘ P.D.lower (Fin.cast P.genus_add_sub_one i)) hc hVd
    (fun q hq => by obtain ⟨p, -, rfl⟩ := hcirc hq; exact (h.notMem_interior p).1)
    (fun i x hx hq => by
      obtain ⟨p, hp, hpq⟩ := hcirc hq
      rw [hσξ i x hx, hlev] at hpq
      exact disjoint_left.1 (hξ.avoids i) (mem_image_of_mem _ (hseg hx))
        (h.isEmbedding.injective hpq ▸ hp))
    fun q hq => ⟨fun hL => (hmem hL).1 hq, harc⟩
  have hdu := exists_halfDiscs (R := L₁.carrier)
    (C := Manifold3.circleSet fun i => e ∘ P.D.upper (Fin.cast P.genus_add_sub_one i)) hc' hV'd
    (fun q hq => by obtain ⟨p, -, rfl⟩ := hcirc hq; exact (h.notMem_interior p).2)
    (fun i x hx hq => by
      obtain ⟨p, hp, hpq⟩ := hcirc hq
      rw [hτη i x hx, neg_zero, hlev] at hpq
      exact disjoint_left.1 (hη.avoids i) (mem_image_of_mem _ (hseg hx))
        (h.isEmbedding.injective hpq ▸ hp))
    fun q hq => ⟨fun hL => (hmem hL).2 hq, harc⟩
  rw [hlow] at hdl
  rw [hupp] at hdu
  -- the basepoints
  have hwoff : ∀ i, P.w i ∉ (⋃ j, range (P.D.lower j)) ∪ ⋃ j, range (P.D.upper j) := fun i => by
    obtain ⟨m, hm⟩ := P.range_w ▸ mem_range_self i
    exact hm ▸ P.D.w_notMem m
  have hzl := fun i => (mem_component_of_isAxes hξ i).1
  have hzu : ∀ i, P.z i ∈ connectedComponentIn (⋃ j, range (P.D.upper j))ᶜ (P.w (π.symm i)) :=
    fun i => by simpa using (mem_component_of_isAxes hη (π.symm i)).2
  have hw := isComplexHeegaardDiagram_of_isPlaced hpl.toIsPlaced hpl.isSide P.genus_add_sub_one
    P.w_injective hwoff
    (fun p hp => existsUnique_mem_component P.w_injective P.range_w
      (fun i => mem_connectedComponentIn fun hi => hwoff i (.inl hi)) (P.D.lower_component p hp))
    (fun p hp => existsUnique_mem_component P.w_injective P.range_w
      (fun i => mem_connectedComponentIn fun hi => hwoff i (.inr hi)) (P.D.upper_component p hp))
  have hz := isComplexHeegaardDiagram_of_isPlaced hpl.toIsPlaced hpl.isSide P.genus_add_sub_one
    hpl.z_injective
    (fun i hi => hi.elim (connectedComponentIn_subset _ _ (hzl i))
      (connectedComponentIn_subset _ _ (hzu i)))
    (fun p hp => existsUnique_mem_component P.w_injective P.range_w hzl (P.D.lower_component p hp))
    (fun p hp => existsUnique_mem_component (P.w_injective.comp π.symm.injective)
      ((π.symm.surjective.range_comp P.w).trans P.range_w) hzu (P.D.upper_component p hp))
  have hL := (FloerAnalysis.isLinkDiagram_iff_of_isPlacedFor hpl).2
    ⟨⟨hw.isPointed, hz.isPointed⟩, hdl, hdu⟩
  obtain ⟨Φ, hΦ, rfl⟩ := exists_diffeomorph_of_isotopicB hiso.symm
  refine ⟨_, _, Φ ∘ e, hw.map_diffeomorph Φ (hΦ _), hL.map_homeomorph Φ.toHomeomorph fun _ _ => rfl,
    fun i => ?_⟩
  rw [show range (L₁.mapDiffeo Φ (comp i)) = Φ '' range (L₁ (comp i)) from range_comp Φ _]
  exact ⟨mem_image_of_mem Φ (hφ.left i ▸ mem_range_self _),
    mem_image_of_mem Φ (hθ.left i ▸ mem_range_self _)⟩

/-- The further points of a diagram of a link may be numbered in any order. -/
theorem isLinkDiagram_comp {g : ℕ} {H₁ H₂ : Set M.carrier}
    {α β : Fin (g + k - 1) → Circle → M.carrier} {w z : Fin k → M.carrier}
    (h : Manifold3.IsLinkDiagram g k H₁ H₂ α β w z L) (τ : Equiv.Perm (Fin k)) :
    Manifold3.IsLinkDiagram g k H₁ H₂ α β w (z ∘ τ) L := by
  have hr : range (z ∘ τ) = range z := τ.surjective.range_comp z
  refine ⟨⟨h.isPointed.1, isPointedHeegaardDiagram_reindex h.isPointed.2 τ⟩, fun i => ?_,
    hr ▸ h.disjoint_basepoints, hr ▸ h.carrier_inter, h.lower_arcs, h.upper_arcs⟩
  obtain ⟨c, _, s, _, ε, hε, hs, -, hu⟩ := h.crosses i
  obtain ⟨_, d, _, t, ε', hε', -, ht, hu'⟩ := h.crosses (τ i)
  exact ⟨c, d, s, t, min ε ε', lt_min hε hε', hs, ht, fun u hu₀ =>
    ⟨(hu u ⟨hu₀.1, hu₀.2.trans_le (min_le_left _ _)⟩).1,
      (hu u ⟨hu₀.1, hu₀.2.trans_le (min_le_left _ _)⟩).2.1,
      (hu' u ⟨hu₀.1, hu₀.2.trans_le (min_le_right _ _)⟩).2.2⟩⟩

/-- **Placed diagrams are the diagrams of links.**  Let `P` be a numbered diagram and `L` a link in
a connected closed oriented three-manifold, every component of which carries a pair of basepoints.
Then `P` is an official diagram of `L` if and only if, after some permutation of the points `z`
inside the components, it is placed for `L` at some side of the manifold. -/
theorem isDiagramOfLink_iff [ConnectedSpace M.carrier] (hcomp : Surjective comp) :
    P.IsDiagramOfLink (Manifold.Orientation.ofOther M.orientation) L comp ↔
      ∃ τ : Equiv.Perm (Fin k), (∀ i, comp (τ i) = comp i) ∧
        ∃ U e, (P.withZ (P.z ∘ τ)).IsPlacedFor L comp U e := by
  constructor
  · rintro ⟨H₁, H₂, ι, hD, hL, hwz⟩
    obtain ⟨τ, hτ, h⟩ := FloerAnalysis.exists_isPlacedFor_of_isLinkDiagram hD hL hwz
    exact ⟨τ, hτ, _, _, h⟩
  · rintro ⟨τ, hτ, U, e, h⟩
    obtain ⟨H₁, H₂, ι, hD, hL, hwz⟩ := isDiagramOfLink_of_isPlacedFor h hcomp
    refine ⟨H₁, H₂, ι, hD, ?_, fun i => ⟨(hwz i).1, ?_⟩⟩
    · have := isLinkDiagram_comp hL τ.symm
      rwa [show (ι ∘ P.z ∘ τ) ∘ τ.symm = ι ∘ P.z from funext fun i => by simp] at this
    · have := (hwz (τ.symm i)).2
      rw [← hτ (τ.symm i)] at this
      simpa using this

end Published2.Links.ArcPlaced
