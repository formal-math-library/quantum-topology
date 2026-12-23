/-
The knot of a link on a diagram of the link with tubes.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.PlacedOfDiagram
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Compact
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.TubeScale
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.FlatFeet
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.NeckDiagram
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.NeckPlaced

/-!
# The knot of a link on a diagram of the link with tubes

A diagram of a link in a closed connected three-manifold gets a tube for every one-handle that joins
two components of the link.  In the end the diagram is one of the knot of the link, with one pair of
basepoints if the diagram of the link has one for each component.

## Main results

* `FurtherNotions.KnotFloer.exists_isPlacedFor_isTube`: one handle.
* `FurtherNotions.KnotFloer.IsKnotification.exists_isArcPlaced_of_isPlacedFor`,
  `FurtherNotions.KnotFloer.IsKnotification.exists_isArcPlaced`: all handles.
-/

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KnotFloer

open Canon FloerAnalysis FloerAnalysis.Link FurtherProofs.RibbonDiagrams

variable {M N : Canon.ClosedOrientedManifold 3} {l : ℕ}
  {i : N.carrier → M.carrier} {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N.carrier}
  {b : Bool → EuclideanSpace ℝ (Fin 3) → M.carrier} {a : Bool → Fin (l + 1)}
  {L : Knot.Link (𝓡 3) M.carrier (l + 1)} {L' : Knot.Link (𝓡 3) N.carrier l}

/-- The circles of a diagram are closed. -/
private theorem isClosed_circles (D : PointedDiagram) :
    IsClosed ((⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)) :=
  .union
    (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (D.lower_isSmoothEmbedding i).isEmbedding.continuous).isClosed)
    (isClosed_iUnion_of_finite fun j =>
      (isCompact_range (D.upper_isSmoothEmbedding j).isEmbedding.continuous).isClosed)

/-- The circles of a placed diagram miss the link. -/
private theorem apply_notMem_carrier {n : ℕ} {P : LinkPointed n} {comp : Fin n → Fin (l + 1)}
    {U : Set M.carrier} {e : P.D.Surface → M.carrier} (hP : P.IsPlacedFor L comp U e)
    {x : P.D.Surface}
    (hx : x ∈ (⋃ i, range (P.D.lower i)) ∪ ⋃ j, range (P.D.upper j)) : e x ∉ L.carrier := by
  rcases hx with hx | hx <;> obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hx
  · obtain ⟨F, hF, h⟩ := hP.lower_null j
    exact h ⟨u, mem_closedBall_zero_iff.2 u.norm_coe.le⟩ u rfl ▸ (hF (mem_range_self _)).2
  · obtain ⟨F, hF, h⟩ := hP.upper_null j
    exact h ⟨u, mem_closedBall_zero_iff.2 u.norm_coe.le⟩ u rfl ▸ (hF (mem_range_self _)).2

/-- **A handle puts a tube on a diagram.**  The tube joins the basepoint of a pair on the one
component and the further point of a pair on the other; the other two points of these pairs become a
pair.  Here `g` numbers the pairs other than `m true`, and `q` numbers the components of the joined
link. -/
theorem exists_isPlacedFor_isTube [ConnectedSpace M.carrier] [ConnectedSpace N.carrier]
    (h : IsLinkNeck i G b a L L')
    (hor : ∀ x ∉ G '' ({0} ×ˢ univ), (Manifold.Orientation.ofOther N.orientation).PreservesAt
      (Manifold.Orientation.ofOther M.orientation) i x)
    {n : ℕ} {P : LinkPointed (n + 1)} {comp : Fin (n + 1) → Fin (l + 1)} {U : Set M.carrier}
    {e : P.D.Surface → M.carrier} (hP : P.IsPlacedFor L comp U e) {m : Bool → Fin (n + 1)}
    (hm : ∀ j, comp (m j) = a j) {g : Fin n → Fin (n + 1)} (hg : Injective g)
    (hgm : ∀ j, g j ≠ m true) :
    ∃ (Q : LinkPointed n) (q : Fin (l + 1) → Fin l) (V : Set N.carrier)
      (e' : Q.D.Surface → N.carrier) (f : OpenPartialHomeomorph P.D.Surface Q.D.Surface)
      (d : Bool → ℂ → P.D.Surface) (ν : ℝ × Circle → Q.D.Surface),
      IsTube f d ν ∧ d true 0 = P.w (m true) ∧ d false 0 = P.z (m false) ∧
      (∀ c, Disjoint (d c '' ball 0 1)
        ((⋃ i, range (P.D.lower i)) ∪ (⋃ j, range (P.D.upper j)) ∪
          ((range P.D.w ∪ range P.z) \ {d c 0}))) ∧
      (range fun i => range (Q.D.lower i)) = (range fun i => range (f ∘ P.D.lower i)) ∧
      (range fun i => range (Q.D.upper i)) = (range fun i => range (f ∘ P.D.upper i)) ∧
      (Q.w = fun j => f (P.w (g j))) ∧
      (Q.z = fun j => f (P.z (Equiv.swap (m true) (m false) (g j)))) ∧
      Surjective q ∧ q (a true) = q (a false) ∧ Q.IsPlacedFor L' (q ∘ comp ∘ g) V e' := by
  obtain ⟨U, e, r, hr, hP, hflat⟩ := exists_isPlacedFor_hasFlatFeet h hP hm
  have h := h.scale hr
  obtain ⟨E, f, d, ν, V, e', hf, hdw, hdz, hd, hlo, hup, hw, hV, hE, hS⟩ :=
    exists_isNeckSurface h (fun x hx => hor x <| by
      rintro ⟨⟨s, v⟩, ⟨rfl, -⟩, rfl⟩
      exact hx ⟨(0, v), ⟨rfl, mem_univ _⟩, by simp⟩) hP hm hflat
  obtain ⟨h₁, h₂, q, hq, hqa, hQ⟩ := exists_isPlacedFor_of_isNeckSurface h hP hm hflat hf ⟨hdw, hdz⟩
    hlo hup hw hV hE hS hg hgm
  -- the points of the link in the discs are the centres
  have hcentre (c : Bool) (v : ℂ) (hv : v ∈ ball (0 : ℂ) 1) : e (d c v) ∈ L.carrier ↔ v = 0 := by
    have hv' : (!₂[0, v.re, v.im] : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 1 := by
      rw [mem_ball_zero_iff] at hv ⊢
      refine lt_of_eq_of_lt ?_ hv
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    rw [hd c v hv, h.ball_mem_link c _ hv', Complex.ext_iff]
    rfl
  -- small discs miss the circles
  have hoff (c : Bool) : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ v ∈ ball (0 : ℂ) 1,
      d c (r * v) ∉ (⋃ i, range (P.D.lower i)) ∪ ⋃ j, range (P.D.upper j) := by
    have h0 : d c 0 ∉ (⋃ i, range (P.D.lower i)) ∪ ⋃ j, range (P.D.upper j) := fun hx =>
      apply_notMem_carrier hP hx ((hcentre c 0 (mem_ball_self one_pos)).2 rfl)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (((hf.contMDiffOn_disc c).contMDiffAt
      (ball_mem_nhds 0 one_pos)).continuousAt.preimage_mem_nhds
        ((isClosed_circles P.D).isOpen_compl.mem_nhds h0))
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr v hv
    refine hball (mem_ball_zero_iff.2 ?_)
    rw [norm_mul, Complex.norm_of_nonneg hr.1.le]
    nlinarith [mem_ball_zero_iff.1 hv, hr.1, hr.2]
  obtain ⟨ρ, ⟨h1, h2⟩, hρ⟩ := (((hoff true).and (hoff false)).and (Ioc_mem_nhdsGT one_pos)).exists
  have h0 (c : Bool) : d c (ρ * 0) = d c 0 := by rw [mul_zero]
  refine ⟨⟨E, _, _, h₁, h₂⟩, q, V, e', f, _, _, hf.scale hρ, (h0 true).trans hdw,
    (h0 false).trans hdz, fun c => ?_, hlo, hup, rfl, rfl, hq, hqa, hQ⟩
  rw [Set.disjoint_left]
  rintro _ ⟨v, hv, rfl⟩ (hx | ⟨hx, hne⟩)
  · cases c
    exacts [h2 v hv hx, h1 v hv hx]
  · rw [← P.range_w] at hx
    have hv' : (ρ : ℂ) * v ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ.1.le]
      nlinarith [mem_ball_zero_iff.1 hv, norm_nonneg v, hρ.1, hρ.2]
    refine hne (congrArg (d c) ?_)
    rw [(hcentre c _ hv').1 (hP.inter_eq.ge (mem_image_of_mem e hx)).1, mul_zero]

/-- A diagram placed for a knot is arc placed. -/
theorem isArcPlaced_of_isPlacedFor {K : Knot.Link (𝓡 3) M.carrier 1} {n : ℕ} {P : LinkPointed n}
    {comp : Fin n → Fin 1} {U : Set M.carrier} {e : P.D.Surface → M.carrier}
    (h : P.IsPlacedFor K comp U e) : BP.IsArcPlaced P.D (range P.z) (K.toCircle 0) U e := by
  have hK : range (K.toCircle 0) = K.carrier :=
    (K.carrier_eq_iUnion_range_toCircle.trans (iSup_unique _)).symm
  have hc (i : Fin n) : comp i = 0 := Subsingleton.elim _ _
  have hw (j : Fin P.D.k) : ∃ i, P.w i = P.D.w j := P.range_w.ge (mem_range_self j)
  have hmono {A A' : Set M.carrier} (hA : A ⊆ A') {avoid : Set P.D.Surface} {θ θ' : ℝ}
      (h : BP.HasShadow (K.toCircle 0) A e avoid θ θ') :
      BP.HasShadow (K.toCircle 0) A' e avoid θ θ' := by
    obtain ⟨σ, G, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨σ, G, h1, h2, h3, h4, h5, fun p hp => hA (h6 p hp), h7⟩
  refine
    { toIsPlaced := hK ▸ h.toIsPlaced
      isSide := h.isSide
      crossesOut := fun j => ?_
      crossesIn := ?_
      inter_eq := by rw [hK, h.inter_eq, P.range_w]
      lower_arc := fun j => ?_
      upper_arc := fun j => ?_ }
  · obtain ⟨i, hi⟩ := hw j
    exact hi ▸ hc i ▸ h.crossesOut i
  · rintro _ ⟨i, rfl⟩
    exact hc i ▸ h.crossesIn i
  · obtain ⟨i, hi⟩ := hw j
    obtain ⟨θ, θ', hθ, hz, hw', hU, hsh⟩ := hc i ▸ h.lower_arc i
    exact ⟨θ, θ', hθ, ⟨_, mem_range_self i, hz.symm⟩, hw'.trans (congrArg e hi), hU,
      hmono inter_subset_left hsh⟩
  · obtain ⟨i, hi⟩ := hw j
    obtain ⟨θ, θ', hθ, hz, hw', hU, hsh⟩ := hc i ▸ h.upper_arc i
    exact ⟨θ, θ', hθ, hz, hw'.trans (congrArg e hi), hU, hmono inter_subset_left hsh⟩

/-- The knot of a link of a closed manifold is arc placed on a placed diagram of the link with
tubes, for any number of pairs of basepoints on the components. -/
theorem IsKnotification.exists_isArcPlaced_of_isPlacedFor {X Y : Type} [TopologicalSpace X]
    [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) X} {L : Knot.Link (𝓡 3) X l}
    {o' : Manifold.Orientation (𝓡 3) Y} {K' : Knot.Link (𝓡 3) Y 1} (h : IsKnotification o' K' o L) :
    ∀ [CompactSpace X] [ConnectedSpace X] {n : ℕ} (P : LinkPointed n) {comp : Fin n → Fin l}
      (_ : Surjective comp) (U : Set X) (e : P.D.Surface → X),
      P.IsPlacedFor (M := ⟨X, o.toOther⟩) L comp U e →
      ∃ (_ : CompactSpace Y) (E : PointedDiagram) (y : Set E.Surface) (V : Set Y)
        (e : E.Surface → Y), ConnectedSpace Y ∧ E.k + l = n + 1 ∧
          IsTubedChain ⟨P.D, range P.z⟩ ⟨E, y⟩ ∧
          BP.IsArcPlaced (M := ⟨Y, o'.toOther⟩) E y (K'.toCircle 0) V e := by
  induction h with
  | knot =>
    intro _ _ n P comp _ U e hP
    exact ⟨‹_›, P.D, range P.z, U, e, ‹_›, by rw [P.k_eq], .refl, isArcPlaced_of_isPlacedFor hP⟩
  | @join l X _ _ _ _ o L X₁ _ _ _ _ o₁ L₁ h h₁ ih =>
    intro _ _ n P comp hcomp U e hP
    obtain ⟨hc, hcc⟩ := h.compactSpace_connectedSpace
    obtain ⟨i, G, b, a, hn, hor⟩ := h.exists_isLinkNeck
    let M : Canon.ClosedOrientedManifold 3 := ⟨X, o.toOther⟩
    let N : Canon.ClosedOrientedManifold 3 := ⟨X₁, o₁.toOther⟩
    have : ConnectedSpace M.carrier := ‹ConnectedSpace X›
    have : ConnectedSpace N.carrier := hcc
    choose m hm using fun j => hcomp (a j)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (m true).pos.ne'
    obtain ⟨Q, q, V, e', f, d, ν, hf, hw, hz, hd, hlo, hup, hQw, hQz, hq, hqa, hQ⟩ :=
      exists_isPlacedFor_isTube (M := M) (N := N) hn hor hP hm
        (Fin.succAbove_right_injective (p := m true)) (m true).succAbove_ne
    have hmm : m true ≠ m false := fun e =>
      Bool.noConfusion (hn.injective_component ((hm _).symm.trans ((congrArg comp e).trans (hm _))))
    have hsurj : Surjective (q ∘ comp ∘ (m true).succAbove) := fun j => by
      obtain ⟨c, rfl⟩ := hq j
      obtain ⟨p, rfl⟩ := hcomp c
      by_cases hp : p = m true
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hmm.symm
        exact ⟨j, by simp [hj, hp, hm, hqa]⟩
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hp
        exact ⟨j, by simp [hj]⟩
    obtain ⟨hc', E, y, V', e'', h1, h2, h3, h4⟩ := ih Q hsurj V e' hQ
    refine ⟨hc', E, y, V', e'', h1, by omega, .head ⟨f, d, ν, hf, hw ▸ ?_, hz ▸ ?_, hd, hlo, hup,
      ?_, ?_⟩ h3, h4⟩
    · exact P.range_w ▸ mem_range_self _
    · exact mem_range_self _
    · rw [← Q.range_w, ← P.range_w, hQw, hw, ← image_singleton,
        ← image_compl_eq_range_sdiff_image P.w_injective, ← Fin.range_succAbove, ← range_comp,
        ← range_comp]
      rfl
    · have hsw : {m false}ᶜ = Equiv.swap (m true) (m false) '' {m true}ᶜ := by
        rw [image_compl_eq (Equiv.bijective _), image_singleton, Equiv.swap_apply_left]
      rw [hQz, hz, ← image_singleton, ← image_compl_eq_range_sdiff_image hP.z_injective, hsw,
        ← Fin.range_succAbove, ← range_comp, ← range_comp, ← range_comp]
      rfl

/-- **The knot of a link of a closed manifold is arc placed on a diagram of the link with
tubes.** -/
theorem IsKnotification.exists_isArcPlaced {X Y : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] [TopologicalSpace Y]
    [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace X]
    [ConnectedSpace X] {o : Manifold.Orientation (𝓡 3) X} {L : Knot.Link (𝓡 3) X l}
    {o' : Manifold.Orientation (𝓡 3) Y} {K' : Knot.Link (𝓡 3) Y 1}
    (h : IsKnotification o' K' o L) {P : LinkPointed l}
    (hP : P.IsDiagramOfLink o L id) :
    ∃ (_ : CompactSpace Y) (E : PointedDiagram) (y : Set E.Surface) (V : Set Y)
      (e : E.Surface → Y), ConnectedSpace Y ∧ E.k = 1 ∧ IsTubedChain ⟨P.D, range P.z⟩ ⟨E, y⟩ ∧
        BP.IsArcPlaced (M := ⟨Y, o'.toOther⟩) E y (K'.toCircle 0) V e := by
  let M : Canon.ClosedOrientedManifold 3 := ⟨X, o.toOther⟩
  have : ConnectedSpace M.carrier := ‹ConnectedSpace X›
  obtain ⟨U, e, h'⟩ := LinkPointed.exists_isPlacedFor_of_isDiagramOfLink (M := M) injective_id hP
  obtain ⟨hc, E, y, V, e, h1, h2, h3⟩ :=
    h.exists_isArcPlaced_of_isPlacedFor P surjective_id U e h'
  exact ⟨hc, E, y, V, e, h1, by omega, h3⟩

end FurtherNotions.KnotFloer
