/-
Small isotopies of links in thickened surfaces, carried to connected surfaces.
-/
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.Handle
import Canon.Lemmas.Skein.TwoCores.Generic
import Canon.Lemmas.Virtual.StablePairs
import Canon.Lemmas.Virtual.UnorientedMoves

/-!
# Small isotopies on connected surfaces

The projection of a link to the surface misses a point of every component.  An isotopy whose
projections miss these points is carried to a connected surface: handles at the points join the
components, and the isotopy runs on the new surface at the same heights.

## Main definitions

* `onSurface`: a link on the surface of another one, as a link in a thickened surface.

## Main results

* `exists_connected_family`: an isotopy which misses a point of every component comes from one on a
  connected surface, by the same destabilisations at all times.
* `exists_finset_forall_ne`: the points which a link misses.
-/

open scoped Manifold ContDiff Topology
open Set Virtual Relation

noncomputable section

namespace FurtherNotions.StableSurfaceLink

/-- The pair with the oriented surface of `P` and the link `L`. -/
def onSurface (P : SurfaceLink) {n : ℕ}
    (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) n)
    (h₁ : ∀ i t, ((L i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x) : SurfaceLink :=
  { P with n := n, link := L, mem_interior := h₁, meets := h₂ }

/-- A link over the part of the capped surface that comes from the cut surface is a
destabilisation of the link carried back. -/
theorem isVerticalDestabilisation_onSurface {P Q : SurfaceLink} {c : Knot.Link P.model P.S 1}
    {g : PartialDiffeomorph P.model Q.model P.S Q.S ∞} (hg : SurfaceLink.IsCutAlong P Q c g)
    {n : ℕ} (L : Knot.Link (Q.model.prod (𝓡∂ 1)) (Q.S × unitInterval) n)
    (hL : ∀ i t, (L i t).1 ∈ g.symm.source) (h₁ : ∀ i t, ((L i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (h₂ : ∀ x : Q.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x)
    (h₃ : ∀ x : P.S × unitInterval, ∃ i t, cutLink L g.symm hL i t ∈ connectedComponent x) :
    (onSurface P (cutLink L g.symm hL) h₁ h₃).IsVerticalDestabilisation (onSurface Q L h₁ h₂) := by
  refine ⟨c, g, rfl, hg, fun i t h => ?_, fun i t => ?_⟩
  · have h' : g.symm (L i t).1 ∈ g.source := g.symm.map_source (hL i t)
    rw [hg.1] at h'
    exact h' h
  · exact Prod.ext (g.right_inv (hL i t)).symm rfl

/-- A clopen set of the surface of `P` which misses the cutting curve stays clopen in the capped
surface. -/
theorem isClopen_image_of_isCutAlong {P Q : SurfaceLink} {c : Knot.Link P.model P.S 1}
    {g : PartialDiffeomorph P.model Q.model P.S Q.S ∞} (hg : SurfaceLink.IsCutAlong P Q c g)
    {U : Set P.S} (hU : IsClopen U) (hc : Disjoint c.carrier U) : IsClopen (g '' U) := by
  have hsub : U ⊆ g.source := hg.1 ▸ disjoint_left.1 hc.symm
  exact ⟨(hU.isClosed.isCompact.image_of_continuousOn
    (g.contMDiffOn.continuousOn.mono hsub)).isClosed,
    g.toOpenPartialHomeomorph.isOpen_image_of_subset_source hU.isOpen hsub⟩

/-- A handle at two points off the projection of a link on the surface of `Q`; the link carried
back to the new surface meets every component. -/
theorem exists_handle_onSurface (Q : SurfaceLink) {n : ℕ}
    (L : Knot.Link (Q.model.prod (𝓡∂ 1)) (Q.S × unitInterval) n)
    (h₁ : ∀ i t, ((L i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (h₂ : ∀ x : Q.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x) {K : Set Q.S}
    (hK : IsClosed K) (hL : ∀ i t, (L i t).1 ∈ K) {x y : Q.S} (hx : x ∉ K) (hy : y ∉ K)
    (hxy : x ≠ y) :
    ∃ (P : SurfaceLink) (c : Knot.Link P.model P.S 1)
      (g : PartialDiffeomorph P.model Q.model P.S Q.S ∞), SurfaceLink.IsCutAlong P Q c g ∧
      K ⊆ g.target ∧ x ∉ g.target ∧ y ∉ g.target ∧
      ∀ z : P.S × unitInterval, ∃ i t, (g.symm (L i t).1, (L i t).2) ∈ connectedComponent z := by
  obtain ⟨P, c, g, h, hcut, hmiss, hlink, hKg, hxg, hyg⟩ :=
    exists_handle (onSurface Q L h₁ h₂) hK hL hx hy hxy
  refine ⟨P, c, g, hcut, hKg, hxg, hyg, fun z => ?_⟩
  obtain ⟨i, t, hit⟩ := P.meets z
  have he : L (Fin.cast h i) t = (g (P.link i t).1, (P.link i t).2) := hlink i t
  have hs : (P.link i t).1 ∈ g.source := hcut.1 ▸ hmiss i t
  refine ⟨Fin.cast h i, t, ?_⟩
  rw [he]
  exact (g.left_inv hs).symm ▸ hit

open Knot.Link in
/-- A smooth family of links whose projections miss a finite set of points that meets every
component of the surface comes from a smooth family on a connected surface: each of its members
is obtained by destabilisations from the member of the new family with the same parameter. -/
theorem exists_connected_family (k : ℕ) : ∀ (Q : SurfaceLink) [Nonempty Q.S] {n : ℕ}
    (F : ℝ → Knot.Link (Q.model.prod (𝓡∂ 1)) (Q.S × unitInterval) n) (s : Finset Q.S) (K : Set Q.S),
    s.card ≤ k + 1 → IsClosed K → (∀ x ∈ s, x ∉ K) →
    (∀ U : Set Q.S, IsClopen U → U.Nonempty → ∃ x ∈ s, x ∈ U) → IsSmoothFamily F →
    (∀ u i t, (F u i t).1 ∈ K) → ∀ (h₁ : ∀ u i t, ((F u i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (h₂ : ∀ u (x : Q.S × unitInterval), ∃ i t, F u i t ∈ connectedComponent x),
    ∃ (P : SurfaceLink) (G : ℝ → Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) n)
      (h₁' : ∀ u i t, ((G u i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1)
      (h₂' : ∀ u (x : P.S × unitInterval), ∃ i t, G u i t ∈ connectedComponent x),
      ConnectedSpace P.S ∧ IsSmoothFamily G ∧
        ∀ u, ReflTransGen SurfaceLink.IsVerticalDestabilisation (onSurface P (G u) (h₁' u) (h₂' u))
          (onSurface Q (F u) (h₁ u) (h₂ u)) := by
  classical
  induction k with
  | zero =>
    intro Q _ n F s K hs hK hsK hsU hF hFK h₁ h₂
    have : PreconnectedSpace Q.S := preconnectedSpace_iff_clopen.2 fun U hU => by
      by_contra! h
      obtain ⟨x, hx, hxU⟩ := hsU U hU h.1
      obtain ⟨y, hy, hyU⟩ := hsU Uᶜ hU.compl (nonempty_compl.2 h.2)
      exact hyU (Finset.card_le_one.1 hs x hx y hy ▸ hxU)
    exact ⟨Q, F, h₁, h₂, ⟨inferInstance⟩, hF, fun _ => .refl⟩
  | succ k ih =>
    intro Q _ n F s K hs hK hsK hsU hF hFK h₁ h₂
    by_cases hcard : s.card ≤ k + 1
    · exact ih Q F s K hcard hK hsK hsU hF hFK h₁ h₂
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < s.card by omega)
    obtain ⟨P, c, g, hcut, hKg, hxg, hyg, hP⟩ := exists_handle_onSurface Q (F 0) (h₁ 0) (h₂ 0)
      (hK.union ((s.erase x).erase y).finite_toSet.isClosed) (fun i t => Or.inl (hFK 0 i t))
      (x := x) (y := y) (by simp [hsK x hx]) (by simp [hsK y hy]) hxy
    have hsrc : ∀ u i t, (F u i t).1 ∈ g.symm.source := fun u i t => hKg (Or.inl (hFK u i t))
    let G : ℝ → Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) n := fun u =>
      cutLink (F u) g.symm (hsrc u)
    have hG : IsSmoothFamily G := fun i =>
      (g.symm.contMDiffOn.comp_contMDiff (contMDiff_fst.comp (hF i)) fun p =>
        hsrc p.1 i p.2).prodMk (contMDiff_snd.comp (hF i))
    have h₂' : ∀ u (x : P.S × unitInterval), ∃ i t, G u i t ∈ connectedComponent x := fun u =>
      SurfaceLink.exists_mem_connectedComponent_of_isotopicB
        (isotopic_of_isSmoothFamily hG 0 u) hP
    have : Nonempty P.S := ⟨c 0 0⟩
    have hc : c 0 0 ∈ c.carrier := c.apply_mem_carrier 0 0
    have hcs : (insert (c 0 0) (((s.erase x).erase y).image g.symm)).card ≤ k + 1 := by
      have h1 := Finset.card_insert_le (c 0 0) (((s.erase x).erase y).image g.symm)
      have h2 : (((s.erase x).erase y).image g.symm).card ≤ _ := Finset.card_image_le
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hxy.symm, hy⟩),
        Finset.card_erase_of_mem hx] at h2
      omega
    have hK' : IsClosed (g.symm '' K) := (hK.isCompact.image_of_continuousOn
      (g.symm.contMDiffOn.continuousOn.mono fun z hz => hKg (Or.inl hz))).isClosed
    obtain ⟨P', G', h₁'', h₂'', hP', hG', hd⟩ := ih P G _ (g.symm '' K) hcs hK' (fun z hz => by
      rintro ⟨w, hw, rfl⟩
      have hwg : w ∈ g.target := hKg (Or.inl hw)
      rcases Finset.mem_insert.1 hz with hz | hz
      · have h' : g.symm w ∈ g.source := g.symm.map_source hwg
        rw [hz, hcut.1] at h'
        exact h' hc
      · obtain ⟨v, hv, hvw⟩ := Finset.mem_image.1 hz
        have : v = w := g.symm.injOn (hKg (Or.inr hv)) hwg hvw
        exact hsK v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)) (this ▸ hw))
      (fun U hU hne => by
        by_cases hcU : c 0 0 ∈ U
        · exact ⟨c 0 0, Finset.mem_insert_self _ _, hcU⟩
        have hdisj : Disjoint c.carrier U := disjoint_left.2
          ((isPreconnected_carrier_of_one c).subset_isClopen hU.compl ⟨_, hc, hcU⟩)
        obtain ⟨w, hw, z, hz, rfl⟩ := hsU _ (isClopen_image_of_isCutAlong hcut hU hdisj)
          (hne.image _)
        have hzs : z ∈ g.source := hcut.1 ▸ disjoint_right.1 hdisj hz
        have hzt : g z ∈ g.target := g.map_source hzs
        exact ⟨z, Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨g z, Finset.mem_erase.2
          ⟨fun h => hyg (h ▸ hzt), Finset.mem_erase.2 ⟨fun h => hxg (h ▸ hzt), hw⟩⟩,
          g.left_inv hzs⟩), hz⟩)
      hG (fun u i t => ⟨_, hFK u i t, rfl⟩) h₁ h₂'
    exact ⟨P', G', h₁'', h₂'', hP', hG', fun u => (hd u).tail
      (isVerticalDestabilisation_onSurface hcut (F u) (hsrc u) (h₁ u) (h₂ u) (h₂' u))⟩

/-! ### Points off the projection -/

/-- Near every point of the surface there are points off the projection of a link, in the same
component. -/
theorem exists_mem_connectedComponent_forall_ne (Q : SurfaceLink) {n : ℕ}
    (L : Knot.Link (Q.model.prod (𝓡∂ 1)) (Q.S × unitInterval) n) (x₀ : Q.S) :
    ∃ x ∈ connectedComponent x₀, ∀ i t, (L i t).1 ≠ x := by
  set φ := extChartAt Q.model x₀ with hφ
  have h1 : φ.target ∈ 𝓝 (φ x₀) := by
    have h := extChartAt_target_mem_nhdsWithin (I := Q.model) x₀
    rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint
      BoundarylessManifold.isInteriorPoint)] at h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h1
  have hdense := Skein.dense_compl_iUnion_image_of_contDiffOn (P := ℝ) (F := Q.E) (ι := Fin n)
    (f := fun i t => φ (L i t).1) (D := fun i => (fun t => (L i t).1) ⁻¹' φ.source)
    (fun i => (isOpen_extChartAt_source x₀).preimage
      (continuous_fst.comp (L.contMDiff i).continuous))
    (fun i => contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (n := 1)).comp
      ((contMDiff_fst.comp (L.contMDiff i)).of_le (by simp)).contMDiffOn fun t ht => by
        simpa [hφ, extChartAt_source] using ht))
    (by rw [Module.finrank_self, Q.finrank_eq]; exact one_lt_two)
  obtain ⟨v, hv, hvr⟩ := hdense.exists_mem_open Metric.isOpen_ball
    ⟨φ x₀, Metric.mem_ball_self hr⟩
  have hsub : φ.symm '' Metric.ball (φ x₀) r ⊆ connectedComponent x₀ :=
    (((convex_ball _ _).isPreconnected).image _
      ((continuousOn_extChartAt_symm x₀).mono hball)).subset_connectedComponent
      ⟨φ x₀, Metric.mem_ball_self hr, extChartAt_to_inv x₀⟩
  refine ⟨φ.symm v, hsub ⟨v, hvr, rfl⟩, fun i t h => hv (mem_iUnion.2 ⟨i, t, ?_, ?_⟩)⟩
  · exact (congrArg (· ∈ φ.source) h).mpr (φ.map_target (hball hvr))
  · exact (congrArg φ h).trans (φ.right_inv (hball hvr))

/-- A link that meets every component of a thickened surface misses a finite set of points of the
surface which meets every component. -/
theorem exists_finset_forall_ne (Q : SurfaceLink) {n : ℕ}
    (L : Knot.Link (Q.model.prod (𝓡∂ 1)) (Q.S × unitInterval) n)
    (h₂ : ∀ x : Q.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x) :
    ∃ s : Finset Q.S, (∀ x ∈ s, ∀ i t, (L i t).1 ≠ x) ∧
      ∀ U : Set Q.S, IsClopen U → U.Nonempty → ∃ x ∈ s, x ∈ U := by
  classical
  choose x hx hne using fun i => exists_mem_connectedComponent_forall_ne Q L (L i 0).1
  refine ⟨Finset.univ.image x, fun y hy => ?_, fun U hU ⟨z, hz⟩ => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact hne i
  · obtain ⟨i, t, hit⟩ := h₂ (z, 0)
    refine ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i), ?_⟩
    have h1 : (L i t).1 ∈ U := hU.connectedComponent_subset hz
      (continuous_fst.image_connectedComponent_subset (z, (0 : unitInterval)) ⟨_, hit, rfl⟩)
    have h2 : (L i 0).1 ∈ U := (isPreconnected_range
      (continuous_fst.comp (L.contMDiff i).continuous)).subset_isClopen hU
      ⟨_, ⟨t, rfl⟩, h1⟩ ⟨0, rfl⟩
    exact hU.connectedComponent_subset h2 (hx i)

end FurtherNotions.StableSurfaceLink
