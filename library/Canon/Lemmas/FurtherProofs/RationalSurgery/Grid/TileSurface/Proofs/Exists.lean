/-
A knot of genus `g` has a diagram with a tiled surface of `n + 2 g - 1` tiles.
-/
import Canon.Lemmas.Grid.TileSurface.Bound
import Canon.Lemmas.Knot.GenusZero
import Canon.Lemmas.Knot.RectSurface.Framed
import Canon.Lemmas.Knot.RectSurface.Ordered
import Canon.Lemmas.Knot.RectSurface.Staircase
import Canon.Lemmas.Knot.RectSurface.Surface
import Canon.Lemmas.FurtherProofs.RationalSurgery.Grid.TileSurface.Nonvanishing
import Canon.Lemmas.FurtherProofs.RationalSurgery.GridConcordance.Hat.UnknotTwoPresents
import Canon.Lemmas.FurtherProofs.RationalSurgery.Knot.RectSurface.Proofs.Normal

/-!
# Grid homology vanishes above the genus

A Seifert surface of least genus can be straightened to horizontal and vertical bands, so a knot
of genus `g` is presented by a diagram of grid number `n` with a tiled surface of `n + 2 g - 1`
tiles (`Knot.exists_presents_isTiling`).  Hence the grid homology of every diagram of the knot
vanishes in the Alexander gradings above the genus
(`Grid.Diagram.le_genus_of_nontrivial`).
-/

open Set
open scoped Manifold DirectSum

namespace FurtherProofs.RationalSurgery

/-- The one tile of the two by two diagram of the unknot. -/
theorem Grid.Diagram.exists_isTiling_unknotTwo :
    ∃ (T : Unit → Grid.RectB 2) (σ : Unit → ℤˣ), Grid.Diagram.unknotTwo.IsTiling T σ := by
  refine ⟨fun _ => ⟨0, 1, 0, 1, by decide, by decide⟩, fun _ => -1, ?_⟩
  constructor <;> (try simp only [Grid.InTileBlock, Grid.IsTileCorner]) <;> decide

end FurtherProofs.RationalSurgery

namespace FurtherProofs.RationalSurgery.Knot

open _root_.Knot
open SpineModel in
/-- **A diagram with a tiled surface of least genus.** -/
theorem exists_presents_isTiling
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (hg : 0 < genus K) :
    ∃ (n : ℕ) (G : Grid.Diagram n) (ι : Type) (_ : Fintype ι) (T : ι → Grid.RectB n)
      (σ : ι → ℤˣ), G.Presents K ∧ G.IsTiling T σ ∧ Fintype.card ι + 1 = n + 2 * genus K := by
  obtain ⟨a, δ, d, hr, hδ, hd, he, hv, hgen, hreg, u₀, hu₀, hK⟩ := exists_normal_data K hg
  obtain ⟨δ₁, d₁, r₁, hδ₁, h₁, he₁, i₁⟩ := exists_rectilinear hr hδ hd he hv hgen hreg
  obtain ⟨δ₂, d₂, r₂, hδ₂, h₂, he₂, hl₂, i₂⟩ := IsRectilinear.exists_levelled hr hδ₁ h₁ he₁
  obtain ⟨δ₃, d₃, r₃, hδ₃, h₃, hl₃, hf₃, i₃⟩ := exists_framed hr hδ₂ h₂ he₂ hl₂
  obtain ⟨u₁, hu₁, hi⟩ := (i₁.trans i₂).trans i₃
  obtain ⟨u₂, hu₂, ht⟩ := exists_tiling hr hδ₃ h₃ hl₃ hf₃
  set u := min u₀ (min u₁ u₂)
  have hu : 0 < u := lt_min hu₀ (lt_min hu₁ hu₂)
  obtain ⟨L₀, hL₀, hLK⟩ := hK u ⟨hu, min_le_left _ _⟩
  obtain ⟨K₀, K₁, hK₀, hK₁, e⟩ := hi u ⟨hu, (min_le_right _ _).trans (min_le_left _ _)⟩
  obtain ⟨K₂, n, G, start, L, ι, hι, T, σ, hK₂, hG, hL, hT, hcard⟩ :=
    ht u ⟨hu, (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain rfl : K₀ = L₀ := link_eq_of_forall fun θ => (hK₀ θ).trans (hL₀ θ).symm
  obtain rfl : K₁ = K₂ := link_eq_of_forall fun θ => (hK₁ θ).trans (hK₂ θ).symm
  exact ⟨n, G, ι, hι, T, σ,
    ⟨start, L, hG, (Link.isotopic_toSphere_iff.2 (hL.trans e.symm)).trans hLK⟩, hT, hcard⟩

/-- A knot of genus zero is presented by the two by two diagram. -/
theorem presents_unknotTwo_of_genus_eq_zero
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (hg : genus K = 0)
    {m : ℕ} {G : Grid.Diagram m} (hG : G.Presents K) : Grid.Diagram.unknotTwo.Presents K := by
  obtain ⟨start, L, -, hL⟩ := hG
  have h0 : genus L = 0 := by rw [← genus_toSphere, genus_eq_of_isotopic_sphere hL, hg]
  obtain ⟨s, L', hL', e⟩ := GridConcordance.presents_unknotTwo
  exact ⟨s, L', hL', e.trans ((Link.isotopic_toSphere_iff.2
    ((genus_eq_zero_iff_isotopic_unknot L).1 h0)).symm.trans hL)⟩

end FurtherProofs.RationalSurgery.Knot

namespace FurtherProofs.RationalSurgery.Grid.Diagram

open _root_.Grid

/-- **The hat homology vanishes above the genus.**  In every grid diagram of a knot the grid
homology with one column's variable set to zero is zero in the Alexander gradings above the
genus. -/
theorem le_genus_of_nontrivial
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {n : ℕ} (G : Diagram n) (hG : G.Presents K) (S : SignAssignment n) (i : Fin n) {s : ℤ}
    (hs : Nontrivial (⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => (s : ℚ))) :
    s ≤ (Knot.genus K : ℤ) := by
  have : Subsingleton G.Component := Fintype.card_le_one_iff_subsingleton.1 hG.card_eq.le
  obtain ⟨d, hd⟩ := (DirectSum.nontrivial_iff_exists _).1 hs
  obtain ⟨e⟩ := nonempty_hatHomology_addEquiv_gridHomology_singleton
    (fun a b => Subsingleton.elim (G.comp a) (G.comp b)) S i d s
  have hne := e.toEquiv.nontrivial
  rcases Nat.eq_zero_or_pos (Knot.genus K) with h0 | h0
  · obtain ⟨T, σ, hT⟩ := exists_isTiling_unknotTwo
    have := hT.two_mul_le_of_nontrivial (Knot.presents_unknotTwo_of_genus_eq_zero K h0 hG) G hG
      S _ _ s hne
    rw [Fintype.card_unit] at this
    omega
  · obtain ⟨m, H, ι, hι, T, σ, hH, hT, hcard⟩ := Knot.exists_presents_isTiling K h0
    have := hT.two_mul_le_of_nontrivial hH G hG S _ _ s hne
    omega

end FurtherProofs.RationalSurgery.Grid.Diagram
