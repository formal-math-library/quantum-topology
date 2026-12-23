/-
Frames and parameters of the twisted surgery triangle.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.SweepAngles
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TriangleFrameExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleCoarse
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleShortPaths
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleWeights
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingRadius
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalPlaces
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalWindow
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedFamilies
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedQuadrant

/-!
# The frame of the twisted surgery triangle

The lower circles get fingers from a basepoint `p` in the quadrant of the crossing right of the
longitude and below the meridian and miss a disc about the first half of the meridian, so that
no level of the band of the meridian lies on that half, nor in any band at an angle of a
crossing of a sweep, the coarse picture
of the cores and the longitude is admissible, has weighted far points and `p` lies in one region
with the band of the meridian next to the longitude in that quadrant.  The bands are thinned
only afterwards: the compact sets of the far data and of the short paths across the lower circles
miss them up to height `7 / 8`, and beside every radius between two lower circles they carry far
points at height `15 / 16`; far data of the cores alone have far points at `p` and at height
`± 3 / 4` on the radius of the longitude.  All parallels nearer than a gap to the longitude miss
these sets.  Then small parameters, which do not depend on `m`, give twisted systems for all turns.

## Main definitions

* `KnotFloer.SurgeryFormula.IsFarPicture`: the far data with weights and the thin bands.
* `KnotFloer.SurgeryFormula.IsFarGap`: the gap.

## Main results

* `KnotFloer.SurgeryFormula.exists_isFarPicture`: the frame.
* `KnotFloer.SurgeryFormula.exists_isFarGap`: the gap with the places.
* `KnotFloer.SurgeryFormula.exists_isTwistedSystem`: the parameters and the systems.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
  HeegaardFloer
open FloerAnalysis.Isotopy (IsBand bandDeriv CutFamily crossing exists_cutFamily_of_circles)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- *The far picture* of a frame: far data of the lower circles and a picture `c` of the cores and
the longitude, weights `z` on them that are zero on periodic domains at `p`, a compact set `C`
with short paths across the lower circles, bands thin enough to miss both compact sets up to
height `7 / 8`, and radii `R` between the lower circles with far points at height `15 / 16`. -/
structure IsFarPicture {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t e : ℕ}
    (F : WindingFrame S (t + 1)) (c : Fin e → Circle → S) (Q K C : Set S)
    (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
    (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S)
    (z : Finset S) (p : S) (R : Set ℝ) : Prop where
  far : HS.IsFarData F.lower c Q K circ lo hi ch q
  picture : circleSet c = circleSet F.core ∪ range F.long
  base_mem : p ∈ Q
  subset : ↑z ⊆ Q
  meets : ∀ x ∈ univ \ (circleSet F.lower ∪ circleSet c), ∃ u ∈ z,
    u ∈ connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet c)) x
  eq_zero_of_nonneg : ∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet c) {p} φ →
    (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet c), 0 ≤ φ v) →
    ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet c), φ v = 0
  sum_eq_zero : ∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet c) {p} φ →
    ∑ u ∈ z, φ u = 0
  isCompact : IsCompact C
  disjoint : Disjoint C (circleSet c)
  paths : ∃ G : CutFamily S (Fin (t + 1)), (∀ k, G.curve k = range (F.lower k)) ∧
    ∀ k, ∃ (x y : S) (γ : Path x y), range γ ⊆ C ∧ crossing (G.isCut k) γ = 1 ∧
      (∀ j, j ≠ k → crossing (G.isCut j) γ = 0) ∧
      ∀ v, v = x ∨ v = y → v ∈ univ \ (circleSet F.lower ∪ circleSet c) ∧
        ∀ D, Disjoint D C → ∃ u ∈ Q, u ∈ connectedComponentIn
          ((univ \ (circleSet F.lower ∪ circleSet c)) \ D) v
  strip : ∀ j (x : ℝ × ℝ), |x.2| ≤ 7 / 8 → F.band j x ∉ K ∪ C
  finite_radii : R.Finite
  radii_mem : R ⊆ Ioo F.s₀ (F.s₀ + 2 * π)
  radii_far : ∀ r ∈ R, F.band F.μ (r, -(15 / 16)) ∈ Q ∧ F.band F.μ (r, 15 / 16) ∈ Q
  radii_off : ∀ r ∈ R, ∀ x : ℝ, |x| ≤ 1 → F.band F.μ (r, x) ∉ range F.long
  reach : ∀ s, (∀ i, s ∉ F.level F.μ i) → (∀ k : ℤ, s ≠ F.s₀ + k * (2 * π)) →
    ∃ r ∈ R, ∃ k : ℤ, ∀ x ∈ uIcc s (r + k * (2 * π)),
      (∀ i, x ∉ F.level F.μ i) ∧ ∀ l : ℤ, x ≠ F.s₀ + l * (2 * π)

/-- *A far gap*: a family gap inside which the parallels also miss the compact sets `K` and, with
all their angles on the way to a strand, the radii `R`. -/
structure IsFarGap {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
    {L : Knot.Link (𝓡 3) Y 1} {t : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    (T : Knot.Tube L) (φ : Fin t → E3 → Y) (ι : S → Y) (F : WindingFrame S (t + 1))
    (σ : ℝ × ℝ → ℝ) (K : Set S) (R : Set ℝ) (η : ℝ) : Prop
    extends IsFamilyGap T φ ι F σ η where
  avoid : ∀ a c : ℝ, |c - F.s₀| < η → ∀ x ∈ K, ι x ≠ torusPoint T a c
  radii : ∀ a c u w : ℝ, |c - F.s₀| < η → |u| ≤ 7 / 8 → w ∈ Icc (0 : ℝ) 1 → ∀ r ∈ R, ∀ x : ℝ,
    |x| ≤ 1 → ι (F.band F.μ (r, x)) ≠ torusPoint T a (w * σ (c, u) + (1 - w) * c)

/-- **Radii between the points of a periodic set** that is finite on a period: finitely many reach
every other level without meeting the set or the lattice. -/
theorem exists_radii {L : Set ℝ} {s₀ : ℝ} (hper : ∀ s (k : ℤ), s + k * (2 * π) ∈ L ↔ s ∈ L)
    (hfin : (L ∩ Icc s₀ (s₀ + 2 * π)).Finite) :
    ∃ R : Set ℝ, R.Finite ∧ R ⊆ Ioo s₀ (s₀ + 2 * π) \ L ∧
      ∀ s ∉ L, (∀ k : ℤ, s ≠ s₀ + k * (2 * π)) → ∃ r ∈ R, ∃ k : ℤ,
        ∀ x ∈ uIcc s (r + k * (2 * π)), x ∉ L ∧ ∀ l : ℤ, x ≠ s₀ + l * (2 * π) := by
  classical
  have hπ := Real.two_pi_pos
  set M : Finset ℝ := insert s₀ (insert (s₀ + 2 * π) hfin.toFinset) with hM
  have hIcc : ∀ x ∈ M, x ∈ Icc s₀ (s₀ + 2 * π) := by
    intro x hx
    simp only [hM, Finset.mem_insert, Set.Finite.mem_toFinset] at hx
    rcases hx with rfl | rfl | hx
    exacts [⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩, hx.2]
  set P : Set (ℝ × ℝ) := {ab | ab.1 ∈ M ∧ ab.2 ∈ M ∧ ab.1 < ab.2 ∧ ∀ x ∈ Ioo ab.1 ab.2, x ∉ M}
  have hfree : ∀ ab ∈ P, ∀ x ∈ Ioo ab.1 ab.2,
      x ∈ Ioo s₀ (s₀ + 2 * π) ∧ x ∉ L ∧ ∀ l : ℤ, x ≠ s₀ + l * (2 * π) := by
    intro ab hab x hx
    have h1 := hIcc _ hab.1
    have h2 := hIcc _ hab.2.1
    have hx' : x ∈ Ioo s₀ (s₀ + 2 * π) := ⟨h1.1.trans_lt hx.1, hx.2.trans_le h2.2⟩
    refine ⟨hx', fun hL => hab.2.2.2 x hx ?_, fun l hl => ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (hfin.mem_toFinset.2 ⟨hL, Ioo_subset_Icc_self hx'⟩))
    · have e0 : (0 : ℝ) < l := by nlinarith [hx'.1]
      have e1 : (l : ℝ) < 1 := by nlinarith [hx'.2]
      have e0' : (0 : ℤ) < l := by exact_mod_cast e0
      have e1' : l < (1 : ℤ) := by exact_mod_cast e1
      omega
  refine ⟨(fun ab => (ab.1 + ab.2) / 2) '' P,
    ((M.finite_toSet.prod M.finite_toSet).subset fun ab h => ⟨h.1, h.2.1⟩).image _, ?_,
    fun s hs hs₀ => ?_⟩
  · rintro _ ⟨ab, hab, rfl⟩
    have := hfree ab hab ((ab.1 + ab.2) / 2) ⟨by linarith [hab.2.2.1], by linarith [hab.2.2.1]⟩
    exact ⟨this.1, this.2.1⟩
  set k : ℤ := ⌊(s - s₀) / (2 * π)⌋
  set u := s - k * (2 * π)
  have hu : s₀ < u ∧ u < s₀ + 2 * π := by
    have h1 := (le_div_iff₀ hπ).1 (Int.floor_le ((s - s₀) / (2 * π)))
    have h2 := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one ((s - s₀) / (2 * π)))
    refine ⟨lt_of_le_of_ne (by simp only [u]; linarith) fun e => hs₀ k ?_, ?_⟩
    · simp only [u] at e
      linarith
    · simp only [u]
      linarith
  have hne₁ : (M.filter (· < u)).Nonempty :=
    ⟨s₀, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hu.1⟩⟩
  have hne₂ : (M.filter (u < ·)).Nonempty :=
    ⟨s₀ + 2 * π, Finset.mem_filter.2 ⟨by simp [hM], hu.2⟩⟩
  set a := (M.filter (· < u)).max' hne₁
  set b := (M.filter (u < ·)).min' hne₂
  obtain ⟨ha, hau⟩ := Finset.mem_filter.1 ((M.filter (· < u)).max'_mem hne₁)
  obtain ⟨hb, hub⟩ := Finset.mem_filter.1 ((M.filter (u < ·)).min'_mem hne₂)
  have huM : u ∉ M := by
    simp only [hM, Finset.mem_insert, Set.Finite.mem_toFinset, not_or]
    refine ⟨hu.1.ne', hu.2.ne, fun h => hs ?_⟩
    have := (hper u k).2 h.1
    simpa [u] using this
  have hab : (a, b) ∈ P := by
    refine ⟨ha, hb, hau.trans hub, fun x hx hxM => ?_⟩
    rcases lt_trichotomy x u with h | h | h
    · exact hx.1.not_ge (Finset.le_max' _ x (Finset.mem_filter.2 ⟨hxM, h⟩))
    · exact huM (h ▸ hxM)
    · exact hx.2.not_ge (Finset.min'_le _ x (Finset.mem_filter.2 ⟨hxM, h⟩))
  refine ⟨_, mem_image_of_mem _ hab, k, fun x hx => ?_⟩
  have hmem : x - k * (2 * π) ∈ Ioo a b := by
    have hlt : a < b := hau.trans hub
    rcases mem_uIcc.1 hx with h | h <;>
      constructor <;> simp only [u] at hau hub <;> linarith [h.1, h.2]
  obtain ⟨-, h1, h2⟩ := hfree (a, b) hab _ hmem
  refine ⟨fun hL => h1 ((hper _ k).1 (by simpa using hL)), fun l hl => h2 (l - k) ?_⟩
  push_cast
  linarith

section Frame

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {t : ℕ}
  {T : Knot.Tube L} {φ : Fin t → E3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {V : X × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}

set_option maxHeartbeats 400000 in
/-- **The frame with a far picture.** -/
theorem exists_isFarPicture [ConnectedSpace S]
    (h : SurfaceCollar (Manifold.sphereOrientation 3) T φ oX V)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hz : T.IsZeroFramed)
    (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (hΦ : oS.Preserves oX Φ)
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0) {a₀ δ θ₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hfeet : ∀ a θ : ℝ, |a - a₀| ≤ 2 * δ →
      T 0 (a, (Circle.exp θ : ℂ)) ∉ ⋃ i, φ i '' closedFeet)
    (hlong : ∀ a : ℝ, T 0 (a, (Circle.exp θ₀ : ℂ)) ∉ ⋃ i, φ i '' closedFeet) :
    ∃ (F : WindingFrame S (t + 1)) (δ₀ : ℝ) (σ : ℝ × ℝ → ℝ),
      IsTubeFrame T φ (level V ∘ Φ) F a₀ δ₀ σ ∧
      ∃ (c : Fin (t + 1 + 1) → Circle → S) (Q K C : Set S) (circ : S → Fin (t + 1))
        (lo hi : S → ℝ) (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S)
        (z : Finset S) (p : S) (R : Set ℝ),
        IsFarPicture F c Q K C circ lo hi ch q z p R ∧
        ∃ (Q' K' : Set S) (circ' : S → Fin (t + 1)) (lo' hi' : S → ℝ)
          (ch' : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q' : S → ZMod 4 → S),
          HS.IsFarData F.lower F.core Q' K' circ' lo' hi' ch' q' ∧
          F.band F.μ (F.s₀, -(3 / 4)) ∈ Q' ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q' ∧ p ∈ Q' ∧
          Disjoint F.halfBands K' ∧
          (∀ i, ∀ y ∈ Icc F.s₀ (F.s₀ + π), y ∉ F.level F.μ i) ∧
          ((∀ j, j ≠ F.μ → ∀ i, ∀ y ∈ F.level j i,
              Real.cos y ≠ 0 ∧ 8 * Real.sin y ≠ Real.cos y ∧ 4 * Real.sin y ≠ Real.cos y) ∧
            ∀ i, ∀ y ∈ F.level F.μ i, cosineHump (2 / 5) 2 (y - (F.s₀ + π)) ≠ 2 / 3 ∧
              cosineHump (1 / 4) (3 / 4) (y - (F.s₀ + π)) ≠ 1 / 2) ∧
          ∃ η > 0, ∀ s ∈ Ioo F.s₀ (F.s₀ + η), ∀ x ∈ Ioo (-1 : ℝ) 0, F.band F.μ (s, x) ∈
            connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet c)) p := by
  classical
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  have hι : Injective (level V ∘ Φ) := fun x y e =>
    Φ.injective (congrArg Prod.fst (h.injective e))
  obtain ⟨ρ, G, A, H⟩ := h.exists_triangleCoordinates ho hφ hoS hΦ hδ hfeet hlong
  obtain ⟨B, hB, hBpos, hBd, hBl, hBoff, hBr⟩ := h.exists_frameBands ho hφ hoS Φ hΦ hδ hδ1 hfeet
  obtain ⟨c₀, hc₀, hc₀r, -⟩ := exists_longitude h hφ Φ hδ hδ1 hBl hlong
  set μ : Fin (t + 1) := Fin.last t
  have hcs : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle (B j) 0) := fun j =>
    (hB j).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp
  -- the coarse picture read in both ways
  set E₁ : Set S := (⋃ i, range fun s => G i (s, 0)) ∪ (range fun v : ℝ => A (0, v)) ∪
    range fun u : ℝ => A (u, 0) with hE₁
  have hmer : ∀ v : ℝ, ((0 : ℝ), v) ∈ cross ρ := fun v =>
    mem_cross.2 (Or.inl ⟨0, by simpa using H.pos⟩)
  have hlon : ∀ u : ℝ, (u, (0 : ℝ)) ∈ cross ρ := fun u =>
    mem_cross.2 (Or.inr ⟨0, by simpa using H.pos⟩)
  have hEeq : E₁ = (⋃ j, range (graphCircle (B j) 0)) ∪ range c₀ := by
    refine image_injective.2 hι ?_
    have hpar : (level V ∘ Φ) '' range (fun v : ℝ => A (0, v)) =
        range fun a : ℝ => T 0 (a, (Circle.exp θ₀ : ℂ)) := by
      rw [← range_comp, show ((level V ∘ Φ) ∘ fun v : ℝ => A (0, v)) =
        (fun a : ℝ => T 0 (a, (Circle.exp θ₀ : ℂ))) ∘ fun v : ℝ => a₀ - 2 * π * v from
          funext fun v => by
            show (level V ∘ Φ) (A (0, v)) = _
            rw [H.level_torus _ (hmer v)]
            simp [torusPlane, torusCoord]]
      exact Surjective.range_comp (fun a => ⟨(a₀ - a) / (2 * π), by field_simp; ring⟩) _
    have hcore : (level V ∘ Φ) '' range (fun u : ℝ => A (u, 0)) =
        range fun θ : ℝ => T 0 (a₀, (Circle.exp θ : ℂ)) := by
      rw [← range_comp, show ((level V ∘ Φ) ∘ fun u : ℝ => A (u, 0)) =
        (fun θ : ℝ => T 0 (a₀, (Circle.exp θ : ℂ))) ∘ fun u : ℝ => θ₀ + 2 * π * u from
          funext fun u => by
            show (level V ∘ Φ) (A (u, 0)) = _
            rw [H.level_torus _ (hlon u)]
            simp only [torusPlane, torusCoord, mul_zero, sub_zero, comp_apply]]
      exact Surjective.range_comp (fun a => ⟨(a - θ₀) / (2 * π), by field_simp; ring⟩) _
    have hslope : range (slopeLoop T 1 0 0 1 fun _ => a₀) =
        range fun θ : ℝ => T 0 (a₀, (Circle.exp θ : ℂ)) := by
      rw [← Circle.exp_surjective.range_comp (slopeLoop T 1 0 0 1 fun _ => a₀)]
      exact congrArg range (funext fun θ => by
        simp [comp_apply, slopeLoop_exp (s := 1) (p := 1) (q := 0) (r := 0) (by norm_num),
          slopePoint])
    have hl : (level V ∘ Φ) '' range c₀ = range fun a : ℝ => T 0 (a, (Circle.exp θ₀ : ℂ)) := by
      rw [← range_comp]
      exact hc₀r
    rw [hE₁, image_union, image_union, image_union, image_iUnion, image_iUnion, hpar, hcore, hl]
    simp only [H.range_core, hBr, upperCircle, ← hslope]
    ext x
    simp only [mem_union, mem_iUnion, Fin.exists_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
    tauto
  -- the open quadrant misses the coarse picture
  have hquad : ∀ x : ℝ × ℝ, 0 < x.1 → x.1 < ρ → -ρ < x.2 → x.2 < 0 → A x ∉ E₁ := by
    intro x h1 h2 h3 h4
    have hx : x ∈ cross ρ := mem_cross.2 (Or.inl ⟨0, by rw [Int.cast_zero, sub_zero, abs_of_pos h1]
                                                        exact h2⟩)
    have hρ := H.lt_half
    rintro ((hm | ⟨v, hv⟩) | ⟨u, hu⟩)
    · obtain ⟨i, s, e⟩ := mem_iUnion.1 hm
      exact H.band_ne i (s, 0) (by simp) _ hx e
    · obtain ⟨⟨m, hm⟩, -⟩ := H.injective _ hx _ (hmer v) hv.symm
      simp only [sub_zero] at hm
      have a : (0 : ℝ) < m := by linarith
      have b : (m : ℝ) < 1 := by linarith
      have a' : 0 < m := by exact_mod_cast a
      have b' : m < 1 := by exact_mod_cast b
      omega
    · obtain ⟨-, n, hn⟩ := H.injective _ hx _ (hlon u) hu.symm
      simp only [sub_zero] at hn
      have a : (-1 : ℝ) < n := by linarith
      have b : (n : ℝ) < 0 := by linarith
      have a' : (-1 : ℤ) < n := by exact_mod_cast a
      have b' : n < 0 := by exact_mod_cast b
      omega
  have hEc : IsClosed E₁ := by
    rw [hEeq]
    exact ((isClosed_iUnion_of_finite fun j =>
      (isCompact_range (hcs j).isEmbedding.continuous).isClosed).union
        (isCompact_range hc₀.isSmoothEmbedding.isEmbedding.continuous).isClosed)
  -- the lower circles
  set half : Fin (t + 1) × Bool → S := fun x =>
    B x.1 ((if x.1 = μ then θ₀ else 0) + (if x.2 then π else 0), 0)
  -- the angles of the crossings of a sweep
  obtain ⟨A₁, A₂, hA₁, hA₂, hcross₁, hcross₂⟩ := exists_crossingAngles
  set crossings : Set S := ⋃ j, (fun a => B j (a, 0)) ''
    if j = μ then (fun u => u + (θ₀ + π)) '' A₂ else A₁
  have hcrossings : crossings.Finite := finite_iUnion fun j => by
    split_ifs
    exacts [(hA₂.image _).image _, hA₁.image _]
  obtain ⟨α, hα, hαd, hαc, hαD, hhalf, hαP, hαt, T', -, -, hfing⟩ :=
    H.exists_lowerCircles_quadrant h hφ hH hEc.isOpen_compl hquad
      (b := Sum.elim (Sum.elim (fun i => graphCircle (G i) 0) fun o : Bool =>
          Manifold.circleDescent fun u =>
            A (0 + u • if o then meridianDirection else longitudeDirection))
        fun o : Option (Fin (t + 1)) => o.elim c₀ fun j => graphCircle (B j) 0)
      (fun j => by
        rcases j with (i | o) | o
        · exact (H.isBand i).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp
        · cases o
          exacts [(H.isSmoothEmbedding_axis (Or.inr rfl)).2,
            (H.isSmoothEmbedding_axis (Or.inl rfl)).2]
        · cases o
          exacts [hc₀.isSmoothEmbedding, hcs _])
      (P := phasePoints G ∪ (range half ∪ crossings))
      ((finite_range _).union ((finite_range _).union hcrossings))
  have hρ0 := H.pos
  set r := ρ / 20 with hrd
  have hr : 0 < r := by linarith
  have hdisc : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 ≤ r ^ 2 → ∀ k, A x ∉ range (α k) := fun x hx =>
    hhalf x (mem_halfMeridianDisc_of_sq_le hρ0 H.lt_half hx)
  obtain ⟨F₁, hlow, hband, htor, -, hFr⟩ :=
    (H.mono (half_pos hr) (by linarith)).exists_frame h hφ hα hαd hαc.isPreconnected
    (fun k i => hαt k (Sum.inl (Sum.inl i)))
    (fun w hw k => by
      rcases hw with rfl | rfl
      exacts [hαt k (Sum.inl (Sum.inr true)), hαt k (Sum.inl (Sum.inr false))])
    (fun k => (hαP k).mono_right subset_union_left) (hdisc _ (by ring_nf; nlinarith))
    (hdisc _ (by ring_nf; positivity))
  subst hlow hband htor
  have hb₁ : quadrantPoint ρ ∈ cross ρ := mem_cross.2 (Or.inl ⟨0, by
    rw [Int.cast_zero, sub_zero, abs_of_pos (by simp; linarith)]
    simp
    linarith⟩)
  -- the frame based at the point of the rim
  set F₀ : TriangleFrame S t :=
    { F₁ with
      base := F₁.torus (quadrantPoint ρ)
      base_notMem := fun hm => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 hm
        exact hhalf _ (quadrantPoint_mem ρ) k hk
      base_outside := by
        rintro (hm | ⟨x, hx, e⟩)
        · obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 hm
          exact H.band_ne i p ((show |p.2| < 1 / 2 from hp).trans (by norm_num)) _ hb₁ e
        · have hrad := F₁.radius_pos
          obtain ⟨⟨m, hm⟩, n, hn⟩ := H.injective x (mem_cross.2 ((mem_cross.1 hx).imp
            (fun ⟨m, hm⟩ => ⟨m, hm.trans_le (by linarith)⟩)
            fun ⟨m, hm⟩ => ⟨m, hm.trans_le (by linarith)⟩)) _ hb₁ e
          have far : ∀ (q : ℝ) (k : ℤ), r / 2 < q → q < 1 / 2 → ¬|q + k| < F₁.radius / 2 := by
            intro q k h1 h2 hk
            obtain ⟨k1, k2⟩ := abs_lt.1 hk
            have a : (-1 : ℝ) < k := by linarith
            have b : (k : ℝ) < 0 := by linarith
            have a' : -1 < k := by exact_mod_cast a
            have b' : k < 0 := by exact_mod_cast b
            omega
          have hρ := H.lt_half
          rcases mem_cross.1 hx with ⟨k, hk⟩ | ⟨k, hk⟩
          · refine far (ρ / 20) (m - k) (by linarith) (by linarith) ?_
            rwa [Int.cast_sub, show ρ / 20 + ((m : ℝ) - k) = x.1 - k by simp at hm; linarith]
          · refine far (3 * ρ / 10) (k - n) (by linarith) (by linarith) ?_
            rw [Int.cast_sub,
              show 3 * ρ / 10 + ((k : ℝ) - n) = -(x.2 - k) by simp at hn; linarith, abs_neg]
            exact hk }
  have hcoarseE : circleSet F₀.coarseSystem = E₁ := by
    rw [F₀.circleSet_coarseSystem, F₀.circleSet_meridianSystem, F₀.circleSet_coreLongitude, hE₁]
    ext x
    simp only [mem_union]
    tauto
  have hcoarse := fun φ => F₀.coarse_eq_zero (φ := φ) (T := T') hfing (by
    rw [hcoarseE]
    exact disjoint_compl_left)
  obtain ⟨z, hzoff, hzmeet, hzsum⟩ := F₀.exists_weighted_points hcoarse
  -- the straightened bands
  obtain ⟨B', δ', σ, Rb, hB'0⟩ := exists_radialBands Φ hδ hδ1 hfeet hlong hB hBpos hBd hBl hBoff
    hBr hc₀ hc₀r hα hαd (fun i j => hαt i (Sum.inr (some j))) (fun i => hαt i (Sum.inr none))
    (fun j i m hm => by
      obtain ⟨e, he⟩ := exists_halfTurn_eq (hB j) (if j = μ then θ₀ else 0) m
      rw [he] at hm
      exact disjoint_left.1 (hαP i) hm (Or.inr (Or.inl ⟨(j, e), rfl⟩)))
  -- the radii
  set Lv : Set ℝ := {s | ∃ i, B' μ (s, 0) ∈ range (F₀.lower i)}
  have hrad := Rb.isRadial_lower μ
  have hLfin : (Lv ∩ Icc θ₀ (θ₀ + 2 * π)).Finite := by
    have : ∀ i, ({s | B' μ (s, 0) ∈ range (F₀.lower i)} ∩ Icc θ₀ (θ₀ + 2 * π)).Finite := fun i => by
      have hc : IsCompact ({s | B' μ (s, 0) ∈ range (F₀.lower i)} ∩ Icc θ₀ (θ₀ + 2 * π)) :=
        isCompact_Icc.inter_left ((isCompact_range (hα i).isEmbedding.continuous).isClosed.preimage
          ((Rb.isBand μ).contMDiff.continuous.comp (by fun_prop)))
      refine hc.finite ⟨discreteTopology_subtype_iff'.2 fun x hx => ?_⟩
      obtain ⟨U, hUm, hU, hxU⟩ := _root_.mem_nhds_iff.1 (hrad.discrete i x hx.1)
      exact ⟨U, hU, Subset.antisymm (fun y hy => hUm hy.1 hy.2.1)
        (singleton_subset_iff.2 ⟨hxU, hx⟩)⟩
    refine (finite_iUnion this).subset fun s hs => ?_
    obtain ⟨i, hi⟩ := hs.1
    exact mem_iUnion.2 ⟨i, hi, hs.2⟩
  obtain ⟨R, hRfin, hR, hreach⟩ := exists_radii (L := Lv) (s₀ := θ₀)
    (fun s k => by simp only [Lv, mem_ofPred_eq, (Rb.isBand μ).periodic_int]) hLfin
  have hoffLong : ∀ r ∈ Ioo θ₀ (θ₀ + 2 * π), ∀ v : ℝ, |v| < 1 → B' μ (r, v) ∉ range c₀ := by
    intro r hr v hv hm
    have h0 : B μ (r, 0) ∈ range c₀ := by
      rw [← hB'0]
      exact ((Rb.isRadial μ).mem_iff none (r, 0) (by simp)).2
        (((Rb.isRadial μ).mem_iff none (r, v) hv).1 hm)
    obtain ⟨u, hu⟩ := h0
    obtain ⟨τ, hτ, rfl⟩ := hc₀.eq_exp u (r, 0) (by simp) hu
    rw [hc₀.apply_exp τ hτ] at hu
    obtain ⟨-, k, hk⟩ := (hB μ).injective (θ₀, τ) (r, 0) hτ (by simp) hu
    simp only at hk
    obtain ⟨h1, h2⟩ := hr
    have e0 : ((-1 : ℤ) : ℝ) < k := by push_cast; nlinarith [Real.two_pi_pos]
    have e1 : (k : ℝ) < 0 := by nlinarith [Real.two_pi_pos]
    have e0' : (-1 : ℤ) < k := by exact_mod_cast e0
    have e1' : k < (0 : ℤ) := by exact_mod_cast e1
    omega
  have hRlong := fun r hr => hoffLong r (hR hr).1
  set sgn : Bool → ℝ := fun b => if b then 1 else -1
  have hsgn : ∀ b v, |sgn b * v| = |v| := fun b v => by cases b <;> simp [sgn]
  have hoff : ∀ r ∈ R, ∀ v : ℝ, |v| < 1 → v ≠ 0 → B' μ (r, v) ∈
      univ \ (circleSet F₀.lower ∪ circleSet F₀.coarseSystem) := by
    intro r hr v hv hv0
    refine ⟨trivial, ?_⟩
    rintro (hm | hm)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact (hR hr).2 ⟨i, (hrad.mem_iff i (r, v) hv).1 hi⟩
    · rw [hcoarseE, hEeq] at hm
      rcases hm with hm | hm
      · obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
        obtain ⟨s, -, hs⟩ := exists_graphCircle_zero_eq (hB j) u
        rw [hs, ← hB'0] at hu
        obtain rfl := Rb.band_disjoint j μ (s, 0) (r, v) (by simp) hv hu
        exact hv0 ((Rb.isBand μ).injective (s, 0) (r, v) (by simp) hv hu).1.symm
      · exact hRlong r hr v hv hm
  -- the quadrant
  obtain ⟨η, hη, hregion⟩ := exists_band_mem_quadrant h H Rb hhalf
    (E := circleSet F₀.coarseSystem) (fun x h1 h2 h3 h4 => hcoarseE ▸ hquad x h1 h2 h3 h4)
    (fun s hs v hv hm => by
      have hv' : |v| < 1 := abs_lt.2 ⟨hv.1, by linarith [hv.2]⟩
      rw [hcoarseE, hEeq] at hm
      rcases hm with hm | hm
      · obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
        obtain ⟨x, -, hx⟩ := exists_graphCircle_zero_eq (hB j) u
        rw [hx, ← hB'0] at hu
        obtain rfl := Rb.band_disjoint j μ (x, 0) (s, v) (by simp) hv' hu
        exact hv.2.ne ((Rb.isBand μ).injective (x, 0) (s, v) (by simp) hv' hu).1.symm
      · exact hoffLong s hs v hv' hm)
  -- the far data
  set E : Set S := insert F₀.base (↑z ∪ (fun x : ℝ × Bool => B' μ (x.1, sgn x.2 * (1 / 2))) ''
    (R ×ˢ univ)) with hE
  have hIfin : (R ×ˢ (univ : Set Bool)).Finite := hRfin.prod finite_univ
  obtain ⟨Q₁, K₁, circ, lo, hi, ch, q, hEQ, hfar⟩ := F₀.exists_coarseFarData (E := E)
    ((z.finite_toSet.union (hIfin.image _)).insert _)
    (insert_subset ⟨mem_univ _, fun hm => hm.elim F₀.base_notMem F₀.base_notMem_coarse⟩
      (union_subset hzoff (image_subset_iff.2 fun x hx => hoff x.1 hx.1 _
        (by rw [hsgn]; norm_num) (by cases x.2 <;> simp [sgn]))))
  obtain ⟨cut, hcut⟩ := exists_cutFamily_of_circles F₀.lower_isSmoothEmbedding F₀.lower_disjoint
  obtain ⟨C, hCc, hCd, hpaths⟩ := F₀.exists_shortPaths hfar hcut
  -- the far data of the cores alone
  have hgraph : ∀ j, graphCircle (B' j) 0 = graphCircle (B j) 0 := fun j =>
    graphCircle_zero_congr (hB'0 j)
  have hcd : HeegaardFloer.CurveFamily.IsCurveFamily fun j => graphCircle (B' j) 0 :=
    TorusChart.isCurveFamily (fun j => hgraph j ▸ hcs j) fun i j hij => by
      refine disjoint_left.2 ?_
      rintro x ⟨u, rfl⟩ ⟨v, hv⟩
      obtain ⟨s, -, hs⟩ := exists_graphCircle_zero_eq (Rb.isBand i) u
      obtain ⟨r, -, hr⟩ := exists_graphCircle_zero_eq (Rb.isBand j) v
      rw [hr, hs] at hv
      exact hij (Rb.band_disjoint j i _ _ (by simp) (by simp) hv).symm
  have hθ₀ : ∀ i, θ₀ ∉ {s | B' μ (s, 0) ∈ range (F₀.lower i)} := fun i hi =>
    Rb.zero_notMem μ i 0 (by simpa [μ] using hi)
  have hradius := fun (v : ℝ) (hv : |v| < 1) (hv0 : v ≠ 0) =>
    radius_notMem Rb.isBand Rb.band_disjoint Rb.isRadial_lower (μ := μ) hθ₀ hv hv0
  have hbase : F₀.base ∈ univ \
      (circleSet F₀.lower ∪ circleSet fun j => graphCircle (B' j) 0) := by
    refine ⟨mem_univ _, fun hm => hm.elim F₀.base_notMem fun hm => F₀.base_notMem_coarse ?_⟩
    rw [hcoarseE, hEeq]
    simp only [circleSet, hgraph] at hm
    exact Or.inl hm
  obtain ⟨Q₂, K₂, circ', lo', hi', ch', q', hEQ', hfarc⟩ := HS.exists_farData
    (TorusChart.isCurveFamily hα hαd) hcd Rb.crosses_core
    (E := {B' μ (θ₀, -(1 / 2)), B' μ (θ₀, 1 / 2), F₀.base}) (toFinite _)
    (insert_subset (hradius _ (by norm_num) (by norm_num))
      (insert_subset (hradius _ (by norm_num) (by norm_num)) (singleton_subset_iff.2 hbase)))
  obtain ⟨w, hw, hw1, hstrip⟩ := exists_strips_notMem Rb.isBand
    ((hfar.isCompact.union hCc).union hfarc.isCompact).isClosed (by norm_num : (0 : ℝ) < 7 / 8)
      fun j s hs => by
      have hm : B' j (s, 0) ∈ circleSet F₀.coarseSystem := by
        rw [hcoarseE, hEeq, hB'0]
        exact Or.inl (mem_iUnion.2 ⟨j, Circle.exp s, graphCircle_zero_exp (hB j) s⟩)
      rcases hs with (hs | hs) | hs
      · exact disjoint_left.1 hfar.disjoint hs hm
      · exact disjoint_left.1 hCd hs hm
      · exact disjoint_left.1 hfarc.disjoint hs
          (mem_iUnion.2 ⟨j, Circle.exp s, graphCircle_zero_exp (Rb.isBand j) s⟩)
  obtain ⟨Q', K', hfar₂, hQ₂, hy₁, hy₂, hK₂⟩ := exists_radius_farData Rb.isBand Rb.band_disjoint
    Rb.isRadial_lower hθ₀ hfarc (hEQ' (mem_insert _ _))
    (hEQ' (mem_insert_of_mem _ (mem_insert _ _))) hw hw1
    fun j x hx hm => hstrip j x (hx.trans (by norm_num)) (Or.inr hm)
  obtain ⟨F, hF, hFlow, hs₀, hFband, hFlong⟩ := h.exists_tubeFrame_of_radialBands ho hz hφ Φ hS
    Rb F₀.lower_isPreconnected hαD hw (hw1.trans (by norm_num))
  have hFμ : F.μ = μ := hF.index_eq
  have hpic : circleSet F₀.coarseSystem = circleSet F.core ∪ range F.long := by
    rw [hcoarseE, hEeq, hFlong]
    refine congrArg (· ∪ _) (iUnion_congr fun j => congrArg range ?_)
    rw [WindingFrame.core, hFband]
    exact (graphCircle_zero_congr fun s => by simp [hB'0]).symm
  -- far points in the thin band
  obtain ⟨Q, K, hQ, hy, hK, hfar'⟩ := hfar.exists_extend hIfin
    (σ := fun x => (fun v => B' μ (x.1, sgn x.2 * v)) '' Icc (w * (15 / 16)) (1 / 2))
    (x := fun x => B' μ (x.1, sgn x.2 * (1 / 2)))
    (y := fun x => B' μ (x.1, sgn x.2 * (w * (15 / 16)))) fun x hx => by
      have hc : Continuous fun v => B' μ (x.1, sgn x.2 * v) :=
        (Rb.isBand μ).contMDiff.continuous.comp (by fun_prop)
      have hle : w * (15 / 16) ≤ 1 / 2 := by nlinarith
      refine ⟨isCompact_Icc.image hc, isPreconnected_Icc.image _ hc.continuousOn, ?_,
        ⟨_, right_mem_Icc.2 hle, rfl⟩, hEQ (mem_insert_of_mem _ (Or.inr ⟨x, hx, rfl⟩)),
        ⟨_, left_mem_Icc.2 hle, rfl⟩⟩
      rintro _ ⟨v, ⟨h1, h2⟩, rfl⟩
      have hv : 0 < v := by nlinarith
      refine hoff x.1 hx.1 _ (by rw [hsgn, abs_of_pos hv]; linarith) ?_
      cases x.2 <;> simp [sgn, hv.ne']
  have hcore : F.core = fun j => graphCircle (B' j) 0 := funext fun j => by
    rw [WindingFrame.core, hFband]
    exact graphCircle_zero_congr fun s => by simp
  refine ⟨F, _, _, hF, F₀.coarseSystem, Q, K, C, circ, lo, hi, ch, q, z, F₀.base, R,
    { far := hFlow.symm ▸ hfar'
      picture := hpic
      base_mem := hQ (hEQ (mem_insert _ _))
      subset := fun u hu => hQ (hEQ (mem_insert_of_mem _ (Or.inl hu)))
      meets := hFlow.symm ▸ hzmeet
      eq_zero_of_nonneg := hFlow.symm ▸ hcoarse
      sum_eq_zero := hFlow.symm ▸ hzsum
      isCompact := hCc
      disjoint := hCd
      paths := ⟨cut, hFlow.symm ▸ hcut, ?_⟩
      strip := ?_
      finite_radii := hRfin
      radii_mem := hs₀.symm ▸ fun r hr => (hR hr).1
      radii_far := ?_
      radii_off := ?_
      reach := ?_ },
    Q', K', circ', lo', hi', ch', q', hcore ▸ hFlow.symm ▸ hfar₂, ?_, ?_,
    hQ₂ (hEQ' (mem_insert_of_mem _ (mem_insert_of_mem _ rfl))), ?_, fun i y hy => ?_,
    ⟨fun j hj i y hy => ?_, fun i y hy => ?_⟩, η, hη, fun s hs x hx => ?_⟩
  · intro k
    obtain ⟨x, y, γ, h1, h2, h3, h4⟩ := hpaths k
    refine ⟨x, y, γ, h1, h2, h3, fun v hv => ?_⟩
    rw [hFlow]
    obtain ⟨h5, h6⟩ := h4 v hv
    exact ⟨h5, fun D hD => (h6 D hD).imp fun u hu => ⟨hQ hu.1, hu.2⟩⟩
  · intro j x hx
    simp only [hFband]
    rintro (hm | hm)
    swap
    · exact hstrip j x hx (Or.inl (Or.inr hm))
    rcases hK hm with hm | hm
    · exact hstrip j x hx (Or.inl (Or.inl hm))
    obtain ⟨i, hi', v, ⟨hv1, hv2⟩, e⟩ := mem_iUnion₂.1 hm
    have hv : 0 < v := by nlinarith
    have hv' : |sgn i.2 * v| < 1 := by rw [hsgn, abs_of_pos hv]; linarith
    have hx' : |w * x.2| < 1 := abs_mul_lt hw (by linarith) (hx.trans_lt (by norm_num))
    obtain rfl := Rb.band_disjoint μ j (i.1, sgn i.2 * v) (x.1, w * x.2) hv' hx' e
    have he := congrArg abs ((Rb.isBand μ).injective (i.1, sgn i.2 * v) (x.1, w * x.2) hv' hx' e).1
    simp only at he
    rw [hsgn, abs_of_pos hv, abs_mul, abs_of_pos hw] at he
    nlinarith
  · intro r hr
    simp only [hFband, hFμ]
    refine ⟨?_, ?_⟩
    · have := hy (r, false) ⟨hr, trivial⟩
      convert this using 3
      simp [sgn]
    · simpa [sgn] using hy (r, true) ⟨hr, trivial⟩
  · intro r hr x hx
    simp only [hFband, hFμ, hFlong]
    exact hRlong r hr _ (by
      rw [abs_mul, abs_of_pos hw]
      nlinarith [abs_nonneg x])
  · intro s hs hs'
    have hiff : ∀ x i, x ∈ F.level F.μ i ↔ B' μ (x, 0) ∈ range (F₀.lower i) := fun x i => by
      rw [← (F.isRadial F.μ).mem_iff i (x, 0) (by simp), hFband, hFμ, hFlow]
      simp [F₀]
    rw [hs₀] at hs' ⊢
    obtain ⟨r, hr, k, hk⟩ := hreach s (fun ⟨i, hi⟩ => hs i ((hiff s i).2 hi)) hs'
    exact ⟨r, hr, k, fun x hx => ⟨fun i hi => (hk x hx).1 ⟨i, (hiff x i).1 hi⟩, (hk x hx).2⟩⟩
  · rw [hFband, hs₀, hFμ]
    exact hy₁
  · rw [hFband, hs₀, hFμ]
    exact hy₂
  · refine disjoint_left.2 fun x hx hxK => ?_
    obtain ⟨j, v, ⟨-, hv⟩, rfl⟩ := mem_iUnion.1 hx
    rw [hFband] at hxK
    exact hK₂ j v (abs_le.2 ⟨hv.1, hv.2⟩) hxK
  · rw [hs₀] at hy
    set u := (y - θ₀) / (2 * π) with hud
    have hu : u ∈ Icc (0 : ℝ) (1 / 2) := by
      constructor
      · exact div_nonneg (by linarith [hy.1]) Real.two_pi_pos.le
      · rw [hud, div_le_iff₀ Real.two_pi_pos]
        linarith [hy.2]
    have hBA : B' μ (y, 0) = F₁.torus (u, 0) := hι <| by
      rw [H.level_torus _ (hlon u), Rb.level_band _ (by simp)]
      simp only [torusPlane, torusCoord, Rb.angle_zero, hud, mul_zero, sub_zero]
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', add_sub_cancel]
    rw [← (F.isRadial F.μ).mem_iff i (y, 0) (by simp), hFband, hFμ, hFlow]
    simp only [mul_zero, hBA]
    exact hhalf _ (halfMeridian_mem hρ0 H.lt_half hu) i
  · by_contra hbad
    obtain ⟨a, ha, k, rfl⟩ := hcross₁ y (by tauto)
    rw [← (F.isRadial j).mem_iff i (_, 0) (by simp), hFband, hFlow] at hy
    simp only [mul_zero, hB'0, (hB j).periodic_int] at hy
    exact disjoint_left.1 (hαP i) hy (Or.inr (Or.inr (mem_iUnion.2 ⟨j, a, by
      rwa [if_neg (hFμ ▸ hj)], rfl⟩)))
  · by_contra hbad
    obtain ⟨b, hb, k, hk⟩ := hcross₂ (y - (F.s₀ + π)) (by tauto)
    rw [hs₀] at hk
    rw [show y = b + (θ₀ + π) + k * (2 * π) by linarith, ← (F.isRadial F.μ).mem_iff i (_, 0)
      (by simp), hFband, hFμ, hFlow] at hy
    simp only [mul_zero, hB'0, (hB μ).periodic_int] at hy
    exact disjoint_left.1 (hαP i) hy (Or.inr (Or.inr (mem_iUnion.2 ⟨μ, b + (θ₀ + π), by
      rw [if_pos rfl]
      exact mem_image_of_mem _ hb, rfl⟩)))
  · rw [hs₀] at hs
    rw [hFband, hFμ, hFlow]
    exact hregion s hs (w * x) ⟨by nlinarith [hx.1, hx.2], mul_neg_of_pos_of_neg hw hx.2⟩

end Frame

section Parameters

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {L : Knot.Link (𝓡 3) Y 1} {oY : Manifold.Orientation (𝓡 3) Y} {t : ℕ} {T : Knot.Tube L}
  {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {V : X × ℝ → Y}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}

/-- **A far picture has a far gap**, with the places of the parallels as far as half of it. -/
theorem exists_isFarGap (h : SurfaceCollar oY T φ oX V) (hφ : IsTunnelCharts T.closedTube φ)
    (W : IsTubeFrame T φ (level V ∘ Φ) F a₀ δ₀ σ) {e : ℕ} {c : Fin e → Circle → S}
    {Q K C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {z : Finset S} {p : S}
    {R : Set ℝ} (P : IsFarPicture F c Q K C circ lo hi ch q z p R) :
    ∃ (η : ℝ) (Pl : Type) (_ : Fintype Pl) (cP : Pl → Fin (t + 1)) (Xp : Pl → ℝ → ℝ),
      IsFarGap T φ (level V ∘ Φ) F σ (K ∪ C) R η ∧
        IsGapPlaces T (level V ∘ Φ) F a₀ δ₀ σ η cP Xp := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  obtain ⟨η₀, G⟩ := exists_isFamilyGap h hφ W
  have hι : Injective (level V ∘ Φ) := fun x y e =>
    Φ.injective (congrArg Prod.fst (h.injective e))
  set Z : Set S := (K ∪ C) ∪ ⋃ r ∈ R, (fun x => F.band F.μ (r, x)) '' Icc (-1) 1
  have hZ : IsClosed ((level V ∘ Φ) '' Z) := ((P.far.isCompact.union P.isCompact).union
    (P.finite_radii.isCompact_biUnion fun r _ => isCompact_Icc.image
      ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)))).image
    ((contMDiff_level h.isLocalDiffeomorph).continuous.comp Φ.continuous) |>.isClosed
  obtain ⟨η₁, hη₁, hav⟩ := exists_parallel_avoid T hZ (θ₀ := F.s₀) fun a hm => by
    obtain ⟨x, hx, hxe⟩ := hm
    obtain ⟨u, hu⟩ : torusPoint T a F.s₀ ∈ range fun u => (level V ∘ Φ) (F.long u) := by
      rw [W.level_long]
      exact ⟨a, rfl⟩
    have hl : F.long u = x := hι (hu.trans hxe.symm)
    rcases hx with hx | hx
    · have hc : x ∈ circleSet c := P.picture ▸ Or.inr ⟨u, hl⟩
      exact hx.elim (fun hK => disjoint_left.1 P.far.disjoint hK hc)
        fun hC => disjoint_left.1 P.disjoint hC hc
    · obtain ⟨r, hr, v, hv, rfl⟩ := mem_iUnion₂.1 hx
      exact P.radii_off r hr v (abs_le.2 hv) ⟨u, hl⟩
  obtain ⟨η', P', hle, hP'⟩ := G.exists_band
  obtain ⟨η₂, hη₂, Pl, hPl, cP, Xp, hXp⟩ := hP'.exists_isGapPlaces W hι
  -- the angles on the way to a strand are near too
  have hev : ∀ᶠ v in 𝓝 F.s₀, ∀ y ∈ Icc (-(7 / 8) : ℝ) (7 / 8) ×ˢ Icc (0 : ℝ) 1,
      |y.2 * σ (v, y.1) + (1 - y.2) * v - F.s₀| < η₁ := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun y hy => ?_
    have hcont : Continuous fun z : ℝ × ℝ × ℝ =>
        |z.2.2 * σ (z.1, z.2.1) + (1 - z.2.2) * z.1 - F.s₀| := by
      have := W.contDiff_angle.continuous
      fun_prop
    refine hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds ?_)
    show |y.2 * σ (F.s₀, y.1) + (1 - y.2) * F.s₀ - F.s₀| < η₁
    rw [angle_radius W ((abs_le.2 hy.1).trans_lt (by norm_num))]
    simpa [sub_mul] using hη₁
  obtain ⟨η₃, hη₃, hnear⟩ := Metric.eventually_nhds_iff.1 hev
  set η := min (min η₀ η₁) (min η₂ η₃) with hη
  have hpos : 0 < η := lt_min (lt_min G.pos hη₁) (lt_min hη₂ hη₃)
  have hlt : ∀ {x : ℝ}, x < η → x < η₀ ∧ x < η₁ ∧ x < η₃ := fun hx =>
    ⟨hx.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      hx.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
      hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hη₀ : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨η, Pl, hPl, cP, Xp,
    ⟨⟨⟨hpos, fun a b hb => G.parallel a b (hlt hb).1,
      fun b s θ w i k hb => G.transition b s θ w i k (hlt hb).1,
      fun i x hx k => hη₀.trans (G.level i x hx k)⟩,
      fun j hj y a b hy hb => G.band j hj y a b hy (hlt hb).1,
      η', P', hη₀.trans hle, hP'⟩,
    fun a b hb x hx e => hav a b (hlt hb).2.1 (e ▸ mem_image_of_mem _ (Or.inl hx)),
    fun a b u w hb hu hw r hr x hx e => hav a (w * σ (b, u) + (1 - w) * b)
      (hnear (by rw [Real.dist_eq]; exact (hlt hb).2.2) (u, w) ⟨abs_le.1 hu, hw⟩) ?_⟩,
    hXp η hpos ((min_le_right _ _).trans (min_le_left _ _))⟩
  rw [← e]
  exact mem_image_of_mem _ (Or.inr (mem_iUnion₂.2 ⟨r, hr, x, abs_le.1 hx, rfl⟩))

/-- **Small parameters give twisted systems for all turns and all small translations**: the slots
lie less than half the gap and at most an eighth above the radius of the longitude, and the first
curve depends neither on the turns nor on the translation. -/
theorem exists_isTwistedSystem (h : SurfaceCollar oY T φ oX V)
    (hφ : IsTunnelCharts T.closedTube φ) (W : IsTubeFrame T φ (level V ∘ Φ) F a₀ δ₀ σ) {η : ℝ}
    (hgap : IsFamilyGap T φ (level V ∘ Φ) F σ η) {q : ℕ} (hq : 0 < q) {n : ℤ}
    (hn : IsCoprime (q : ℤ) n) :
    ∃ (ε b φ₀ : ℝ) (γ : Circle → S), 0 < ε ∧ b + ε * q ≤ F.s₀ + η / 2 ∧
      b + ε * q ≤ F.s₀ + 1 / 8 ∧
      ∀ c : ℝ, c < 0 → -c ≤ ε / 2 → ∀ m a : ℕ, a < m → |n| < q * m → ∃ δ : Circle → S,
        IsTwistedSystem T φ (level V ∘ Φ) F a₀ δ₀ σ q n m a ε b c η φ₀ γ δ := by
  set ε := min η (1 / 2) / (4 * (q + 1)) with hεdef
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hmin : 0 < min η (1 / 2) := lt_min hgap.pos (by norm_num)
  have hε : 0 < ε := by positivity
  have hεq : ε * q + ε = min η (1 / 2) / 4 := by
    rw [hεdef]
    field_simp
  have hεη : ε * q + ε ≤ η / 4 ∧ ε * q + ε ≤ π / 4 :=
    ⟨hεq ▸ div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num),
      hεq ▸ div_le_div_of_nonneg_right ((min_le_right _ _).trans
        (by linarith [Real.pi_gt_three])) (by norm_num)⟩
  have hεe : ε * q + ε ≤ 1 / 8 := hεq ▸ (div_le_div_of_nonneg_right (min_le_right _ _)
    (by norm_num)).trans (by norm_num)
  have hη := hgap.pos
  have hεq2 : ε * q ≤ 2 * π := by linarith [Real.pi_pos]
  set b := F.s₀ + ε
  have slots : ∀ b', F.s₀ < b' → b' ≤ b → ∀ j,
      ∃ k : ℤ, |b' + slotLevel q ε j - k * (2 * π) - F.s₀| < η := fun b' h1 h2 j => by
    obtain ⟨e1, e2⟩ := slotLevel_mem hq hε j
    exact ⟨j / q, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have off : ∀ b', F.s₀ < b' → b' ≤ b → ∀ (i : Fin (t + 1)) (x : ℝ), x ∈ F.level F.μ i →
      ∀ j k : ℤ, x ≠ b' + slotLevel q ε j + k * π := fun b' h1 h2 i x hx j k =>
    hgap.toIsSlotGap.level_ne_slot hq hε
      (by rw [abs_of_pos (sub_pos.2 h1)]; linarith) hx j k
  have hb : F.s₀ < b ∧ b ≤ b := ⟨by linarith, le_rfl⟩
  obtain ⟨φ₀, hφ₀⟩ := exists_isShiftPhase F
  have hι : Injective (level V ∘ Φ) := fun x y e =>
    Φ.injective (congrArg Prod.fst (h.injective e))
  have hL := isBandStrands_turnLevel hq hn hε hεq2 b
  obtain ⟨γ, hγ, hfeet⟩ :=
    exists_isFractionalCurve h hφ W hL hgap.toIsSlotGap (slots b hb.1 hb.2)
  have D₁ : IsFractionalSystem T φ (level V ∘ Φ) F a₀ δ₀ σ q n ε b η
      (fun j θ => b + turnLevel q n ε j θ) γ :=
    ⟨hγ, hL, W, hι, hgap, slots b hb.1 hb.2, fun j θ i _ hx => by
        rw [deriv_const_add]
        exact deriv_turnLevel_ne_zero (fun l k => off b hb.1 hb.2 i _ hx l k) rfl,
      fun l i hx => off b hb.1 hb.2 i _ hx l 0 (by
        simp [turnLevel_of_le (show (0 : ℝ) ≤ 5 / 8 by norm_num)]),
      hγ.isPreconnected_family h hφ W hL hgap (slots b hb.1 hb.2) hfeet⟩
  refine ⟨ε, b, φ₀, γ, hε, by linarith, by linarith, fun c hc₀ hcε m a ha hm => ?_⟩
  have hc : F.s₀ < b + c ∧ b + c ≤ b := ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ⟩ := exists_isFractionalSystem h hφ W hgap
    (isBandStrands_twistLevel hq hn hε hεq2 m a (b + c)) (slots _ hc.1 hc.2)
    (fun j θ i _ hx => deriv_twistLevel_ne_zero (fun l k => off _ hc.1 hc.2 i _ hx l k) hq ha rfl)
    (fun l i hx => off _ hc.1 hc.2 i _ hx l (-(2 * a + 1)) (by
      rw [twistLevel_middle ⟨by norm_num, by norm_num⟩]
      push_cast
      ring))
  exact ⟨δ, D₁, hδ, ha, hm, hε, hεq2, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, hφ₀, hγ.isPreconnected_graphs h hφ W hL hgap (slots b hb.1 hb.2)
      hfeet (shiftHeight_spec φ₀).2.1 fun s => ((shiftHeight_spec φ₀).2.2 s).trans (by norm_num)⟩

end Parameters

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
