/-
The linear map of stated skein modules induced by an embedding of surfaces and an order of the
boundary edges.
-/
import Canon.Lemmas.Links2.StatedSkein.OpenEmbedding
import Canon.Lemmas.Manifold.BoundaryLocallyConnected
import Canon.Lemmas.Skein.EndGaugeBoundary
import Canon.Lemmas.Skein.ShearEmbedding
import Canon.Lemmas.Skein.TwoPunctures
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Embeddings of surfaces with an order of the boundary edges

Let `j : S → S'` be an embedding of surfaces with boundary which may carry several boundary edges
of `S` into one boundary edge of `S'`, and let a function `ρ` order these edges.  A stated tangle
of `S` has an image in `S'` in which the ends over a lower edge are below the ends over a higher
edge: the image under a shear `(x, t) ↦ (j x, t + g x)` by a smooth function `g` which is constant
on every boundary edge.  This file shows that the class of the image does not depend on `g` and
that it defines a linear map of the stated skein modules.

## Main statements

* `Skein.IsMarkedEmbedding.isOpenEmbedding`: an embedding of surfaces with boundary is an open
  embedding.
* `Skein.exists_contMDiff_eq_boundary`: a function on the boundary that is constant on every edge
  extends to a smooth function on the surface, with a given value on a closed set.
* `Skein.IsRaised I I' j ρ g B`: the shear by `g` puts the ends of `B` in the order `ρ`.
* `Skein.StatedTangle.exists_image_shear`: every stated tangle has such an image.
* `Skein.StatedSkein.exists_linearMap_shear`: the linear map.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']

/-- An embedding of surfaces with boundary is an open embedding. -/
theorem IsMarkedEmbedding.isOpenEmbedding {o : Manifold.Orientation I S}
    {o' : Manifold.Orientation I' S'} {P : Set S} {P' : Set S'} {j : S → S'}
    (h : IsMarkedEmbedding o o' P P' j) : Topology.IsOpenEmbedding j := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x⟩⟩
  · exact .of_continuous_injective_isOpenMap h.contMDiff.continuous h.injective fun U _ => by
      rw [U.eq_empty_of_isEmpty, image_empty]
      exact isOpen_empty
  · obtain ⟨B, -, -⟩ := h.preserves x
    have B' : E ≃ₗ[ℝ] E' := B
    exact Brouwer.isOpenEmbedding_of_injective_of_boundary B'.finrank_eq h.contMDiff.continuous
      h.injective h.boundary

/-- The function `v` has one value on every boundary edge of the surface. -/
def IsEdgewiseConst (I : ModelWithCorners ℝ E H) (v : S → ℝ) : Prop :=
  ∀ x ∈ I.boundary S, ∀ y ∈ I.boundary S,
    connectedComponentIn (I.boundary S) x = connectedComponentIn (I.boundary S) y → v x = v y

/-- A function on the boundary of a surface that has one value on every edge extends to a smooth
function on the surface, which has a given value `c₀` on a closed set `D`, if the boundary points
in `D` have the value `c₀`. -/
theorem exists_contMDiff_eq_boundary [T2Space S] [SigmaCompactSpace S] {v : S → ℝ}
    (hv : IsEdgewiseConst I v) {D : Set S} (hD : IsClosed D) {c₀ : ℝ}
    (hvD : ∀ x ∈ D, x ∈ I.boundary S → v x = c₀) :
    ∃ g : S → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ (∀ x ∈ I.boundary S, g x = v x) ∧
      ∀ x ∈ D, g x = c₀ := by
  have hcl : IsClosed (I.boundary S) := by
    rw [← I.compl_interior]
    exact (I.isOpen_interior (n := ∞) (by simp)).isClosed_compl
  set t : S → Set ℝ := fun x => {c | (x ∈ I.boundary S → c = v x) ∧ (x ∈ D → c = c₀)} with ht
  have hconv : ∀ x, Convex ℝ (t x) := by
    rintro x a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ s t hs ht hst
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [ha hx, hb hx, ← add_smul, hst, one_smul]
    · rw [ha' hx, hb' hx, ← add_smul, hst, one_smul]
  have hloc : ∀ x, ∃ c, ∀ᶠ y in 𝓝 x, c ∈ t y := fun x => by
    by_cases hx : x ∈ I.boundary S
    · refine ⟨v x, ?_⟩
      have h1 := mem_nhdsWithin_iff_eventually.1
        (Manifold.connectedComponentIn_boundary_mem_nhdsWithin (I := I)
          (mem_connectedComponentIn hx))
      have h2 : ∀ y ∈ I.boundary S, y ∈ connectedComponentIn (I.boundary S) x → v x = v y :=
        fun y hy hxy => hv x hx y hy (connectedComponentIn_eq hxy)
      by_cases hxD : x ∈ D
      · filter_upwards [h1] with y hy
        exact ⟨fun hyb => h2 y hyb (hy hyb), fun _ => hvD x hxD hx⟩
      · filter_upwards [h1, hD.isOpen_compl.mem_nhds hxD] with y hy hyD
        exact ⟨fun hyb => h2 y hyb (hy hyb), fun h => absurd h hyD⟩
    · refine ⟨c₀, ?_⟩
      filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy
      exact ⟨fun h => absurd h hy, fun _ => rfl⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) I hconv hloc
  exact ⟨g, g.contMDiff, fun x hx => (hg x).1 hx, fun x hx => (hg x).2 hx⟩

/-- The shear over `j` by the function `g` puts the ends of the set `B` in the order `ρ`: of two
boundary points of `B` that `j` carries into one boundary edge, the one with the smaller value of
`ρ` has the lower image. -/
def IsRaised (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H') (j : S → S')
    (ρ g : S → ℝ) (B : Set (S × ℝ)) : Prop :=
  ∀ p ∈ B, ∀ q ∈ B, p.1 ∈ I.boundary S → q.1 ∈ I.boundary S →
    connectedComponentIn (I'.boundary S') (j p.1) =
      connectedComponentIn (I'.boundary S') (j q.1) →
    ρ p.1 < ρ q.1 → p.2 + g p.1 < q.2 + g q.1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The boundary points of a system of bands are the points of the ends of its rectangles. -/
private theorem exists_eq_of_mem_boundary {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I (I.boundary S) c a) {p : S × ℝ}
    (hp : p ∈ bandSystemSet c a) (hpb : p.1 ∈ I.boundary S) :
    ∃ k, ∃ b : Bool, ∃ s ∈ Icc (-1 : ℝ) 1, a k (if b then 1 else 0, s) = p := by
  have hpb' := TangleStack.mem_boundary_prod_real_iff.2 hpb
  rcases hp with ⟨i, s, t, ht, rfl⟩ | hp
  · have h1 := h.1.1.2.2.2.2 i s t ht
    rw [← ModelWithCorners.compl_interior] at hpb'
    exact absurd h1 hpb'
  · obtain ⟨k, ⟨t, s⟩, hts, rfl⟩ := mem_iUnion.1 hp
    rcases (h.1.2.2.2.2.1 k _ hts).1 hpb' with h0 | h0
    · obtain rfl : t = 0 := h0
      exact ⟨k, false, s, hts.2, by simp⟩
    · obtain rfl : t = 1 := h0
      exact ⟨k, true, s, hts.2, by simp⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- For a large constant `K` the function `K ρ` puts the ends of all the tangles of an isotopy in
the order `ρ`. -/
private theorem exists_isRaised_mul {ρ : S → ℝ} (hρ : IsEdgewiseConst I ρ) {n m : ℕ}
    {c : ℝ → Fin n → ℝ × ℝ → S × ℝ} {a : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I (I.boundary S) (c u) (a u)) :
    ∃ K : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandSystemSet (c u) (a u),
      ∀ q ∈ bandSystemSet (c u) (a u), p.1 ∈ I.boundary S → q.1 ∈ I.boundary S →
      ρ p.1 < ρ q.1 → p.2 + K * ρ p.1 < q.2 + K * ρ q.1 := by
  have hcont : ∀ k, ContinuousOn (fun p : ℝ × ℝ × ℝ => a p.1 k p.2) (univ ×ˢ bandRect) :=
    fun k => (hsm.2 k).continuousOn
  have hrect : ∀ (b : Bool), ∀ s ∈ Icc (-1 : ℝ) 1, ((if b then 1 else 0 : ℝ), s) ∈ bandRect :=
    fun b s hs => by cases b <;> simpa [bandRect] using hs
  -- the heights are bounded
  have hM : ∀ k, ∃ M, ∀ u ∈ Icc (0 : ℝ) 1, ∀ z ∈ bandRect, |(a u k z).2| ≤ M := fun k => by
    have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ bandRect) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (f := fun p : ℝ × ℝ × ℝ => (a p.1 k p.2).2)
      (continuous_snd.comp_continuousOn ((hcont k).mono (prod_mono (subset_univ _) subset_rfl)))
    exact ⟨M, fun u hu z hz => hM (u, z) ⟨hu, hz⟩⟩
  choose M hM using hM
  obtain ⟨B, hB⟩ := (finite_range M).bddAbove
  -- the edges of the ends do not change
  let r : Fin m × Bool → ℝ := fun x => ρ (a 0 x.1 (if x.2 then 1 else 0, 0)).1
  have hr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ b : Bool, ∀ s ∈ Icc (-1 : ℝ) 1,
      ρ (a u k (if b then 1 else 0, s)).1 = r (k, b) := by
    intro u hu k b s hs
    have hb : (if b then 1 else 0 : ℝ) ∈ ({0, 1} : Set ℝ) := by cases b <;> simp
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    rw [((hpar u hu).2.1 k _ hb s hs).2]
    let γ : ℝ → S := fun u => (a u k (if b then 1 else 0, 0)).1
    have hγ : ContinuousOn γ (Icc 0 1) := by
      refine continuous_fst.comp_continuousOn ((hcont k).comp
        (f := fun u : ℝ => (u, ((if b then 1 else 0 : ℝ), (0 : ℝ)))) ?_ fun u _ => ?_)
      · exact (continuous_id.prodMk continuous_const).continuousOn
      · exact ⟨mem_univ _, hrect b 0 h0⟩
    have hγb : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ I.boundary S := fun u hu =>
      ((hpar u hu).2.1 k _ hb 0 h0).1
    have hpre := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image γ hγ
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    refine hρ _ (hγb u hu) _ (hγb 0 h01) (connectedComponentIn_eq ?_)
    exact hpre.subset_connectedComponentIn (mem_image_of_mem γ hu)
      (forall_mem_image.2 hγb) (mem_image_of_mem γ h01)
  -- the constant
  obtain ⟨K, hK⟩ := (finite_range fun x : (Fin m × Bool) × Fin m × Bool =>
    (2 * B + 1) / (r x.2 - r x.1)).bddAbove
  refine ⟨K, fun u hu p hp q hq hpb hqb hpq => ?_⟩
  obtain ⟨k, b, s, hs, rfl⟩ := exists_eq_of_mem_boundary (hpar u hu) hp hpb
  obtain ⟨k', b', s', hs', rfl⟩ := exists_eq_of_mem_boundary (hpar u hu) hq hqb
  rw [hr u hu k b s hs, hr u hu k' b' s' hs'] at hpq ⊢
  have h1 : (2 * B + 1) / (r (k', b') - r (k, b)) ≤ K := hK ⟨((k, b), k', b'), rfl⟩
  rw [div_le_iff₀ (sub_pos.2 hpq)] at h1
  have h2 := (abs_le.1 ((hM k u hu _ (hrect b s hs)).trans (hB ⟨k, rfl⟩))).2
  have h3 := (abs_le.1 ((hM k' u hu _ (hrect b' s' hs')).trans (hB ⟨k', rfl⟩))).1
  nlinarith

section Shear

variable {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {j : S → S'}
  {ρ g g' : S → ℝ}

/-- Different boundary edges that `j` carries into one boundary edge have different values of
`ρ`. -/
def SeparatesEdges (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H') (j : S → S')
    (ρ : S → ℝ) : Prop :=
  ∀ x ∈ I.boundary S, ∀ y ∈ I.boundary S,
    connectedComponentIn (I'.boundary S') (j x) = connectedComponentIn (I'.boundary S') (j y) →
      ρ x = ρ y → connectedComponentIn (I.boundary S) x = connectedComponentIn (I.boundary S) y

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [FiniteDimensional ℝ E'] [IsManifold I' ∞ S'] in
/-- Two boundary points of a tangle whose images have the same height over one boundary edge are
equal. -/
private theorem eq_of_isRaised (hs : SeparatesEdges I I' j ρ) (hg : IsEdgewiseConst I g)
    {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I (I.boundary S) c a) (hr : IsRaised I I' j ρ g (bandSystemSet c a))
    (p : S × ℝ) (hp : p ∈ bandSystemSet c a) (q : S × ℝ) (hq : q ∈ bandSystemSet c a)
    (hpb : p.1 ∈ I.boundary S) (hqb : q.1 ∈ I.boundary S)
    (hpq : connectedComponentIn (I'.boundary S') (j p.1) =
      connectedComponentIn (I'.boundary S') (j q.1))
    (hh : p.2 + g p.1 = q.2 + g q.1) : p = q := by
  rcases lt_trichotomy (ρ p.1) (ρ q.1) with hlt | heq | hgt
  · exact absurd hh (hr p hp q hq hpb hqb hpq hlt).ne
  · have hc := hs p.1 hpb q.1 hqb hpq heq
    rw [hg p.1 hpb q.1 hqb hc] at hh
    exact h.2.2.2 p hp q hq (TangleStack.mem_boundary_prod_real_iff.2 hpb)
      (TangleStack.mem_boundary_prod_real_iff.2 hqb) hc (add_right_cancel hh)
  · exact absurd hh (hr q hq p hp hqb hpb hpq.symm hgt).ne'

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [FiniteDimensional ℝ E'] [IsManifold I' ∞ S'] in
/-- A tangle whose ends are put in order is shearable. -/
private theorem isShearable_of_isRaised {L : Type*} (hs : SeparatesEdges I I' j ρ)
    (hg : IsEdgewiseConst I g) {T : StatedTangle I (I.boundary S) L}
    (hr : IsRaised I I' j ρ g T.1.1) : T.IsShearable I' j g := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  intro p q hp hq hpq hh
  have hp' := T.iUnion_ends_eq_inter_boundary.subset hp
  have hq' := T.iUnion_ends_eq_inter_boundary.subset hq
  exact eq_of_isRaised hs hg h (hB ▸ hr) p (hB ▸ hp'.1) q (hB ▸ hq'.1)
    (TangleStack.mem_boundary_prod_real_iff.1 hp'.2)
    (TangleStack.mem_boundary_prod_real_iff.1 hq'.2) hpq hh

/-- **The class of the image of a tangle under an isotopy.**  If the shears by `g` and by `g'` put
the ends of all tangles of an isotopy in the order `ρ`, then the images of the first tangle under
the one and of the last tangle under the other are isotopic. -/
private theorem isotopicB_of_isRaised (h : IsMarkedEmbedding o o' ∅ ∅ j)
    (hs : SeparatesEdges I I' j ρ) (hgs : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) (hg : IsEdgewiseConst I g)
    (hgs' : ContMDiff I 𝓘(ℝ, ℝ) ∞ g') (hg' : IsEdgewiseConst I g')
    {L : Type*} {T T' : StatedTangle I (I.boundary S) L} {n m : ℕ}
    {c : ℝ → Fin n → ℝ × ℝ → S × ℝ} {a : ℝ → Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → L}
    (hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I (I.boundary S) (c u) (a u))
    (h0 : T.1 = (bandSystemSet (c 0) (a 0), bandEnds (a 0) σ))
    (h1 : T'.1 = (bandSystemSet (c 1) (a 1), bandEnds (a 1) σ))
    (hr : ∀ u ∈ Icc (0 : ℝ) 1, IsRaised I I' j ρ g (bandSystemSet (c u) (a u)))
    (hr' : ∀ u ∈ Icc (0 : ℝ) 1, IsRaised I I' j ρ g' (bandSystemSet (c u) (a u)))
    (hT : T.IsShearable I' j g) (hT' : T'.IsShearable I' j g') :
    (T.shear h hgs hT).IsotopicB (T'.shear h hgs' hT') := by
  refine StatedTangle.isotopicB_shear h (γ := fun u z => (1 - u) * g z + u * g' z) ?_ hgs hgs'
    (by funext z; simp) (by funext z; simp) hT hT' hsm hpar h0 h1
    fun u hu p hp q hq hpb hqb hpq hh =>
      eq_of_isRaised hs (g := fun z => (1 - u) * g z + u * g' z) (fun x hx y hy hxy => ?_)
        (hpar u hu) (fun p hp q hq hpb hqb hpq hlt => ?_) p hp q hq hpb hqb hpq hh
  · have h2 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × S => p.1 := contMDiff_fst
    exact ((contMDiff_const.sub h2).mul (hgs.comp contMDiff_snd)).add
      (h2.mul (hgs'.comp contMDiff_snd))
  · show (1 - u) * g x + u * g' x = (1 - u) * g y + u * g' y
    rw [hg x hx y hy hxy, hg' x hx y hy hxy]
  · have e1 := hr u hu p hp q hq hpb hqb hpq hlt
    have e2 := hr' u hu p hp q hq hpb hqb hpq hlt
    show p.2 + ((1 - u) * g p.1 + u * g' p.1) < q.2 + ((1 - u) * g q.1 + u * g' q.1)
    rcases hu.2.eq_or_lt with rfl | hu1
    · linarith
    · nlinarith [mul_lt_mul_of_pos_left e1 (sub_pos.2 hu1), mul_le_mul_of_nonneg_left e2.le hu.1]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A continuous map that sends boundary points to boundary points carries every boundary edge into
a boundary edge. -/
private theorem connectedComponentIn_map_eq (h : IsMarkedEmbedding o o' ∅ ∅ j) {x y : S}
    (hy : y ∈ I.boundary S)
    (hxy : connectedComponentIn (I.boundary S) x = connectedComponentIn (I.boundary S) y) :
    connectedComponentIn (I'.boundary S') (j x) = connectedComponentIn (I'.boundary S') (j y) := by
  by_cases hx : x ∈ I.boundary S
  · have hpre := isPreconnected_connectedComponentIn (F := I.boundary S) (x := x) |>.image j
      h.contMDiff.continuous.continuousOn
    refine connectedComponentIn_eq (hpre.subset_connectedComponentIn
      (mem_image_of_mem j (mem_connectedComponentIn hx))
      (forall_mem_image.2 fun z hz => h.boundary z (connectedComponentIn_subset _ _ hz))
      (mem_image_of_mem j (hxy ▸ mem_connectedComponentIn hy)))
  · rw [connectedComponentIn_eq_empty hx] at hxy
    exact absurd (hxy ▸ mem_connectedComponentIn hy) (notMem_empty y)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- If the shear puts the ends in order, then no end of the image of a tangle lies between the
images of two consecutive ends in a half-disc. -/
private theorem noEndBetween_shear (h : IsMarkedEmbedding o o' ∅ ∅ j)
    (hρ : IsEdgewiseConst I ρ) (hs : SeparatesEdges I I' j ρ) (hg : IsEdgewiseConst I g)
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ) {f : ℝ → ℝ} {c₀ : ℝ}
    (hc : ∀ x ∈ standardHalfDisc, g (ψ x) = c₀) {A B : Set (S × ℝ)}
    (hr : IsRaised I I' j ρ g B) (hA : ∀ p ∈ A, p.1 ∈ I.boundary S → p ∈ B)
    (hV : Prod.map ψ f '' lowerEnd ⊆ B)
    (hU : Prod.map ψ f '' upperEnd ⊆ B)
    (hno : NoEndBetween I A (ψ 0) (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd)) :
    NoEndBetween I' (shearMap j g '' A) (j (ψ 0))
      (Prod.map (j ∘ ψ) (fun t => f t + c₀) '' lowerEnd)
      (Prod.map (j ∘ ψ) (fun t => f t + c₀) '' upperEnd) := by
  rintro _ ⟨p, hp, rfl⟩ hpb hpc _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ ⟨h1, h2⟩
  have hpb' : p.1 ∈ I.boundary S := h.mem_boundary_iff.1 hpb
  have h0 : ψ 0 ∈ I.boundary S := (hψ.2.2.2 0).2 rfl
  have hc0 : g (ψ 0) = c₀ := hc 0 fun k => by
    show |(0 : ℝ)| ≤ 3
    norm_num
  have hedge : ∀ y : EuclideanHalfSpace 2, y.1 0 = 0 →
      connectedComponentIn (I.boundary S) (ψ y) = connectedComponentIn (I.boundary S) (ψ 0) :=
    fun y hy => by
      rw [eq_halfPlanePt_zero (x := y) hy rfl]
      exact hψ.connectedComponentIn_eq _
  have hb : ∀ y : EuclideanHalfSpace 2, y.1 0 = 0 → ψ y ∈ I.boundary S := fun y hy =>
    (hψ.2.2.2 y).2 hy
  have hgy : ∀ y : EuclideanHalfSpace 2, y.1 0 = 0 → g (ψ y) = c₀ := fun y hy =>
    (hg _ (hb y hy) _ h0 (hedge y hy)).trans hc0
  have hρy : ∀ y : EuclideanHalfSpace 2, y.1 0 = 0 → ρ (ψ y) = ρ (ψ 0) := fun y hy =>
    hρ _ (hb y hy) _ h0 (hedge y hy)
  rcases lt_trichotomy (ρ p.1) (ρ (ψ 0)) with hlt | heq | hgt
  · have h3 := hr p (hA p hp hpb') _ (hV ⟨q, hq, rfl⟩) hpb' (hb q.1 hq.1)
      (hpc.trans (connectedComponentIn_map_eq h h0 (hedge q.1 hq.1)).symm)
      ((hρy q.1 hq.1).symm ▸ hlt)
    change p.2 + g p.1 < f q.2 + g (ψ q.1) at h3
    rw [hgy q.1 hq.1] at h3
    exact absurd h1 (not_le.2 h3)
  · have h3 := hs p.1 hpb' (ψ 0) h0 hpc heq
    have h4 : g p.1 = c₀ := (hg p.1 hpb' (ψ 0) h0 h3).trans hc0
    change f q.2 + c₀ ≤ p.2 + g p.1 at h1
    change p.2 + g p.1 ≤ f q'.2 + c₀ at h2
    rw [h4] at h1 h2
    exact hno p hp hpb' h3 _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
      ⟨le_of_add_le_add_right h1, le_of_add_le_add_right h2⟩
  · have h3 := hr _ (hU ⟨q', hq', rfl⟩) p (hA p hp hpb') (hb q'.1 hq'.1) hpb'
      ((connectedComponentIn_map_eq h h0 (hedge q'.1 hq'.1)).trans hpc.symm)
      ((hρy q'.1 hq'.1).symm ▸ hgt)
    change f q'.2 + g (ψ q'.1) < p.2 + g p.1 at h3
    rw [hgy q'.1 hq'.1] at h3
    exact absurd h2 (not_le.2 h3)

section Existence

variable [T2Space S] [SigmaCompactSpace S]

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ S'] in
/-- **Putting the ends in order.**  For a stated tangle `T` and a half-disc `D` there is a smooth
function on the surface which has one value on every boundary edge and on the half-disc and by
which the ends of `T` are put in the order `ρ`. -/
private theorem exists_isRaised (hρ : IsEdgewiseConst I ρ) {L : Type*}
    (T : StatedTangle I (I.boundary S) L) {D : Set S} (hD : IsClosed D) {ρ₀ : ℝ}
    (hD₀ : ∀ x ∈ D, x ∈ I.boundary S → ρ x = ρ₀) (j : S → S') :
    ∃ g : S → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ IsEdgewiseConst I g ∧ IsRaised I I' j ρ g T.1.1 ∧
      ∃ c₀, ∀ x ∈ D, g x = c₀ := by
  obtain ⟨n, m, c, a, σ, h, hB, -⟩ := T.2
  obtain ⟨K, hK⟩ := exists_isRaised_mul hρ (c := fun _ => c) (a := fun _ => a)
    (TangleStack.isSmoothBandDeformation_const h.1) fun _ _ => h
  obtain ⟨g, hgs, hgb, hgD⟩ := exists_contMDiff_eq_boundary (I := I) (v := fun x => K * ρ x)
    (fun x hx y hy hxy => congrArg (K * ·) (hρ x hx y hy hxy)) hD (c₀ := K * ρ₀)
    fun x hx hxb => congrArg (K * ·) (hD₀ x hx hxb)
  refine ⟨g, hgs, fun x hx y hy hxy => ?_, fun p hp q hq hpb hqb _ hlt => ?_, _, hgD⟩
  · rw [hgb x hx, hgb y hy, hρ x hx y hy hxy]
  · rw [hgb _ hpb, hgb _ hqb]
    exact hK 0 ⟨le_rfl, zero_le_one⟩ p (hB ▸ hp) q (hB ▸ hq) hpb hqb hlt

omit [FiniteDimensional ℝ E] [T2Space S] [SigmaCompactSpace S] in
/-- The ends over the half-disc of an oriented chart at a boundary point. -/
private theorem eq_of_mem_image_halfDisc (hρ : IsEdgewiseConst I ρ) {ψ : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedHalfDisc o ψ) (x : S) (hx : x ∈ ψ '' standardHalfDisc)
    (hxb : x ∈ I.boundary S) : ρ x = ρ (ψ 0) := by
  obtain ⟨y, -, rfl⟩ := hx
  refine hρ _ hxb _ ((hψ.2.2.2 0).2 rfl) ?_
  rw [eq_halfPlanePt_zero (x := y) ((hψ.2.2.2 y).1 hxb) rfl]
  exact hψ.connectedComponentIn_eq _

/-- Every stated tangle has an image under a shear that puts its ends in the order `ρ`. -/
theorem StatedTangle.exists_image_shear (h : IsMarkedEmbedding o o' ∅ ∅ j)
    (hρ : IsEdgewiseConst I ρ) (hs : SeparatesEdges I I' j ρ) {L : Type*}
    (T : StatedTangle I (I.boundary S) L) :
    ∃ (T' : StatedTangle I' (I'.boundary S') L) (g : S → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧
      IsEdgewiseConst I g ∧ IsRaised I I' j ρ g T.1.1 ∧ T'.1.1 = shearMap j g '' T.1.1 ∧
      ∀ l, T'.1.2 l = shearMap j g '' T.1.2 l := by
  obtain ⟨g, hgs, hge, hgr, -⟩ := exists_isRaised (I' := I') hρ T (D := ∅) isClosed_empty (ρ₀ := 0)
    (fun x hx => absurd hx (notMem_empty x)) j
  exact ⟨T.shear h hgs (isShearable_of_isRaised hs hge hgr), g, hgs, hge, hgr, rfl, fun _ => rfl⟩

/-- **The linear map induced by an embedding of surfaces and an order of the edges.**  Let `j` be
an embedding of surfaces with boundary and let the function `ρ` have one value on every boundary
edge and different values on different edges which `j` carries into one edge.  There is a linear
map of the stated skein modules which sends the class of a stated tangle to the class of its image
under every shear that puts its ends in the order `ρ`. -/
theorem StatedSkein.exists_linearMap_shear (h : IsMarkedEmbedding o o' ∅ ∅ j)
    (hρ : IsEdgewiseConst I ρ) (hs : SeparatesEdges I I' j ρ) (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ F : StatedSkein o R r →ₗ[R] StatedSkein o' R r,
      ∀ (T : StatedSurfaceTangle I S) (T' : StatedSurfaceTangle I' S') (g : S → ℝ),
        ContMDiff I 𝓘(ℝ, ℝ) ∞ g → IsEdgewiseConst I g → IsRaised I I' j ρ g T.1.1 →
        T'.1.1 = shearMap j g '' T.1.1 → (∀ l, T'.1.2 l = shearMap j g '' T.1.2 l) →
          F (StatedSkein.mk o R r T) = StatedSkein.mk o' R r T' := by
  have hex := fun T : StatedSurfaceTangle I S => exists_isRaised (I' := I') hρ T
    (D := (∅ : Set S)) isClosed_empty (ρ₀ := 0) (fun x hx => absurd hx (notMem_empty x)) j
  choose G hGs hGe hGr _ using hex
  have hGT : ∀ T : StatedSurfaceTangle I S, T.IsShearable I' j (G T) := fun T =>
    isShearable_of_isRaised hs (hGe T) (hGr T)
  -- the class of the image does not depend on the function
  have hind : ∀ (T : StatedSurfaceTangle I S) (g : S → ℝ) (hgs : ContMDiff I 𝓘(ℝ, ℝ) ∞ g),
      IsEdgewiseConst I g → IsRaised I I' j ρ g T.1.1 → ∀ hT : T.IsShearable I' j g,
        StatedSkein.mk o' R r (T.shear h (hGs T) (hGT T)) =
          StatedSkein.mk o' R r (T.shear h hgs hT) := by
    intro T g hgs hge hgr hT
    obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := T.2
    have e : T.1 = (bandSystemSet c a, bandEnds a σ) := Prod.ext hB he
    exact StatedSkein.mk_eq_of_isotopic (isotopicB_of_isRaised h hs (hGs T) (hGe T) hgs hge
      (c := fun _ => c) (a := fun _ => a) (TangleStack.isSmoothBandDeformation_const hpar.1)
      (fun _ _ => hpar) e e (fun _ _ => hB ▸ hGr T) (fun _ _ => hB ▸ hgr) (hGT T) hT)
  have hbm : ∀ {T T' : StatedSurfaceTangle I S}, (∀ p, (∃ l, p ∈ T'.1.2 l) → ∃ l, p ∈ T.1.2 l) →
      ∀ p ∈ T'.1.1, p.1 ∈ I.boundary S → p ∈ T.1.1 := fun {T T'} hTT' p hp hpb =>
    (T.iUnion_ends_eq_inter_boundary.subset (hTT' p (T'.iUnion_ends_eq_inter_boundary.symm.subset
      ⟨hp, TangleStack.mem_boundary_prod_real_iff.2 hpb⟩))).1
  have hbd : ∀ {T T' : StatedSurfaceTangle I S} {g : S → ℝ}, (∀ p, (∃ l, p ∈ T'.1.2 l) →
      ∃ l, p ∈ T.1.2 l) → IsRaised I I' j ρ g T.1.1 → IsRaised I I' j ρ g T'.1.1 :=
    fun hTT' hr p hp q hq hpb hqb => hr p (hbm hTT' p hp hpb) q (hbm hTT' q hq hqb) hpb hqb
  have hclosed : ∀ {ψ : EuclideanHalfSpace 2 → S}, IsOrientedHalfDisc o ψ →
      IsClosed (ψ '' standardHalfDisc) := fun hψ =>
    (TwoPunctures.isCompact_standardHalfDisc.image hψ.1.continuous).isClosed
  have hends : ∀ {T T' : StatedSurfaceTangle I S} {U V : Set (S × ℝ)} {μ ν : ℤˣ},
      T'.1.2 = addEnds T.1.2 U V μ ν → U ⊆ T'.1.1 ∧ V ⊆ T'.1.1 := by
    intro T T' U V μ ν he
    refine ⟨fun p hp => (T'.iUnion_ends_eq_inter_boundary.subset ⟨μ, ?_⟩).1,
      fun p hp => (T'.iUnion_ends_eq_inter_boundary.subset ⟨ν, ?_⟩).1⟩
    · rw [he]
      exact Or.inl (Or.inr ⟨hp, rfl⟩)
    · rw [he]
      exact Or.inr ⟨hp, rfl⟩
  -- the pictures of a trivial arc
  have harc : ∀ (μ ν : ℤˣ) (T T' : StatedSurfaceTangle I S),
      StatedTangle.IsTrivialArcUnion o μ ν T T' →
        ∃ U U' : StatedSurfaceTangle I' S', StatedTangle.IsTrivialArcUnion o' μ ν U U' ∧
          StatedSkein.mk o' R r (T.shear h (hGs T) (hGT T)) = StatedSkein.mk o' R r U ∧
          StatedSkein.mk o' R r (T'.shear h (hGs T') (hGT T')) = StatedSkein.mk o' R r U' := by
    rintro μ ν T T' ⟨ψ, f, hψ, hf, hdisj, hno, hB, he⟩
    obtain ⟨g, hgs, hge, hgr, c₀, hc₀⟩ := exists_isRaised (I' := I') hρ T' (hclosed hψ)
      (eq_of_mem_image_halfDisc hρ hψ) j
    obtain ⟨hU, hV⟩ := hends he
    have hTT' : T.1.1 ⊆ T'.1.1 := hB ▸ subset_union_left
    have hgT : IsRaised I I' j ρ g T.1.1 := fun p hp q hq => hgr p (hTT' hp) q (hTT' hq)
    have h1 := isShearable_of_isRaised hs hge hgT
    have h2 := isShearable_of_isRaised hs hge hgr
    have hcD : ∀ x ∈ standardHalfDisc, g (ψ x) = c₀ := fun x hx => hc₀ _ (mem_image_of_mem ψ hx)
    exact ⟨T.shear h hgs h1, T'.shear h hgs h2,
      StatedTangle.isTrivialArcUnion_shear h hgs h1 h2 hψ hf hdisj hB he hcD
        (noEndBetween_shear h hρ hs hge hψ hcD hgr (fun p hp _ => hTT' hp) hV hU hno),
      hind T g hgs hge hgT h1, hind T' g hgs hge hgr h2⟩
  -- the pictures of an exchange of states
  have hexch : ∀ (μ ν : ℤˣ) (T₁ T₂ T₃ : StatedSurfaceTangle I S),
      StatedTangle.IsStateExchange o μ ν T₁ T₂ T₃ →
        ∃ U₁ U₂ U₃ : StatedSurfaceTangle I' S', StatedTangle.IsStateExchange o' μ ν U₁ U₂ U₃ ∧
          StatedSkein.mk o' R r (T₁.shear h (hGs T₁) (hGT T₁)) = StatedSkein.mk o' R r U₁ ∧
          StatedSkein.mk o' R r (T₂.shear h (hGs T₂) (hGT T₂)) = StatedSkein.mk o' R r U₂ ∧
          StatedSkein.mk o' R r (T₃.shear h (hGs T₃) (hGT T₃)) = StatedSkein.mk o' R r U₃ := by
    rintro μ ν T₁ T₂ T₃ ⟨ψ, f, hψ, hf, h1, h3, h13, h21, hno, he1, he2⟩
    obtain ⟨g, hgs, hge, hgr, c₀, hc₀⟩ := exists_isRaised (I' := I') hρ T₁ (hclosed hψ)
      (eq_of_mem_image_halfDisc hρ hψ) j
    obtain ⟨hU, hV⟩ := hends he1
    have hr2 : IsRaised I I' j ρ g T₂.1.1 := h21 ▸ hgr
    have h31 : ∀ p, (∃ l, p ∈ T₃.1.2 l) → ∃ l, p ∈ T₁.1.2 l := fun p ⟨l, hl⟩ =>
      ⟨l, by rw [he1]; exact Or.inl (Or.inl hl)⟩
    have hr3 : IsRaised I I' j ρ g T₃.1.1 := hbd h31 hgr
    have s1 := isShearable_of_isRaised hs hge hgr
    have s2 := isShearable_of_isRaised hs hge hr2
    have s3 := isShearable_of_isRaised hs hge hr3
    have hcD : ∀ x ∈ standardHalfDisc, g (ψ x) = c₀ := fun x hx => hc₀ _ (mem_image_of_mem ψ hx)
    exact ⟨T₁.shear h hgs s1, T₂.shear h hgs s2, T₃.shear h hgs s3,
      StatedTangle.isStateExchange_shear h hgs s1 s2 s3 hψ hf h1 h3 h13 h21 he1 he2 hcD
        (noEndBetween_shear h hρ hs hge hψ hcD hgr (hbm h31) hV hU hno),
      hind T₁ g hgs hge hgr s1, hind T₂ g hgs hge hr2 s2, hind T₃ g hgs hge hr3 s3⟩
  have hiso : ∀ T T' : StatedSurfaceTangle I S, T.IsotopicB T' →
      StatedSkein.mk o' R r (T.shear h (hGs T) (hGT T)) =
        StatedSkein.mk o' R r (T'.shear h (hGs T') (hGT T')) := by
    rintro T T' ⟨n, m, c, a, σ, hsm, hpar, h0, h1⟩
    obtain ⟨K, hK⟩ := exists_isRaised_mul hρ hsm hpar
    obtain ⟨g, hgs, hgb, -⟩ := exists_contMDiff_eq_boundary (I := I) (v := fun x => K * ρ x)
      (fun x hx y hy hxy => congrArg (K * ·) (hρ x hx y hy hxy)) (D := ∅) isClosed_empty (c₀ := 0)
      fun x hx => absurd hx (notMem_empty x)
    have hge : IsEdgewiseConst I g := fun x hx y hy hxy => by
      rw [hgb x hx, hgb y hy, hρ x hx y hy hxy]
    have hgr : ∀ u ∈ Icc (0 : ℝ) 1, IsRaised I I' j ρ g (bandSystemSet (c u) (a u)) :=
      fun u hu p hp q hq hpb hqb _ hlt => by
        rw [hgb _ hpb, hgb _ hqb]
        exact hK u hu p hp q hq hpb hqb hlt
    have hT : IsRaised I I' j ρ g T.1.1 := by
      rw [h0]
      exact hgr 0 ⟨le_rfl, zero_le_one⟩
    have hT' : IsRaised I I' j ρ g T'.1.1 := by
      rw [h1]
      exact hgr 1 ⟨zero_le_one, le_rfl⟩
    have s1 := isShearable_of_isRaised hs hge hT
    have s2 := isShearable_of_isRaised hs hge hT'
    rw [hind T g hgs hge hT s1, hind T' g hgs hge hT' s2]
    exact StatedSkein.mk_eq_of_isotopic
      (isotopicB_of_isRaised h hs hgs hge hgs hge hsm hpar h0 h1 hgr hgr s1 s2)
  obtain ⟨F, hF⟩ := StatedSkein.exists_lift o R r
    (fun T => StatedSkein.mk o' R r (T.shear h (hGs T) (hGT T))) hiso
    (fun Tp T0 Ti hT => by
      have hT' := hT
      obtain ⟨φ, hφ, hcross, hpb, h0b, hib, hp0, hpi, he0, hei⟩ := hT'
      have r0 : IsRaised I I' j ρ (G Tp) T0.1.1 :=
        hbd (fun p ⟨l, hl⟩ => ⟨l, (congrFun he0 l).symm.subset hl⟩) (hGr Tp)
      have ri : IsRaised I I' j ρ (G Tp) Ti.1.1 :=
        hbd (fun p ⟨l, hl⟩ => ⟨l, (congrFun hei l).symm.subset hl⟩) (hGr Tp)
      have s0 := isShearable_of_isRaised hs (hGe Tp) r0
      have si := isShearable_of_isRaised hs (hGe Tp) ri
      rw [hind T0 _ (hGs Tp) (hGe Tp) r0 s0, hind Ti _ (hGs Tp) (hGe Tp) ri si]
      exact StatedSkein.mk_skein (hT.shear h (hGs Tp) (hGT Tp) s0 si))
    (fun T T' hT => by
      have hT' := hT
      obtain ⟨φ, hφ, hdisj, hB, he⟩ := hT'
      have r0 : IsRaised I I' j ρ (G T') T.1.1 :=
        hbd (fun p ⟨l, hl⟩ => ⟨l, (congrFun he l).symm.subset hl⟩) (hGr T')
      have s0 := isShearable_of_isRaised hs (hGe T') r0
      rw [hind T _ (hGs T') (hGe T') r0 s0]
      exact StatedSkein.mk_loop (hT.shear h (hGs T') s0 (hGT T')))
    (fun T T' hT => by
      obtain ⟨U, U', hU, e, e'⟩ := harc _ _ T T' hT
      rw [e, e']
      exact StatedSkein.mk_trivialArc hU)
    (fun T T' hT => by
      rcases hT with hT | hT
      · obtain ⟨U, U', hU, e, e'⟩ := harc _ _ T T' hT
        rw [e']
        exact StatedSkein.mk_trivialArc_eq_zero (Or.inl hU)
      · obtain ⟨U, U', hU, e, e'⟩ := harc _ _ T T' hT
        rw [e']
        exact StatedSkein.mk_trivialArc_eq_zero (Or.inr hU))
    (fun T₁ T₂ T₃ hT => by
      obtain ⟨U₁, U₂, U₃, hU, e1, e2, e3⟩ := hexch _ _ T₁ T₂ T₃ hT
      rw [e1, e2, e3]
      exact StatedSkein.mk_stateExchange hU)
  refine ⟨F, fun T T' g hgs hge hgr h1 h2 => ?_⟩
  rw [hF, hind T g hgs hge hgr (isShearable_of_isRaised hs hge hgr)]
  exact congrArg _ (Subtype.ext (Prod.ext h1.symm (funext fun l => (h2 l).symm)))

end Existence

end Shear

end Skein
