/-
Normal forms of a two-colouring of the complement of two crossing surfaces.
-/
import Canon.Lemmas.GordonLitherland.Colouring
import Canon.Lemmas.Manifold.ChartLinearChange
import Canon.Lemmas.Manifold.FiniteSetChart
import Canon.Lemmas.Topology.SphereDegree

/-!
# Normal forms of colourings

At every point of a crossed pair of surfaces a colouring of the complement has one of three
forms in a centred chart: a plane separating the colours, two planes with the colour of the
product of the two coordinates, or two half-planes with one edge, bounding a quadrant of one
colour and its complement of the other.  Every colouring is adherent to all of both surfaces.

## Main results

* `Knot.GordonLitherland.exists_centredChart`: a chart moved to the origin and cut down to a
  ball inside a given neighbourhood.
* `Knot.GordonLitherland.IsColouring.exists_plane_form`.
* `Knot.GordonLitherland.IsCrossedPair.exists_crossing_form`,
  `Knot.GordonLitherland.IsCrossedPair.exists_edge_form`.
* `Knot.GordonLitherland.IsCrossedPair.closure_colour`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace Knot.GordonLitherland

/-- A set read through the chart is carried onto the part of its model in the range. -/
theorem image_eq_of_mem_iff {φ : OpenPartialHomeomorph E3 E3} {A M : Set E3}
    (h : ∀ y ∈ φ.source, y ∈ A ↔ φ y ∈ M) : φ '' (φ.source ∩ A) = φ.target ∩ M := by
  ext w
  refine ⟨?_, fun hw => ⟨φ.symm w, ⟨φ.map_target hw.1, (h _ (φ.map_target hw.1)).2
    (by rw [φ.right_inv hw.1]; exact hw.2)⟩, φ.right_inv hw.1⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨φ.map_source hy.1, (h y hy.1).1 hy.2⟩

/-- A chart moved so that a point goes to the origin and cut down to a ball inside a given
neighbourhood of the point. -/
theorem exists_centredChart {φ : OpenPartialHomeomorph E3 E3}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3) {p : E3} (hp : p ∈ φ.source) {U : Set E3}
    (hU : U ∈ 𝓝 p) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3, ∃ r, 0 < r ∧ p ∈ ψ.source ∧ ψ.source ⊆ U ∧
      ψ p = 0 ∧ ψ.target = ball 0 r ∧ ∀ y ∈ ψ.source, y ∈ φ.source ∧ φ y = ψ y + φ p := by
  set τ : OpenPartialHomeomorph E3 E3 :=
    (Homeomorph.addRight (-φ p)).toOpenPartialHomeomorph with hτ
  have hτG : τ ∈ contDiffGroupoid ∞ (𝓡 3) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · simpa [contDiffPregroupoid, hτ] using
        (contDiff_id.add contDiff_const : ContDiff ℝ ∞ fun x : E3 => x + -φ p).contDiffOn
    · simpa [contDiffPregroupoid, hτ, Homeomorph.addRight_symm] using
        (contDiff_id.add contDiff_const : ContDiff ℝ ∞ fun x : E3 => x + φ p).contDiffOn
  set χ := φ.trans τ with hχ
  have hχa : χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3 :=
    StructureGroupoid.trans_mem_maximalAtlas hφ hτG
  have hχs : χ.source = φ.source := by simp [hχ, hτ]
  have hχe : ∀ y, χ y = φ y - φ p := fun y => by simp [hχ, hτ, sub_eq_add_neg]
  have hχp : χ p = 0 := by rw [hχe, sub_self]
  have hpχ : p ∈ χ.source := hχs ▸ hp
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (χ.open_target.mem_nhds (hχp ▸ χ.map_source hpχ : (0 : E3) ∈ χ.target))
    (hχp ▸ χ.tendsto_symm hpχ (interior_mem_nhds.2 hU) :
      χ.symm ⁻¹' interior U ∈ 𝓝 (0 : E3)))
  have hso : IsOpen (χ.source ∩ χ ⁻¹' ball 0 r) := χ.isOpen_inter_preimage isOpen_ball
  refine ⟨χ.restr (χ.source ∩ χ ⁻¹' ball 0 r),
    restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 3)) hχa hso, r, hr, ?_, ?_, hχp, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ hso]
    exact ⟨hpχ, hpχ, show χ p ∈ ball (0 : E3) r by rw [hχp]; exact mem_ball_self hr⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ hso]
    rintro y ⟨hy, -, hyr⟩
    have := (hball hyr).2
    rw [mem_preimage, χ.left_inv hy] at this
    exact interior_subset this
  · rw [OpenPartialHomeomorph.restr_target, hso.interior_eq]
    ext w
    refine ⟨fun hw => ?_, fun hw => ⟨(hball hw).1, χ.map_target (hball hw).1, ?_⟩⟩
    · have := hw.2.2
      rwa [mem_preimage, χ.right_inv hw.1] at this
    · rwa [mem_preimage, χ.right_inv (hball hw).1]
  · intro y hy
    rw [OpenPartialHomeomorph.restr_source' _ _ hso, hχs] at hy
    exact ⟨hy.1, by rw [OpenPartialHomeomorph.restr_apply, hχe, sub_add_cancel]⟩

/-- The reflection in the first coordinate. -/
private abbrev flipZero : E3 ≃L[ℝ] E3 :=
  (SphereDegree.coordReflection (0 : Fin 3)).toContinuousLinearEquiv

/-- The flip negates the first coordinate and keeps the other two. -/
private theorem flipZero_apply (x : E3) :
    flipZero x 0 = -x 0 ∧ flipZero x 1 = x 1 ∧ flipZero x 2 = x 2 := by
  simp [SphereDegree.coordReflection_apply]

/-- Following a centred ball chart by the reflection gives another one. -/
private theorem reflect {φ : OpenPartialHomeomorph E3 E3}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3) {p : E3} {r : ℝ} (h0 : φ p = 0)
    (ht : φ.target = ball 0 r) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3, ψ.source = φ.source ∧ ψ p = 0 ∧
      ψ.target = ball 0 r ∧ ∀ y, ψ y 0 = -φ y 0 ∧ ψ y 1 = φ y 1 ∧ ψ y 2 = φ y 2 := by
  refine ⟨_, Manifold.trans_continuousLinearEquiv_mem_maximalAtlas hφ flipZero, by simp,
    by simp [h0], ?_, fun y => flipZero_apply (φ y)⟩
  ext w
  simp [ht]

/-- A convex piece of the ball of a chart that misses the surfaces has one colour. -/
private theorem colour_piece {F S B C P : Set E3} (hc : IsColouring F S B C)
    {φ : OpenPartialHomeomorph E3 E3} {r : ℝ} (ht : φ.target = ball 0 r)
    (hP : IsPreconnected (ball 0 r ∩ P)) (hPX : ∀ y ∈ φ.source, φ y ∈ P → y ∉ F ∪ S) :
    (∀ y ∈ φ.source, φ y ∈ P → y ∈ B) ∨ ∀ y ∈ φ.source, φ y ∈ P → y ∈ C := by
  have hs : φ.symm '' (ball 0 r ∩ P) ⊆ B ∪ C := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hc.union_eq]
    exact hPX _ (φ.map_target (ht ▸ hw.1)) (by rw [φ.right_inv (ht ▸ hw.1)]; exact hw.2)
  have hpre := hP.image φ.symm (φ.continuousOn_symm.mono (ht ▸ inter_subset_left))
  have hmem : ∀ {A : Set E3}, φ.symm '' (ball 0 r ∩ P) ⊆ A → ∀ y ∈ φ.source, φ y ∈ P → y ∈ A :=
    fun h y hy hyP => h ⟨φ y, ⟨ht ▸ φ.map_source hy, hyP⟩, φ.left_inv hy⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 hpre B C hc.isOpen_left hc.isOpen_right hs
    (by rw [hc.disjoint.inter_eq, inter_empty]) with h | h
  · exact .inl (hmem h)
  · exact .inr (hmem h)

/-- Two pieces that make up the complement near a point adherent to both colours have different
colours. -/
private theorem colour_pair {F S B C : Set E3} (hc : IsColouring F S B C) {x : E3} {N P Q : Set E3}
    (hN : N ∈ 𝓝 x) (hcov : ∀ y ∈ N, y ∉ F ∪ S → y ∈ P ∨ y ∈ Q)
    (hB : x ∈ closure B) (hC : x ∈ closure C)
    (hP : (∀ y ∈ P, y ∈ B) ∨ ∀ y ∈ P, y ∈ C) (hQ : (∀ y ∈ Q, y ∈ B) ∨ ∀ y ∈ Q, y ∈ C) :
    ((∀ y ∈ P, y ∈ B) ∧ ∀ y ∈ Q, y ∈ C) ∨ ((∀ y ∈ P, y ∈ C) ∧ ∀ y ∈ Q, y ∈ B) := by
  have hno : ∀ {A A' : Set E3}, A' ⊆ (F ∪ S)ᶜ → Disjoint A A' → x ∈ closure A' →
      ¬((∀ y ∈ P, y ∈ A) ∧ ∀ y ∈ Q, y ∈ A) := by
    rintro A A' hA' hd hx ⟨hP', hQ'⟩
    obtain ⟨y, hyN, hy⟩ := mem_closure_iff_nhds.1 hx N hN
    rcases hcov y hyN (hA' hy) with h | h
    · exact disjoint_left.1 hd (hP' y h) hy
    · exact disjoint_left.1 hd (hQ' y h) hy
  rcases hP with hP | hP <;> rcases hQ with hQ | hQ
  · exact absurd ⟨hP, hQ⟩ (hno (hc.union_eq ▸ subset_union_right) hc.disjoint hC)
  · exact .inl ⟨hP, hQ⟩
  · exact .inr ⟨hP, hQ⟩
  · exact absurd ⟨hP, hQ⟩ (hno (hc.union_eq ▸ subset_union_left) hc.disjoint.symm hB)

/-- The colours are read in a chart from pieces that cover the complement. -/
private theorem colour_iff {B C : Set E3} (hd : Disjoint B C)
    {P Q : Prop} {y : E3} (hy : y ∈ B ∪ C ↔ P ∨ Q) (hP : P → y ∈ B) (hQ : Q → y ∈ C) :
    (y ∈ B ↔ P) ∧ (y ∈ C ↔ Q) := by
  refine ⟨⟨fun h => ?_, hP⟩, ⟨fun h => ?_, hQ⟩⟩
  · exact (hy.1 (.inl h)).resolve_right fun q => disjoint_left.1 hd h (hQ q)
  · exact (hy.1 (.inr h)).resolve_left fun p => disjoint_left.1 hd (hP p) h

/-- An open half space of a coordinate is convex. -/
private theorem convex_pos (i : Fin 3) : Convex ℝ {y : E3 | 0 < y i} :=
  convex_halfSpace_gt (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) i).isLinear 0

/-- The opposite open half space is convex. -/
private theorem convex_neg (i : Fin 3) : Convex ℝ {y : E3 | y i < 0} :=
  convex_halfSpace_lt (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) i).isLinear 0

/-- A colouring does not mind the order of the surfaces. -/
theorem IsColouring.symm {F S B C : Set E3} (hc : IsColouring F S B C) : IsColouring S F B C :=
  ⟨hc.isOpen_left, hc.isOpen_right, hc.disjoint, union_comm F S ▸ hc.union_eq, hc.flip_right,
    hc.flip_left⟩

/-- At a point of one surface off the other a colouring is a plane with the colours on its two
sides. -/
theorem IsColouring.exists_plane_form {F S B C : Set E3} (hc : IsColouring F S B C)
    (hS : IsClosed S) {p : E3} (hp : p ∈ F \ S) (hs : IsSurfaceAt F p) {U : Set E3}
    (hU : U ∈ 𝓝 p) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3, ∃ r, 0 < r ∧ p ∈ φ.source ∧ φ.source ⊆ U ∧
      φ p = 0 ∧ φ.target = ball 0 r ∧ φ.source ⊆ Sᶜ ∧
      φ '' (φ.source ∩ F) = φ.target ∩ {y | y 0 = 0} ∧
      φ '' (φ.source ∩ C) = φ.target ∩ {y | 0 < y 0} ∧
      φ '' (φ.source ∩ B) = φ.target ∩ {y | y 0 < 0} := by
  obtain ⟨φ₀, hφ₀, hp₀, hF₀⟩ := hs
  obtain ⟨φ, hφ, r, hr, hpφ, hsU, h0, ht, he⟩ := exists_centredChart hφ₀ hp₀
    (inter_mem hU (hS.isOpen_compl.mem_nhds hp.2))
  have hz := (mem_iff_of_image_eq hF₀ hp₀).1 hp.1
  have hF : ∀ y ∈ φ.source, y ∈ F ↔ φ y 0 = 0 := fun y hy => by
    rw [mem_iff_of_image_eq hF₀ (he y hy).1, (he y hy).2]
    simp [show φ₀ p 0 = 0 from hz]
  have hX : ∀ y ∈ φ.source, y ∉ F ∪ S ↔ φ y 0 < 0 ∨ 0 < φ y 0 := fun y hy => by
    rw [← ne_iff_lt_or_gt, Ne, ← hF y hy]
    exact ⟨fun h h' => h (.inl h'), fun h h' => h'.elim h (hsU hy).2⟩
  have hP := colour_piece hc ht ((convex_ball (0 : E3) r).inter (convex_neg 0)).isPreconnected
    fun y hy h => (hX y hy).2 (.inl h)
  have hQ := colour_piece hc ht ((convex_ball (0 : E3) r).inter (convex_pos 0)).isPreconnected
    fun y hy h => (hX y hy).2 (.inr h)
  have hfl := hc.flip_left p hp
  have hpair := colour_pair hc (P := {y | y ∈ φ.source ∧ φ y 0 < 0})
    (Q := {y | y ∈ φ.source ∧ 0 < φ y 0}) (φ.open_source.mem_nhds hpφ)
    (fun y hy hyX => ((hX y hy).1 hyX).imp (fun h => ⟨hy, h⟩) fun h => ⟨hy, h⟩) hfl.1 hfl.2
    (hP.imp (fun h y hy => h y hy.1 hy.2) fun h y hy => h y hy.1 hy.2)
    (hQ.imp (fun h y hy => h y hy.1 hy.2) fun h y hy => h y hy.1 hy.2)
  have fin : ∀ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3, ψ.source = φ.source → ψ p = 0 →
      ψ.target = ball 0 r → (∀ y ∈ ψ.source, (y ∈ F ↔ ψ y 0 = 0) ∧
        (y ∈ B ↔ ψ y 0 < 0) ∧ (y ∈ C ↔ 0 < ψ y 0)) →
      ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3, ∃ r, 0 < r ∧ p ∈ φ.source ∧ φ.source ⊆ U ∧
        φ p = 0 ∧ φ.target = ball 0 r ∧ φ.source ⊆ Sᶜ ∧
        φ '' (φ.source ∩ F) = φ.target ∩ {y | y 0 = 0} ∧
        φ '' (φ.source ∩ C) = φ.target ∩ {y | 0 < y 0} ∧
        φ '' (φ.source ∩ B) = φ.target ∩ {y | y 0 < 0} := fun ψ hψ hs h0 ht h =>
    ⟨ψ, hψ, r, hr, hs ▸ hpφ, fun y hy => (hsU (hs ▸ hy)).1, h0, ht, fun y hy => (hsU (hs ▸ hy)).2,
      image_eq_of_mem_iff fun y hy => (h y hy).1, image_eq_of_mem_iff fun y hy => (h y hy).2.2,
      image_eq_of_mem_iff fun y hy => (h y hy).2.1⟩
  have hU' : ∀ y ∈ φ.source, y ∈ B ∪ C ↔ φ y 0 < 0 ∨ 0 < φ y 0 := fun y hy => by
    rw [hc.union_eq]; exact hX y hy
  rcases hpair with ⟨hn, hpo⟩ | ⟨hn, hpo⟩
  · exact fin φ hφ rfl h0 ht fun y hy => ⟨hF y hy,
      colour_iff hc.disjoint (hU' y hy) (fun h => hn y ⟨hy, h⟩) fun h => hpo y ⟨hy, h⟩⟩
  · obtain ⟨ψ, hψ, hψs, hψ0, hψt, hψe⟩ := reflect hφ h0 ht
    refine fin ψ hψ hψs hψ0 hψt fun y hy => ?_
    rw [hψs] at hy
    rw [(hψe y).1, neg_eq_zero, neg_lt_zero, neg_pos]
    exact ⟨hF y hy, colour_iff hc.disjoint ((hU' y hy).trans or_comm) (fun h => hpo y ⟨hy, h⟩)
      fun h => hn y ⟨hy, h⟩⟩

variable {n m : ℕ} {L : Link (𝓡 3) E3 n} {c : Link (𝓡 3) E3 m} {F S B C : Set E3}

/-- At a point of a circle a colouring is two planes with the colour of the product of the two
coordinates. -/
theorem IsCrossedPair.exists_crossing_form (h : IsCrossedPair L c F S)
    (hc : IsColouring F S B C) {p : E3} (hp : p ∈ c.carrier) {U : Set E3} (hU : U ∈ 𝓝 p) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3, ∃ r, 0 < r ∧ p ∈ φ.source ∧ φ.source ⊆ U ∧
      φ p = 0 ∧ φ.target = ball 0 r ∧
      φ '' (φ.source ∩ F) = φ.target ∩ {y | y 0 = 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | y 1 = 0} ∧
      φ '' (φ.source ∩ c.carrier) = φ.target ∩ {y | y 0 = 0 ∧ y 1 = 0} ∧
      φ '' (φ.source ∩ C) = φ.target ∩ {y | 0 < y 0 * y 1} ∧
      φ '' (φ.source ∩ B) = φ.target ∩ {y | y 0 * y 1 < 0} := by
  have hpFS : p ∈ F ∩ S := h.inter_eq.symm ▸ Or.inr hp
  have hLc : IsClosed L.carrier := by
    have : IsCompact L.carrier := isCompact_iUnion fun i =>
      (L.periodic i).compact_of_continuous Real.two_pi_pos.ne' (L.contMDiff i).continuous
    exact this.isClosed
  obtain ⟨φ₀, hφ₀, hp₀, hF₀, hS₀⟩ := h.exists_chart_crossing p hp
  obtain ⟨φ, hφ, r, hr, hpφ, hsU, h0, ht, he⟩ := exists_centredChart hφ₀ hp₀
    (inter_mem hU (hLc.isOpen_compl.mem_nhds (disjoint_right.1 h.disjoint_carrier hp)))
  have hz0 := (mem_iff_of_image_eq hF₀ hp₀).1 hpFS.1
  have hz1 := (mem_iff_of_image_eq hS₀ hp₀).1 hpFS.2
  have hF : ∀ y ∈ φ.source, y ∈ F ↔ φ y 0 = 0 := fun y hy => by
    rw [mem_iff_of_image_eq hF₀ (he y hy).1, (he y hy).2]
    simp [show φ₀ p 0 = 0 from hz0]
  have hS : ∀ y ∈ φ.source, y ∈ S ↔ φ y 1 = 0 := fun y hy => by
    rw [mem_iff_of_image_eq hS₀ (he y hy).1, (he y hy).2]
    simp [show φ₀ p 1 = 0 from hz1]
  have hcc : ∀ y ∈ φ.source, y ∈ c.carrier ↔ φ y 0 = 0 ∧ φ y 1 = 0 := fun y hy => by
    rw [← hF y hy, ← hS y hy, ← mem_inter_iff, h.inter_eq]
    exact ⟨.inr, fun h' => h'.resolve_left (hsU hy).2⟩
  -- the four quadrants
  set Pc : Bool → Bool → Set E3 := fun a b =>
    {y | (bif a then 0 < y 0 else y 0 < 0) ∧ (bif b then 0 < y 1 else y 1 < 0)} with hPc
  have hconv : ∀ a b, Convex ℝ (Pc a b) := by
    intro a b
    rcases a <;> rcases b
    · exact (convex_neg 0).inter (convex_neg 1)
    · exact (convex_neg 0).inter (convex_pos 1)
    · exact (convex_pos 0).inter (convex_neg 1)
    · exact (convex_pos 0).inter (convex_pos 1)
  have hX : ∀ y ∈ φ.source, y ∉ F ∪ S ↔ φ y 0 ≠ 0 ∧ φ y 1 ≠ 0 := fun y hy => by
    rw [mem_union, hF y hy, hS y hy, not_or]
  have hQc : ∀ a b, (∀ y ∈ φ.source, φ y ∈ Pc a b → y ∈ B) ∨
      ∀ y ∈ φ.source, φ y ∈ Pc a b → y ∈ C := fun a b =>
    colour_piece hc ht ((convex_ball (0 : E3) r).inter (hconv a b)).isPreconnected fun y hy hP =>
      (hX y hy).2 (by rcases a <;> rcases b <;> exact
        ⟨by first | exact ne_of_lt hP.1 | exact ne_of_gt hP.1,
          by first | exact ne_of_lt hP.2 | exact ne_of_gt hP.2⟩)
  let T : Bool → Bool → Set E3 := fun a b => {y | y ∈ φ.source ∧ φ y ∈ Pc a b}
  have hT : ∀ a b, (∀ y ∈ T a b, y ∈ B) ∨ ∀ y ∈ T a b, y ∈ C := fun a b =>
    (hQc a b).imp (fun h y hy => h y hy.1 hy.2) fun h y hy => h y hy.1 hy.2
  -- quadrants sharing a wall have different colours, as seen from a point of that wall
  have hwall : ∀ (i j : Fin 3) (s : ℝ), (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) → s ≠ 0 → |s| < r →
      ∀ (P Q : Set E3),
      (∀ y ∈ φ.source, φ y j * s > 0 → (φ y i < 0 → y ∈ P) ∧ (0 < φ y i → y ∈ Q)) →
      ((∀ y ∈ P, y ∈ B) ∨ ∀ y ∈ P, y ∈ C) → ((∀ y ∈ Q, y ∈ B) ∨ ∀ y ∈ Q, y ∈ C) →
      ((∀ y ∈ P, y ∈ B) ∧ ∀ y ∈ Q, y ∈ C) ∨ ((∀ y ∈ P, y ∈ C) ∧ ∀ y ∈ Q, y ∈ B) := by
    intro i j s hij hs hsr P Q hPQ hP hQ
    set w : E3 := s • EuclideanSpace.single j (1 : ℝ) with hw
    have hwb : w ∈ φ.target := by rw [ht, mem_ball_zero_iff, hw, norm_smul]; simpa using hsr
    set x := φ.symm w
    have hx : x ∈ φ.source := φ.map_target hwb
    have hxe : φ x = w := φ.right_inv hwb
    have hj : φ x j * s > 0 := by rw [hxe]; simpa [hw] using mul_self_pos.2 hs
    have hN : φ.source ∩ (fun y => φ y j * s) ⁻¹' Ioi 0 ∈ 𝓝 x :=
      inter_mem (φ.open_source.mem_nhds hx) ((((PiLp.continuous_apply 2 _ j).continuousAt.comp
        (φ.continuousAt hx)).mul continuousAt_const).preimage_mem_nhds (Ioi_mem_nhds hj))
    have hfl : x ∈ closure B ∧ x ∈ closure C := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc.flip_left x ⟨(hF x hx).2 (by rw [hxe]; simp [hw]),
          fun h' => by have := (hS x hx).1 h'; rw [this] at hj; simp at hj⟩
      · exact hc.flip_right x ⟨(hS x hx).2 (by rw [hxe]; simp [hw]),
          fun h' => by have := (hF x hx).1 h'; rw [this] at hj; simp at hj⟩
    refine colour_pair hc hN (fun y hy hyX => ?_) hfl.1 hfl.2 hP hQ
    have hne : φ y i ≠ 0 := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ((hX y hy.1).1 hyX).1
      · exact ((hX y hy.1).1 hyX).2
    exact (lt_or_gt_of_ne hne).imp (hPQ y hy.1 hy.2).1 (hPQ y hy.1 hy.2).2
  have hs2 : |r / 2| < r ∧ |(-(r / 2))| < r := by
    rw [abs_neg, abs_of_pos (by positivity)]; exact ⟨by linarith, by linarith⟩
  have hr2 : r / 2 ≠ 0 := by positivity
  have w1 := hwall 0 1 (r / 2) (.inl ⟨rfl, rfl⟩) hr2 hs2.1 (T false true) (T true true)
    (fun y hy hj => have : 0 < φ y 1 := pos_of_mul_pos_left hj (by positivity)
      ⟨fun h => ⟨hy, h, this⟩, fun h => ⟨hy, h, this⟩⟩) (hT _ _) (hT _ _)
  have w3 := hwall 1 0 (r / 2) (.inr ⟨rfl, rfl⟩) hr2 hs2.1 (T true false) (T true true)
    (fun y hy hj => have : 0 < φ y 0 := pos_of_mul_pos_left hj (by positivity)
      ⟨fun h => ⟨hy, this, h⟩, fun h => ⟨hy, this, h⟩⟩) (hT _ _) (hT _ _)
  have w4 := hwall 1 0 (-(r / 2)) (.inr ⟨rfl, rfl⟩) (neg_ne_zero.2 hr2) hs2.2
    (T false false) (T false true)
    (fun y hy hj =>
      have : φ y 0 < 0 := neg_of_mul_pos_left hj (neg_nonpos.2 (by positivity : (0:ℝ) ≤ r / 2))
      ⟨fun h => ⟨hy, this, h⟩, fun h => ⟨hy, this, h⟩⟩) (hT _ _) (hT _ _)
  have hne : ∀ a b, ∃ y, y ∈ T a b := by
    intro a b
    set w : E3 := (bif a then r / 4 else -(r / 4)) • EuclideanSpace.single 0 (1 : ℝ) +
      (bif b then r / 4 else -(r / 4)) • EuclideanSpace.single 1 (1 : ℝ) with hw
    have hwt : w ∈ φ.target := by
      rw [ht, mem_ball_zero_iff, hw]
      refine (norm_add_le _ _).trans_lt ?_
      rcases a <;> rcases b <;> simp [norm_smul, abs_of_pos hr] <;> linarith
    refine ⟨φ.symm w, φ.map_target hwt, ?_⟩
    rw [φ.right_inv hwt, hw]
    rcases a <;> rcases b <;> simp [hPc, hr]
  have hnot : ∀ a b, (∀ y ∈ T a b, y ∈ B) → ¬∀ y ∈ T a b, y ∈ C := fun a b hB hC =>
    (hne a b).elim fun y hy => disjoint_left.1 hc.disjoint (hB y hy) (hC y hy)
  -- the colour is that of the product, up to a reflection
  have hall : ((∀ y ∈ T true true, y ∈ C) ∧ (∀ y ∈ T false false, y ∈ C) ∧
      (∀ y ∈ T true false, y ∈ B) ∧ ∀ y ∈ T false true, y ∈ B) ∨
      ((∀ y ∈ T true true, y ∈ B) ∧ (∀ y ∈ T false false, y ∈ B) ∧
      (∀ y ∈ T true false, y ∈ C) ∧ ∀ y ∈ T false true, y ∈ C) := by
    rcases w1 with ⟨a1, b1⟩ | ⟨a1, b1⟩
    · rcases w3 with ⟨a3, -⟩ | ⟨-, b3⟩
      · rcases w4 with ⟨a4, b4⟩ | ⟨a4, -⟩
        · exact absurd b4 (hnot _ _ a1)
        · exact .inl ⟨b1, a4, a3, a1⟩
      · exact absurd b1 (hnot _ _ b3)
    · rcases w3 with ⟨-, b3⟩ | ⟨a3, -⟩
      · exact absurd b3 (hnot _ _ b1)
      · rcases w4 with ⟨a4, -⟩ | ⟨-, b4⟩
        · exact .inr ⟨b1, a4, a3, a1⟩
        · exact absurd a1 (hnot _ _ b4)
  have hU' : ∀ y ∈ φ.source, y ∈ B ∪ C ↔ φ y 0 * φ y 1 < 0 ∨ 0 < φ y 0 * φ y 1 := fun y hy => by
    rw [hc.union_eq, mem_compl_iff, hX y hy, ← mul_ne_zero_iff]
    exact ne_iff_lt_or_gt
  have fin : ∀ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3, ψ.source = φ.source → ψ p = 0 →
      ψ.target = ball 0 r → (∀ y ∈ ψ.source, (y ∈ F ↔ ψ y 0 = 0) ∧ (y ∈ S ↔ ψ y 1 = 0) ∧
        (y ∈ c.carrier ↔ ψ y 0 = 0 ∧ ψ y 1 = 0) ∧
        (y ∈ B ↔ ψ y 0 * ψ y 1 < 0) ∧ (y ∈ C ↔ 0 < ψ y 0 * ψ y 1)) →
      ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3, ∃ r, 0 < r ∧ p ∈ φ.source ∧ φ.source ⊆ U ∧
        φ p = 0 ∧ φ.target = ball 0 r ∧
        φ '' (φ.source ∩ F) = φ.target ∩ {y | y 0 = 0} ∧
        φ '' (φ.source ∩ S) = φ.target ∩ {y | y 1 = 0} ∧
        φ '' (φ.source ∩ c.carrier) = φ.target ∩ {y | y 0 = 0 ∧ y 1 = 0} ∧
        φ '' (φ.source ∩ C) = φ.target ∩ {y | 0 < y 0 * y 1} ∧
        φ '' (φ.source ∩ B) = φ.target ∩ {y | y 0 * y 1 < 0} := fun ψ hψ hs h0 ht h =>
    ⟨ψ, hψ, r, hr, hs ▸ hpφ, fun y hy => (hsU (hs ▸ hy)).1, h0, ht,
      image_eq_of_mem_iff fun y hy => (h y hy).1, image_eq_of_mem_iff fun y hy => (h y hy).2.1,
      image_eq_of_mem_iff fun y hy => (h y hy).2.2.1,
      image_eq_of_mem_iff fun y hy => (h y hy).2.2.2.2,
      image_eq_of_mem_iff fun y hy => (h y hy).2.2.2.1⟩
  rcases hall with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · refine fin φ hφ rfl h0 ht fun y hy => ⟨hF y hy, hS y hy, hcc y hy,
      colour_iff hc.disjoint (hU' y hy) (fun hm => ?_) fun hm => ?_⟩
    · rcases mul_neg_iff.1 hm with ⟨a, b⟩ | ⟨a, b⟩
      exacts [h3 y ⟨hy, a, b⟩, h4 y ⟨hy, a, b⟩]
    · rcases mul_pos_iff.1 hm with ⟨a, b⟩ | ⟨a, b⟩
      exacts [h1 y ⟨hy, a, b⟩, h2 y ⟨hy, a, b⟩]
  · obtain ⟨ψ, hψ, hψs, hψ0, hψt, hψe⟩ := reflect hφ h0 ht
    refine fin ψ hψ hψs hψ0 hψt fun y hy => ?_
    rw [hψs] at hy
    rw [(hψe y).1, (hψe y).2.1, neg_eq_zero, neg_mul, neg_lt_zero, neg_pos]
    refine ⟨hF y hy, hS y hy, hcc y hy,
      colour_iff hc.disjoint ((hU' y hy).trans or_comm) (fun hm => ?_) fun hm => ?_⟩
    · rcases mul_pos_iff.1 hm with ⟨a, b⟩ | ⟨a, b⟩
      exacts [h1 y ⟨hy, a, b⟩, h2 y ⟨hy, a, b⟩]
    · rcases mul_neg_iff.1 hm with ⟨a, b⟩ | ⟨a, b⟩
      exacts [h3 y ⟨hy, a, b⟩, h4 y ⟨hy, a, b⟩]

/-- At a point of the link a colouring is two half-planes with one edge, the quadrant between
them of one colour and the rest of the other. -/
theorem IsCrossedPair.exists_edge_form (h : IsCrossedPair L c F S)
    (hc : IsColouring F S B C) {p : E3} (hp : p ∈ L.carrier) {U : Set E3} (hU : U ∈ 𝓝 p) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3, ∃ r, 0 < r ∧ p ∈ φ.source ∧ φ.source ⊆ U ∧
      φ p = 0 ∧ φ.target = ball 0 r ∧
      φ '' (φ.source ∩ F) = φ.target ∩ {y | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | y 1 = 0 ∧ 0 ≤ y 0} ∧
      φ '' (φ.source ∩ L.carrier) = φ.target ∩ {y | y 0 = 0 ∧ y 1 = 0} ∧
      ((φ '' (φ.source ∩ C) = φ.target ∩ {y | 0 < y 0 ∧ 0 < y 1} ∧
          φ '' (φ.source ∩ B) = φ.target ∩ {y | y 0 < 0 ∨ y 1 < 0}) ∨
        (φ '' (φ.source ∩ B) = φ.target ∩ {y | 0 < y 0 ∧ 0 < y 1} ∧
          φ '' (φ.source ∩ C) = φ.target ∩ {y | y 0 < 0 ∨ y 1 < 0})) := by
  obtain ⟨φ₀, hφ₀, hp₀, hF₀, hS₀, hL₀⟩ := h.exists_chart_edge p hp
  obtain ⟨φ, hφ, r, hr, hpφ, hsU, h0, ht, he⟩ := exists_centredChart hφ₀ hp₀ hU
  obtain ⟨hz0, hz1⟩ : φ₀ p 0 = 0 ∧ φ₀ p 1 = 0 := (mem_iff_of_image_eq hL₀ hp₀).1 hp
  have hF : ∀ y ∈ φ.source, y ∈ F ↔ φ y 0 = 0 ∧ 0 ≤ φ y 1 := fun y hy => by
    rw [mem_iff_of_image_eq hF₀ (he y hy).1, (he y hy).2]
    simp [hz0, hz1]
  have hS : ∀ y ∈ φ.source, y ∈ S ↔ φ y 1 = 0 ∧ 0 ≤ φ y 0 := fun y hy => by
    rw [mem_iff_of_image_eq hS₀ (he y hy).1, (he y hy).2]
    simp [hz0, hz1]
  have hL : ∀ y ∈ φ.source, y ∈ L.carrier ↔ φ y 0 = 0 ∧ φ y 1 = 0 := fun y hy => by
    rw [mem_iff_of_image_eq hL₀ (he y hy).1, (he y hy).2]
    simp [hz0, hz1]
  have hU' : ∀ y ∈ φ.source, y ∈ B ∪ C ↔
      (0 < φ y 0 ∧ 0 < φ y 1) ∨ (φ y 0 < 0 ∨ φ y 1 < 0) := fun y hy => by
    rw [hc.union_eq, mem_compl_iff, mem_union, hF y hy, hS y hy]
    rcases lt_trichotomy (φ y 0) 0 with a | a | a <;>
      rcases lt_trichotomy (φ y 1) 0 with b | b | b <;>
        simp [a, b, le_of_lt, ne_of_lt, ne_of_gt, not_le_of_gt, not_lt_of_ge]
  have hP := colour_piece hc ht
    ((convex_ball (0 : E3) r).inter ((convex_pos 0).inter (convex_pos 1))).isPreconnected
    fun y hy hm => hc.union_eq.subset ((hU' y hy).2 (.inl hm))
  have hR : IsPreconnected (ball (0 : E3) r ∩ {y | y 0 < 0 ∨ y 1 < 0}) := by
    rw [show {y : E3 | y 0 < 0 ∨ y 1 < 0} = {y | y 0 < 0} ∪ {y | y 1 < 0} from rfl,
      inter_union_distrib_left]
    have hw : (-(r / 4)) • EuclideanSpace.single 0 (1 : ℝ) +
        (-(r / 4)) • EuclideanSpace.single 1 (1 : ℝ) ∈ ball (0 : E3) r := by
      rw [mem_ball_zero_iff]
      refine (norm_add_le _ _).trans_lt ?_
      simp [norm_smul, abs_of_pos hr]; linarith
    exact IsPreconnected.union _ ⟨hw, by simp [hr]⟩ ⟨hw, by simp [hr]⟩
      ((convex_ball _ _).inter (convex_neg 0)).isPreconnected
      ((convex_ball _ _).inter (convex_neg 1)).isPreconnected
  have hQ := colour_piece hc ht hR fun y hy hm => hc.union_eq.subset ((hU' y hy).2 (.inr hm))
  -- seen at a point of the first half-plane
  set w : E3 := (r / 2) • EuclideanSpace.single 1 (1 : ℝ) with hw
  have hwt : w ∈ φ.target := by
    rw [ht, mem_ball_zero_iff, hw, norm_smul]; simp [abs_of_pos hr]; linarith
  have hx : φ.symm w ∈ φ.source := φ.map_target hwt
  have hfl := hc.flip_left (φ.symm w) ⟨(hF _ hx).2 (by rw [φ.right_inv hwt]; simp [hw]; positivity),
    fun h' => by
      have := ((hS _ hx).1 h').1
      rw [φ.right_inv hwt] at this
      simp [hw, hr.ne'] at this⟩
  have hpair := colour_pair hc (P := {y | y ∈ φ.source ∧ 0 < φ y 0 ∧ 0 < φ y 1})
    (Q := {y | y ∈ φ.source ∧ (φ y 0 < 0 ∨ φ y 1 < 0)}) (φ.open_source.mem_nhds hx)
    (fun y hy hyX => ((hU' y hy).1 (hc.union_eq ▸ hyX)).imp (fun h => ⟨hy, h⟩) fun h => ⟨hy, h⟩)
    hfl.1 hfl.2 (hP.imp (fun h y hy => h y hy.1 hy.2) fun h y hy => h y hy.1 hy.2)
    (hQ.imp (fun h y hy => h y hy.1 hy.2) fun h y hy => h y hy.1 hy.2)
  refine ⟨φ, hφ, r, hr, hpφ, hsU, h0, ht, image_eq_of_mem_iff hF, image_eq_of_mem_iff hS,
    image_eq_of_mem_iff hL, ?_⟩
  rcases hpair with ⟨hPB, hQC⟩ | ⟨hPC, hQB⟩
  · have hi := fun y hy => colour_iff hc.disjoint (hU' y hy) (fun h => hPB y ⟨hy, h⟩)
      fun h => hQC y ⟨hy, h⟩
    exact .inr ⟨image_eq_of_mem_iff fun y hy => (hi y hy).1,
      image_eq_of_mem_iff fun y hy => (hi y hy).2⟩
  · have hi := fun y hy => colour_iff hc.disjoint.symm ((union_comm B C) ▸ hU' y hy)
      (fun h => hPC y ⟨hy, h⟩) fun h => hQB y ⟨hy, h⟩
    exact .inl ⟨image_eq_of_mem_iff fun y hy => (hi y hy).1,
      image_eq_of_mem_iff fun y hy => (hi y hy).2⟩

/-- The two closed colours are the colours with both surfaces added. -/
theorem IsCrossedPair.closure_colour (h : IsCrossedPair L c F S) (hc : IsColouring F S B C) :
    F ∪ S ⊆ closure B ∩ closure C ∧ closure C = C ∪ (F ∪ S) ∧ closure B = B ∪ (F ∪ S) ∧
      closure B ∪ closure C = univ := by
  have hsub : F ∪ S ⊆ closure B ∩ closure C := by
    intro p hp
    by_cases hpF : p ∈ F
    · by_cases hpS : p ∈ S
      · have hp' : p ∈ L.carrier ∪ c.carrier := h.inter_eq ▸ ⟨hpF, hpS⟩
        have key : ∀ (φ : OpenPartialHomeomorph E3 E3) (r : ℝ) (A : Set E3) (M : Set E3) (v : E3),
            0 < r → p ∈ φ.source → φ p = 0 → φ.target = ball 0 r →
            φ '' (φ.source ∩ A) = φ.target ∩ M → (∀ t : ℝ, 0 < t → t • v ∈ M) →
            p ∈ closure A := by
          intro φ r A M v hr hps h0 ht hA hv
          refine mem_closure_of_chart hps (T := φ.target ∩ M)
            (fun y hy hyT => (mem_iff_of_image_eq hA hy).2 hyT.2)
            (mem_closure_of_segment (v := v) ?_)
          rw [h0]
          have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : E3) + t • v ∈ ball (0 : E3) r :=
            (((by fun_prop : Continuous fun t : ℝ => (0 : E3) + t • v).tendsto' 0 0 (by simp)
              ).eventually (ball_mem_nhds _ hr)).filter_mono nhdsWithin_le_nhds
          filter_upwards [hb, self_mem_nhdsWithin] with t htb ht0
          exact ⟨ht ▸ htb, by rw [zero_add]; exact hv t ht0⟩
        rcases hp' with hpL | hpc
        · obtain ⟨φ, -, r, hr, hps, -, h0, ht, -, -, -, h' | h'⟩ :=
            h.exists_edge_form hc hpL univ_mem
          · exact ⟨key φ r B _ (-EuclideanSpace.single 0 1) hr hps h0 ht h'.2
              fun t ht => by simp [ht], key φ r C _ (EuclideanSpace.single 0 1 +
                EuclideanSpace.single 1 1) hr hps h0 ht h'.1 fun t ht => by simp [ht]⟩
          · exact ⟨key φ r B _ (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) hr hps h0
              ht h'.1 fun t ht => by simp [ht], key φ r C _ (-EuclideanSpace.single 0 1)
                hr hps h0 ht h'.2 fun t ht => by simp [ht]⟩
        · obtain ⟨φ, -, r, hr, hps, -, h0, ht, -, -, -, hC', hB'⟩ :=
            h.exists_crossing_form hc hpc univ_mem
          exact ⟨key φ r B _ (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1) hr hps h0
            ht hB' fun t ht => by simp [ht],
            key φ r C _ (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) hr hps h0 ht hC'
              fun t ht => by simp [ht]⟩
      · exact hc.flip_left p ⟨hpF, hpS⟩
    · exact hc.flip_right p ⟨hp.resolve_left hpF, hpF⟩
  have hcl : ∀ {A A' : Set E3}, IsOpen A' → Disjoint A A' → A ∪ A' = (F ∪ S)ᶜ →
      F ∪ S ⊆ closure A → closure A = A ∪ (F ∪ S) := by
    intro A A' hA' hd hu hX
    refine subset_antisymm (fun y hy => ?_) (union_subset subset_closure hX)
    by_contra hy'
    simp only [mem_union, not_or] at hy'
    have hyA' : y ∈ A' :=
      ((hu.symm ▸ fun h' => h'.elim hy'.2.1 hy'.2.2 : y ∈ A ∪ A')).resolve_left hy'.1
    obtain ⟨z, hz', hz⟩ := mem_closure_iff.1 hy A' hA' hyA'
    exact disjoint_left.1 hd hz hz'
  have hC := hcl hc.isOpen_left hc.disjoint.symm ((union_comm C B).trans hc.union_eq)
    fun y hy => (hsub hy).2
  have hB := hcl hc.isOpen_right hc.disjoint hc.union_eq fun y hy => (hsub hy).1
  refine ⟨hsub, hC, hB, eq_univ_of_forall fun y => ?_⟩
  by_cases hy : y ∈ F ∪ S
  · exact .inl (hsub hy).1
  · have hy' : y ∈ B ∪ C := hc.union_eq.symm ▸ hy
    exact hy'.imp (fun h => subset_closure h) fun h => subset_closure h

end Knot.GordonLitherland
