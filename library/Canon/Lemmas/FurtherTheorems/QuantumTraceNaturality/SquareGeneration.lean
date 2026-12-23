/-
Simple arcs generate the stated SLn skein algebra of a square and of loose triangles.
-/
import Canon.Lemmas.FurtherTheorems.QuantumTraceNaturality.PolygonCut
import Canon.Lemmas.FurtherTheorems.QuantumTraceNaturality.SquareEdge
import Canon.Lemmas.FurtherTheorems.QuantumTraceNaturality.StripStraighten
import Canon.Lemmas.QuantumTrace.Flip.SquarePart
import Canon.Lemmas.QuantumTrace.NotchedStrip.SquareTransfer

/-!
# The skein algebra of a square and of loose triangles

If an ideal triangulation has only the two sides of one diagonal on one edge, the surface consists
of the square of this diagonal and of triangles.  The square is a strip without two points of its
right edge, and so two simple arcs from its first side to one other side, with the same states, have
one class, and these arcs and the corner arcs of the other triangles generate the stated `SLₙ` skein
algebra of the surface.

## Main results

* `FurtherTheorems.QuantumTraceNaturality.exists_squareChart`: the square as a strip.
* `FurtherTheorems.QuantumTraceNaturality.mk_eq_of_isSimpleArc_square`: arcs with the same ends.
* `FurtherTheorems.QuantumTraceNaturality.adjoin_squareArcs_eq_top`: the generators.
-/

open scoped Manifold ContDiff
open Set Function Surface Surface.IdealTriangulation TopologicalSpace

universe u

noncomputable section

namespace FurtherTheorems.QuantumTraceNaturality

open Skein Skein.NotchedStrip FurtherTheory.CornerGeneration

/-- The part of the right edge of the strip that is the side `i ≠ 0` of the square. -/
def squareInterval : Fin 4 → Set ℝ :=
  ![∅, Iio (7 / 30), Ioo (7 / 30) (1 / 2), Ioi (1 / 2)]

/-- The intervals are convex. -/
theorem convex_squareInterval (i : Fin 4) : Convex ℝ (squareInterval i) := by
  fin_cases i
  exacts [convex_empty, convex_Iio _, convex_Ioo _ _, convex_Ioi _]

/-- The intervals contain no missing point. -/
theorem disjoint_squareInterval (i : Fin 4) :
    Disjoint (squareInterval i) (squareNotches : Set ℝ) := by
  refine disjoint_left.2 fun y hy hN => ?_
  rcases (mem_squareNotches_iff y).1 hN with rfl | rfl <;> fin_cases i
  · exact hy
  · exact lt_irrefl (7 / 30 : ℝ) hy
  · exact lt_irrefl _ hy.1
  · exact absurd hy (by norm_num [squareInterval])
  · exact hy
  · exact absurd hy (by norm_num [squareInterval])
  · exact lt_irrefl _ hy.2
  · exact lt_irrefl (1 / 2 : ℝ) hy

/-- The intervals cover the right edge. -/
theorem exists_mem_squareInterval {y : ℝ} (hy : y ∉ squareNotches) :
    ∃ i : Fin 4, i ≠ 0 ∧ y ∈ squareInterval i := by
  rw [mem_squareNotches_iff, not_or] at hy
  rcases lt_or_gt_of_ne hy.1 with h | h
  · exact ⟨1, by decide, h⟩
  rcases lt_or_gt_of_ne hy.2 with h' | h'
  · exact ⟨2, by decide, h, h'⟩
  · exact ⟨3, by decide, h'⟩

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*}
  {lam : IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- **The square as a strip.**  If only the two sides of a diagonal are glued, the union of its two
faces is open and closed and is the strip without two points of its right edge; the left edge is the
side `0` of the square and the three parts of the right edge are the other sides. -/
theorem exists_squareChart (h : lam.IsSmooth (𝓡∂ 2) o) (hf : f₁ ≠ f₂)
    (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
      (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁))) :
    ∃ (U : Opens S) (ret : S → U) (Φ : surface squareNotches ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U),
      (U : Set S) = lam.faceSet f₁ ∪ lam.faceSet f₂ ∧ IsClopen (U : Set S) ∧
      IsSummand (o.restrictOpens U) o (Subtype.val : U → S) ret ∧
      (orientation squareNotches).Preserves (o.restrictOpens U) Φ ∧
      (∀ z, (Φ z : S) ∈ lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ 0) ↔
        ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0) ∧
      ∀ i ≠ 0, ∀ z, (Φ z : S) ∈ lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ i) ↔
        ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧ (z : Icc (0 : ℝ) 1 × ℝ).2 ∈ squareInterval i := by
  obtain ⟨U, ret, lamQ, g₁, g₂, hUeq, hU, hsum, hres, hsm, hg₁, hg₂, hne, hF, hdU, hbU⟩ :=
    h.exists_isSummand_square hf hd hbase
  obtain ⟨Φ, hΦ, h0, h1, h2, h3⟩ := exists_diffeomorph_of_isSquareTable hsm
    ⟨hne, hF, hdU, hbU, lamQ.side_surjective⟩
  have hs₁ : ∀ k, (lamQ.side g₁ k).1 = lam.side f₁ k := fun k => by
    rw [← hres.side_eq g₁ k, hg₁]
  have hs₂ : ∀ k, (lamQ.side g₂ k).1 = lam.side f₂ k := fun k => by
    rw [← hres.side_eq g₂ k, hg₂]
  have e0 : ∀ z : surface squareNotches, ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 →
      (Φ.symm z : S) ∈ lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ 0) := fun z hz => by
    have := (hres.mem_edgeSet_iff _ _).1 (h0 z hz)
    rwa [hs₁] at this
  have e1 : ∀ i ≠ 0, ∀ z : surface squareNotches, ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 →
      (z : Icc (0 : ℝ) 1 × ℝ).2 ∈ squareInterval i →
      (Φ.symm z : S) ∈ lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ i) := by
    intro i hi z hz hy
    fin_cases i
    · exact absurd rfl hi
    · have := (hres.mem_edgeSet_iff _ _).1 (h1 z hz hy)
      rwa [hs₁] at this
    · have := (hres.mem_edgeSet_iff _ _).1 (h2 z hz hy.1 hy.2)
      rwa [hs₂] at this
    · have := (hres.mem_edgeSet_iff _ _).1 (h3 z hz hy)
      rwa [hs₂] at this
  -- a point of a side of the square lies on the boundary of the strip
  have hbd : ∀ (i : Fin 4) (z : surface squareNotches),
      (Φ.symm z : S) ∈ lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ i) →
      ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∨ ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := by
    intro i z hz
    have hb : (Φ.symm z : S) ∈ (𝓡∂ 2).boundary S :=
      edgeSet_subset_boundary (isBoundaryEdge_squareEdge hf hbase i) hz
    have hb' : Φ.symm z ∈ (𝓡∂ 2).boundary U := (hsum.mem_boundary_iff).1 hb
    rw [← Φ.symm.image_boundary (by simp)] at hb'
    obtain ⟨z', hz', he⟩ := hb'
    obtain rfl := Φ.symm.injective he
    exact (mem_boundary_iff _).1 hz'
  have hdisj : ∀ {i j : Fin 4} {x : S}, x ∈ lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ i) →
      x ∈ lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ j) → i = j := fun {i j x} hi hj =>
    squareEdge_injective hf hbase (by_contra fun hne =>
      disjoint_left.1 (lam.edgeSet_disjoint hne) hi hj)
  refine ⟨U, ret, Φ.symm, hUeq, hU, hsum, hΦ.diffeomorph_symm, fun z => ⟨fun hz => ?_, e0 z⟩,
    fun i hi z => ⟨fun hz => ?_, fun hz => e1 i hi z hz.1 hz.2⟩⟩
  · refine (hbd 0 z hz).resolve_right fun hz1 => ?_
    obtain ⟨j, hj, hy⟩ := exists_mem_squareInterval ((mem_surface_iff _).1 z.2 hz1)
    exact hj (hdisj hz (e1 j hj z hz1 hy)).symm
  · rcases hbd i z hz with hz0 | hz1
    · exact absurd (hdisj hz (e0 z hz0)) hi
    · obtain ⟨j, hj, hy⟩ := exists_mem_squareInterval ((mem_surface_iff _).1 z.2 hz1)
      obtain rfl := hdisj hz (e1 j hj z hz1 hy)
      exact ⟨hz1, hy⟩

variable {n : ℕ} {R : Type*} [CommRing R]

/-- **Simple arcs from the first side of a square to one other side**, or back, with the same states
have one class. -/
theorem mk_eq_of_isSimpleArc_square (h : lam.IsSmooth (𝓡∂ 2) o) (hf : f₁ ≠ f₂)
    (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
      (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁)))
    {j : Fin 4} (hj : j ≠ 0) {W W' : FramedWeb (𝓡∂ 2) S n} {s t : Fin n}
    (hW : (W.IsSimpleArc (lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ 0))
        (lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ j)) s t ∧
      W'.IsSimpleArc (lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ 0))
        (lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ j)) s t) ∨
      (W.IsSimpleArc (lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ j))
        (lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ 0)) s t ∧
      W'.IsSimpleArc (lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ j))
        (lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ 0)) s t)) (v : Rˣ) :
    StatedSLnSkein.mk o R v W = StatedSLnSkein.mk o R v W' := by
  obtain ⟨U, ret, Φ, hUeq, -, hsum, -, h0, h1⟩ := exists_squareChart h hf hd hbase
  have hsub : ∀ i, lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ i) ⊆ U := fun i => by
    obtain ⟨f, k, he, -, -, hfi, -⟩ :=
      exists_squareEdge_eq (lam := lam) (k₁ := k₁) (k₂ := k₂) hf i
    rw [he, hUeq]
    refine (lam.edgeSet_side_subset_faceSet f k).trans ?_
    rw [hfi]
    split_ifs
    exacts [subset_union_left, subset_union_right]
  have hstrip := isStrip_of_diffeomorph Φ
  have hA : lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ 0) = (Subtype.val : U → S) ''
      {z | ((Φ.symm z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0} := by
    refine Subset.antisymm (fun x hx => ⟨⟨x, hsub 0 hx⟩, (h0 _).1 ?_, rfl⟩) ?_
    · rwa [Φ.apply_symm_apply]
    · rintro _ ⟨z, hz, rfl⟩
      simpa using (h0 _).2 hz
  have hB : lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ j) = (Subtype.val : U → S) ''
      {z | ((Φ.symm z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧
        (Φ.symm z : Icc (0 : ℝ) 1 × ℝ).2 ∈ squareInterval j} := by
    refine Subset.antisymm (fun x hx => ⟨⟨x, hsub j hx⟩, (h1 j hj _).1 ?_, rfl⟩) ?_
    · rwa [Φ.apply_symm_apply]
    · rintro _ ⟨z, hz, rfl⟩
      simpa using (h1 j hj _).2 hz
  obtain ⟨κ, hκ⟩ := exists_algHom_pushWeb (R := R) (n := n) (v := v)
    (isPushMap_of_isSummand hsum) hsum.contMDiff hsum.preserves
  have key : ∀ V V' : FramedWeb (𝓡∂ 2) S n, (∀ z ∈ V.carrier, z.1 ∈ range (Subtype.val : U → S)) →
      (∀ z ∈ V'.carrier, z.1 ∈ range (Subtype.val : U → S)) →
      (hsum.webPart V).Isotopic (hsum.webPart V') →
      StatedSLnSkein.mk o R v V = StatedSLnSkein.mk o R v V' := fun V V' hV hV' he => by
    rw [← pushWeb_webPart hsum V hV, ← pushWeb_webPart hsum V' hV', ← hκ, ← hκ,
      StatedSLnSkein.mk_eq_of_isotopic he]
  rw [hA, hB] at hW
  rcases hW with ⟨hW, hW'⟩ | ⟨hW, hW'⟩
  all_goals
    obtain ⟨hp, hc⟩ := SLnTriangle.isSimpleArc_webPart
      (χ := fun _ : Unit => (Subtype.val : U → S)) (f := ()) hsum hW
    obtain ⟨hp', hc'⟩ := SLnTriangle.isSimpleArc_webPart
      (χ := fun _ : Unit => (Subtype.val : U → S)) (f := ()) hsum hW'
    refine key W W' (fun z hz => (hc hz).1) (fun z hz => (hc' hz).1) ?_
  · exact isotopic_of_isSimpleArc hstrip squareNotches.isClosed (convex_squareInterval j)
      (disjoint_squareInterval j) hp hp'
  · exact isotopic_of_isSimpleArc_back hstrip squareNotches.isClosed (convex_squareInterval j)
      (disjoint_squareInterval j) hp hp'

/-- A surface with half-plane charts that is diffeomorphic to the strip without two points. -/
theorem exists_diffeomorph_squareNotches : ∃ (Q : Type) (_ : TopologicalSpace Q)
    (_ : ChartedSpace (EuclideanHalfSpace 2) Q) (_ : IsManifold (𝓡∂ 2) ∞ Q)
    (oQ : Manifold.Orientation (𝓡∂ 2) Q)
    (Ψ : surface squareNotches ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ Q),
    (orientation squareNotches).Preserves oQ Ψ ∧ IsPuncturedBordered oQ := by
  let e : idealTriangle ≃ₜ ModelTriangle.{0} :=
    (IdealTriangulation.isHomeomorph_faceMap_unit ModelTriangle.triangulation).homeomorph
      (ModelTriangle.triangulation.faceMap ())
  obtain ⟨Φ, hΦ, -⟩ :=
    exists_diffeomorph_splitDomain ModelTriangle.isSmooth_triangulation.{0} e fun _ => rfl
  refine ⟨splitDomain e, inferInstance, inferInstance, inferInstance, _, Φ.symm,
    hΦ.diffeomorph_symm, ModelTriangle.isSmooth_triangulation.isPuncturedBordered.restrictOpens
      (finite_singleton (e ⟨splitPoint, splitPoint_mem_idealTriangle⟩)) _ ?_⟩
  ext d
  refine not_congr ?_
  rw [mem_singleton_iff, ← e.symm_apply_eq, Subtype.ext_iff]

/-- A summand, seen through a diffeomorphism. -/
theorem isSummand_comp_diffeomorph {Q T : Type*} [TopologicalSpace Q]
    [ChartedSpace (EuclideanHalfSpace 2) Q] [IsManifold (𝓡∂ 2) ∞ Q] [TopologicalSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] [IsManifold (𝓡∂ 2) ∞ T]
    {oQ : Manifold.Orientation (𝓡∂ 2) Q} {oT : Manifold.Orientation (𝓡∂ 2) T} {j : T → S}
    {r : S → T} (h : IsSummand oT o j r) (Θ : Q ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) (hΘ : oQ.Preserves oT Θ) :
    IsSummand oQ o (j ∘ Θ) (Θ.symm ∘ r) where
  contMDiff := h.contMDiff.comp Θ.contMDiff
  contMDiff_retraction := Θ.symm.contMDiff.comp h.contMDiff_retraction
  leftInverse x := by simp [h.leftInverse]
  isClopen_range := by
    rw [(show Surjective Θ from Θ.surjective).range_comp]
    exact h.isClopen_range
  preserves x := (h.preserves _).comp (hΘ x) (h.contMDiff.mdifferentiableAt (by simp))
    (Θ.contMDiff.mdifferentiableAt (by simp))
  boundary x hx := h.boundary _ (Θ.image_boundary (by simp) ▸ mem_image_of_mem Θ hx)

/-- **The generators of the skein algebra of a square and loose triangles**: simple arcs between the
first side of the square and another one, and corner arcs of the other triangles. -/
theorem adjoin_squareArcs_eq_top (hn : 2 ≤ n) (w : Rˣ) (h : lam.IsSmooth (𝓡∂ 2) o) (hf : f₁ ≠ f₂)
    (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
      (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁))) :
    Algebra.adjoin R {x : StatedSLnSkein n o R (w ^ n) |
      ∃ (W : FramedWeb (𝓡∂ 2) S n) (s t : Fin n), x = StatedSLnSkein.mk o R (w ^ n) W ∧
        ((∃ j : Fin 4, j ≠ 0 ∧
          (W.IsSimpleArc (lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ 0))
            (lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ j)) s t ∨
          W.IsSimpleArc (lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ j))
            (lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ 0)) s t)) ∨
        ∃ f x y, f ≠ f₁ ∧ f ≠ f₂ ∧ x ≠ y ∧
          W.IsSimpleArc (lam.edgeSet (lam.side f x)) (lam.edgeSet (lam.side f y)) s t)} = ⊤ := by
  set G : Set (StatedSLnSkein n o R (w ^ n)) := _
  set A := Algebra.adjoin R G
  obtain ⟨U, ret, Φ, hUeq, hU, hsum, hΦ, h0, h1⟩ := exists_squareChart h hf hd hbase
  obtain ⟨Q, _, _, _, oQ, Ψ, hΨ, hQ⟩ := exists_diffeomorph_squareNotches
  have hmono : ∀ {W : FramedWeb (𝓡∂ 2) S n} {B B' C C' : Set S} {s t : Fin n},
      W.IsSimpleArc B C s t → B ⊆ B' → C ⊆ C' → W.IsSimpleArc B' C' s t :=
    fun ⟨γ, hp, hf, hv, hs, h0, h1, h2⟩ hB hC => ⟨γ, hp, hf, hv, hs, hB h0, hC h1, h2⟩
  -- webs over the square
  have hin : ∀ W : FramedWeb (𝓡∂ 2) S n, (∀ z ∈ W.carrier, z.1 ∈ U) →
      StatedSLnSkein.mk o R (w ^ n) W ∈ A := by
    intro W hW
    have hs := isSummand_comp_diffeomorph hsum (Ψ.symm.trans Φ)
      (hΨ.diffeomorph_symm.diffeomorph_trans hΦ)
    obtain ⟨κ, hκ⟩ := exists_algHom_pushWeb (R := R) (n := n) (v := w ^ n)
      (isPushMap_of_isSummand hs) hs.contMDiff hs.preserves
    have hle : (Algebra.adjoin R (stripArcs n oQ (w ^ n) (squareNotches : Set ℝ)
        (notchedPoint Ψ))).map κ ≤ A := by
      rw [AlgHom.map_adjoin]
      refine Algebra.adjoin_mono ?_
      rintro _ ⟨_, ⟨y, s, t, V, hy, hV, rfl⟩, rfl⟩
      obtain ⟨i, hi, hyi⟩ := exists_mem_squareInterval hy
      have hP : ∀ x ∈ Icc (0 : ℝ) 1, ∃ z : surface squareNotches,
          (Subtype.val ∘ (Ψ.symm.trans Φ)) (notchedPoint Ψ (x, y)) = (Φ z : S) ∧
          ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = x ∧ (z : Icc (0 : ℝ) 1 × ℝ).2 = y := fun x hx => by
        have hm : (projIcc 0 1 zero_le_one x, y) ∈ surface squareNotches :=
          (mem_surface_iff _).2 fun _ => hy
        refine ⟨toSurface squareNotches (projIcc 0 1 zero_le_one x, y), ?_, ?_, ?_⟩
        · simp [notchedPoint]
        · rw [coe_toSurface hm, projIcc_of_mem _ hx]
        · rw [coe_toSurface hm]
      obtain ⟨z₀, e₀, hx₀, -⟩ := hP 0 (left_mem_Icc.2 zero_le_one)
      obtain ⟨z₁, e₁, hx₁, hy₁⟩ := hP 1 (right_mem_Icc.2 zero_le_one)
      have m₀ : Subtype.val ∘ (Ψ.symm.trans Φ) '' {notchedPoint Ψ (0, y)} ⊆
          lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ 0) := by
        rw [image_singleton, singleton_subset_iff, e₀]
        exact (h0 z₀).2 hx₀
      have m₁ : Subtype.val ∘ (Ψ.symm.trans Φ) '' {notchedPoint Ψ (1, y)} ⊆
          lam.edgeSet (squareEdge lam f₁ f₂ k₁ k₂ i) := by
        rw [image_singleton, singleton_subset_iff, e₁]
        exact (h1 i hi z₁).2 ⟨hx₁, hy₁ ▸ hyi⟩
      exact ⟨_, s, t, hκ V, .inl ⟨i, hi, hV.imp
        (fun hV => hmono (isSimpleArc_pushWeb hs hV) m₀ m₁)
        fun hV => hmono (isSimpleArc_pushWeb hs hV) m₁ m₀⟩⟩
    rw [← pushWeb_webPart hs W fun z hz => ?_, ← hκ]
    · exact hle ⟨_, adjoin_stripArcs_eq_top_of_diffeomorph hn w Ψ hΨ hQ ▸
        Algebra.mem_top, rfl⟩
    · exact ⟨(Ψ.symm.trans Φ).symm ⟨z.1, hW z hz⟩, by simp⟩
  -- webs over the other triangles
  have hout : ∀ W : FramedWeb (𝓡∂ 2) S n, (∀ z ∈ W.carrier, z.1 ∉ U) →
      StatedSLnSkein.mk o R (w ^ n) W ∈ A := by
    intro W hW
    rcases W.carrier.eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
    · exact hin W fun z hz => absurd hz (he ▸ notMem_empty z)
    let V : Opens S := ⟨(U : Set S)ᶜ, hU.compl.isOpen⟩
    have hV : IsClopen (V : Set S) := hU.compl
    have hs := IsSummand.of_isClopen (o := o) hV ⟨z₀.1, hW z₀ hz₀⟩
    have hres := lam.isRestriction_restrictClopen hV
    have hface : ∀ f : {f : F // lam.faceSet f ⊆ V}, f.1 ≠ f₁ ∧ f.1 ≠ f₂ := fun f => by
      obtain ⟨x, hx⟩ := lam.faceSet_nonempty f.1
      have hxU : x ∉ lam.faceSet f₁ ∪ lam.faceSet f₂ := hUeq ▸ f.2 hx
      exact ⟨fun e => hxU (.inl (e ▸ hx)), fun e => hxU (.inr (e ▸ hx))⟩
    have := lam.finite_faces
    obtain ⟨κ, hκ⟩ := exists_algHom_pushWeb (R := R) (n := n) (v := w ^ n)
      (isPushMap_of_isSummand hs) hs.contMDiff hs.preserves
    have hle : (Algebra.adjoin R (cornerArcs n (o.restrictOpens V) (w ^ n)
        (lam.restrictClopen hV))).map κ ≤ A := by
      rw [AlgHom.map_adjoin]
      refine Algebra.adjoin_mono ?_
      rintro _ ⟨_, ⟨f, x, y, s, t, W', hxy, hW', rfl⟩, rfl⟩
      have he := fun k => (hres.image_edgeSet ((lam.restrictClopen hV).side f k)).trans
        (congrArg lam.edgeSet (hres.side_eq f k).symm)
      exact ⟨_, s, t, hκ W', .inr ⟨f.1, x, y, (hface f).1, (hface f).2, hxy,
        hmono (isSimpleArc_pushWeb hs hW') (he x).subset (he y).subset⟩⟩
    rw [← pushWeb_webPart hs W fun z hz => ⟨⟨z.1, hW z hz⟩, rfl⟩, ← hκ]
    refine hle ⟨_, adjoin_cornerArcs_eq_top hn w (h.of_isRestriction hres) (fun p q hpq => ?_) ▸
      Algebra.mem_top, rfl⟩
    rcases hbase (p.1.1, p.2) (q.1.1, q.2) (congrArg Subtype.val hpq) with e | ⟨e, -⟩ | ⟨e, -⟩
    · exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg Prod.snd e :)
    · exact absurd (congrArg Prod.fst e) (hface p.1).1
    · exact absurd (congrArg Prod.fst e) (hface p.1).2
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x ∈ Submodule.span R (range (StatedSLnSkein.mk (n := n) o R (w ^ n))) :=
    StatedSLnSkein.span_range_mk (n := n) (o := o) (w ^ n) ▸ Submodule.mem_top
  refine (Submodule.span_le (p := Subalgebra.toSubmodule A)).2 ?_ hx
  rintro _ ⟨W, rfl⟩
  obtain ⟨W₁, W₂, he, hW₁, hW₂⟩ := exists_mk_eq_mul_of_isClopen o (w ^ n) hU W
  rw [he]
  exact A.mul_mem (hin W₁ hW₁) (hout W₂ fun z hz => (hW₂ z hz).1)

end FurtherTheorems.QuantumTraceNaturality
