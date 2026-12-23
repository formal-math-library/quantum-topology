/-
The developing map of a positive framed local system of rank two.
-/
import Canon.Lemmas.FockGoncharov.Transition.ConvexPolygon
import Canon.Lemmas.FockGoncharov.Transition.Cusp
import Canon.Lemmas.Surface.IdealRealization.ClosedFaces

/-!
# The developing map

The flags at the corners of a triangle, seen from a point over it, place the point in the disc by
its barycentric coordinates.  The place does not depend on the triangle, varies continuously and
tends to the point of the flag at a corner of any triangulation.  For convex polygons it
determines the point over the surface.

## Main definitions and statements

* `FockGoncharov.developPoint`: the place of a point over the surface.
* `FockGoncharov.developPoint_inj`: it determines the point.
* `FockGoncharov.exists_develop_path`: the place along a triangle of a second triangulation.
-/

open Surface Filter Topology
open scoped MatrixGroups

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-- A point has a neighbourhood in which every path from it has the class of a segment of a face
that ends at any given preimage of its end, the segment being short. -/
theorem exists_segment_nhd [Finite F] (z : S) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 z, ∀ (z' : S) (γ : Path z z'), (∀ t, γ t ∈ V) → ∀ (g : F) (y : idealTriangle)
      (hy : z' = T.faceMap g y), ∃ (y₀ : idealTriangle) (hy₀ : z = T.faceMap g y₀),
        dist y₀ y < ε ∧ Path.Homotopic.Quotient.mk γ = T.pathIn g y₀ y hy₀ hy := by
  obtain ⟨e, he, hze⟩ : ∃ e : OpenPartialHomeomorph S (EuclideanHalfSpace 2),
      Convex ℝ (Subtype.val '' e.target) ∧ z ∈ e.source := by
    obtain ⟨c, hc, hzc⟩ := IdealRealization.exists_chart T.sideLeTwo (T.toHomeomorph.symm z)
    refine ⟨T.toHomeomorph.symm.toOpenPartialHomeomorph.trans c, ?_, by simpa using hzc⟩
    rcases hc with ⟨f, rfl⟩ | ⟨f, k, rfl⟩
    · simpa using convex_faceChart_target (T := T) f
    · simpa using convex_edgeChart_target (T := T) f k
  have hball : ∀ (g : F) (y₀ : idealTriangle), T.faceMap g y₀ = z →
      ∃ δ > 0, δ ≤ ε ∧ ∀ y, dist y y₀ < δ → T.faceMap g y ∈ e.source := fun g y₀ h => by
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1
      (e.open_source.preimage (T.continuous_faceMap g)) y₀ (by simpa [h] using hze)
    exact ⟨min δ ε, lt_min hδ hε, min_le_right _ _, fun y hy =>
      hsub (Metric.mem_ball.2 (hy.trans_le (min_le_left _ _)))⟩
  choose δ hδ hδε hδs using hball
  let W : F → Set idealTriangle := fun g =>
    {y | ∃ (y₀ : idealTriangle) (h : T.faceMap g y₀ = z), dist y y₀ < δ g y₀ h}
  have hW : ∀ g, IsOpen (W g) := fun g => by
    have : W g = ⋃ y₀, ⋃ h : T.faceMap g y₀ = z, Metric.ball y₀ (δ g y₀ h) := by
      ext y
      simp [W]
    rw [this]
    exact isOpen_iUnion fun y₀ => isOpen_iUnion fun h => Metric.isOpen_ball
  have hV : e.source ∩ ⋂ g, (T.faceMap g '' (W g)ᶜ)ᶜ ∈ 𝓝 z := by
    refine inter_mem (e.open_source.mem_nhds hze) (iInter_mem.2 fun g => ?_)
    refine (T.isClosedMap_faceMap g _ (hW g).isClosed_compl).isOpen_compl.mem_nhds ?_
    rintro ⟨y, hy, h⟩
    exact hy ⟨y, h, by simpa using hδ g y h⟩
  refine ⟨_, hV, fun z' γ hγ g y hy => ?_⟩
  have hyW : y ∈ W g := by
    by_contra h
    have := Set.mem_iInter.1 (hγ 1).2 g
    rw [γ.target] at this
    exact this ⟨y, h, hy.symm⟩
  obtain ⟨y₀, h₀, hd⟩ := hyW
  refine ⟨y₀, h₀.symm, by rw [dist_comm]; exact hd.trans_le (hδε g y₀ h₀), ?_⟩
  refine Path.Homotopic.Quotient.eq.2 (homotopic_of_mem_source e he γ _ (fun t => (hγ t).1)
    fun t => ?_)
  refine hδs g y₀ h₀ _ (lt_of_le_of_lt ?_ hd)
  simp only [Subtype.dist_eq, trianglePath, Path.coe_mk', ContinuousMap.coe_mk, dist_eq_norm]
  rw [show (1 - (t : ℝ)) • (y₀ : Fin 3 → ℝ) + (t : ℝ) • (y : Fin 3 → ℝ) - (y₀ : Fin 3 → ℝ) =
    (t : ℝ) • ((y : Fin 3 → ℝ) - (y₀ : Fin 3 → ℝ)) by module, norm_smul,
    Real.norm_of_nonneg t.2.1]
  exact mul_le_of_le_one_left (norm_nonneg _) t.2.2

end Surface.IdealTriangulation

namespace FockGoncharov

universe u v

section

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}
  {L : FramedLocalSystem K m P} {G : F → Fin 3 → Flag K m}

/-- A flag at a corner does not change with the name of the point. -/
theorem coverFlag_cast {z₀ : ↥((P : Set M)ᶜ)} {f : F} {x : idealTriangle} {z : ↥((P : Set M)ᶜ)}
    (h : T.faceMap f x = z) (c : Path.Homotopic.Quotient z₀ z) (i : Fin 3) :
    coverFlag L G f x (c.cast rfl h) i = (classTransport L.localSystem c)⁻¹ •
      classTransport L.localSystem (T.faceClass f triangleCentre x) • G f i := by
  rw [coverFlag, classTransport_cast]

variable [T2Space M] (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i))
include hG

/-- The flags at the two ends of an edge seen from a point of it in the two triangles. -/
theorem coverFlag_glue {z₀ z : ↥((P : Set M)ᶜ)} {f g : F} {k l : Fin 3}
    (hm : T.IsMate (f, k) (g, l)) {x y : idealTriangle} (hx : (x : Fin 3 → ℝ) (k + 2) = 0)
    (hy : (y : Fin 3 → ℝ) (l + 2) = 0) (h : T.faceMap f x = z) (h' : T.faceMap g y = z)
    (c : Path.Homotopic.Quotient z₀ z) :
    coverFlag L G f x (c.cast rfl h) k = coverFlag L G g y (c.cast rfl h') (l + 1) ∧
      coverFlag L G f x (c.cast rfl h) (k + 1) = coverFlag L G g y (c.cast rfl h') l := by
  have htr : classTransport L.localSystem (T.faceClass f x (triangleMid k)) =
      classTransport L.localSystem (T.faceClass g y (triangleMid l)) := by
    have h1 := congrArg (classTransport L.localSystem) (T.pathIn_mate hm hx hy
      (p := T.faceMap f x) (q := T.sideMid (f, k)) rfl (h.trans h'.symm) rfl
      (T.sideMid_eq hm.1 hm.2))
    exact ((classTransport_pathIn _ _ _).symm.trans h1).trans (classTransport_pathIn _ _ _)
  have key : ∀ (f : F) (x : idealTriangle) (k i : Fin 3) (h : T.faceMap f x = z),
      coverFlag L G f x (c.cast rfl h) i = (classTransport L.localSystem c)⁻¹ •
        (classTransport L.localSystem (T.faceClass f x (triangleMid k)))⁻¹ •
          classTransport L.localSystem (T.faceClass f triangleCentre (triangleMid k)) • G f i := by
    intro f x k i h
    rw [coverFlag_cast, ← T.faceClass_trans f triangleCentre x (triangleMid k),
      classTransport_trans, mul_smul, inv_smul_smul]
  refine ⟨?_, ?_⟩
  · rw [key f x k k h, key g y l (l + 1) h', htr]
    congr 2
    have hA := isCornerFlag_side hG (f, k) 0
    have hB := isCornerFlag_side hG (g, l) 1
    simp only [add_zero] at hA
    exact hA.eq_of_isMate hm hB
  · rw [key f x k (k + 1) h, key g y l l h', htr]
    congr 2
    have hA := isCornerFlag_side hG (f, k) 1
    have hB := isCornerFlag_side hG (g, l) 0
    simp only [add_zero] at hB
    exact (hB.eq_of_isMate hm.symm hA).symm

end

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {F E : Type}
  {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {L : FramedLocalSystem ℝ 2 P}
  {G : F → Fin 3 → Flag ℝ 2}

variable (L G) in
/-- The place in the disc of a point over a point of a triangle. -/
def developPoint {z₀ : ↥((P : Set M)ᶜ)} (f : F) (x : idealTriangle)
    (c : Path.Homotopic.Quotient z₀ (T.faceMap f x)) : ℝ × ℝ :=
  ∑ i, (x : Fin 3 → ℝ) i • flagPoint (coverFlag L G f x c i)

theorem developPoint_congr [T2Space M] (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i))
    {z₀ z : ↥((P : Set M)ᶜ)} {f g : F} {x y : idealTriangle} (h : T.faceMap f x = z)
    (h' : T.faceMap g y = z) (c : Path.Homotopic.Quotient z₀ z) :
    developPoint L G f x (c.cast rfl h) = developPoint L G g y (c.cast rfl h') := by
  rcases T.faceMap_eq_faceMap_iff.1 (h.trans h'.symm) with ⟨rfl, rfl⟩ |
    ⟨k, l, hne, hs, hk, hl, e1, e2⟩
  · rfl
  · obtain ⟨q1, q2⟩ := coverFlag_glue hG ⟨hne, hs⟩ hk hl h h' c
    have key : ∀ (a : Fin 3) (φ : Fin 3 → ℝ × ℝ), ∑ i, φ i = φ a + φ (a + 1) + φ (a + 2) := by
      intro a φ
      rw [Fin.sum_univ_three]
      fin_cases a <;> simp <;> abel
    simp only at hk hl e1 e2
    rw [developPoint, developPoint, key k, key l, hk, hl, e1, e2, q1, q2]
    simp only [zero_smul, add_zero]
    exact add_comm _ _

variable {σ : E → F × Fin 3} {q₀ : F × Fin 3} {mate : F × Fin 3 → F × Fin 3}
  (hmate : ∀ q, T.IsMate q (mate q))

variable (σ q₀ L G) in
/-- The points of the flags at the vertices of a polygon. -/
def vertexPoint (n k : ℕ) : ℝ × ℝ :=
  flagPoint (polyVertex σ hmate (branchFlags (q₀ := q₀) L G) n k)

variable (σ q₀ L G) in
/-- The vertices of every polygon are in convex position. -/
def HasConvexPolygons : Prop :=
  ∀ n, ∃ s : ℝ, ∀ i j k, i < j → j < k → k ≤ 2 ^ (n + 1) → k < i + 2 ^ (n + 1) →
    0 < s * orient (vertexPoint L G σ q₀ hmate n i) (vertexPoint L G σ q₀ hmate n j)
      (vertexPoint L G σ q₀ hmate n k)

variable [T2Space M] (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i))

include hG in
theorem developPoint_eq_nodePoint {n : ℕ} {p : Branch 2 T q₀} {w : Fin 3 → ℕ}
    (hp : PolyNode σ hmate n p w) (y : idealTriangle) :
    developPoint L G p.side.1 y (coverPoint p y).2 =
      nodePoint (vertexPoint L G σ q₀ hmate n) w p y := by
  have key : ∀ (a : Fin 3) (φ : Fin 3 → ℝ × ℝ), ∑ i, φ i = ∑ i, φ (a + i) := fun a φ =>
    (Equiv.sum_comp (Equiv.addLeft a) φ).symm
  simp only [developPoint]
  rw [key p.side.2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← branchFlags_eq_coverFlag, PolyNode.value hmate (isGlued_branchFlags hmate hG) hp]
  rfl

include hG in
/-- A point over the surface as a point of a polygon of any large depth. -/
theorem exists_node_developPoint (f : F) (x : idealTriangle)
    (c : Path.Homotopic.Quotient (T.sideMid q₀) (T.faceMap f x)) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∃ (p : Branch 2 T q₀) (w : Fin 3 → ℕ), PolyNode σ hmate n p w ∧
      coverPoint p x = ⟨T.faceMap f x, c⟩ ∧
      developPoint L G f x c = nodePoint (vertexPoint L G σ q₀ hmate n) w p x := by
  obtain ⟨n₀, p, w, hp, rfl, hpt⟩ := exists_polyNode σ hmate 2 f x c
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨w', hp'⟩ := hp.exists_le hmate hn
  refine ⟨p, w', hp', hpt, ?_⟩
  rw [← developPoint_eq_nodePoint hmate hG hp']
  exact congrArg _ (eq_of_heq (Sigma.mk.inj_iff.1 hpt).2).symm

include hG in
/-- **The developing map determines the point over the surface.** -/
theorem developPoint_inj (hc : HasConvexPolygons L G σ q₀ hmate) {f g : F}
    {x y : idealTriangle} {c : Path.Homotopic.Quotient (T.sideMid q₀) (T.faceMap f x)}
    {d : Path.Homotopic.Quotient (T.sideMid q₀) (T.faceMap g y)}
    (h : developPoint L G f x c = developPoint L G g y d) :
    (⟨T.faceMap f x, c⟩ :
      Σ z : ↥((P : Set M)ᶜ), Path.Homotopic.Quotient (T.sideMid q₀) z) =
        ⟨T.faceMap g y, d⟩ := by
  obtain ⟨n₁, h₁⟩ := exists_node_developPoint (σ := σ) hmate hG f x c
  obtain ⟨n₂, h₂⟩ := exists_node_developPoint (σ := σ) hmate hG g y d
  obtain ⟨p, w, hp, hpt, hd⟩ := h₁ (max n₁ n₂) (le_max_left _ _)
  obtain ⟨p', w', hp', hpt', hd'⟩ := h₂ (max n₁ n₂) (le_max_right _ _)
  obtain ⟨s, hs⟩ := hc (max n₁ n₂)
  rw [← hpt, ← hpt']
  refine PolyNode.coverPoint_eq hmate hs ?_ hp hp' (hd.symm.trans (h.trans hd'))
  rw [vertexPoint, vertexPoint, polyVertex_period hmate (isGlued_branchFlags hmate hG)]

include hG in
theorem sq_add_sq_developPoint_lt (hc : HasConvexPolygons L G σ q₀ hmate) (f : F)
    (x : idealTriangle) (c : Path.Homotopic.Quotient (T.sideMid q₀) (T.faceMap f x)) :
    (developPoint L G f x c).1 ^ 2 + (developPoint L G f x c).2 ^ 2 < 1 := by
  obtain ⟨n, h⟩ := exists_node_developPoint (σ := σ) hmate hG f x c
  obtain ⟨p, w, hp, -, hd⟩ := h n le_rfl
  obtain ⟨s, hs⟩ := hc n
  obtain ⟨h12, h20, hb, h01⟩ := PolyNode.bounds hmate hp
  have hpos := hs _ _ _ h12 h20 (hb 0) h01
  rw [hd]
  refine sq_add_sq_nodePoint_lt (fun i => sq_add_sq_flagPoint _) ?_ p x
  rw [← orient_rotate]
  exact (mul_ne_zero_iff.1 hpos.ne').2

/-! ### The developing map along a triangle of a second triangulation -/

theorem dist_sum_smul_le {x y : idealTriangle} {A : Fin 3 → ℝ × ℝ} (hA : ∀ i, ‖A i‖ ≤ 1) :
    dist (∑ i, (x : Fin 3 → ℝ) i • A i) (∑ i, (y : Fin 3 → ℝ) i • A i) ≤ 3 * dist x y := by
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => dist x y) fun i _ => ?_).trans (by simp)
  rw [← sub_smul, norm_smul, Subtype.dist_eq, dist_eq_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) (hA i) |>.trans
    (norm_le_pi_norm ((x : Fin 3 → ℝ) - (y : Fin 3 → ℝ)) i)

theorem norm_flagPoint_le (H : Flag ℝ 2) : ‖flagPoint H‖ ≤ 1 := by
  have h := sq_add_sq_flagPoint H
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

variable {F' E' : Type} {T' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F' E'}
  {G' : F' → Fin 3 → Flag ℝ 2}

include hG in
/-- **The developing map along a triangle of a second triangulation.**  It is continuous and tends
to the points of the flags at the corners. -/
theorem exists_develop_path [CompactSpace M]
    (hG' : ∀ f i, IsCornerFlag T' L f i triangleCentre (G' f i)) {z₀ : ↥((P : Set M)ᶜ)} {f' : F'}
    {y₀ : idealTriangle} (c : Path.Homotopic.Quotient z₀ (T'.faceMap f' y₀)) :
    ∃ Ψ : idealTriangle → ℝ × ℝ, Continuous Ψ ∧
      (∀ (x' : idealTriangle) (f : F) (x : idealTriangle) (h : T.faceMap f x = T'.faceMap f' x'),
        Ψ x' = developPoint L G f x ((c.trans (T'.faceClass f' y₀ x')).cast rfl h)) ∧
      ∀ i, Tendsto Ψ (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ)))
        (𝓝 (flagPoint (coverFlag L G' f' y₀ c i))) := by
  have := T.finite_faces
  choose fr xr hr using fun x' : idealTriangle => T.exists_faceMap_eq (T'.faceMap f' x')
  let Ψ : idealTriangle → ℝ × ℝ := fun x' =>
    developPoint L G (fr x') (xr x') ((c.trans (T'.faceClass f' y₀ x')).cast rfl (hr x'))
  have hΨ : ∀ (x' : idealTriangle) (f : F) (x : idealTriangle)
      (h : T.faceMap f x = T'.faceMap f' x'),
      Ψ x' = developPoint L G f x ((c.trans (T'.faceClass f' y₀ x')).cast rfl h) :=
    fun x' f x h => developPoint_congr hG (hr x') h _
  refine ⟨Ψ, continuous_iff_continuousAt.2 fun x₁ => ?_, hΨ, fun i => ?_⟩
  · rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨V, hV, hseg⟩ := T.exists_segment_nhd (T'.faceMap f' x₁) (ε := ε / 4) (by linarith)
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1
      ((T'.continuous_faceMap f').continuousAt.preimage_mem_nhds hV)
    filter_upwards [Metric.ball_mem_nhds x₁ hδ] with x' hx'
    have hmem : ∀ t, trianglePath x₁ x' t ∈ Metric.ball x₁ δ := fun t => by
      refine Metric.mem_ball.2 (lt_of_le_of_lt ?_ (Metric.mem_ball.1 hx'))
      simp only [Subtype.dist_eq, trianglePath, Path.coe_mk', ContinuousMap.coe_mk,
        dist_eq_norm]
      rw [show (1 - (t : ℝ)) • (x₁ : Fin 3 → ℝ) + (t : ℝ) • (x' : Fin 3 → ℝ) -
        (x₁ : Fin 3 → ℝ) = (t : ℝ) • ((x' : Fin 3 → ℝ) - (x₁ : Fin 3 → ℝ)) by module,
        norm_smul, Real.norm_of_nonneg t.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
    obtain ⟨y, hy, hd, hcl⟩ := hseg _ ((trianglePath x₁ x').map (T'.faceC f').continuous)
      (fun t => hδV (hmem t)) (fr x') (xr x') (hr x').symm
    · rw [hΨ x₁ (fr x') y hy.symm]
      have key : ∀ i, coverFlag L G (fr x') (xr x')
          ((c.trans (T'.faceClass f' y₀ x')).cast rfl (hr x')) i =
          coverFlag L G (fr x') y ((c.trans (T'.faceClass f' y₀ x₁)).cast rfl hy.symm) i := by
        intro i
        rw [coverFlag_cast, coverFlag_cast, ← T'.faceClass_trans f' y₀ x₁ x',
          ← T.faceClass_trans (fr x') triangleCentre y (xr x'), classTransport_trans,
          classTransport_trans, classTransport_trans, classTransport_trans]
        have e : classTransport L.localSystem (T'.faceClass f' x₁ x') =
            classTransport L.localSystem (T.faceClass (fr x') y (xr x')) :=
          (congrArg (classTransport L.localSystem) hcl).trans (classTransport_pathIn _ _ _)
        rw [e]
        simp only [_root_.mul_inv_rev, mul_smul, inv_smul_smul]
      show dist (developPoint L G (fr x') (xr x') _) _ < ε
      simp only [developPoint, key]
      refine lt_of_le_of_lt (dist_sum_smul_le fun i => norm_flagPoint_le _) ?_
      rw [dist_comm]
      linarith
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨p, hp, hev⟩ := isCornerFlag_iff.1 (hG' f' i)
    choose P₁ hP₁ hev₁ using fun f i => isCornerFlag_iff.1 (hG f i)
    have hlim : Tendsto (T'.faceMap f') (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ)))
        (comap Subtype.val (𝓝 (p : M))) := tendsto_comap_iff.2 hp
    have hnear : ∀ j : Fin 3, {x : idealTriangle | 1 - ε / 4 < (x : Fin 3 → ℝ) j} ∈
        comap Subtype.val (𝓝 (Pi.single j 1 : Fin 3 → ℝ)) := fun j =>
      preimage_mem_comap ((continuous_apply j).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (by simp; linarith)))
    filter_upwards [hev, hlim.eventually (eventually_exists_corner T p
      (s := fun f j => {x | _ ∧ _}) fun f j => inter_mem (hev₁ f j) (hnear j))]
      with x' h1 ⟨f, j, x, ⟨e1, e2⟩, hx, hfj⟩
    have := neBot_corner j
    rw [show P₁ f j = p from Subtype.ext (tendsto_nhds_unique (hP₁ f j) hfj)] at e1
    rw [hΨ x' f x hx]
    have hflag : coverFlag L G f x ((c.trans (T'.faceClass f' y₀ x')).cast rfl hx) j =
        coverFlag L G' f' y₀ c i := by
      rw [coverFlag_corner _ e1, ← coverFlag_move f' y₀ x' c i, coverFlag_corner _ h1,
        classTransport_cast]
      exact congrArg _ (congrArg (L.flag p) hx)
    rw [← hflag, developPoint]
    generalize hA : (fun l => flagPoint (coverFlag L G f x
      ((c.trans (T'.faceClass f' y₀ x')).cast rfl hx) l)) = A
    have hn : ∀ l, ‖A l‖ ≤ 1 := fun l => hA ▸ norm_flagPoint_le _
    simp only [funext_iff] at hA
    simp only [hA, dist_eq_norm]
    have hs := idealTriangle_sum x.2 j
    have h0 := idealTriangle_nonneg x.2
    have key : ∑ l, (x : Fin 3 → ℝ) l • A l - A j =
        (x : Fin 3 → ℝ) (j + 1) • (A (j + 1) - A j) +
          (x : Fin 3 → ℝ) (j + 2) • (A (j + 2) - A j) := by
      rw [← Equiv.sum_comp (Equiv.addLeft j), Fin.sum_univ_three]
      simp only [Equiv.coe_addLeft, add_zero]
      rw [show (x : Fin 3 → ℝ) j = 1 - (x : Fin 3 → ℝ) (j + 1) - (x : Fin 3 → ℝ) (j + 2) by
        linarith]
      module
    rw [key]
    refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add
      (le_of_eq (norm_smul _ _)) (le_of_eq (norm_smul _ _)))) ?_
    rw [Real.norm_of_nonneg (h0 _), Real.norm_of_nonneg (h0 _)]
    have b1 := (norm_sub_le (A (j + 1)) (A j)).trans (add_le_add (hn _) (hn _))
    have b2 := (norm_sub_le (A (j + 2)) (A j)).trans (add_le_add (hn _) (hn _))
    nlinarith [mul_le_mul_of_nonneg_left b1 (h0 (j + 1)),
      mul_le_mul_of_nonneg_left b2 (h0 (j + 2))]

end FockGoncharov
