/-
The order of the corners of the triangles of a second triangulation around a polygon.
-/
import Canon.Lemmas.FockGoncharov.Atlas.Reconstruction
import Canon.Lemmas.FockGoncharov.Transition.Linking

/-!
# The order of the corners

A positive system of rank two makes all polygons convex, so the vertex of a corner of a second
triangulation is well defined, and as sides do not link, the four corners around an edge of the
second triangulation follow each other in one of the two orders of the polygon.

## Main statements

* `FockGoncharov.exists_cusp`: the vertex of a corner.
* `FockGoncharov.exists_faceVertices`, `FockGoncharov.exists_quadVertices`: the vertices of a
  triangle and of two adjacent ones.
-/

open Surface
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u

/-- Three numbers follow each other cyclically. -/
def IsCyclicTriple (a b c : ℕ) : Prop := a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b

/-- Four numbers follow each other cyclically. -/
def IsCyclicQuad (a b c d : ℕ) : Prop :=
  a < b ∧ b < c ∧ c < d ∨ b < c ∧ c < d ∧ d < a ∨ c < d ∧ d < a ∧ a < b ∨
    d < a ∧ a < b ∧ b < c

theorem isCyclicTriple_or {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsCyclicTriple a b c ∨ IsCyclicTriple c b a := by
  unfold IsCyclicTriple
  omega

theorem isCyclicQuad_or {a b c d : ℕ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (h1 : IsCyclicTriple a b c ↔ IsCyclicTriple a b d)
    (h2 : IsCyclicTriple b c d ↔ IsCyclicTriple b c a) :
    IsCyclicQuad a b c d ∨ IsCyclicQuad d c b a := by
  unfold IsCyclicTriple at h1 h2
  unfold IsCyclicQuad
  rcases hab.lt_or_gt with p | p <;> rcases hac.lt_or_gt with q | q <;>
    rcases had.lt_or_gt with r | r <;> rcases hbc.lt_or_gt with u | u <;>
    rcases hbd.lt_or_gt with v | v <;> rcases hcd.lt_or_gt with w | w <;>
    first
    | (clear h1 h2; omega)
    | simp [p, q, r, u, v, w, p.not_gt, q.not_gt, r.not_gt, u.not_gt, v.not_gt,
        w.not_gt] at h1 h2 ⊢

/-- The orientation of three of the vertices of a convex polygon tells their cyclic order. -/
theorem isCyclicTriple_iff {Q : ℕ → ℝ × ℝ} {s : ℝ} {N : ℕ}
    (hQ : ∀ i j k, i < j → j < k → k ≤ N → k < i + N → 0 < s * orient (Q i) (Q j) (Q k))
    {a b c : ℕ} (ha : a < N) (hb : b < N) (hc : c < N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (0 < s * orient (Q a) (Q b) (Q c) ↔ IsCyclicTriple a b c) ∧
      s * orient (Q a) (Q b) (Q c) ≠ 0 := by
  have pos : ∀ {i j k}, IsCyclicTriple i j k → i < N → j < N → k < N →
      0 < s * orient (Q i) (Q j) (Q k) := by
    intro i j k h hi hj hk
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hQ i j k h1 h2 hk.le (by omega)
    · rw [← orient_rotate (Q i) (Q j) (Q k)]
      exact hQ j k i h1 h2 hi.le (by omega)
    · rw [orient_rotate (Q k) (Q i) (Q j)]
      exact hQ k i j h1 h2 hj.le (by omega)
  rcases isCyclicTriple_or hab hac hbc with h | h
  · exact ⟨iff_of_true (pos h ha hb hc) h, (pos h ha hb hc).ne'⟩
  · have h' := pos h hc hb ha
    rw [orient_swap (Q b) (Q c) (Q a) , orient_rotate (Q a) (Q b) (Q c), mul_neg] at h'
    refine ⟨iff_of_false (by linarith) ?_, by linarith⟩
    unfold IsCyclicTriple at h ⊢
    omega

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {F E : Type}
  {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {σ : E → F × Fin 3} {q₀ : F × Fin 3}
  {mate : F × Fin 3 → F × Fin 3} (hmate : ∀ q, T.IsMate q (mate q)) [T2Space M]

include hmate in
/-- A system of rank two with positive coordinates makes every polygon convex. -/
theorem hasConvexPolygons_of_pos (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e)
    {L : FramedLocalSystem ℝ 2 P} {G : F → Fin 3 → Flag ℝ 2}
    (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) {x : ChartIndex F E 2 → ℝ}
    (hL : HasCoordinates T σ L x) (hx : ∀ i, 0 < x i) :
    HasConvexPolygons L G σ q₀ hmate := by
  intro n
  obtain ⟨hv, -⟩ := hasCoordinates_spec hσ hL hG
  have hQ : IsPositivePart {r : ℝ | 0 < r} :=
    { one_mem := (one_pos : (0 : ℝ) < 1)
      zero_notMem := fun h => lt_irrefl (0 : ℝ) h
      add_mem := fun {a b} (ha : 0 < a) (hb : 0 < b) => add_pos ha hb
      mul_mem := fun {a b} (ha : 0 < a) (hb : 0 < b) => mul_pos ha hb
      inv_mem := fun {a} (ha : 0 < a) => inv_pos.2 ha }
  obtain ⟨ε, g, hε, hg, hpos⟩ := exists_posCycle (q₀ := q₀) hmate hσ hG (fun f => (hv f).1)
    (fun f a => (hv f).2 a) hL hQ hx two_pos n
  exact ⟨ε, fun i j k h1 h2 h3 h4 => (hpos i j k h1 h2 h3 h4).orient_pos hε
    (hg i (by omega)) (hg j (by omega)) (hg k h3)⟩

/-- The vertices of convex polygons have distinct flags. -/
theorem HasConvexPolygons.polyVertex_injective {L : FramedLocalSystem ℝ 2 P}
    {G : F → Fin 3 → Flag ℝ 2} (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i))
    (hc : HasConvexPolygons L G σ q₀ hmate) (n k l : ℕ) (hk : k < 2 ^ (n + 1))
    (hl : l < 2 ^ (n + 1))
    (h : polyVertex σ hmate (branchFlags (q₀ := q₀) L G) n k =
      polyVertex σ hmate (branchFlags (q₀ := q₀) L G) n l) : k = l := by
  wlog hkl : k ≤ l generalizing k l
  · exact (this l k hl hk h.symm (by omega)).symm
  refine hkl.eq_or_lt.resolve_right fun hlt => ?_
  obtain ⟨s, hs⟩ := hc (n + 1)
  have hglue := isGlued_branchFlags (σ := σ) (q₀ := q₀) hmate hG
  have e : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [pow_succ]; omega
  have hp := hs (2 * k) (2 * k + 1) (2 * l) (by omega) (by omega) (by omega) (by omega)
  rw [vertexPoint, vertexPoint, vertexPoint, polyVertex_two_mul hmate hglue n hk.le,
    polyVertex_two_mul hmate hglue n hl.le, h, (orient_self _ _).1, mul_zero] at hp
  exact lt_irrefl _ hp

variable {F' E' : Type} {T' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F' E'}

/-- The corner `i` of the triangle `f'` seen along `c` is the vertex `k` of the polygon `n`. -/
def IsCuspVertex (σ : E → F × Fin 3) (f' : F') {y : idealTriangle}
    (c : Path.Homotopic.Quotient (T.sideMid q₀) (T'.faceMap f' y)) (i : Fin 3) (n k : ℕ) : Prop :=
  k < 2 ^ (n + 1) ∧ ∀ (K : Type) [Field K] (m : ℕ) (L : FramedLocalSystem K m P)
    (G : F → Fin 3 → Flag K m) (G' : F' → Fin 3 → Flag K m),
      (∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) →
      (∀ f i, IsCornerFlag T' L f i triangleCentre (G' f i)) →
        coverFlag L G' f' y c i = polyVertex σ hmate (branchFlags (q₀ := q₀) L G) n k

theorem IsCuspVertex.lift {f' : F'} {y : idealTriangle}
    {c : Path.Homotopic.Quotient (T.sideMid q₀) (T'.faceMap f' y)} {i : Fin 3} {n k : ℕ}
    (h : IsCuspVertex hmate σ f' c i n k) {N : ℕ} (hN : n ≤ N) :
    IsCuspVertex hmate σ f' c i N (2 ^ (N - n) * k) := by
  refine ⟨?_, fun K _ m L G G' hG hG' => (h.2 K m L G G' hG hG').trans ?_⟩
  · calc 2 ^ (N - n) * k < 2 ^ (N - n) * 2 ^ (n + 1) :=
        Nat.mul_lt_mul_of_pos_left h.1 (Nat.two_pow_pos _)
      _ = 2 ^ (N + 1) := by rw [← pow_add]; congr 1; omega
  · have e := polyVertex_pow_mul hmate (isGlued_branchFlags (σ := σ) (q₀ := q₀) hmate hG) n
      h.1.le (N - n)
    rw [show n + (N - n) = N by omega] at e
    exact e.symm

/-- A corner of another triangle at the same end of a side is the same vertex. -/
theorem IsCuspVertex.glue {f g : F'} {k l : Fin 3} (hm : T'.IsMate (f, k) (g, l))
    (c : Path.Homotopic.Quotient (T.sideMid q₀) (T'.sideMid (f, k))) {n v : ℕ} :
    (IsCuspVertex hmate σ f (y := triangleMid k) c k n v →
      IsCuspVertex hmate σ g (y := triangleMid l)
        (c.cast rfl (T'.sideMid_eq hm.1 hm.2).symm) (l + 1) n v) ∧
    (IsCuspVertex hmate σ f (y := triangleMid k) c (k + 1) n v →
      IsCuspVertex hmate σ g (y := triangleMid l)
        (c.cast rfl (T'.sideMid_eq hm.1 hm.2).symm) l n v) := by
  constructor <;> intro h <;> refine ⟨h.1, fun K _ m L G G' hG hG' => ?_⟩
  all_goals
    obtain ⟨e1, e2⟩ := coverFlag_glue hG' hm (x := triangleMid k) (y := triangleMid l)
      (sideAt_add_two _ _) (sideAt_add_two _ _) (z := T'.sideMid (f, k)) rfl
      (T'.sideMid_eq hm.1 hm.2).symm c
    have ec := fun i => congrArg (fun z => coverFlag L G' f (triangleMid k) z i)
      (Path.Homotopic.Quotient.cast_rfl_rfl c)
  · exact e1.symm.trans ((ec _).trans (h.2 K m L G G' hG hG'))
  · exact e2.symm.trans ((ec _).trans (h.2 K m L G G' hG hG'))

variable [CompactSpace M] {L₀ : FramedLocalSystem ℝ 2 P} {G₀ : F → Fin 3 → Flag ℝ 2}
  (hG₀ : ∀ f i, IsCornerFlag T L₀ f i triangleCentre (G₀ f i))
  (hc₀ : HasConvexPolygons L₀ G₀ σ q₀ hmate)

include hG₀ hc₀ in
/-- **Every corner of a second triangulation is a vertex.** -/
theorem exists_cusp (f' : F') {y : idealTriangle}
    (c : Path.Homotopic.Quotient (T.sideMid q₀) (T'.faceMap f' y)) (i : Fin 3) :
    ∃ n k, IsCuspVertex hmate σ f' c i n k := by
  obtain ⟨H, hH⟩ := exists_isCornerFlag T' L₀ f' i y
  obtain ⟨n, k, hk, h₀, -⟩ := exists_vertex_pair hmate hG₀ c σ hG₀ hH hH
  exact ⟨n, k, hk, fun K _ m L G G' hG hG' =>
    exists_cuspVertex hmate hG c hG₀ (hc₀.polyVertex_injective hmate hG₀) hk hH h₀
      ((hG' f' i).move y)⟩

include hG₀ hc₀ in
/-- Finitely many corners as vertices of one polygon. -/
theorem exists_cusps {ι : Type*} [Finite ι] (f' : ι → F') {y : ι → idealTriangle}
    (c : ∀ j, Path.Homotopic.Quotient (T.sideMid q₀) (T'.faceMap (f' j) (y j)))
    (i : ι → Fin 3) : ∃ (n : ℕ) (k : ι → ℕ), ∀ j, IsCuspVertex hmate σ (f' j) (c j) (i j) n (k j) := by
  choose n k h using fun j => exists_cusp hmate hG₀ hc₀ (f' j) (c j) (i j)
  obtain ⟨N, hN⟩ := Finite.exists_le n
  exact ⟨N, fun j => 2 ^ (N - n j) * k j, fun j => (h j).lift hmate (hN j)⟩

/-- Corners with different flags in one system are different vertices. -/
theorem IsCuspVertex.ne {f g : F'} {y y' : idealTriangle}
    {c : Path.Homotopic.Quotient (T.sideMid q₀) (T'.faceMap f y)}
    {d : Path.Homotopic.Quotient (T.sideMid q₀) (T'.faceMap g y')} {i j : Fin 3} {n k l : ℕ}
    (h : IsCuspVertex hmate σ f c i n k) (h' : IsCuspVertex hmate σ g d j n l)
    {L : FramedLocalSystem ℝ 2 P} {G' : F' → Fin 3 → Flag ℝ 2}
    (hG' : ∀ f i, IsCornerFlag T' L f i triangleCentre (G' f i))
    (hne : coverFlag L G' f y c i ≠ coverFlag L G' g y' d j) : k ≠ l := by
  rintro rfl
  choose G hG using fun f i => exists_isCornerFlag T L f i triangleCentre
  exact hne ((h.2 ℝ 2 L G G' hG hG').trans (h'.2 ℝ 2 L G G' hG hG').symm)

omit [T2Space M] [CompactSpace M] in
/-- Two of three generic lines are different. -/
theorem IsGenericTriple.ne_of_rank_two {H : Fin 3 → Flag ℝ 2} (hH : IsGenericTriple H) {i j : Fin 3}
    (hij : i ≠ j) : H i ≠ H j := by
  intro e
  have key : ∀ a : Fin 3, H a ≠ H (a + 1) := fun a e => by
    choose g hg using fun i => QuotientGroup.mk_surjective (H (a + i))
    have h3 : IsGenericTriple fun i => ((![g 0, g 0, g 2] i : GL (Fin 2) ℝ) : Flag ℝ 2) := by
      convert hH.rotate a using 1
      funext i
      fin_cases i
      · exact hg 0
      · exact (hg 0).trans (by simpa using e)
      · exact hg 2
    have := (isGenericFrames_iff _).2 h3 1 1 0 rfl
    rw [(frameMinor_two _).1] at this
    simp at this
    exact this (by ring)
  rcases (by decide : ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ i = j + 1) i j hij with rfl | rfl
  exacts [key i e, key j e.symm]

variable {σ' : E' → F' × Fin 3} {L₁ : FramedLocalSystem ℝ 2 P}
  (hσ' : ∀ e, T'.side (σ' e).1 (σ' e).2 = e)
  (hL₁ : HasCoordinates T' σ' L₁ fun _ => 1)

include hG₀ hc₀ hL₁ in
/-- **The vertices of a triangle of the second triangulation.** -/
theorem exists_faceVertices (f : F') {y : idealTriangle}
    (c : Path.Homotopic.Quotient (T.sideMid q₀) (T'.faceMap f y)) :
    ∃ n, ∃ k : Fin 3 → ℕ, (∀ i, IsCuspVertex hmate σ f c i n (k i)) ∧
      (IsCyclicTriple (k 0) (k 1) (k 2) ∨ IsCyclicTriple (k 2) (k 1) (k 0)) := by
  obtain ⟨n, k, hk⟩ := exists_cusps hmate hG₀ hc₀ (fun _ : Fin 3 => f) (fun _ => c) id
  obtain ⟨G', hG'⟩ := exists_centreFlags hL₁
  obtain ⟨G'', hG'', hgen, -⟩ := hL₁.1 f
  have e : G'' = G' f := funext fun i => (hG'' i).unique (hG' f i)
  rw [e] at hgen
  have ne : ∀ i j : Fin 3, i ≠ j → k i ≠ k j := fun i j hij =>
    (hk i).ne hmate (hk j) hG' fun h =>
      hgen.ne_of_rank_two hij (smul_left_cancel _ (smul_left_cancel _ h))
  exact ⟨n, k, hk, isCyclicTriple_or (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 1 2 (by decide))⟩

include hG₀ hc₀ hσ' hL₁ in
/-- **The vertices around an edge of the second triangulation.** -/
theorem exists_quadVertices (e : E') {g : F'} {l : Fin 3} (hm : T'.IsMate (σ' e) (g, l))
    (c : Path.Homotopic.Quotient (T.sideMid q₀) (T'.sideMid (σ' e))) :
    ∃ n, ∃ k : Fin 4 → ℕ,
      IsCuspVertex hmate σ (σ' e).1 (y := triangleMid (σ' e).2) c (σ' e).2 n (k 0) ∧
      IsCuspVertex hmate σ g (y := triangleMid l) (c.cast rfl (T'.sideMid_eq hm.1 hm.2).symm)
        (l + 2) n (k 1) ∧
      IsCuspVertex hmate σ (σ' e).1 (y := triangleMid (σ' e).2) c ((σ' e).2 + 1) n (k 2) ∧
      IsCuspVertex hmate σ (σ' e).1 (y := triangleMid (σ' e).2) c ((σ' e).2 + 2) n (k 3) ∧
      (IsCyclicQuad (k 0) (k 1) (k 2) (k 3) ∨ IsCyclicQuad (k 3) (k 2) (k 1) (k 0)) := by
  obtain ⟨f, a, hfa⟩ : ∃ f a, σ' e = (f, a) := ⟨_, _, rfl⟩
  obtain ⟨-, g₁, l₁, hgl, hne, H, h0, h1, h2, h3, hval⟩ := hL₁.2 e
  obtain ⟨rfl, rfl⟩ : g₁ = g ∧ l₁ = l :=
    Prod.ext_iff.1 ((show T'.IsMate (σ' e) (g₁, l₁) from
      ⟨Ne.symm hne, (hσ' e).trans hgl.symm⟩).unique hm)
  generalize hq : σ' e = q at hm c h0 h2 h3 ⊢
  obtain ⟨f, a⟩ := q
  set d : Path.Homotopic.Quotient (T.sideMid q₀) (T'.sideMid (g₁, l₁)) :=
    c.cast rfl (T'.sideMid_eq hm.1 hm.2).symm
  -- the vertices
  obtain ⟨n, k, hk⟩ := exists_cusps hmate hG₀ hc₀
    (![f, g₁, f, f] : Fin 4 → F') (y := ![triangleMid a, triangleMid l₁, triangleMid a, triangleMid a])
    (fun j => match j with | 0 => c | 1 => d | 2 => c | 3 => c) ![a, l₁ + 2, a + 1, a + 2]
  have k0 : IsCuspVertex hmate σ f (y := triangleMid a) c a n (k 0) := hk 0
  have k1 : IsCuspVertex hmate σ g₁ (y := triangleMid l₁) d (l₁ + 2) n (k 1) := hk 1
  have k2 : IsCuspVertex hmate σ f (y := triangleMid a) c (a + 1) n (k 2) := hk 2
  have k3 : IsCuspVertex hmate σ f (y := triangleMid a) c (a + 2) n (k 3) := hk 3
  refine ⟨n, k, k0, k1, k2, k3, ?_⟩
  have k0' := (IsCuspVertex.glue hmate hm c).1 k0
  have k2' := (IsCuspVertex.glue hmate hm c).2 k2
  -- they are distinct
  obtain ⟨G', hG'⟩ := exists_centreFlags hL₁
  have hgen : ∀ f, IsGenericTriple (G' f) := fun f => by
    obtain ⟨G'', hG'', hgen, -⟩ := hL₁.1 f
    rwa [show G'' = G' f from funext fun i => (hG'' i).unique (hG' f i)] at hgen
  have neF : ∀ {f : F'} {y : idealTriangle}
      {c : Path.Homotopic.Quotient (T.sideMid q₀) (T'.faceMap f y)} {i j : Fin 3} {u v : ℕ},
      IsCuspVertex hmate σ f c i n u → IsCuspVertex hmate σ f c j n v → i ≠ j → u ≠ v :=
    fun hu hv hij => hu.ne hmate hv hG' fun h =>
      (hgen _).ne_of_rank_two hij (smul_left_cancel _ (smul_left_cancel _ h))
  have n01 : k 0 ≠ k 1 := neF k0' k1 (by generalize l₁ = t; revert t; decide)
  have n02 : k 0 ≠ k 2 := neF k0 k2 (by generalize a = t; revert t; decide)
  have n03 : k 0 ≠ k 3 := neF k0 k3 (by generalize a = t; revert t; decide)
  have n12 : k 1 ≠ k 2 := neF k1 k2' (by generalize l₁ = t; revert t; decide)
  have n23 : k 2 ≠ k 3 := neF k2 k3 (by generalize a = t; revert t; decide)
  have n13 : k 1 ≠ k 3 := k1.ne hmate k3 hG' fun h => by
    have htr : classTransport L₁.localSystem d = classTransport L₁.localSystem c :=
      classTransport_cast _ _ _ _
    have e1 := h1.unique ((hG' g₁ (l₁ + 2)).move (triangleMid l₁))
    have e3 := h3.unique ((hG' f (a + 2)).move (triangleMid a))
    simp only [coverFlag] at h
    have heq : H 1 = H 3 := (e1.trans (smul_left_cancel _
      (h.trans (congrArg (fun A => A⁻¹ • _) htr.symm)))).trans e3.symm
    choose r hr using fun i => QuotientGroup.mk_surjective (H i)
    have hH : H = fun i => ((![r 0, r 1, r 2, r 1] i : GL (Fin 2) ℝ) : Flag ℝ 2) := by
      funext i
      fin_cases i
      exacts [(hr 0).symm, (hr 1).symm, (hr 2).symm, heq.symm.trans (hr 1).symm]
    have hv := hval ⟨1, by simp⟩
    rw [hH, ← frameEdgeFraction_eq_edgeCoordinate _ le_rfl le_rfl (show 1 + 1 = 2 from rfl),
      frameEdgeFraction] at hv
    simp only [Nat.sub_self, (frameMinor_two _).1, (frameMinor_two _).2.1,
      (frameMinor_two _).2.2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hv
    by_cases h0 : ((r 2 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (r 1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 -
        (r 2 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (r 1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0) *
        ((r 0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (r 1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 -
        (r 0 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (r 1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0) = 0
    · rw [h0, div_zero] at hv
      exact one_ne_zero hv
    · rw [eq_div_iff h0] at hv
      exact h0 (by linear_combination (1 / 2 : ℝ) * hv)
  -- sides do not link
  obtain ⟨s, hs⟩ := hc₀ n
  choose G₂ hG₂ using fun f i => exists_isCornerFlag T' L₀ f i triangleCentre
  have pt : ∀ {f : F'} {y : idealTriangle}
      {c : Path.Homotopic.Quotient (T.sideMid q₀) (T'.faceMap f y)} {i : Fin 3} {u : ℕ},
      IsCuspVertex hmate σ f c i n u →
        flagPoint (coverFlag L₀ G₂ f y c i) = vertexPoint L₀ G₀ σ q₀ hmate n u := fun hu =>
    congrArg flagPoint (hu.2 ℝ 2 L₀ G₀ G₂ hG₀ hG₂)
  have l1 := not_linked hmate hG₀ hG₂ hc₀ (y := triangleMid l₁) (y' := triangleMid a) d c
    (l₁ + 1) (a + 1)
  rw [show l₁ + 1 + 1 = l₁ + 2 by abel, show a + 1 + 1 = a + 2 by abel] at l1
  replace l1 : 0 ≤ orient (vertexPoint L₀ G₀ σ q₀ hmate n (k 0))
      (vertexPoint L₀ G₀ σ q₀ hmate n (k 1)) (vertexPoint L₀ G₀ σ q₀ hmate n (k 2)) *
    orient (vertexPoint L₀ G₀ σ q₀ hmate n (k 0))
      (vertexPoint L₀ G₀ σ q₀ hmate n (k 1)) (vertexPoint L₀ G₀ σ q₀ hmate n (k 3)) := by
    rw [← pt k0', ← pt k1, ← pt k2, ← pt k3]
    exact l1
  have l2 := not_linked hmate hG₀ hG₂ hc₀ (y := triangleMid l₁) (y' := triangleMid a) d c
    (l₁ + 2) (a + 2)
  rw [(by decide : ∀ t : Fin 3, t + 2 + 1 = t) l₁, (by decide : ∀ t : Fin 3, t + 2 + 1 = t) a]
    at l2
  replace l2 : 0 ≤ orient (vertexPoint L₀ G₀ σ q₀ hmate n (k 1))
      (vertexPoint L₀ G₀ σ q₀ hmate n (k 2)) (vertexPoint L₀ G₀ σ q₀ hmate n (k 3)) *
    orient (vertexPoint L₀ G₀ σ q₀ hmate n (k 1))
      (vertexPoint L₀ G₀ σ q₀ hmate n (k 2)) (vertexPoint L₀ G₀ σ q₀ hmate n (k 0)) := by
    rw [← pt k2', ← pt k1, ← pt k3, ← pt k0]
    exact l2
  have b := fun j => (hk j).1
  have same : ∀ {p q : ℝ}, 0 ≤ p * q → s * p ≠ 0 → s * q ≠ 0 → (0 < s * p ↔ 0 < s * q) := by
    intro p q hpq hp hq
    have : 0 ≤ (s * p) * (s * q) := by nlinarith [mul_self_nonneg s]
    exact ⟨fun h => lt_of_le_of_ne (nonneg_of_mul_nonneg_right this h) hq.symm,
      fun h => lt_of_le_of_ne (nonneg_of_mul_nonneg_left this h) hp.symm⟩
  obtain ⟨i1, z1⟩ := isCyclicTriple_iff hs (b 0) (b 1) (b 2) n01 n02 n12
  obtain ⟨i2, z2⟩ := isCyclicTriple_iff hs (b 0) (b 1) (b 3) n01 n03 n13
  obtain ⟨i3, z3⟩ := isCyclicTriple_iff hs (b 1) (b 2) (b 3) n12 n13 n23
  obtain ⟨i4, z4⟩ := isCyclicTriple_iff hs (b 1) (b 2) (b 0) n12 n01.symm n02.symm
  exact isCyclicQuad_or n01 n02 n03 n12 n13 n23 (i1.symm.trans ((same l1 z1 z2).trans i2))
    (i3.symm.trans ((same l2 z3 z4).trans i4))

end FockGoncharov
