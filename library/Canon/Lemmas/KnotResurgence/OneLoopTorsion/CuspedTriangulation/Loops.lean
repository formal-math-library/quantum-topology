/-
Edge loops of the subdivided triangulation in the classes of the normal loops on the cusps.
-/
import Canon.Lemmas.KnotResurgence.LabelledGluing
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.CuspedTriangulation.Boundary
import Canon.Lemmas.Triangulation.TwistedBoundary

/-!
# Edge loops for the normal loops on the cusps

In the truncation triangle of a step, the middle of a side is the top vertex of the label `{1}`
and the centre is that of `{2}`.  The step is moved linearly, inside the triangle and keeping its
ends, to the edge path `{1}`, `{1, 2}`, `{2}`, `{1, 2}`, `{1}` through its two flags.

* `CuspedTriangulation.exists_circle_homotopy`: homotopies given piece by piece on the circle.
* `CuspedTriangulation.cuspAt_step`: the steps of a loop are at one cusp.
* `CuspedTriangulation.exists_edgeLoop`: the edge loop of a normal loop.

This file is a lemma library.
-/

noncomputable section

open Equiv Finset Set
open scoped unitInterval

namespace TuraevViro.GluedTetrahedra.CuspedTriangulation

/-! ## Homotopies given piece by piece -/

/-- Where a point of an equal piece of the circle is. -/
def pieceTime (n : ℕ) (i : Fin (n + 1)) (u : I) : ℝ := ((i : ℕ) + (u : ℝ)) / (n + 1)

theorem pieceTime_mem (n : ℕ) (i : Fin (n + 1)) (u : I) : pieceTime n i u ∈ I := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n + 1 := by exact_mod_cast i.isLt
  refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) u.2.1) (by positivity),
    (div_le_one (by positivity)).2 ?_⟩
  linarith [u.2.2]

theorem exists_pieceTime_eq (n : ℕ) (z : Circle) :
    ∃ i u, Circle.exp (2 * Real.pi * pieceTime n i u) = z := by
  obtain ⟨s, rfl⟩ := Path.exists_exp_eq z
  set a : ℝ := s * (n + 1) with ha
  have h0 : 0 ≤ a := mul_nonneg s.2.1 (by positivity)
  have h1 : a ≤ n + 1 := mul_le_of_le_one_left (by positivity) s.2.2
  let i : Fin (n + 1) := ⟨min n ⌊a⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩
  have hu : a - (i : ℕ) ∈ I := by
    rcases le_total n ⌊a⌋₊ with h | h
    · have := (Nat.cast_le.2 h).trans (Nat.floor_le h0) (α := ℝ)
      simp only [i, min_eq_left h, Set.mem_Icc]
      constructor <;> linarith
    · have := Nat.floor_le h0
      have := Nat.lt_floor_add_one a
      simp only [i, min_eq_right h, Set.mem_Icc]
      constructor <;> linarith
  refine ⟨i, ⟨_, hu⟩, ?_⟩
  rw [pieceTime]
  simp [ha, mul_div_assoc, div_self (show ((n : ℝ) + 1) ≠ 0 by positivity)]

/-- Two pieces share a point of the circle only at their ends. -/
theorem eq_or_ends {n : ℕ} {i i' : Fin (n + 1)} {u u' : I}
    (h : Circle.exp (2 * Real.pi * pieceTime n i u) =
      Circle.exp (2 * Real.pi * pieceTime n i' u')) :
    (i = i' ∧ u = u') ∨ ((u : ℝ) = 0 ∨ (u : ℝ) = 1) ∧ ((u' : ℝ) = 0 ∨ (u' : ℝ) = 1) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  have hk' : pieceTime n i u = pieceTime n i' u' + k :=
    mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp only [pieceTime] at hk'
  field_simp at hk'
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (i' : ℕ) + k * (n + 1) - (i : ℕ) := ⟨_, rfl⟩
  have hmr : (m : ℝ) = (u : ℝ) - (u' : ℝ) := by
    rw [hm]; push_cast; linarith
  obtain ⟨hu0, hu1⟩ := u.2
  obtain ⟨hu0', hu1'⟩ := u'.2
  have hb : -1 ≤ m ∧ m ≤ 1 := by
    constructor <;> rw [← Int.cast_le (R := ℝ), hmr] <;> push_cast <;> linarith
  obtain hm0 | hm0 | hm0 : m = 0 ∨ m = 1 ∨ m = -1 := by omega
  · refine Or.inl ⟨Fin.ext ?_, Subtype.ext (by simpa [hm0, sub_eq_zero] using hmr.symm)⟩
    have hi := i.isLt
    have hi' := i'.isLt
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
      · nlinarith
      · exact hk0
      · nlinarith
    rw [hk0] at hm
    omega
  · rw [hm0, Int.cast_one] at hmr
    exact Or.inr ⟨Or.inr (by linarith), Or.inl (by linarith)⟩
  · rw [hm0, Int.cast_neg, Int.cast_one] at hmr
    exact Or.inr ⟨Or.inl (by linarith), Or.inr (by linarith)⟩

/-- A homotopy of loops given piece by piece, fixed at the ends of the pieces. -/
theorem exists_circle_homotopy {X : Type*} [TopologicalSpace X] {x : X} (γ : Path x x) {n : ℕ}
    (G : Fin (n + 1) → C(I × I, X))
    (h0 : ∀ i u, G i (0, u) = γ.extend (pieceTime n i u))
    (hend : ∀ i r (u : I), (u : ℝ) = 0 ∨ (u : ℝ) = 1 → G i (r, u) = G i (0, u)) :
    ∃ H : C(I × Circle, X), (∀ i r u, H (r, Circle.exp (2 * Real.pi * pieceTime n i u)) =
      G i (r, u)) ∧ ∀ z, H (0, z) = γ.circleMap z := by
  let q : Fin (n + 1) × I × I → I × Circle := fun p =>
    (p.2.1, Circle.exp (2 * Real.pi * pieceTime n p.1 p.2.2))
  have hq : Continuous q := continuous_prod_of_discrete_left.2 fun i => by
    show Continuous fun p : I × I => (p.1, Circle.exp (2 * Real.pi * pieceTime n i p.2))
    unfold pieceTime
    fun_prop
  have hsurj : Function.Surjective q := fun ⟨r, z⟩ => by
    obtain ⟨i, u, hu⟩ := exists_pieceTime_eq n z
    exact ⟨(i, r, u), Prod.ext rfl hu⟩
  have hcm : ∀ i u, G i (0, u) = γ.circleMap (Circle.exp (2 * Real.pi * pieceTime n i u)) :=
    fun i u => by
      rw [h0, γ.extend_apply (pieceTime_mem n i u)]
      exact (γ.circleMap_exp ⟨_, pieceTime_mem n i u⟩).symm
  let F : I × Circle → X := fun p =>
    G (Function.surjInv hsurj p).1 (Function.surjInv hsurj p).2
  have hF : ∀ p, F (q p) = G p.1 p.2 := by
    rintro ⟨i, r, u⟩
    have e := Function.surjInv_eq hsurj (q (i, r, u))
    simp only [F]
    generalize Function.surjInv hsurj (q (i, r, u)) = p' at e
    obtain ⟨i', r', u'⟩ := p'
    simp only [q, Prod.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    rcases eq_or_ends e with ⟨rfl, rfl⟩ | ⟨hu', hu⟩
    · rfl
    · show G i' (r', u') = G i (r', u)
      rw [hend i' r' u' hu', hend i r' u hu, hcm, hcm, e]
  have hGc : Continuous fun p : Fin (n + 1) × I × I => G p.1 p.2 :=
    continuous_prod_of_discrete_left.2 fun i => (G i).continuous
  have hFc : Continuous F :=
    ((hq.isClosedMap.isQuotientMap hq hsurj).continuous_iff).2 ((funext hF : F ∘ q = _) ▸ hGc)
  refine ⟨⟨F, hFc⟩, fun i r u => hF (i, r, u), fun z => ?_⟩
  obtain ⟨i, u, rfl⟩ := exists_pieceTime_eq n z
  exact (hF (i, 0, u)).trans (hcm i u)

/-! ## A step in its triangle -/

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The third barycentric coordinate on the way from a segment to the bent path. -/
def bendCoord (r u : ℝ) : ℝ := (1 - r) * (u / 6) + r * min (2 * u / 9) (u / 9 + 1 / 18)

theorem bendCoord_mem {r u : ℝ} (hr : r ∈ I) (hu : u ∈ I) :
    0 ≤ bendCoord r u ∧ bendCoord r u ≤ 1 / 6 := by
  obtain ⟨hr0, hr1⟩ := hr
  obtain ⟨hu0, hu1⟩ := hu
  have h0 : 0 ≤ min (2 * u / 9) (u / 9 + 1 / 18) := le_min (by linarith) (by linarith)
  have h1 : min (2 * u / 9) (u / 9 + 1 / 18) ≤ 1 / 6 := (min_le_right _ _).trans (by linarith)
  have h2 : (1 - r) * (u / 6) ≤ (1 - r) * (1 / 6) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h1 hr0
  exact ⟨add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hr0 h0),
    by unfold bendCoord; linarith⟩

/-- The points of the truncation triangle swept out between a segment and the bent path. -/
def bendShape (r u : I) : Fin 4 → ℝ :=
  ![2 / 3, 1 / 3 - bendCoord r u - bendCoord r (1 - u), bendCoord r u, bendCoord r (1 - u)]

theorem bendShape_mem (π : Perm (Fin 4)) (r u : I) (J : Fin 4 → Prop) :
    bendShape r u ∘ π.symm ∈ truncatedTetrahedron J := by
  obtain ⟨a0, a1⟩ := bendCoord_mem r.2 u.2
  obtain ⟨b0, b1⟩ := bendCoord_mem r.2 (u := 1 - (u : ℝ))
    ⟨by linarith [u.2.2], by linarith [u.2.1]⟩
  have key : ∀ b, 0 ≤ bendShape r u b ∧ bendShape r u b ≤ 2 / 3 := fun b => by
    refine ⟨?_, ?_⟩ <;> fin_cases b <;> simp [bendShape] <;> linarith
  refine ⟨⟨fun a => (key _).1, ?_⟩, fun a _ => (key _).2⟩
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp π.symm (bendShape r u), Fin.sum_univ_four]
  simp [bendShape]
  ring

/-- The way from the segment of a step to its bent path. -/
def bendMap (x : Flag T) : C(I × I, M) where
  toFun p := T.homeo (Quot.mk _ ⟨x.1, ⟨bendShape p.1 p.2 ∘ x.2.symm, bendShape_mem x.2 p.1 p.2 _⟩⟩)
  continuous_toFun := by
    refine T.homeo.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp ?_))
    refine Continuous.subtype_mk (continuous_pi fun b => ?_) _
    simp only [Function.comp_apply]
    generalize x.2.symm b = b'
    fin_cases b' <;> simp [bendShape, bendCoord] <;> fun_prop

theorem bendShape_zero (π : Perm (Fin 4)) (u : I) :
    bendShape 0 u ∘ π.symm = CuspLoop.segmentPoint π u := by
  unfold CuspLoop.segmentPoint
  congr 1
  funext b
  fin_cases b <;> simp [bendShape, bendCoord]
  ring

theorem bendMap_of_end (x : Flag T) (r u : I) (hu : (u : ℝ) = 0 ∨ (u : ℝ) = 1) :
    bendMap T x (r, u) = bendMap T x (0, u) := by
  refine homeo_mk_congr rfl ?_
  show bendShape r u ∘ _ = bendShape 0 u ∘ _
  congr 1
  funext b
  rcases hu with hu | hu <;> fin_cases b <;>
    simp [bendShape, bendCoord, hu] <;> norm_num <;> ring

theorem bendMap_mem_cuspTorus (hI : ∀ t a, T.ideal t a) (x : Flag T) (p : I × I) :
    bendMap T x p ∈ T.cuspTorus (cuspOf T x) :=
  ⟨x.1, ⟨_, bendShape_mem x.2 p.1 p.2 _⟩, x.2 0, hI _ _, rfl, by simp [bendShape], rfl⟩

/-- The four edges of the bent path, by the codes of the labels of their ends. -/
def quarterEnds : Fin 4 → Fin 7 × Fin 7 := ![(1, 5), (5, 3), (3, 5), (5, 1)]

/-- The flags of the four edges of the bent path. -/
def quarterFlag (x : Flag T) (j : Fin 4) : Flag T :=
  if j < 2 then (x.1, x.2 * swap 2 3) else x

theorem cuspOf_quarterFlag (x : Flag T) (j : Fin 4) :
    cuspOf T (quarterFlag T x j) = cuspOf T x := by
  unfold quarterFlag cuspOf
  split_ifs <;> simp [swap_apply_of_ne_of_ne]

/-- The weights on an edge from one label to another. -/
def pairWeight (a b : Label) (t : ℝ) : Label → ℝ := Pi.single a (1 - t) + Pi.single b t

theorem qOf_pairWeight (a b : Label) (t : ℝ) (k : Fin 3) : qOf (pairWeight a b t) k =
    (if mem a.1 k then (1 - t) / size a.1 else 0) + if mem b.1 k then t / size b.1 else 0 := by
  have h : ∀ (a : Label) (s : ℝ), qOf (Pi.single a s) k = if mem a.1 k then s / size a.1 else 0 :=
    fun a s => by
      rw [qOf, Finset.sum_eq_single a (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (by simp)]
      simp
  rw [← h, ← h, qOf, qOf, qOf, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [pairWeight, Pi.add_apply]
  split_ifs <;> ring

theorem sOf_pairWeight {a b : Fin 7} (t : ℝ) : sOf (pairWeight (a, true) (b, true) t) = 1 := by
  have h : ∀ (a : Fin 7) (s : ℝ), sOf (Pi.single ((a, true) : Label) s) = s := fun a s => by
    rw [sOf, Finset.sum_eq_single (a, true) (fun l _ hl => by simp [Pi.single_eq_of_ne hl])
      (by simp)]
    simp
  have : sOf (pairWeight (a, true) (b, true) t) =
      sOf (Pi.single ((a, true) : Label) (1 - t)) + sOf (Pi.single ((b, true) : Label) t) := by
    rw [sOf, sOf, sOf, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [pairWeight, Pi.add_apply]
    split_ifs <;> ring
  rw [this, h, h, sub_add_cancel]

theorem weight_pairWeight {a b : Label} (hab : Comparable a b) (t : I) :
    (qOf (pairWeight a b t), sOf (pairWeight a b t)) ∈ prism ∧
      weight (qOf (pairWeight a b t), sOf (pairWeight a b t)) = pairWeight a b t := by
  refine weight_eq (fun l => ?_) ?_ fun l l' hl hl' => ?_
  · simp only [pairWeight, Pi.add_apply, Pi.single_apply]
    split_ifs <;> linarith [t.2.1, t.2.2]
  · simp only [pairWeight, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
      Finset.mem_univ, if_true, sub_add_cancel]
  · have h : ∀ l, pairWeight a b t l ≠ 0 → l = a ∨ l = b := fun l hl => by
      by_contra hne
      push Not at hne
      exact hl (by simp [pairWeight, hne.1, hne.2])
    rcases h l hl with rfl | rfl <;> rcases h l' hl' with rfl | rfl
    exacts [Or.inl ⟨fun _ => id, id⟩, hab, hab.symm, Or.inl ⟨fun _ => id, id⟩]

/-- The ends of an edge of the bent path. -/
def quarterVertex (x : Flag T) (j : Fin 4) (e : Bool) : SubVertex T :=
  vertexOf T (if e then (quarterEnds j).2 else (quarterEnds j).1, true) (quarterFlag T x j)

variable (hI : ∀ t a, T.ideal t a)

open Classical in
/-- The weights along an edge of the bent path. -/
theorem weightMap_bendMap_one (x : Flag T) (j : Fin 4) (t : I) {u : I}
    (hu : (u : ℝ) = ((j : ℕ) + (t : ℝ)) / 4) (v : SubVertex T) :
    weightMap T hI (bendMap T x (1, u)) v =
      if vertexOf T v.1 (quarterFlag T x j) = v then
        pairWeight ((quarterEnds j).1, true) ((quarterEnds j).2, true) t v.1 else 0 := by
  obtain ⟨hc, hw⟩ := weight_pairWeight
    ((by decide : ∀ j, Comparable ((quarterEnds j).1, true) ((quarterEnds j).2, true)) j) t
  have e : bendMap T x (1, u) = cornerPoint T (quarterFlag T x j) ⟨_, hc⟩ := by
    refine homeo_mk_congr (by simp [quarterFlag, apply_ite Prod.fst]) ?_
    have hcons : ∀ (a : ℝ) (f : Fin 3 → ℝ), (Fin.cons a f : Fin 4 → ℝ) = ![a, f 0, f 1, f 2] :=
      fun a f => by funext i; fin_cases i <;> rfl
    simp only [sOf_pairWeight, ofCoords_one, hcons]
    funext b
    obtain ⟨c, rfl⟩ := x.2.surjective b
    simp only [Function.comp_apply, symm_apply_apply]
    have ht0 := t.2.1
    have ht1 := t.2.2
    fin_cases j <;> fin_cases c <;>
      simp +decide [quarterFlag, quarterEnds, bendShape, bendCoord, hu, meanPoint, qOf_pairWeight,
        size_eq, Perm.mul_def, swap_apply_def] <;> grind
  rw [e, weightMap_cornerPoint, chart, hw]

theorem quarterVertex_mem_faces (x : Flag T) (j : Fin 4) :
    ({numbering T (quarterVertex T x j false), numbering T (quarterVertex T x j true)} :
      Finset (Fin (T.cuspedTriangulation hI).numVertices)) ∈ (T.cuspedTriangulation hI).faces := by
  refine ⟨by simp, quarterFlag T x j, ?_⟩
  have key : ∀ (w : SubVertex T) {l : Label} {x : Flag T}, w = vertexOf T l x →
      w = vertexOf T w.1 x := by
    rintro _ l x rfl
    rfl
  intro i hi
  obtain ⟨e, rfl⟩ : ∃ e, numbering T (quarterVertex T x j e) = i := by
    simpa [eq_comm, or_comm] using hi
  refine ⟨key _ (symm_apply_apply _ _), fun i' hi' => ?_⟩
  obtain ⟨e', rfl⟩ : ∃ e, numbering T (quarterVertex T x j e) = i' := by
    simpa [eq_comm, or_comm] using hi'
  simp only [symm_apply_apply, quarterVertex, vertexOf]
  exact (by decide : ∀ (j : Fin 4) (e e' : Bool), Comparable
    (if e then (quarterEnds j).2 else (quarterEnds j).1, true)
    (if e' then (quarterEnds j).2 else (quarterEnds j).1, true)) j e e'

theorem carrier_quarter_subset (x : Flag T) (j : Fin 4) :
    (T.cuspedTriangulation hI).carrier
      {numbering T (quarterVertex T x j false), numbering T (quarterVertex T x j true)} ⊆
        T.cuspTorus (cuspOf T x) := by
  rw [carrier_subset_cuspTorus_iff]
  intro v hv
  obtain ⟨e, rfl⟩ : ∃ e, quarterVertex T x j e = v := by
    simpa [eq_comm, or_comm] using hv
  rw [quarterVertex, topCusp_vertexOf, if_pos rfl, cuspOf_quarterFlag]

theorem bendMap_mem_carrier (x : Flag T) (j : Fin 4) (t : I) {u : I}
    (hu : (u : ℝ) = ((j : ℕ) + (t : ℝ)) / 4) :
    bendMap T x (1, u) ∈ (T.cuspedTriangulation hI).carrier
      {numbering T (quarterVertex T x j false), numbering T (quarterVertex T x j true)} := by
  classical
  refine (mem_carrier_iff T hI).2 fun v hv => ?_
  rw [weightMap_bendMap_one T hI x j t hu] at hv
  split_ifs at hv with h
  · by_contra hne
    refine hv ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, EmbeddingLike.apply_eq_iff_eq] at hne
    push Not at hne
    have h1 : v.1 ≠ ((quarterEnds j).1, true) := fun e => hne.1 (by rw [← h, e]; rfl)
    have h2 : v.1 ≠ ((quarterEnds j).2, true) := fun e => hne.2 (by rw [← h, e]; rfl)
    simp [pairWeight, h1, h2]
  · exact absurd rfl hv

theorem bendMap_eq_vertex (x : Flag T) (j : Fin 4) (e : Bool) {u : I}
    (hu : (u : ℝ) = ((j : ℕ) + if e then 1 else 0) / 4) :
    bendMap T x (1, u) =
      (T.cuspedTriangulation hI).vertex (numbering T (quarterVertex T x j e)) := by
  classical
  refine weightMap_injective T hI (funext fun v => ?_)
  rw [weightMap_bendMap_one T hI x j (if e then 1 else 0) (by cases e <;> simpa using hu),
    weightMap_vertex]
  by_cases hv : v = quarterVertex T x j e
  · subst hv
    cases e <;> simp [quarterVertex, vertexOf, pairWeight]
  · rw [if_neg hv]
    by_cases h : vertexOf T v.1 (quarterFlag T x j) = v
    · rw [if_pos h]
      have h1 : v.1 ≠ (if e then (quarterEnds j).2 else (quarterEnds j).1, true) :=
        fun h' => hv (by rw [← h, h']; rfl)
      cases e <;> simp_all [pairWeight]
    · rw [if_neg h]

/-! ## The edge loop -/

/-- The steps of a loop are at one cusp. -/
theorem cuspAt_step (L : T.CuspLoop) (i : Fin (L.n + 1)) :
    cuspOf T (L.step i) = cuspOf T (L.step 0) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have e : i.succ = i.castSucc + 1 := i.coeSucc_eq_succ.symm
    rw [← ih, e, cuspOf, L.vertex_step_succ,
      show (L.step (i.castSucc + 1)).1 = (T.neighbourSide (L.step i.castSucc).1
        ((L.step i.castSucc).2 3)).1 from congrArg Prod.fst (L.tet_step_succ i.castSucc :)]
    exact cuspAt_gluingPerm T ((L.step i.castSucc).2.injective.ne (by decide))

theorem exp_succ {N : ℕ} (k : Fin (N + 1)) :
    Circle.exp (2 * Real.pi * (((k + 1 : Fin (N + 1)) : ℕ) / (N + 1))) =
      Circle.exp (2 * Real.pi * (((k : ℕ) + 1) / (N + 1))) := by
  have h : ((N : ℝ) + 1) ≠ 0 := by positivity
  by_cases hk : k = Fin.last N
  · subst hk
    simp [div_self h]
  · rw [Fin.val_add_one, if_neg hk]
    push_cast
    rfl

/-- **A normal loop on the cusps is freely homotopic in its torus to an edge loop.** -/
theorem exists_edgeLoop (L : T.CuspLoop) {x : M} {γ : Path x x} (hγ : L.IsRealization γ) :
    ∃ (m : ℕ) (v : Fin (m + 1) → Fin (T.cuspedTriangulation hI).numVertices) (c : C(Circle, M)),
      (T.cuspedTriangulation hI).IsEdgeLoop
          (T.cuspTorus (T.cuspAt (L.step 0).1 ((L.step 0).2 0))) v c ∧
        c.HomotopicWith γ.circleMap
          fun l => ∀ θ, l θ ∈ T.cuspTorus (T.cuspAt (L.step 0).1 ((L.step 0).2 0)) := by
  obtain ⟨H, hH, hH0⟩ := exists_circle_homotopy γ (fun i => bendMap T (L.step i))
    (fun i u => (homeo_mk_congr rfl (bendShape_zero _ u)).trans (hγ i u).symm)
    fun i r u hu => bendMap_of_end T _ r u hu
  have htorus : ∀ r z, H (r, z) ∈ T.cuspTorus (cuspOf T (L.step 0)) := fun r z => by
    obtain ⟨i, u, rfl⟩ := exists_pieceTime_eq L.n z
    rw [hH, ← cuspAt_step T L i]
    exact bendMap_mem_cuspTorus T hI _ _
  let c : C(Circle, M) := ⟨fun z => H (1, z), by fun_prop⟩
  let step : Fin (4 * L.n + 3 + 1) → Flag T := fun k => L.step ⟨k / 4, by omega⟩
  let quarter : Fin (4 * L.n + 3 + 1) → Fin 4 := fun k => ⟨k % 4, Nat.mod_lt _ (by norm_num)⟩
  let v : Fin (4 * L.n + 3 + 1) → Bool → Fin (T.cuspedTriangulation hI).numVertices :=
    fun k e => numbering T (quarterVertex T (step k) (quarter k) e)
  have hc : ∀ (k : Fin (4 * L.n + 3 + 1)) (t : I), ∃ u : I,
      (u : ℝ) = ((quarter k : ℕ) + (t : ℝ)) / 4 ∧
        c (Circle.exp (2 * Real.pi * (((k : ℕ) + (t : ℝ)) / ((4 * L.n + 3 : ℕ) + 1)))) =
          bendMap T (step k) (1, u) := fun k t => by
    have hq : ((quarter k : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ (quarter k).isLt
    refine ⟨⟨((quarter k : ℕ) + (t : ℝ)) / 4,
        by linarith [t.2.1, Nat.cast_nonneg (α := ℝ) (quarter k : ℕ)],
      by linarith [t.2.2]⟩, rfl, ?_⟩
    refine Eq.trans (congrArg c (congrArg Circle.exp ?_)) (hH ⟨k / 4, by omega⟩ 1 _)
    simp only [pieceTime, quarter]
    have hk : ((k : ℕ) : ℝ) = 4 * ((k / 4 : ℕ) : ℝ) + ((k % 4 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod (k : ℕ) 4).symm
    rw [hk]
    push_cast
    field_simp
    ring
  have hend : ∀ (k : Fin (4 * L.n + 3 + 1)) (e : Bool), c (Circle.exp (2 * Real.pi *
      (((k : ℕ) + if e then 1 else 0) / ((4 * L.n + 3 : ℕ) + 1)))) =
      (T.cuspedTriangulation hI).vertex (v k e) := fun k e => by
    obtain ⟨u, hu, he⟩ := hc k (if e then 1 else 0)
    have e' : (((if e then 1 else 0 : I)) : ℝ) = if e then 1 else 0 := by cases e <;> simp
    rw [e'] at he hu
    exact he.trans (bendMap_eq_vertex T hI (step k) (quarter k) e hu)
  have hnext : ∀ k, v k true = v (k + 1) false := fun k => by
    refine (T.cuspedTriangulation hI).vertex_injective ?_
    rw [← hend, ← hend]
    simp only [if_true, Bool.false_eq_true, if_false, add_zero]
    rw [exp_succ]
  refine ⟨4 * L.n + 3, fun k => v k false, c, fun k => ?_, ?_⟩
  · simp only [← hnext k]
    refine ⟨quarterVertex_mem_faces T hI _ _, ?_, ?_, fun t => ?_⟩
    · refine (carrier_quarter_subset T hI (step k) (quarter k)).trans (Eq.subset ?_)
      exact congrArg _ (cuspAt_step T L _)
    · simpa using hend k false
    · obtain ⟨u, hu, he⟩ := hc k t
      rw [he]
      exact bendMap_mem_carrier T hI (step k) (quarter k) t hu
  · refine ContinuousMap.HomotopicWith.symm ⟨⟨⟨H, fun z => hH0 z, fun z => rfl⟩, fun r θ => ?_⟩⟩
    exact htorus r θ

end TuraevViro.GluedTetrahedra.CuspedTriangulation
