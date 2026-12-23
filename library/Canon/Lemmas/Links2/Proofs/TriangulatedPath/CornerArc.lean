/-
The paths around a cusp in the proofs and the official corner arcs.
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.AroundCusp
import Canon.Lemmas.Links2.TriangulatedPath.Route
import Canon.Published2.TriangulatedPath.CornerArc

/-!
# Paths around a cusp and corner arcs

In a surface glued from ideal triangles the proofs follow paths around a cusp on the boundary, from
the boundary side that leaves it to the one that arrives at it.  Up to homotopy with fixed ends
these are the official corner arcs.

## Main result

* `Published2.Links.CornerArc.isAroundCusp_iff`: the two notions agree.
-/

open Set unitInterval Surface Surface.IdealRealization Surface.ClosurePattern
  Published2.TriangulatedPath

noncomputable section

namespace Published2.Links.CornerArc

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E}

section Triangulation

variable {S : Type*} [TopologicalSpace S] {T : IdealTriangulation S F E} {n : ℕ} {a : ℕ → F}
  {k : ℕ → Fin 3}

/-- Along corners that are glued one after the other a path can turn left all the time. -/
theorem exists_hasRoute (h : ∀ j < n, (a j, k j + 2) ≠ (a (j + 1), k (j + 1)) ∧
      T.side (a j) (k j + 2) = T.side (a (j + 1)) (k (j + 1)))
    {x y : idealTriangle} (hx : (x : Fin 3 → ℝ) (k 0 + 2) = 0) (hy : (y : Fin 3 → ℝ) (k n + 1) = 0)
    {p q : S} (hp : T.faceMap (a 0) x = p) (hq : T.faceMap (a n) y = q) :
    ∃ γ : Path p q, HasRoute T γ ((List.range (n + 1)).map fun j => (a j, k j, k j + 2)) := by
  have hs (i : Fin 3) : i ≠ i + 2 := by fin_cases i <;> decide
  induction n generalizing y q with
  | zero =>
    subst hp hq
    exact ⟨_, hasRoute_segment (a 0) hx (by rwa [add_two_add_two]) (hs _)⟩
  | succ n ih =>
    obtain ⟨γ, hγ⟩ := ih (fun j hj => h j (by omega)) (y := triangleMid (k n + 2))
      (by rw [← add_two_add_two]; exact sideAt_add_two _ _) rfl
    have h1 : T.faceMap (a (n + 1)) (triangleMid (k (n + 1))) = T.faceMap (a n)
        (triangleMid (k n + 2)) :=
      (T.sideMid_eq (h n (by omega)).1 (h n (by omega)).2).symm
    subst hq
    obtain ⟨γ', hγ'⟩ : ∃ γ' : Path (T.faceMap (a n) (triangleMid (k n + 2)))
        (T.faceMap (a (n + 1)) y), HasRoute T γ' [(a (n + 1), k (n + 1), k (n + 1) + 2)] := by
      rw [← h1]
      exact ⟨_, hasRoute_segment _ (sideAt_add_two _ _) (by rwa [add_two_add_two]) (hs _)⟩
    rw [List.range_succ, List.map_append]
    refine ⟨γ.trans γ', hγ.trans hγ' fun s hs s' hs' => ?_⟩
    rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat,
      Option.mem_some_iff] at hs
    rw [List.map_singleton, List.head?_cons, Option.mem_some_iff] at hs'
    subst hs hs'
    exact ⟨(h n (by omega)).2, (h n (by omega)).1⟩

/-- A path that turns left all the time goes around the corners of a fan, in the sense of the
proofs. -/
theorem isFanPath_of_hasRoute (hn : 0 < n) {x y : S} {γ : Path x y}
    (h : HasRoute T γ ((List.range n).map fun j => (a j, k j, k j + 2))) :
    IsFanPath T.side n a k fun r => T.toHomeomorph.symm (γ.extend r) := by
  obtain ⟨hc, t, δ, h0, h1, hδ⟩ := h
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range] at h1 hδ
  have hstep (i : ℕ) (hi : i < n - 1) : T.side (a i) (k i + 2) = T.side (a (i + 1)) (k (i + 1)) ∧
      (a i, k i + 2) ≠ (a (i + 1), k (i + 1)) := by
    have := List.isChain_iff_getElem.1 hc i (by simp; omega)
    rwa [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range] at this
  have hpart (i : ℕ) (hi : i < n - 1) :
      (a (i + 1), k (i + 1)) = partner T.side (a i) (k i + 2) :=
    eq_partner T.sideLeTwo (hstep i hi).2.symm (hstep i hi).1.symm
  refine ⟨t, δ, ⟨h0, by rwa [Nat.sub_add_cancel hn], fun i hi => (hδ i (by omega)).1.le,
    fun i hi => (hδ i (by omega)).2.1, fun i hi r hr => ?_,
    fun i hi hb => (hstep i hi).2 (hb (_, _) (hstep i hi).1.symm).symm,
    fun i hi => (congrArg Prod.fst (hpart i hi)).symm, fun i hi => (hδ i (by omega)).2.2.2.1,
    fun i hi => ?_⟩, fun i hi => (hδ i (by omega)).1, ?_, ?_⟩
  · rw [← (hδ i (by omega)).2.2.2.2.2 r hr]
    exact T.toHomeomorph.symm_apply_apply _
  · rw [← hpart i hi]
    exact (hδ (i + 1) (by omega)).2.2.1
  · have := (hδ 0 hn).2.2.1
    rwa [h0] at this
  · have := (hδ (n - 1) (by omega)).2.2.2.1
    rwa [Nat.sub_add_cancel hn, h1, add_two_add_two] at this

end Triangulation

variable [Finite F] [hs : Fact (SideLeTwo side)]

omit [Finite F] in
/-- The corners at one ideal vertex have one cusp in the double of the surface. -/
theorem base_eq_of_mk_eq {c c' : F × Fin 3}
    (h : Quot.mk (CornerGlued side) c = Quot.mk (CornerGlued side) c') :
    CuspCycle.base (doublePerm hs.out) (Sum.inl c.1, c.2) =
      CuspCycle.base (doublePerm hs.out) (Sum.inl c'.1, c'.2) := by
  refine congrArg (Quot.lift (fun c : F × Fin 3 =>
    CuspCycle.base (doublePerm hs.out) (Sum.inl c.1, c.2)) fun p q ⟨hne, he⟩ => ?_) h
  have h1 : doublePerm hs.out (Sum.inl q.1, q.2) = (Sum.inl p.1, p.2) := by
    refine (cornerPerm_doubleSide_inl hs.out _ _ fun hb => hne (hb _ he)).trans ?_
    rw [← eq_partner hs.out hne he]
  rw [← h1, CuspCycle.base_apply]

/-- Only one boundary side leaves an ideal vertex. -/
theorem eq_of_mk_eq {b b' : BoundarySide side}
    (h : Quot.mk (CornerGlued side) b.1 = Quot.mk (CornerGlued side) b'.1) : b = b' := by
  obtain ⟨_, n, a, k, hF, hb⟩ := exists_isBoundaryFan_first hs.out b
  obtain ⟨_, n', a', k', hF', hb'⟩ := exists_isBoundaryFan_first hs.out b'
  have h1 := (hF.eq_of_base_eq hF' hF.pos hF'.pos
    (base_eq_of_mk_eq (c := (a 0, k 0)) (c' := (a' 0, k' 0)) (by rwa [hb, hb']))).2 0 hF.pos
  exact Subtype.ext (by rw [← hb, ← hb', h1.1, h1.2])

/-- A path of left turns around an ideal vertex on the boundary, from a boundary edge to a boundary
edge, passes through all corners of the fan of this vertex. -/
theorem eq_fan {c₀ : (F ⊕ F) × Fin 3} {n : ℕ} {a : ℕ → F} {k : ℕ → Fin 3}
    (hF : IsBoundaryFan hs.out c₀ n a k) {b : BoundarySide side} (hb : (a 0, k 0) = b.1)
    {l : List (F × Fin 3 × Fin 3)} (hl : l ≠ [])
    (hc : l.IsChain fun s s' => side s.1 s.2.2 = side s'.1 s'.2.1 ∧ (s.1, s.2.2) ≠ (s'.1, s'.2.1))
    (h₀ : IsBoundarySide side (l.head hl).1 (l.head hl).2.1)
    (h₁ : IsBoundarySide side (l.getLast hl).1 (l.getLast hl).2.2)
    (hv : ∀ s ∈ l, Quot.mk (CornerGlued side) (s.1, s.2.1) = Quot.mk (CornerGlued side) b.1 ∧
      s.2.2 = s.2.1 + 2) :
    l = (List.range n).map fun j => (a j, k j, k j + 2) := by
  have key (i : ℕ) (hi : i < l.length) : i < n ∧ l[i] = (a i, k i, k i + 2) := by
    induction i with
    | zero =>
      refine ⟨hF.pos, ?_⟩
      have h2 := hv _ (l.getElem_mem hi)
      rw [List.head_eq_getElem] at h₀
      have h3 := congrArg Subtype.val (eq_of_mk_eq (b := ⟨(l[0].1, l[0].2.1), h₀⟩) (b' := b) h2.1)
      obtain ⟨e1, e2⟩ := Prod.mk.inj (h3.trans hb.symm)
      exact Prod.ext e1 (Prod.ext e2 (by rw [h2.2, e2]))
    | succ i ih =>
      obtain ⟨hin, e⟩ := ih (by omega)
      obtain ⟨h2, h3⟩ := List.isChain_iff_getElem.1 hc i hi
      rw [e] at h2 h3
      have h4 : i + 1 < n := by
        by_contra h
        obtain rfl : i = n - 1 := by omega
        exact h3 (hF.last _ h2.symm).symm
      have h5 := eq_partner hs.out h3.symm h2.symm
      rw [hF.partner_eq i h4] at h5
      obtain ⟨e1, e2⟩ := Prod.mk.inj h5
      exact ⟨h4, Prod.ext e1 (Prod.ext e2 (by rw [(hv _ (l.getElem_mem hi)).2, e2]))⟩
  have hpos := List.length_pos_iff.2 hl
  have hn : l.length = n := by
    obtain ⟨h2, h3⟩ := key (l.length - 1) (by omega)
    rw [List.getLast_eq_getElem, h3] at h₁
    by_contra h
    exact hF.not_isBoundarySide (l.length - 1) (by omega) h₁
  refine List.ext_getElem (by simp [hn]) fun i hi _ => ?_
  rw [(key i hi).2, List.getElem_map, List.getElem_range]

omit [Finite F] hs in
/-- A boundary side is the only side on its edge. -/
theorem isBoundaryEdge_iff {S : Type*} [TopologicalSpace S] {T : IdealTriangulation S F E} {f : F}
    {k : Fin 3} : T.IsBoundaryEdge (T.side f k) ↔ IsBoundarySide T.side f k :=
  ⟨fun ⟨_, _, h⟩ q hq => (h q hq).trans (h (f, k) rfl).symm, fun h => ⟨(f, k), rfl, h⟩⟩

/-- In a surface glued from finitely many ideal triangles, a path is around the cusp that the
boundary side `b` leaves, in the sense of the proofs, exactly when on `[0, 1]` it is an official
corner arc at this ideal vertex. -/
theorem isAroundCusp_iff (hsurj : ∀ e : E, ∃ f k, side f k = e) (b : BoundarySide side)
    (g : ℝ → IdealRealization side) :
    IsAroundCusp b g ↔ ∃ γ : Path (g 0) (g 1), (∀ s : I, γ s = g s) ∧
      IsCornerArc (IdealTriangulation.ofSide side hsurj hs.out)
        ((IdealTriangulation.ofSide side hsurj hs.out).vertex b.1.1 b.1.2) γ := by
  constructor
  · rintro ⟨c₀, n, a, k, g', h₁, h₂, hF, hb, hg', i₁, i₂, hh⟩
    have hn := Nat.sub_add_cancel hF.pos
    obtain ⟨H⟩ := id hh
    have e (s : I) (hs : s ∈ ({0, 1} : Set I)) : g' s = g s := by
      rw [← i₁, ← i₂]
      exact (H.eq_fst 1 hs).symm.trans (H.apply_one s)
    have e0 : g' 0 = g 0 := e 0 (Or.inl rfl)
    have e1 : g' 1 = g 1 := e 1 (Or.inr rfl)
    obtain ⟨t, x, hx, -, hx0, hx1⟩ := id hg'
    obtain ⟨γ', hγ'⟩ := exists_hasRoute (T := IdealTriangulation.ofSide side hsurj hs.out)
      (n := n - 1) (a := a) (k := k) (fun j hj => ⟨(hF.side_eq (by omega)).1.symm,
        (hF.side_eq (by omega)).2.symm⟩) hx0 hx1
      ((hx.eq_mk 0 (Nat.zero_le _) 0 ⟨hx.start.le,
        (hx.time_mem (i := 0 + 1) (by omega)).1⟩).symm.trans e0)
      ((hx.eq_mk (n - 1) le_rfl 1 ⟨(hx.time_mem (i := n - 1) (by omega)).2,
        hx.finish.ge⟩).symm.trans e1)
    rw [hn] at hγ'
    have hv (j : ℕ) (hj : j < n) :
        Quot.mk (CornerGlued side) (a j, k j) = Quot.mk (CornerGlued side) b.1 := by
      induction j with
      | zero => rw [hb]
      | succ j ih =>
        have h : CornerGlued side (a (j + 1), k (j + 1)) (a j, k j) := hF.side_eq hj
        exact (Quot.sound h).trans (ih (by omega))
    have hhom := hg'.homotopicRel hs.out (isFanPath_of_hasRoute hF.pos hγ') hF.first hF.last
      (e0.trans γ'.extend_zero.symm) (e1.trans γ'.extend_one.symm) i₁ (c' := γ'.toContinuousMap)
      fun s => (γ'.extend_apply s.2).symm
    refine ⟨⟨h₂, i₂ 0, i₂ 1⟩, i₂, γ', _, by simp [hF.pos.ne'], hh.symm.trans hhom, hγ', ?_, ?_,
      fun s hs' => ?_⟩
    · rw [List.head_eq_getElem, List.getElem_map, List.getElem_range]
      exact isBoundaryEdge_iff.2 hF.first
    · rw [List.getLast_eq_getElem, List.getElem_map, List.getElem_range, List.length_map,
        List.length_range]
      exact isBoundaryEdge_iff.2 hF.last
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs'
      exact ⟨hv j (List.mem_range.1 hj), rfl⟩
  · rintro ⟨γ, hγ, γ', l, hl, hh, hr, hb₀, hb₁, hv⟩
    obtain ⟨c₀, n, a, k, hF, hb⟩ := exists_isBoundaryFan_first hs.out b
    have e := eq_fan hF hb hl hr.1 (isBoundaryEdge_iff.1 hb₀) (isBoundaryEdge_iff.1 hb₁) hv
    rw [e] at hr
    exact ⟨c₀, n, a, k, γ'.extend, γ'.toContinuousMap, γ.toContinuousMap, hF, hb,
      isFanPath_of_hasRoute hF.pos hr, fun s => (γ'.extend_apply s.2).symm, hγ, hh.symm⟩

end Published2.Links.CornerArc
