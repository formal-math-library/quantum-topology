/-
The surface and the spheres of a surface that is cut twice.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.MarkTransport
import Canon.Lemmas.FurtherTheory.FRSGluing.TwicePieces

/-!
# The surface and the spheres of a surface that is cut twice

If `S ⊔ H` is `E` cut twice, then `S` is `E` cut along the circles, with the points `(U i, +)` and
`(U' i, +)` on the hemispheres, and `H` is a number of round spheres.

## Main results

* `FurtherTheory.FRSGluing.TwiceCut.pieces`, `FurtherTheory.FRSGluing.TwiceCut.isTwicePieces`.
* `FurtherTheory.FRSGluing.TwiceCut.isMarked`, `FurtherTheory.FRSGluing.TwiceCut.isSpheres`.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT.FRS (pole side)
open DefectTQFT.RoundSphere
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

theorem halfTurn_mem_polarCap {ε : ℝ} {b : Bool} {u : S2} (hu : u ∈ polarCap ε b) :
    halfTurn u ∈ polarCap ε !b := by
  have h : -ε < side b * height u := hu
  show -ε < side (!b) * height (halfTurn u)
  rw [height_halfTurn]
  cases b <;> simpa [side] using h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E S H : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ} {U U' : ι → C}

namespace TwiceCut

variable (T : TwiceCut E f ε U U' S H)

theorem rest_notMem {x : E.surface.carrier} (hx : x ∉ equators f) : T.first.rest x ∉
    equators fun i u => T.first.cap i false (halfTurn u) := fun h => by
  obtain ⟨j, v, hv, e⟩ := mem_equators_iff.1 h
  exact T.first.toPieces.rest_ne_cap hx (i := j) (b := false) (u := halfTurn v) (by simp [hv])
    e.symm

theorem upper_notMem {i : ι} {u : S2} (hu : u ∈ polarCap ε true) : T.first.cap i true u ∉
    equators fun i u => T.first.cap i false (halfTurn u) := fun h => by
  obtain ⟨j, v, hv, e⟩ := mem_equators_iff.1 h
  have := (T.first.cap_injective j i false true _ (mem_polarCap_of_nonneg T.first.width.1
    (by simp [hv])) u hu e).2.1
  exact Bool.noConfusion this

theorem lower_notMem {i : ι} {u : S2} (hu : u ∈ polarCap ε false) (h0 : height u ≠ 0) :
    T.first.cap i false u ∉ equators fun i u => T.first.cap i false (halfTurn u) := fun h => by
  obtain ⟨j, v, hv, e⟩ := mem_equators_iff.1 h
  have := (T.first.cap_injective j i false false _ (mem_polarCap_of_nonneg T.first.width.1
    (by simp [hv])) u hu e).2.2
  exact h0 (by rw [← this, height_halfTurn, hv, neg_zero])

/-- The surface `S` is `E` cut along the circles. -/
@[simps rest cap]
def pieces : CutPieces (M := E.surface) f ε S.surface where
  finite_index := T.first.toPieces.finite_index
  width := T.first.width
  collar_oriented := T.first.collar_oriented
  collar_injective := T.first.collar_injective
  rest := T.rest
  cap := T.cap
  rest_oriented x hx := by
    refine isOrientedAt_inl_comp_iff (P := H.surface).1 (IsOrientedAt.congr
      ((T.second.rest_oriented _ (T.rest_notMem hx)).comp (T.first.rest_oriented x hx)) ?_)
    filter_upwards [T.first.toPieces.isClosed_equators.isOpen_compl.mem_nhds hx] with y hy
    exact T.second_rest y hy
  rest_injOn x hx y hy h := by
    refine T.first.rest_injOn hx hy (T.second.rest_injOn (T.rest_notMem hx) (T.rest_notMem hy) ?_)
    rw [T.second_rest x hx, T.second_rest y hy, h]
  cap_oriented i b u hu := by
    refine isOrientedAt_inl_comp_iff (P := H.surface).1 ?_
    cases b
    · refine IsOrientedAt.congr ((T.second.cap_oriented i true _ (halfTurn_mem_polarCap hu)).comp
        (isOrientedAt_halfTurn u)) ?_
      filter_upwards [(CutPieces.isOpen_polarCap ε false).mem_nhds hu] with v hv
      exact T.second_lower i v hv
    · refine IsOrientedAt.congr ((T.second.rest_oriented _ (T.upper_notMem hu)).comp
        (T.first.cap_oriented i true u hu)) ?_
      filter_upwards [(CutPieces.isOpen_polarCap ε true).mem_nhds hu] with v hv
      exact T.second_upper i v hv
  cap_injective i j b c u hu v hv h := by
    have h' := congrArg (Sum.inl (β := H.surface.carrier)) h
    cases b <;> cases c
    · rw [← T.second_lower i u hu, ← T.second_lower j v hv] at h'
      obtain ⟨h1, -, h2⟩ := T.second.cap_injective i j true true _ (halfTurn_mem_polarCap hu) _
        (halfTurn_mem_polarCap hv) h'
      exact ⟨h1, rfl, halfTurn_injective h2⟩
    · rw [← T.second_lower i u hu, ← T.second_upper j v hv] at h'
      have := ((T.second.overlap _ (T.upper_notMem hv) i true _ (halfTurn_mem_polarCap hu)).1
        h'.symm).2
      rw [halfTurn_halfTurn] at this
      exact Bool.noConfusion (T.first.cap_injective j i true false v hv u hu this).2.1
    · rw [← T.second_upper i u hu, ← T.second_lower j v hv] at h'
      have := ((T.second.overlap _ (T.upper_notMem hu) j true _ (halfTurn_mem_polarCap hv)).1 h').2
      rw [halfTurn_halfTurn] at this
      exact Bool.noConfusion (T.first.cap_injective i j true false u hu v hv this).2.1
    · rw [← T.second_upper i u hu, ← T.second_upper j v hv] at h'
      exact T.first.cap_injective i j true true u hu v hv
        (T.second.rest_injOn (T.upper_notMem hu) (T.upper_notMem hv) h')
  overlap x hx i b u hu := by
    cases b
    · refine Iff.trans (b := T.second.rest (T.first.rest x) = T.second.cap i true (halfTurn u))
        ?_ ?_
      · rw [T.second_rest x hx, T.second_lower i u hu]
        exact Sum.inl_injective.eq_iff.symm
      · rw [T.second.overlap _ (T.rest_notMem hx) i true _ (halfTurn_mem_polarCap hu),
          halfTurn_halfTurn, T.first.overlap x hx i false u hu]
        simp [side]
    · refine Iff.trans (b := T.second.rest (T.first.rest x) = T.second.rest (T.first.cap i true u))
        ?_ ?_
      · rw [T.second_rest x hx, T.second_upper i u hu]
        exact Sum.inl_injective.eq_iff.symm
      · rw [T.second.rest_injOn.eq_iff (T.rest_notMem hx) (T.upper_notMem hu),
          T.first.overlap x hx i true u hu]
  cover y := by
    rcases T.second.cover (Sum.inl y) with ⟨x₁, hx₁, h⟩ | ⟨i, b, v, hv, h⟩
    · rcases T.first.toPieces.rest_or_cap x₁ with ⟨x, hx, rfl⟩ | ⟨i, b, u, hu, rfl⟩
      · exact Or.inl ⟨x, hx, Sum.inl_injective ((T.second_rest x hx).symm.trans h)⟩
      · have hu' := mem_polarCap_of_nonneg T.first.width.1 hu
        cases b
        · have h0 : height u ≠ 0 := fun h0 => hx₁ (mem_equators_iff.2
            ⟨i, halfTurn u, by simp [h0], by simp⟩)
          have hneg : height u < 0 := lt_of_le_of_ne (by simpa [side] using hu) h0
          exact absurd ((T.second_south i u hneg).symm.trans h) (by simp)
        · exact Or.inr ⟨i, true, u, hu', Sum.inl_injective ((T.second_upper i u hu').symm.trans h)⟩
    · cases b
      · have h1 := T.second_north i (halfTurn v) (by
          have h2 : -ε < side false * height v := hv
          simpa [side] using h2)
        rw [halfTurn_halfTurn, h] at h1
        exact absurd h1 (by simp)
      · have h1 := T.second_lower i (halfTurn v) (halfTurn_mem_polarCap (b := true) hv)
        rw [halfTurn_halfTurn, h] at h1
        exact Or.inr ⟨i, false, halfTurn v, halfTurn_mem_polarCap (b := true) hv,
          (Sum.inl_injective h1).symm⟩

theorem isTwicePieces :
    IsTwicePieces T.pieces T.sphere T.first.toPieces T.second.toPieces where
  rest := T.second_rest
  upper := T.second_upper
  lower := T.second_lower
  south := T.second_south
  north := T.second_north

/-- A marked point of the surface after the first cut is one of `S ⊔ H`. -/
theorem hasMark_second {g : S2 → T.middle.surface.carrier} {b : Bool} {s : Bool} {V : C}
    (hg : IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := T.middle.surface) g
      (ofSpace (pole b)))
    (hn : g (ofSpace (pole b)) ∉ equators fun i u => T.first.cap i false (halfTurn u))
    (h : HasMark T.middle (g (ofSpace (pole b))) s (poleVec (M := T.middle.surface) g b) V) :
    HasMark (S.sum H) (T.second.rest (g (ofSpace (pole b)))) s
      (poleVec (M := (S.sum H).surface) (T.second.rest ∘ g) b) V := by
  have h' := h.map T.second.marks_old
  rwa [mfderiv_poleVec (M := T.middle.surface) (N := (S.sum H).surface)
    (T.second.rest_oriented _ hn).mdifferentiableAt hg.mdifferentiableAt] at h'

theorem south_pole_lt : height (ofSpace (pole false)) < 0 := by
  rw [height, spacePoint_ofSpace_of_sqLength (sqLength_pole false)]
  simp [pole]

theorem north_pole_pos : 0 < height (ofSpace (pole true)) := by
  rw [height, spacePoint_ofSpace_of_sqLength (sqLength_pole true)]
  simp [pole]

/-- The marked points after the two cuts. -/
theorem mark_cases {m : MarkedPoint C (S.sum H).surface} (hm : m ∈ (S.sum H).marks) :
    (∃ m' ∈ E.marks, m.pt = Sum.inl (T.rest m'.pt)) ∨
      (∃ i b, m.pt = Sum.inl (T.cap i b (ofSpace (pole b)))) ∨
      ∃ i b, m.pt = Sum.inr (T.sphere i (ofSpace (pole b))) := by
  have hε := T.first.width.1
  rcases T.second.marks_only m hm with ⟨m₁, hm₁, h⟩ | ⟨i, b, h⟩
  · rcases T.first.marks_only m₁ hm₁ with ⟨m', hm', h'⟩ | ⟨i, b, h'⟩
    · rw [h', T.second_rest _ (T.first.marks_notMem m' hm')] at h
      exact Or.inl ⟨m', hm', h⟩
    · cases b
      · rw [h', T.second_south i _ south_pole_lt] at h
        exact Or.inr (Or.inr ⟨i, false, h⟩)
      · rw [h', T.second_upper i _ (pole_mem_polarCap hε true)] at h
        exact Or.inr (Or.inl ⟨i, true, h⟩)
  · cases b
    · have e := T.second_north i (ofSpace (pole true)) (by linarith [north_pole_pos])
      rw [halfTurn_pole] at e
      exact Or.inr (Or.inr ⟨i, true, h.trans e⟩)
    · have e := T.second_lower i _ (pole_mem_polarCap hε false)
      rw [halfTurn_pole] at e
      exact Or.inr (Or.inl ⟨i, false, h.trans e⟩)

/-- The surface `H` consists of round spheres. -/
theorem isSpheres : IsSpheres T.sphere U U' where
  oriented i u := by
    refine isOrientedAt_inr_comp_iff (N := S.surface).1 ?_
    rcases lt_or_ge (height u) 0 with h | h
    · have hu : u ∈ polarCap ε false := mem_polarCap_of_nonneg T.first.width.1 (by
        simpa [side] using h.le)
      refine IsOrientedAt.congr ((T.second.rest_oriented _ (T.lower_notMem hu h.ne)).comp
        (T.first.cap_oriented i false u hu)) ?_
      filter_upwards [(isOpen_lt continuous_height continuous_const).mem_nhds h] with v hv
      exact T.second_south i v hv
    · have hu : -ε < height u := by linarith [T.first.width.1]
      refine IsOrientedAt.congr ((T.second.cap_oriented i false (halfTurn u) (by
        show -ε < side false * height (halfTurn u)
        simpa [side] using hu)).comp (isOrientedAt_halfTurn u)) ?_
      filter_upwards [(isOpen_lt continuous_const continuous_height).mem_nhds hu] with v hv
      exact T.second_north i v hv
  injective i j u v h := by
    have h' := congrArg (Sum.inr (α := S.surface.carrier)) h
    have key : ∀ {i u}, 0 ≤ height u → -ε < height u ∧ halfTurn u ∈ polarCap ε false ∧
        T.second.cap i false (halfTurn u) = Sum.inr (T.sphere i u) := fun {i u} h0 => by
      have hu : -ε < height u := by linarith [T.first.width.1]
      exact ⟨hu, by
        show -ε < side false * height (halfTurn u)
        simpa [side] using hu, T.second_north i u hu⟩
    have key' : ∀ {u}, height u < 0 → u ∈ polarCap ε false := fun {u} h0 =>
      mem_polarCap_of_nonneg T.first.width.1 (by simpa [side] using h0.le)
    have mixed : ∀ {i j u v}, height u < 0 → 0 ≤ height v →
        (Sum.inr (T.sphere i u) : S.surface.carrier ⊕ H.surface.carrier) ≠
          Sum.inr (T.sphere j v) := by
      intro i j u v hu hv h
      obtain ⟨-, hv2, hv3⟩ := key (i := j) hv
      rw [← T.second_south i u hu, ← hv3] at h
      have := ((T.second.overlap _ (T.lower_notMem (key' hu) hu.ne) j false _ hv2).1 h).1
      simp only [side, height_halfTurn, Bool.false_eq_true, if_false] at this
      linarith
    rcases lt_or_ge (height u) 0 with hu | hu <;> rcases lt_or_ge (height v) 0 with hv | hv
    · rw [← T.second_south i u hu, ← T.second_south j v hv] at h'
      obtain ⟨h1, -, h2⟩ := T.first.cap_injective i j false false u (key' hu) v (key' hv)
        (T.second.rest_injOn (T.lower_notMem (key' hu) hu.ne) (T.lower_notMem (key' hv) hv.ne) h')
      exact ⟨h1, h2⟩
    · exact absurd h' (mixed hu hv)
    · exact absurd h'.symm (mixed hv hu)
    · obtain ⟨-, hu2, hu3⟩ := key (i := i) hu
      obtain ⟨-, hv2, hv3⟩ := key (i := j) hv
      rw [← hu3, ← hv3] at h'
      obtain ⟨h1, -, h2⟩ := T.second.cap_injective i j false false _ hu2 _ hv2 h'
      exact ⟨h1, halfTurn_injective h2⟩
  surjective y := by
    rcases T.second.cover (Sum.inr y) with ⟨x₁, hx₁, h⟩ | ⟨i, b, v, hv, h⟩
    · rcases T.first.toPieces.rest_or_cap x₁ with ⟨x, hx, rfl⟩ | ⟨i, b, u, hu, rfl⟩
      · exact absurd ((T.second_rest x hx).symm.trans h) (by simp)
      · cases b
        · have h0 : height u ≠ 0 := fun h0 => hx₁ (mem_equators_iff.2
            ⟨i, halfTurn u, by simp [h0], by simp⟩)
          have hneg : height u < 0 := lt_of_le_of_ne (by simpa [side] using hu) h0
          exact ⟨i, u, Sum.inr_injective ((T.second_south i u hneg).symm.trans h)⟩
        · exact absurd ((T.second_upper i u (mem_polarCap_of_nonneg T.first.width.1 hu)).symm.trans
            h) (by simp)
    · cases b
      · have h1 := T.second_north i (halfTurn v) (by
          have h2 : -ε < side false * height v := hv
          simpa [side] using h2)
        rw [halfTurn_halfTurn, h] at h1
        exact ⟨i, halfTurn v, (Sum.inr_injective h1).symm⟩
      · have h1 := T.second_lower i (halfTurn v) (halfTurn_mem_polarCap (b := true) hv)
        rw [halfTurn_halfTurn, h] at h1
        exact absurd h1 (by simp)
  marks i b := by
    refine (hasMark_inr_pole_iff (S := S)).1 ?_
    cases b
    · have hp := pole_mem_polarCap T.first.width.1 false
      have h := T.hasMark_second (T.first.cap_oriented i false _ hp)
        (T.lower_notMem hp south_pole_lt.ne) (T.first.marks_new i false)
      rwa [T.second_south i _ south_pole_lt, poleVec_congr (M := (S.sum H).surface)
        (g' := fun u => Sum.inr (T.sphere i u)) (by
          filter_upwards [(isOpen_lt continuous_height continuous_const).mem_nhds south_pole_lt]
            with v hv using T.second_south i v hv)] at h
    · have h0 : -ε < height (ofSpace (pole true)) := by linarith [north_pole_pos, T.first.width.1]
      have h := T.second.marks_new i false
      have e := T.second_north i _ h0
      rw [halfTurn_pole] at e
      have hv := poleVec_comp_halfTurn (M := (S.sum H).surface) (g := T.second.cap i false)
        (b := true) (T.second.cap_oriented i false _
          (pole_mem_polarCap T.first.width.1 false)).mdifferentiableAt
      rw [poleVec_congr (M := (S.sum H).surface) (g' := fun u => Sum.inr (T.sphere i u)) (by
          filter_upwards [(isOpen_lt continuous_const continuous_height).mem_nhds h0]
            with v hv using T.second_north i v hv)] at hv
      rw [hv, ← e]
      exact h
  marks_only m hm := by
    rcases T.mark_cases (m := m.inr) (Or.inr ⟨m, hm, rfl⟩) with ⟨m', -, h⟩ | ⟨i, b, h⟩ | ⟨i, b, h⟩
    · exact absurd (show (Sum.inr m.pt : S.surface.carrier ⊕ H.surface.carrier) = _ from h)
        (by simp)
    · exact absurd (show (Sum.inr m.pt : S.surface.carrier ⊕ H.surface.carrier) = _ from h)
        (by simp)
    · exact ⟨i, b, Sum.inr_injective h⟩

/-- The marked points of `S` are those of `E` and the points `(U i, +)` and `(U' i, +)`. -/
theorem isMarked : T.pieces.IsMarked (fun _ => false) fun i b => if b then U i else U' i where
  notMem := T.first.marks_notMem
  old m hm := by
    have hn := T.first.marks_notMem m hm
    have h := (T.first.marks_old m hm).map T.second.marks_old
    refine hasMark_inl_iff (H := H).1 ?_
    have e : T.second.rest ∘ T.first.rest =ᶠ[𝓝 m.pt] fun x => Sum.inl (T.rest x) := by
      filter_upwards [T.first.toPieces.isClosed_equators.isOpen_compl.mem_nhds hn] with y hy
      exact T.second_rest y hy
    have h1 := mfderiv_comp (g := T.second.rest) (f := T.first.rest) m.pt
      (T.second.rest_oriented _ (T.rest_notMem hn)).mdifferentiableAt
      (T.first.rest_oriented _ hn).mdifferentiableAt
    have h2 : mfderiv (𝓡 2) (𝓡 2) T.second.rest (T.first.rest m.pt)
        (mfderiv (𝓡 2) (𝓡 2) T.first.rest m.pt m.vec) =
          mfderiv (𝓡 2) (𝓡 2) T.rest m.pt m.vec := by
      have h3 := congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
        A m.vec) (h1.symm.trans (e.mfderiv_eq.trans
          (mfderiv_inl_comp (M' := H.surface.carrier) T.rest m.pt)))
      exact h3
    rw [h2, T.second_rest _ hn] at h
    exact h
  new i b := by
    have hε := T.first.width.1
    refine (hasMark_inl_pole_iff (H := H) (g := T.cap i b)).1 ?_
    cases b
    · have hp := pole_mem_polarCap hε false
      have h := T.second.marks_new i true
      have e := T.second_lower i _ hp
      rw [halfTurn_pole] at e
      have hv := poleVec_comp_halfTurn (M := (S.sum H).surface) (g := T.second.cap i true)
        (b := false) (T.second.cap_oriented i true _ (pole_mem_polarCap hε true)).mdifferentiableAt
      rw [poleVec_congr (M := (S.sum H).surface) (g' := fun u => Sum.inl (T.cap i false u)) (by
          filter_upwards [(CutPieces.isOpen_polarCap ε false).mem_nhds hp]
            with v hv using T.second_lower i v hv)] at hv
      rw [hv, ← e]
      exact h
    · have hp := pole_mem_polarCap hε true
      have h := T.hasMark_second (T.first.cap_oriented i true _ hp) (T.upper_notMem hp)
        (T.first.marks_new i true)
      rwa [T.second_upper i _ hp, poleVec_congr (M := (S.sum H).surface)
        (g' := fun u => Sum.inl (T.cap i true u)) (by
          filter_upwards [(CutPieces.isOpen_polarCap ε true).mem_nhds hp]
            with v hv using T.second_upper i v hv)] at h
  only m hm := by
    rcases T.mark_cases (m := m.inl) (Or.inl ⟨m, hm, rfl⟩) with ⟨m', hm', h⟩ | ⟨i, b, h⟩ | ⟨i, b, h⟩
    · exact Or.inl ⟨m', hm', Sum.inl_injective h⟩
    · exact Or.inr ⟨i, b, Sum.inl_injective h⟩
    · exact absurd (show (Sum.inl m.pt : S.surface.carrier ⊕ H.surface.carrier) = _ from h)
        (by simp)

end TwiceCut

end FurtherTheory.FRSGluing

end
