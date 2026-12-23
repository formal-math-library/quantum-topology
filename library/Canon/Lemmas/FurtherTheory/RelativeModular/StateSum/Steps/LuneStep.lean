/-
The scalar state sum across a lune H-move.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.CrushSteps
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Moves.Lune
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Steps.NumberedCells
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Steps.PillowLinks
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Steps.PillowNumberings

/-!
# The step of a lune

With positive numberings that agree on the kept tetrahedra the complexes of the two sides of a
lune H-move differ by a lune move of complexes. A class has admissible colourings on both sides
with equal values on the kept edges, so the scalar sums agree.

## Main results

* `SpineCalculus.LuneHMove.exists_lune`: the lune move of the complexes.
* `SpineCalculus.exists_rankedSum_eq_of_luneHMove`: the scalar sum across a lune H-move.
-/

open TuraevViro TuraevViro.GluedTetrahedra RelativeModular
open Equiv (Perm)
open scoped Manifold

universe w₁ w v

noncomputable section

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {L L' : Set M}
  {H : HTriangulation M L} {H' : HTriangulation M L'} {π : H.tri.Tet → Perm (Fin 4)}
  {π' : H'.tri.Tet → Perm (Fin 4)}

namespace LuneHMove

variable (m : LuneHMove H H')

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- An edge of a cut side between named vertices other than the ends of the common edge is not
the common edge. -/
theorem edgeOf_cutSide_ne (p i : Fin 2) {v w : Fin 4} (h : v ≠ w)
    (h01 : ({v, w} : Finset (Fin 4)) ≠ {0, 1}) :
    edgeOf H.tri (m.toZeroTwoMove.cutSide p i).1 (m.toZeroTwoMove.cutMap p i v)
      (m.toZeroTwoMove.cutMap p i w) ≠ m.oldEdge := by
  intro he
  set c := m.toZeroTwoMove.cutMap p i
  have k0 : ∀ j : Fin 2, (0 : Fin 4) ≠ cavityApex j ∧ (1 : Fin 4) ≠ cavityApex j := by decide
  have hold : edgeOf H.tri (m.toZeroTwoMove.cutSide p i).1 (c 0) (c 1) = m.oldEdge := by
    rw [edgeOf_eq_joinEdge (c.injective.ne (by decide)),
      m.toZeroTwoMove.joinEdge_cutSide p i (by decide) (k0 i).1 (k0 i).2,
      m.toZeroTwoMove.joinEdge_outerSide i rfl, oldEdge,
      edgeOf_eq_joinEdge ((m.outerMap 0).injective.ne (by decide))]
    rfl
  have hends := congrArg (edgeEnds H.quasiRegular) (he.trans hold.symm)
  rw [edgeEnds_edgeOf _ (c.injective.ne h), edgeEnds_edgeOf _ (c.injective.ne (by decide)),
    Sym2.eq_iff] at hends
  have hinj : Function.Injective (cornerPoint H.quasiRegular (m.toZeroTwoMove.cutSide p i).1 ∘ c) :=
    (cornerPoint_injective H.quasiRegular _).comp c.injective
  rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h01 (by rw [hinj h1, hinj h2])
  · exact h01 (by rw [hinj h1, hinj h2, Finset.pair_comm])

/-- **The lune move of the complexes.** With numberings that agree on the kept tetrahedra the
larger complex goes to the smaller by a lune move which keeps these, and every edge that remains
is an edge of a kept tetrahedron. -/
theorem exists_lune (hπ : H.tri.IsPositiveNumbering o π) (hπ' : H'.tri.IsPositiveNumbering o π')
    (hkeep : ∀ t, π' (m.keep t).1 = π t) :
    ∃ N : (toTetComplex H' hπ').Lune (toTetComplex H hπ),
      (∀ t, N.tet (.inl t) = (m.keep t).1) ∧
      ∀ x, ∃ t a b, a ≠ b ∧
        (toTetComplex H' hπ').edge (m.keep t).1 a b = N.edge (.inl x) := by
  classical
  obtain ⟨V, hV⟩ := m.exists_vertexEquiv
  obtain ⟨T, hT, hT'⟩ := m.exists_tetEquiv
  obtain ⟨EF, hFk, hFc, hFp, hFi⟩ := m.exists_faceEquiv
  obtain ⟨E, hEh, hEm, hEk, hEo⟩ := m.exists_edgeEquiv
  -- the first tetrahedron is the one with the named vertices `0, 2, 1, 3` in positive order
  obtain ⟨p₀, hp₀⟩ : ∃ p, Perm.sign (π' (m.pillow p)) * Perm.sign (m.label p) = -1 := by
    rcases Int.units_eq_one_or (Perm.sign (π' (m.pillow 0)) * Perm.sign (m.label 0)) with h | h
    · exact ⟨0 + 1, by rw [m.sign_numbering_pillow_succ hπ' 0, h]⟩
    · exact ⟨0, h⟩
  have hcases : ∀ p : Fin 2, p = p₀ ∨ p = p₀ + 1 :=
    (show ∀ q p : Fin 2, p = q ∨ p = q + 1 by decide) p₀
  have hne : p₀ + 1 ≠ p₀ := (show ∀ q : Fin 2, q + 1 ≠ q by decide) p₀
  -- edges and faces that remain
  let fE : (H.tri.Edge ⊕ Unit) ⊕ Unit → H'.tri.Edge := Sum.elim
    (Sum.elim (fun e => if h : e = m.oldEdge then E (.inr (.inl p₀)) else E (.inl ⟨e, h⟩))
      fun _ => E (.inr (.inl (p₀ + 1))))
    fun _ => E (.inr (.inr ()))
  let fF : (H.tri.Face ⊕ Fin 2) ⊕ Fin 2 → H'.tri.Face := Sum.elim
    (Sum.elim (fun g => if h : ∃ i, m.cutFace i = g then EF (.inr (.inl (p₀, h.choose)))
        else EF (.inl ⟨g, fun ⟨i, hi⟩ => h ⟨i, hi⟩⟩))
      fun k => EF (.inr (.inl (p₀ + 1, ![1, 0] k))))
    fun q => EF (.inr (.inr q))
  have hEold : fE (.inl (.inl m.oldEdge)) = E (.inr (.inl p₀)) := dif_pos rfl
  have hEne : ∀ e (h : e ≠ m.oldEdge), fE (.inl (.inl e)) = E (.inl ⟨e, h⟩) :=
    fun e h => dif_neg h
  have hFcut : ∀ i, fF (.inl (.inl (m.cutFace i))) = EF (.inr (.inl (p₀, i))) := fun i => by
    have h : ∃ j, m.cutFace j = m.cutFace i := ⟨i, rfl⟩
    simp only [fF, Sum.elim_inl, dif_pos h, m.cutFace_injective h.choose_spec]
  have hFne : ∀ g (h : g ∉ Set.range m.cutFace), fF (.inl (.inl g)) = EF (.inl ⟨g, h⟩) :=
    fun g h => dif_neg fun ⟨i, hi⟩ => h ⟨i, hi⟩
  have hEbij : Function.Bijective fE := by
    refine ⟨?_, fun e' => ?_⟩
    · rintro ((e | ⟨⟩) | ⟨⟩) ((e' | ⟨⟩) | ⟨⟩) heq
      all_goals try rcases eq_or_ne e m.oldEdge with rfl | he
      all_goals try rcases eq_or_ne e' m.oldEdge with rfl | he'
      all_goals
        simp only [fE, Sum.elim_inl, Sum.elim_inr, dif_neg, *, not_false_eq_true,
          EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
          Subtype.mk.injEq, hne.symm] at heq ⊢
      all_goals exact heq
    · obtain ⟨⟨e, he⟩ | p | ⟨⟩, rfl⟩ := E.surjective e'
      · exact ⟨.inl (.inl e), hEne e he⟩
      · rcases hcases p with rfl | rfl
        exacts [⟨.inl (.inl m.oldEdge), hEold⟩, ⟨.inl (.inr ()), rfl⟩]
      · exact ⟨.inr (), rfl⟩
  have hFbij : Function.Bijective fF := by
    refine ⟨?_, fun f' => ?_⟩
    · have key : Function.Injective (![1, 0] : Fin 2 → Fin 2) := by decide
      rintro ((g | k) | q) ((g' | k') | q') heq
      all_goals try by_cases hg : g ∈ Set.range m.cutFace
      all_goals try by_cases hg' : g' ∈ Set.range m.cutFace
      all_goals try obtain ⟨i, rfl⟩ := hg
      all_goals try obtain ⟨i', rfl⟩ := hg'
      all_goals try rw [hFcut] at heq
      all_goals try rw [hFcut] at heq
      all_goals try rw [hFne _ hg] at heq
      all_goals try rw [hFne _ hg'] at heq
      all_goals
        simp only [fF, Sum.elim_inl, Sum.elim_inr, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq,
          Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq, hne, hne.symm,
          false_and, true_and, key.eq_iff] at heq ⊢
      all_goals first
        | exact heq
        | exact congrArg m.cutFace heq
    · obtain ⟨⟨g, hg⟩ | ⟨p, i⟩ | q, rfl⟩ := EF.surjective f'
      · exact ⟨.inl (.inl g), hFne g hg⟩
      · rcases hcases p with rfl | rfl
        · exact ⟨.inl (.inl (m.cutFace i)), hFcut i⟩
        · refine ⟨.inl (.inr (![1, 0] i)), ?_⟩
          have key : ∀ i : Fin 2, (![1, 0] : Fin 2 → Fin 2) (![1, 0] i) = i := by decide
          simp only [fF, Sum.elim_inl, Sum.elim_inr, key]
      · exact ⟨.inr q, rfl⟩
  let ν : Perm (Fin 4) := Equiv.swap 1 2
  let order : Fin 2 → Perm (Fin 4) := fun j =>
    (π' (m.pillow (p₀ + j)))⁻¹ * m.label (p₀ + j) * ν
  have horder : ∀ j a, π' (m.pillow (p₀ + j)) (order j a) = m.label (p₀ + j) (ν a) := fun j a => by
    simp [order]
  let rim : Fin 4 → Fin 4 → H.tri.Edge := fun a b =>
    edgeOf H.tri (m.outerSide (ZeroTwoMove.faceOf (ν a) (ν b))).1
      (m.outerMap (ZeroTwoMove.faceOf (ν a) (ν b)) (ν a))
      (m.outerMap (ZeroTwoMove.faceOf (ν a) (ν b)) (ν b))
  have hrim02 : rim 0 2 = m.oldEdge := rfl
  have hkept : ∀ t a b, a ≠ b →
      (∃ h : edgeOf H.tri t a b ≠ m.oldEdge, edgeOf H'.tri (m.keep t).1 a b = E (.inl ⟨_, h⟩)) ∨
      (edgeOf H.tri t a b = m.oldEdge ∧
        ∃ p, edgeOf H'.tri (m.keep t).1 a b = E (.inr (.inl p))) := fun t a b hab => by
    rcases eq_or_ne (edgeOf H.tri t a b) m.oldEdge with h | h
    exacts [Or.inr ⟨h, hEo t a b hab h⟩, Or.inl ⟨h, hEk t a b hab h⟩]
  refine ⟨{
    vertexMap := V.symm
    edge := Equiv.ofBijective fE hEbij
    face := Equiv.ofBijective fF hFbij
    tet := (Equiv.sumCongr (Equiv.refl _) (Equiv.addLeft p₀)).trans T
    order := order
    sign_order := ?sign_order
    point := fun a => cornerVertex H' (m.pillow p₀) (m.label p₀ (ν a))
    vertex_old := ?vertex_old
    rim := rim
    edge_old := ?edge_old
    outer := fun k => m.cutFace (![1, 0] k)
    face_old := ?face_old
    vertex_kept := ?vertex_kept
    edge_kept := ?edge_kept
    face_kept := ?face_kept
    link_kept := ?link_kept
    link_merge := ?link_merge
    link_once := ?link_once
    axis_notMem := ?axis_notMem }, hT, ?_⟩
  case sign_order =>
    intro j
    have hν : Perm.sign ν = -1 := Equiv.Perm.sign_swap (by decide)
    simp only [order, map_mul, map_inv, Int.units_inv_eq_self, hν]
    fin_cases j
    · simp [hp₀]
    · simp [m.sign_numbering_pillow_succ hπ' p₀, hp₀]
  case vertex_old =>
    intro j a
    show cornerVertex H' (T (.inr (p₀ + j))) (π' (T (.inr (p₀ + j))) (order j a)) = _
    rw [hT', horder]
    rcases hcases (p₀ + j) with h | h <;> rw [h]
    exact Subtype.ext (corner_pillow_swap H'.quasiRegular.1 m.toZeroTwoMove p₀ (ν a))
  case edge_old =>
    intro j a b hab
    show edgeOf H'.tri (T (.inr (p₀ + j))) (π' (T (.inr (p₀ + j))) (order j a))
      (π' (T (.inr (p₀ + j))) (order j b)) = fE (TetComplex.luneEdge rim j a b)
    rw [hT', horder, horder]
    rcases eq_or_ne (a, b) (1, 3) with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact (hEm (p₀ + j)).trans (by simp [TetComplex.luneEdge, fE])
    rcases eq_or_ne (a, b) (0, 2) with h' | h'
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
      refine (hEh (p₀ + j)).trans ?_
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rw [add_zero]
        exact hEold.symm
      · rfl
    · have key : ∀ a b : Fin 4, a < b → (a, b) ≠ (1, 3) → (a, b) ≠ (0, 2) →
          ({Equiv.swap 1 2 a, Equiv.swap 1 2 b} : Finset (Fin 4)) ≠ {2, 3} ∧
            ({Equiv.swap 1 2 a, Equiv.swap 1 2 b} : Finset (Fin 4)) ≠ {0, 1} := by
        decide
      obtain ⟨h23, h01⟩ := key a b hab h h'
      have hvw : ν a ≠ ν b := ν.injective.ne hab.ne
      set i := ZeroTwoMove.faceOf (ν a) (ν b) with hi
      obtain ⟨hv, hw⟩ := ZeroTwoMove.faceOf_spec (ν a) (ν b) hvw h23
      have hcne := m.edgeOf_cutSide_ne (p₀ + j) i hvw h01
      have hrim : edgeOf H.tri (m.toZeroTwoMove.cutSide (p₀ + j) i).1
          (m.toZeroTwoMove.cutMap (p₀ + j) i (ν a)) (m.toZeroTwoMove.cutMap (p₀ + j) i (ν b)) =
            rim a b := by
        rw [edgeOf_eq_joinEdge ((m.toZeroTwoMove.cutMap _ i).injective.ne hvw),
          m.toZeroTwoMove.joinEdge_cutSide (p₀ + j) i hvw hv hw]
        exact (edgeOf_eq_joinEdge ((m.outerMap i).injective.ne hvw)).symm
      have hle : TetComplex.luneEdge rim j a b = .inl (.inl (rim a b)) := by
        simp [TetComplex.luneEdge, h, Prod.ext_iff.not.1 h']
      rw [hle,
        hEne _ (hrim ▸ hcne), edgeOf_eq_joinEdge ((m.label _).injective.ne hvw),
        ← m.toZeroTwoMove.joinEdge_pillow_outer (p₀ + j) i hvw hv hw,
        ← edgeOf_eq_joinEdge ((m.toZeroTwoMove.cutMap _ i).injective.ne hvw),
        hEk _ _ _ ((m.toZeroTwoMove.cutMap _ i).injective.ne hvw) hcne]
      exact congrArg (fun e => E (.inl e)) (Subtype.ext hrim)
  case face_old =>
    intro j a
    rw [faceOf_toTetComplex]
    show faceAt H'.tri (T (.inr (p₀ + j)), π' (T (.inr (p₀ + j))) (order j a)) =
      fF (TetComplex.luneFace (fun k => m.cutFace (![1, 0] k)) j a)
    rw [hT', horder]
    fin_cases a
    · exact hFi (p₀ + j) 0
    · refine (hFp (p₀ + j) 1).trans ?_
      fin_cases j
      · simp [TetComplex.luneFace, hFcut]
      · rfl
    · exact hFi (p₀ + j) 1
    · refine (hFp (p₀ + j) 0).trans ?_
      fin_cases j
      · simp [TetComplex.luneFace, hFcut]
      · rfl
  case vertex_kept =>
    intro t a
    show cornerVertex H t (π t a) = V.symm (cornerVertex H' (T (.inl t)) (π' (T (.inl t)) a))
    rw [hT, hkeep, ← hV, Equiv.symm_apply_apply]
  case edge_kept =>
    intro t a b hab
    show ∃ x, edgeOf H'.tri (T (.inl t)) (π' (T (.inl t)) a) (π' (T (.inl t)) b) = fE (.inl x) ∧
      edgeOf H.tri t (π t a) (π t b) = Sum.elim id (fun _ => rim 0 2) x
    rw [hT, hkeep]
    rcases hkept t _ _ ((π t).injective.ne hab) with ⟨h, he⟩ | ⟨h, p, he⟩
    · exact ⟨.inl (edgeOf H.tri t (π t a) (π t b)), by rw [he, hEne _ h], rfl⟩
    · rcases hcases p with rfl | rfl
      · exact ⟨.inl m.oldEdge, by rw [he, hEold], h⟩
      · exact ⟨.inr (), he, h.trans hrim02.symm⟩
  case face_kept =>
    intro t a
    rw [faceOf_toTetComplex, faceOf_toTetComplex]
    show ∃ x, faceAt H'.tri (T (.inl t), π' (T (.inl t)) a) = fF (.inl x) ∧
      faceAt H.tri (t, π t a) = Sum.elim id (fun k => m.cutFace (![1, 0] k)) x
    rw [hT, hkeep]
    by_cases h : faceAt H.tri (t, π t a) ∈ Set.range m.cutFace
    · obtain ⟨i, hi⟩ := h
      obtain ⟨p, hx⟩ := m.exists_cutSide_eq hi.symm
      have hx' : faceAt H'.tri ((m.keep t).1, π t a) = EF (.inr (.inl (p, i))) := by
        rw [← hFc p i, ← hx]
      rcases hcases p with rfl | rfl
      · exact ⟨.inl (m.cutFace i), by rw [hx', hFcut], hi.symm⟩
      · have key : ∀ i : Fin 2, (![1, 0] : Fin 2 → Fin 2) (![1, 0] i) = i := by decide
        exact ⟨.inr (![1, 0] i), by rw [hx']; simp [fF, key], by simp [key, hi]⟩
    · exact ⟨.inl (faceAt H.tri (t, π t a)), by rw [hFk t _ h, hFne _ h], rfl⟩
  case link_kept =>
    intro e he
    obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
    show _ ↔ fE (.inl (.inl (edgeOf H.tri t a b))) ∈ H'.linkEdges
    rw [hEne _ he, ← hEk t a b hab he]
    exact (m.edgeOf_keep_mem_link_iff hab he).symm
  case link_merge =>
    show m.oldEdge ∈ H.linkEdges ↔
      fE (.inl (.inl m.oldEdge)) ∈ H'.linkEdges ∨ E (.inr (.inl (p₀ + 1))) ∈ H'.linkEdges
    rw [hEold, ← hEh p₀, ← hEh (p₀ + 1)]
    refine ⟨fun h => ?_, fun h => h.elim m.oldEdge_mem_link m.oldEdge_mem_link⟩
    obtain ⟨p, hl⟩ := m.halfEdge_mem_link h
    rcases hcases p with rfl | rfl
    exacts [Or.inl hl, Or.inr hl]
  case link_once =>
    show ¬(fE (.inl (.inl m.oldEdge)) ∈ H'.linkEdges ∧ E (.inr (.inl (p₀ + 1))) ∈ H'.linkEdges)
    rw [hEold, ← hEh p₀, ← hEh (p₀ + 1)]
    refine fun h => m.not_halfEdge_mem_link fun p => ?_
    rcases hcases p with rfl | rfl
    exacts [h.1, h.2]
  case axis_notMem =>
    show E (.inr (.inr ())) ∉ H'.linkEdges
    rw [← hEm 0]
    exact m.middleEdge_notMem_link 0
  intro x
  show ∃ t a b, a ≠ b ∧ edgeOf H'.tri (m.keep t).1 (π' (m.keep t).1 a) (π' (m.keep t).1 b) =
    fE (.inl x)
  -- every half is an edge of a kept tetrahedron
  have hhalf : ∀ p, ∃ t a b, a ≠ b ∧ edgeOf H'.tri (m.keep t).1 a b = E (.inr (.inl p)) :=
    fun p => by
      have h01 : (0 : Fin 4) ≠ 1 := by decide
      refine ⟨(m.toZeroTwoMove.cutSide p 0).1, m.toZeroTwoMove.cutMap p 0 0,
        m.toZeroTwoMove.cutMap p 0 1, (m.toZeroTwoMove.cutMap p 0).injective.ne h01, ?_⟩
      rw [← hEh p, edgeOf_eq_joinEdge ((m.toZeroTwoMove.cutMap p 0).injective.ne h01),
        edgeOf_eq_joinEdge ((m.label p).injective.ne h01)]
      exact m.toZeroTwoMove.joinEdge_pillow_outer p 0 h01 (by decide) (by decide)
  obtain ⟨t, a, b, hab, he⟩ : ∃ t a b, a ≠ b ∧ edgeOf H'.tri (m.keep t).1 a b = fE (.inl x) := by
    rcases x with e | ⟨⟩
    · rcases eq_or_ne e m.oldEdge with rfl | he
      · rw [hEold]
        exact hhalf p₀
      · obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
        exact ⟨t, a, b, hab, by rw [hEne _ he, hEk t a b hab he]⟩
    · exact hhalf (p₀ + 1)
  exact ⟨t, (π t).symm a, (π t).symm b, (π t).symm.injective.ne hab, by simpa [hkeep] using he⟩

end LuneHMove

variable {G : Type w₁} [AddCommGroup G] {X : Set G} {k : Type w} [Field k] {Λ : Type v}
  [DecidableEq Λ]

/-- **The state sum across a lune H-move.** For any positive numberings on both sides a class has
admissible colourings with equal scalar sums. -/
theorem exists_rankedSum_eq_of_luneHMove (S : SymbolSystem G X k Λ) (hS : S.IsRankFree)
    (hX : IsSmallSymmetric X) (φ : FirstCohomologyClass M G) (m : LuneHMove H H')
    (hπ : H.tri.IsPositiveNumbering o π) (hπ' : H'.tri.IsPositiveNumbering o π') :
    ∃ (Φ : H.Colouring G) (Φ' : H'.Colouring G) (rk : (toTetComplex H hπ).Vertex ↪ ℕ)
      (rk' : (toTetComplex H' hπ').Vertex ↪ ℕ), Φ.IsAdmissible X ∧ Φ'.IsAdmissible X ∧
      Φ.Represents φ ∧ Φ'.Represents φ ∧
      (toTetComplex H hπ).rankedSum rk S (toColouring H Φ hπ) =
        (toTetComplex H' hπ').rankedSum rk' S (toColouring H' Φ' hπ') := by
  obtain ⟨ψ, ψ', hψ, hψ', ha, ha', hval⟩ := exists_admissible_of_luneHMove hX m φ
  obtain ⟨π'', hπ'', hkeep⟩ := exists_isPositiveNumbering_of_crushesTo m.crushes
    (Subtype.val_injective.comp m.keep.injective) H.quasiRegular H'.quasiRegular hπ
  obtain ⟨N, hN, hocc⟩ := m.exists_lune hπ hπ'' hkeep
  let K := toTetComplex H' hπ''
  let K₀ := toTetComplex H hπ
  let Φ := toColouring H (cocycleColouring H ψ) hπ
  let Φ' := toColouring H' (cocycleColouring H' ψ') hπ''
  have hres : N.Restricts Φ' Φ := by
    intro x v hv
    obtain ⟨t, a, b, hab, he⟩ := hocc x
    obtain ⟨y, hy, hy'⟩ := N.edge_kept t a b hab
    rw [hN, he] at hy
    obtain rfl : x = y := Sum.inl_injective (N.edge.injective hy)
    have hmerge : N.edgeMerge x = K₀.edge t a b := hy'.symm
    rw [← he] at hv ⊢
    rw [hmerge]
    have key : ∀ a b, a ≠ b → Φ.value (K₀.edge t a b) (N.vertexMap (K.vertex (m.keep t).1 a)) =
        Φ'.value (K.edge (m.keep t).1 a b) (K.vertex (m.keep t).1 a) := fun a b hab => by
      rw [← hN, ← N.vertex_kept, hN]
      change Φ.value (edgeOf _ _ _ _) (cornerVertex _ _ _) =
        Φ'.value (edgeOf _ _ _ _) (cornerVertex _ _ _)
      rw [toColouring_value _ _ _ _ ((π t).injective.ne hab),
        toColouring_value _ _ _ _ ((π'' _).injective.ne hab), hkeep, hval]
    rw [K.ends_edge _ a b hab, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact key a b hab
    · rw [← K.edge_symm (m.keep t).1 a b, ← K₀.edge_symm t a b]
      exact key b a hab.symm
  let rk : K₀.Vertex ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  let rk'' : K.Vertex ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  let rk' : (toTetComplex H' hπ').Vertex ↪ ℕ :=
    (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  refine ⟨cocycleColouring H ψ, cocycleColouring H' ψ', rk, rk', ha, ha',
    cocycleColouring_represents H hψ, cocycleColouring_represents H' hψ', ?_⟩
  rw [← rankedSum_eq_of_numberings hS hπ'' hπ' ha' rk'' rk']
  exact (N.rankedSum_eq hS hres (toColouring_isAdmissible H' _ hπ'' ha') rk'' rk).symm

end SpineCalculus

end
