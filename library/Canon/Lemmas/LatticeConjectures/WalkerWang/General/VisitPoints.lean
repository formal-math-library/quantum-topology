import Canon.Lemmas.LatticeConjectures.WalkerWang.General.EdgeCombing
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitUnion

/-!
# The points of a visit on the edges

A visit meets the middles of edges at its entry and at its exit alone, so at a dart its points
are those of the word of the visit in time, and putting them at their places in the two sheets is
a combing.

## Main definitions

* `LatticeConjectures.Modular.combedVisit`: the exit and the entry of a visit put in the bundle
  of the visit at a dart.

## Main results

* `LatticeConjectures.Modular.mem_visitWords_iff`, `LatticeConjectures.Modular.perm_visitWords`.
* `LatticeConjectures.Modular.exists_isCombing_visit`,
  `LatticeConjectures.Modular.combedVisit_unitary`.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {p : P} {dir : E → D}

/-- A visit is on the middle of an edge at its entry and its exit alone. -/
theorem eq_entryPoint_or_exitPoint {i : ℕ} (hi : i < L.visitCount p)
    {y : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = false) (h : visitOf L p y = i) :
    y = L.entryPoint p i ∨ y = L.exitPoint (L.entryPoint p i) := by
  rw [visitOf, List.findIdx_eq (by simpa using hi)] at h
  simp only [List.getElem_range, decide_eq_true_eq] at h
  rcases h.1 with h | h <;> obtain ⟨j, hj, he⟩ := List.mem_iterate.1 h
  · obtain rfl : j = 0 := by
      by_contra h0
      rw [he, L.side_iterate_of_lt (Nat.pos_of_ne_zero h0) hj] at hy
      exact Bool.noConfusion hy
    exact Or.inl he
  · obtain rfl : j = L.visitLength (L.entryPoint p i) - 1 := by
      by_contra hne
      have h1 := L.side_iterate_of_lt (x := L.entryPoint p i) (Nat.succ_pos j) (by omega)
      rw [Function.iterate_succ_apply', ← he, PlaquetteCurves.next, L.chord_chord, joinPoint_side,
        hy] at h1
      exact Bool.noConfusion h1
    exact Or.inr (by rw [PlaquetteCurves.exitPoint, ← he, L.chord_chord])

/-- The entry and the exit belong to their visit. -/
theorem visitOf_entryPoint_exitPoint {i : ℕ} (hi : i < L.visitCount p) :
    visitOf L p (L.entryPoint p i) = i ∧ visitOf L p (L.exitPoint (L.entryPoint p i)) = i := by
  have h0 := (L.visitLength_spec (L.entryPoint_side p i)).1
  refine ⟨visitOf_of_mem hi (Or.inl (List.mem_iterate.2 ⟨0, h0, rfl⟩)),
    visitOf_of_mem hi (Or.inr (List.mem_iterate.2 ⟨_, Nat.sub_lt h0 Nat.one_pos, ?_⟩))⟩
  rw [PlaquetteCurves.exitPoint, L.chord_chord]

variable (hdir : Γ.IsBranching dir) {d : D} {i : ℕ} (hi : i < L.visitCount p)
include hdir hi

open Classical in
/-- **The points of a visit on an edge** are those of its exit and its entry there, each in its
sheet. -/
theorem mem_visitWords_iff {top : Bool} {x : Γ.SidePoint L.mid L.corner} :
    x ∈ visitWords L p dir d i top ↔
      x ∈ exitWord L dir p d i ++ entryWord L dir p d i ∧ x.2.2.1 = top := by
  constructor
  · intro hx
    obtain ⟨hb, hv⟩ := List.mem_filter.1 hx
    have he := (List.mem_filter.1 hb).1
    obtain ⟨-, hm, ht⟩ := mem_sideWord.1 he
    have hside : (dartPoint L dir d x).2.1 = false := by
      unfold dartPoint
      by_cases h : dir (Γ.edge d) = d
      · rw [if_pos h]; exact hm
      · rw [if_neg h]; exact (joinPoint_side x).trans hm
    have hd := dartPoint_fst hdir he
    have hx' : edgePoint L dir (dartPoint L dir d x) = x := by
      unfold edgePoint
      rw [hd]
      unfold dartPoint
      split_ifs with h
      · rfl
      · exact joinPoint_joinPoint x
    refine ⟨?_, ht⟩
    rcases eq_entryPoint_or_exitPoint hi hside (of_decide_eq_true hv) with h | h
    · refine List.mem_append_right _ ?_
      rw [entryWord, if_pos (by rw [← h, hd]), List.mem_singleton, ← h, hx']
    · refine List.mem_append_left _ ?_
      rw [exitWord, if_pos (by rw [← h, hd]), List.mem_singleton, ← h, hx']
  · rintro ⟨hx, ht⟩
    obtain ⟨y, hy, hyd, hyv, rfl⟩ : ∃ y : Γ.SidePoint L.mid L.corner, y.2.1 = false ∧ y.1 = d ∧
        visitOf L p y = i ∧ x = edgePoint L dir y := by
      rcases List.mem_append.1 hx with hx | hx
      · rw [exitWord] at hx
        split_ifs at hx with h
        · exact ⟨_, L.exitPoint_side (L.entryPoint_side p i), h,
            (visitOf_entryPoint_exitPoint hi).2, List.mem_singleton.1 hx⟩
        · simp at hx
      · rw [entryWord] at hx
        split_ifs at hx with h
        · exact ⟨_, L.entryPoint_side p i, h, (visitOf_entryPoint_exitPoint hi).1,
            List.mem_singleton.1 hx⟩
        · simp at hx
    have hdp : dartPoint L dir d (edgePoint L dir y) = y := by
      unfold edgePoint dartPoint
      rw [hyd]
      split_ifs with h
      · rfl
      · exact joinPoint_joinPoint y
    have hcurve : pointCurve L (edgePoint L dir y) = p := by
      have hp : pointCurve L y = p := visitOf_lt_iff.1 (hyv.symm ▸ hi)
      unfold edgePoint
      split_ifs
      · exact hp
      · rw [pointCurve_joinPoint, hp]
    refine List.mem_filter.2 ⟨List.mem_filter.2 ⟨mem_sideWord.2 ⟨?_, ?_, ht⟩,
      decide_eq_true hcurve⟩, decide_eq_true (by simp only [hdp, hyv])⟩
    · unfold edgePoint
      split_ifs with h
      · rw [← h, hyd]
      · rw [joinPoint_dart_of_mid hy, hdir.dir_edge_eq_flip
            (hyd ▸ h : dir (Γ.edge y.1) ≠ y.1) |>.symm,
          hyd]
    · unfold edgePoint
      by_cases h : dir (Γ.edge y.1) = y.1
      · rw [if_pos h]; exact hy
      · rw [if_neg h]; exact (joinPoint_side y).trans hy

open Classical in
/-- The bundle of a visit at a dart has no point twice, the two sheets together. -/
theorem nodup_visitWords :
    (visitWords L p dir d i false ++ visitWords L p dir d i true).Nodup := by
  have hnd : ∀ top, (visitWords L p dir d i top).Nodup := fun top => by
    refine ((List.Nodup.filter _ ?_).filter _)
    simp only [edgeWord, sideWord, cond_false, List.nodup_reverse]
    exact (List.nodup_finRange _).map fun a b h => by simpa using h
  refine List.nodup_append.2 ⟨hnd false, hnd true, fun a ha c hc hac => ?_⟩
  subst hac
  exact Bool.false_ne_true (((mem_visitWords_iff hdir hi).1 ha).2.symm.trans
    ((mem_visitWords_iff hdir hi).1 hc).2)

open Classical in
/-- The exit and the entry of a visit at a dart are the points of its bundle there. -/
theorem perm_visitWords :
    (exitWord L dir p d i ++ entryWord L dir p d i).Perm
      (visitWords L p dir d i false ++ visitWords L p dir d i true) := by
  have hl : (exitWord L dir p d i ++ entryWord L dir p d i).Nodup := by
    unfold exitWord entryWord
    by_cases h1 : (L.exitPoint (L.entryPoint p i)).1 = d <;>
      by_cases h2 : (L.entryPoint p i).1 = d <;>
      simp only [h1, h2, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil,
        List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_false_eq_true, and_self, and_true]
    intro he
    have hne : L.exitPoint (L.entryPoint p i) ≠ L.entryPoint p i := fun h => by
      have h0 := (L.visitLength_spec (L.entryPoint_side p i)).1
      have hin : ∀ j < L.visitLength (L.entryPoint p i),
          EntersAt L.chord joinPoint L.start p (L.next^[j] (L.entryPoint p i)) := fun j _ =>
        L.entersAt_iff_mem_loop.2 (L.iterate_next_mem_loop (L.entryPoint_mem_loop p i) j)
      refine L.isCurveFamily.not_entersAt_chord (hin _ (Nat.sub_lt h0 Nat.one_pos)) (q := p) ?_
      rw [show L.chord (L.next^[L.visitLength (L.entryPoint p i) - 1] (L.entryPoint p i)) =
        L.entryPoint p i from h]
      exact hin 0 h0
    simp only [edgePoint, h1, h2] at he
    split_ifs at he
    · exact hne he
    · exact hne (L.isCurveFamily.involutive_join.injective he)
  refine (List.perm_ext_iff_of_nodup hl (nodup_visitWords hdir hi)).2 fun x => ?_
  rw [List.mem_append (s := visitWords L p dir d i false), mem_visitWords_iff hdir hi,
    mem_visitWords_iff hdir hi]
  cases x.2.2.1 <;> simp

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M) (lab : P → M)
  (B : T.Braiding)

open Classical in
/-- The exit and the entry of a visit at a dart combed into its two sheets, the top points over
and the bottom ones under. -/
theorem exists_isCombing_visit :
    letI := B.braidedCategory
    ∃ f : pointsObj T (pointLabel L lab) (exitWord L dir p d i ++ entryWord L dir p d i) ⟶
        pointsObj T (pointLabel L lab)
          (visitWords L p dir d i false ++ visitWords L p dir d i true),
      IsCombing (fun x => pointObj T (pointLabel L lab x)) (fun x => x.2.2.1)
        (exitWord L dir p d i ++ entryWord L dir p d i)
        (visitWords L p dir d i false ++ visitWords L p dir d i true) f :=
  letI := B.braidedCategory
  IsCombing.exists_of_perm (perm_visitWords hdir hi)

variable (L)

open Classical in
/-- The exit and the entry of a visit put in the bundle of the visit at a dart, the exit outside. -/
noncomputable def combedVisit :
    pointsObj T (pointLabel L lab) (exitWord L dir p d i) ⊗
        pointsObj T (pointLabel L lab) (entryWord L dir p d i) ⟶
      visitBundle L T lab p dir d i :=
  (appendIso _ _ _).inv ≫ (exists_isCombing_visit hdir hi T lab B (L := L)).choose ≫
    (appendIso (fun x => pointObj T (pointLabel L lab x)) (visitWords L p dir d i false)
      (visitWords L p dir d i true)).hom

open Classical in
/-- Putting the exit and the entry in the bundle of a visit is unitary. -/
theorem combedVisit_unitary :
    combedVisit L hdir hi T lab B (d := d) ≫ adjointHom (combedVisit L hdir hi T lab B) = 𝟙 _ ∧
      adjointHom (combedVisit L hdir hi T lab B (d := d)) ≫ combedVisit L hdir hi T lab B =
        𝟙 _ := by
  let _ := B.braidedCategory
  obtain ⟨h₁, h₂⟩ := IsCombing.unitary B
    (exists_isCombing_visit hdir hi T lab B (L := L) (d := d)).choose_spec
  have key : ∀ {X Y Z W : T.Obj} (a : X ≅ Y) {f : Y ⟶ Z} (c : Z ≅ W),
      adjointHom a.hom = a.inv → adjointHom c.hom = c.inv → f ≫ adjointHom f = 𝟙 Y →
      adjointHom f ≫ f = 𝟙 Z →
      (a.hom ≫ f ≫ c.hom) ≫ adjointHom (a.hom ≫ f ≫ c.hom) = 𝟙 X ∧
        adjointHom (a.hom ≫ f ≫ c.hom) ≫ a.hom ≫ f ≫ c.hom = 𝟙 W := by
    intro X Y Z W a f c ha hc h₁ h₂
    simp only [adjointHom_comp, ha, hc, Category.assoc]
    refine ⟨?_, ?_⟩
    · rw [Iso.hom_inv_id_assoc, reassoc_of% h₁, Iso.hom_inv_id]
    · rw [Iso.inv_hom_id_assoc, reassoc_of% h₂, Iso.inv_hom_id]
  refine key (appendIso _ _ _).symm _ (adjointHom_appendIso_inv _ _ _) ?_ h₁ h₂
  exact (congrArg adjointHom (adjointHom_appendIso_inv _ _ _).symm).trans (adjointHom_adjointHom _)

end LatticeConjectures.Modular
