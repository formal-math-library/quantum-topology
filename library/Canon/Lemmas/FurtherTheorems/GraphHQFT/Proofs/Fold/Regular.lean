/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Existence
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.PatternSigns
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.PairedPattern
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.FlipSum
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Change

/-!
# Regions stay regular when triangles are exchanged across a flat tetrahedron

The old triangles of a flat tetrahedron and the new ones cover the same points and have the same
outer sides.  So the triangles of the region stay a closed pattern.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Fold.fresh`: the triangles after the exchange.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Fold.isRegular`: the region stays regular.
-/

open Function Set DefectTQFT FieldTheoryResults.DeltaSurface
open Relation (EqvGen)

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- Two sides of a tetrahedron meet in an edge. -/
theorem tetraSide_predAbove (i : Fin 4) (m : Fin 3) (q : stdSimplex ℝ (Fin 2)) :
    tetraSide (i.succAbove m) (stdSimplex.map (m.predAbove i).succAbove q) =
      tetraSide i (stdSimplex.map m.succAbove q) := by
  refine (stdSimplex.map_comp_apply _ _ q).trans
    (Eq.trans ?_ (stdSimplex.map_comp_apply _ _ q).symm)
  exact congrArg (fun g => stdSimplex.map g q)
    (funext fun l => Fin.succAbove_succAbove_succAbove_predAbove i m l)

theorem tetraSide_injective (i : Fin 4) : Injective (tetraSide i) := fun q q' e =>
  stdSimplex.ext (funext fun l => by
    have := congrArg (fun y : stdSimplex ℝ (Fin 4) => y (i.succAbove l)) e
    exact (stdSimplex.map_succAbove_apply i q l).symm.trans
      (this.trans (stdSimplex.map_succAbove_apply i q' l)))

namespace Region.Fold

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {ι : Type}
  {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)} (h : P.Fold f)

/-- The triangles after the exchange, by number. -/
abbrev Fresh : Type :=
  {j // j ∉ range h.index} ⊕ {i // 0 < h.slant.coord i}

/-- **The triangles after the exchange.** -/
def fresh : h.Fresh → C(stdSimplex ℝ (Fin 3), P.around.W) :=
  Sum.elim (fun j => P.face j) fun i => h.flat.comp (tetraSide i)

theorem fresh_mem (z : h.Fresh) (q : stdSimplex ℝ (Fin 3)) : h.fresh z q ∈ P.rim := by
  obtain j | i := z
  · exact mem_iUnion.2 ⟨j, mem_range_self q⟩
  · exact h.flat_mem _

/-- Every point of the flat tetrahedron is on a new side. -/
theorem exists_new_eq (y : stdSimplex ℝ (Fin 4)) :
    ∃ (i : {i // 0 < h.slant.coord i}) (q : _), h.flat (tetraSide i q) = h.flat y := by
  have hl := Slant.length_nonneg (w := h.slant) (y := y)
  obtain ⟨i, hi, h₀⟩ := Slant.height_eq_zero_iff.1 (Slant.height_slide (w := h.slant) (y := y)
    le_rfl hl)
  obtain ⟨q, hq⟩ := exists_tetraSide_eq h₀
  exact ⟨⟨i, hi⟩, q, (congrArg h.flat hq).trans
    (h.flat_eq_iff.2 ⟨_, Slant.slide_apply le_rfl hl⟩).symm⟩

include h in
/-- **The triangles cover the same points** before the exchange and after it. -/
theorem rim_eq : (P.withTriangles f).rim = P.rim := by
  ext w
  constructor
  · intro hw
    obtain ⟨l, q, rfl⟩ := mem_iUnion.1 hw
    exact h.face_mem_rim l q
  · intro hw
    obtain ⟨j, q, rfl⟩ := mem_iUnion.1 hw
    by_cases hj : j ∈ range h.index
    · obtain ⟨i, rfl⟩ := hj
      obtain ⟨i', q', hq⟩ := h.exists_new_eq (tetraSide i q)
      obtain ⟨l, hl⟩ := h.exists_new i' i'.2
      exact mem_iUnion.2 ⟨l, q', (DFunLike.congr_fun hl q').trans
        (hq.trans (h.face_index_apply i q).symm)⟩
    · obtain ⟨l, hl⟩ := h.exists_old j hj
      exact mem_iUnion.2 ⟨l, q, DFunLike.congr_fun hl q⟩

/-- The gluing of the new sides of the tetrahedron. -/
def freshMate : h.Fresh × Fin 3 → Option (h.Fresh × Fin 3)
  | (.inl _, _) => none
  | (.inr i, m) => if hi : 0 < h.slant.coord (i.1.succAbove m) then
      some (.inr ⟨_, hi⟩, m.predAbove i.1) else none

theorem freshMate_cases {a b : h.Fresh × Fin 3} (hab : h.freshMate a = some b) :
    ∃ (i : {i // 0 < h.slant.coord i}) (m : Fin 3) (hi : 0 < h.slant.coord (i.1.succAbove m)),
      a = (.inr i, m) ∧ b = (.inr ⟨_, hi⟩, m.predAbove i.1) := by
  obtain ⟨j | i, m⟩ := a
  · cases hab
  · by_cases hi : 0 < h.slant.coord (i.1.succAbove m)
    · rw [freshMate, dif_pos hi] at hab
      exact ⟨i, m, hi, rfl, (Option.some.inj hab).symm⟩
    · rw [freshMate, dif_neg hi] at hab
      cases hab

variable {n : ℕ} (e : Fin n ≃ P.Index)

/-- An old side that is not between two old triangles of the tetrahedron. -/
def IsOuter (a : Fin n × Fin 3) : Prop :=
  ∀ i, h.index i = e a.1 → 0 < h.slant.coord (i.1.succAbove a.2)

open scoped Classical in
/-- An old side as a side of the triangles after the exchange. -/
def outerSide (a : {a // h.IsOuter e a}) : h.Fresh × Fin 3 :=
  if hj : ∃ i, h.index i = e a.1.1 then
    (.inr ⟨hj.choose.1.succAbove a.1.2, a.2 _ hj.choose_spec⟩, a.1.2.predAbove hj.choose.1)
  else (.inl ⟨e a.1.1, hj⟩, a.1.2)

variable {e}

theorem outerSide_cases (a : {a // h.IsOuter e a}) :
    (∃ hj, h.outerSide e a = (.inl ⟨e a.1.1, hj⟩, a.1.2)) ∨
      ∃ i, ∃ hi : h.index i = e a.1.1,
        h.outerSide e a = (.inr ⟨i.1.succAbove a.1.2, a.2 i hi⟩, a.1.2.predAbove i.1) := by
  by_cases hj : ∃ i, h.index i = e a.1.1
  · exact .inr ⟨_, hj.choose_spec, dif_pos hj⟩
  · exact .inl ⟨hj, dif_neg hj⟩

/-- The sides are the same maps. -/
theorem fresh_outerSide (a : {a // h.IsOuter e a}) (q : stdSimplex ℝ (Fin 2)) :
    h.fresh (h.outerSide e a).1 (stdSimplex.map (h.outerSide e a).2.succAbove q) =
      P.face (e a.1.1) (stdSimplex.map a.1.2.succAbove q) := by
  rcases h.outerSide_cases a with ⟨hj, ha⟩ | ⟨i, hi, ha⟩
  · rw [ha]
    rfl
  · rw [ha, ← hi, face_index_apply]
    exact congrArg h.flat (tetraSide_predAbove i.1 a.1.2 q)

theorem outerSide_injective : Injective (h.outerSide e) := fun a b hab => by
  rcases h.outerSide_cases a with ⟨hj, ha⟩ | ⟨i, hi, ha⟩ <;>
    rcases h.outerSide_cases b with ⟨hj', hb⟩ | ⟨i', hi', hb⟩ <;> rw [ha, hb] at hab
  · simp only [Prod.mk.injEq, Sum.inl.injEq, Subtype.mk.injEq, e.injective.eq_iff] at hab
    exact Subtype.ext (Prod.ext hab.1 hab.2)
  · simp at hab
  · simp at hab
  · simp only [Prod.mk.injEq, Sum.inr.injEq, Subtype.mk.injEq] at hab
    have h₁ : i.1 = i'.1 := by
      rw [← Fin.succAbove_succAbove_predAbove i.1 a.1.2, hab.1, hab.2,
        Fin.succAbove_succAbove_predAbove]
    have h₂ : a.1.2 = b.1.2 := by
      rw [← Fin.predAbove_predAbove_succAbove i.1 a.1.2, hab.1, hab.2,
        Fin.predAbove_predAbove_succAbove]
    obtain rfl := Subtype.ext h₁
    exact Subtype.ext (Prod.ext (e.injective (hi.symm.trans hi')) h₂)

theorem freshMate_eq_none_iff (a : h.Fresh × Fin 3) :
    h.freshMate a = none ↔ a ∈ range (h.outerSide e) := by
  constructor
  · intro ha
    obtain ⟨j | i, m⟩ := a
    · have ho : h.IsOuter e (e.symm j, m) := fun i hi =>
        absurd ⟨i, hi.trans (e.apply_symm_apply _)⟩ j.2
      rcases h.outerSide_cases ⟨_, ho⟩ with ⟨hj, ha⟩ | ⟨i, hi, ha⟩
      · exact ⟨_, ha.trans (Prod.ext (congrArg Sum.inl (Subtype.ext (e.apply_symm_apply _))) rfl)⟩
      · exact absurd ⟨i, hi.trans (e.apply_symm_apply _)⟩ j.2
    · have hi : ¬ 0 < h.slant.coord (i.1.succAbove m) := fun hi => by
        rw [freshMate, dif_pos hi] at ha
        cases ha
      have hi := (h.slant.coord_ne _).lt_or_gt.resolve_right hi
      have hs : (i.1.succAbove m).succAbove (m.predAbove i.1) = i.1 :=
        Fin.succAbove_succAbove_predAbove _ _
      have ho : h.IsOuter e (e.symm (h.index ⟨_, hi⟩), m.predAbove i.1) := fun i' hi' => by
        obtain rfl := h.index_injective (hi'.trans (e.apply_symm_apply _))
        exact (congrArg h.slant.coord hs).symm ▸ i.2
      rcases h.outerSide_cases ⟨_, ho⟩ with ⟨hj, ha⟩ | ⟨i', hi', ha⟩
      · exact absurd ⟨_, (e.apply_symm_apply _).symm⟩ hj
      · obtain rfl := h.index_injective (hi'.trans (e.apply_symm_apply _))
        exact ⟨_, ha.trans (Prod.ext (congrArg Sum.inr (Subtype.ext hs))
          (Fin.predAbove_predAbove_succAbove _ _))⟩
  · rintro ⟨a, rfl⟩
    rcases h.outerSide_cases a with ⟨hj, ha⟩ | ⟨i, hi, ha⟩ <;> rw [ha, freshMate]
    rw [dif_neg]
    rw [Fin.succAbove_succAbove_predAbove]
    exact i.2.not_gt

section Pattern

variable {positive : Fin n → Bool} {mate : Fin n × Fin 3 → Fin n × Fin 3}
  (H : IsClosedPattern (fun i => P.rimFace (e i)) positive mate)

include H

/-- The side between two old triangles of the tetrahedron. -/
theorem mate_eq_of_neg {i : {i // h.slant.coord i < 0}} {m : Fin 3}
    (hi : h.slant.coord (i.1.succAbove m) < 0) :
    mate (e.symm (h.index i), m) = (e.symm (h.index ⟨_, hi⟩), m.predAbove i.1) := by
  refine ((FieldTheoryResults.RimSystem.eq_or_eq_mate_of_side_eq H
    (a := (e.symm (h.index i), m)) (b := (e.symm (h.index ⟨_, hi⟩), m.predAbove i.1))
      (ContinuousMap.ext fun q => Subtype.ext ?_)).resolve_left fun hab => ?_).symm
  · show P.face (e (e.symm (h.index _))) _ = P.face (e (e.symm (h.index _))) _
    rw [e.apply_symm_apply, e.apply_symm_apply, face_index_apply, face_index_apply]
    exact congrArg h.flat (tetraSide_predAbove i.1 m q)
  · exact Fin.succAbove_ne i.1 m (congrArg Subtype.val (h.index_injective
      (e.symm.injective (congrArg Prod.fst hab))))

theorem isOuter_mate {a : Fin n × Fin 3} (ha : h.IsOuter e a) : h.IsOuter e (mate a) := by
  intro i hi
  by_contra hn
  have hn := (h.slant.coord_ne _).lt_or_gt.resolve_right hn
  have h₁ := h.mate_eq_of_neg H hn
  rw [show (e.symm (h.index i), (mate a).2) = mate a from
    Prod.ext ((e.symm_apply_eq).2 hi) rfl, H.mate_mate] at h₁
  obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₁
  have h₄ := ha ⟨_, hn⟩ (e.eq_symm_apply.1 h₂).symm
  rw [h₃] at h₄
  exact i.2.not_gt ((Fin.succAbove_succAbove_predAbove i.1 _) ▸ h₄)

/-- The old triangles have the signs of the sides of a tetrahedron. -/
theorem exists_sign : ∃ s : Bool, ∀ i, positive (e.symm (h.index i)) =
    (s == decide ((i.1 : ℕ) % 2 = 0)) := by
  obtain ⟨i₀, hi₀⟩ := h.slant.neg.exists_coord_pos
  have hi₀ : h.slant.coord i₀ < 0 := neg_pos.1 hi₀
  refine ⟨positive (e.symm (h.index ⟨i₀, hi₀⟩)) == decide ((i₀ : ℕ) % 2 = 0), fun ⟨i, hi⟩ => ?_⟩
  by_cases hii : i = i₀
  · subst hii
    have key : ∀ a b : Bool, a = ((a == b) == b) := by decide
    exact key _ _
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hii
    have h₁ := H.direction (e.symm (h.index ⟨i₀, hi₀⟩), m)
    rw [h.mate_eq_of_neg H (i := ⟨i₀, hi₀⟩) hi] at h₁
    have key : ∀ (i : Fin 4) (m : Fin 3) (a b : Bool),
        (a == decide (m = 1)) = !(b == decide (m.predAbove i = 1)) →
          b = ((a == decide ((i : ℕ) % 2 = 0)) == decide ((i.succAbove m : ℕ) % 2 = 0)) := by
      decide
    exact key _ _ _ _ h₁

omit H in
variable (e) in
/-- A point of a triangle after the exchange lies over a point of an old triangle. -/
def Over (z : h.Fresh × stdSimplex ℝ (Fin 3)) (r : Fin n × stdSimplex ℝ (Fin 3)) : Prop :=
  (∃ hj, z = (.inl ⟨e r.1, hj⟩, r.2)) ∨ ∃ i i', z.1 = .inr i ∧ h.index i' = e r.1 ∧
    h.flat (tetraSide i z.2) = h.flat (tetraSide i' r.2)

omit H in
variable {h} in
theorem Over.apply_eq {z : h.Fresh × stdSimplex ℝ (Fin 3)} {r : Fin n × stdSimplex ℝ (Fin 3)}
    (hz : h.Over e z r) : h.fresh z.1 z.2 = P.face (e r.1) r.2 := by
  rcases hz with ⟨hj, rfl⟩ | ⟨i, i', hi, hi', hq⟩
  · rfl
  · rw [hi, ← hi', face_index_apply]
    exact hq

omit H in
variable (e) in
theorem exists_over_old (z : h.Fresh × stdSimplex ℝ (Fin 3)) : ∃ r, h.Over e z r := by
  obtain ⟨j | i, q⟩ := z
  · refine ⟨(e.symm j, q), .inl ⟨(e.apply_symm_apply _).symm ▸ j.2, ?_⟩⟩
    exact Prod.ext (congrArg Sum.inl (Subtype.ext (e.apply_symm_apply _).symm)) rfl
  · obtain ⟨i', q', hq, -⟩ := h.exists_face_eq (tetraSide i q)
    exact ⟨(e.symm (h.index i'), q'), .inr ⟨i, i', rfl, (e.apply_symm_apply _).symm,
      hq.symm.trans (h.face_index_apply i' q')⟩⟩

omit H in
theorem exists_over_fresh (r : Fin n × stdSimplex ℝ (Fin 3)) : ∃ z, h.Over e z r := by
  by_cases hr : e r.1 ∈ range h.index
  · obtain ⟨i', hi'⟩ := hr
    obtain ⟨i, q, hq⟩ := h.exists_new_eq (tetraSide i' r.2)
    exact ⟨(.inr i, q), .inr ⟨i, i', rfl, hi', hq⟩⟩
  · exact ⟨(.inl ⟨_, hr⟩, r.2), .inl ⟨hr, rfl⟩⟩

omit H in
variable {h} in
/-- Points over one point are the same or glued. -/
theorem Over.eqvGen {z z' : h.Fresh × stdSimplex ℝ (Fin 3)} {r : Fin n × stdSimplex ℝ (Fin 3)}
    (hz : h.Over e z r) (hz' : h.Over e z' r) : EqvGen (GlueStep h.freshMate) z z' := by
  rcases hz with ⟨hj, rfl⟩ | ⟨i, i', hi, hi', hq⟩ <;>
    rcases hz' with ⟨hj', rfl⟩ | ⟨k, k', hk, hk', hq'⟩
  · exact .refl _
  · exact absurd ⟨_, hk'⟩ hj
  · exact absurd ⟨_, hi'⟩ hj'
  obtain rfl := h.index_injective (hi'.trans hk'.symm)
  obtain ⟨z, q⟩ := z
  obtain ⟨z', q'⟩ := z'
  obtain rfl : z = .inr i := hi
  obtain rfl : z' = .inr k := hk
  have hh : ∀ (i : {i // 0 < h.slant.coord i}) q, h.slant.height (tetraSide i q) = 0 :=
    fun i q => Slant.height_eq_zero_iff.2 ⟨i, i.2, tetraSide_apply_self _ _⟩
  have hy : tetraSide i q = tetraSide k q' :=
    h.eq_of_flat_eq (hq.trans hq'.symm) ((hh _ _).trans (hh _ _).symm)
  by_cases hik : k = i
  · subst hik
    rw [tetraSide_injective _ hy]
    exact .refl _
  · obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (fun h => hik (Subtype.ext h) : k.1 ≠ i.1)
    have h₀ : q m = 0 := by
      have := tetraSide_apply_self k.1 q'
      rw [← hy, ← hm] at this
      exact (stdSimplex.map_succAbove_apply i.1 q m).symm.trans this
    obtain ⟨p, rfl⟩ := stdSimplex.exists_map_succAbove_eq m q h₀
    have hk : 0 < h.slant.coord (i.1.succAbove m) := hm ▸ k.2
    obtain rfl : k = ⟨_, hk⟩ := Subtype.ext hm.symm
    obtain rfl := tetraSide_injective _ ((tetraSide_predAbove i.1 m p).trans hy)
    exact .rel _ _ ⟨m, m.predAbove i.1, p, dif_pos hk, rfl, rfl⟩

/-- Points over points that are identified are glued. -/
theorem eqvGen_of_over {r r' : Fin n × stdSimplex ℝ (Fin 3)} (hr : EqvGen (EdgeStep mate) r r') :
    ∀ {z z'}, h.Over e z r → h.Over e z' r' → EqvGen (fun z z' => GlueStep h.freshMate z z' ∨
      PairStep (h.outerSide e) (fun a => ⟨mate a.1, h.isOuter_mate H a.2⟩) z z') z z' := by
  have up : ∀ {z z'}, EqvGen (GlueStep h.freshMate) z z' →
      EqvGen (fun z z' => GlueStep h.freshMate z z' ∨ PairStep (h.outerSide e)
        (fun a => ⟨mate a.1, h.isOuter_mate H a.2⟩) z z') z z' := fun hz => hz.mono fun _ _ => .inl
  induction hr with
  | rel r r' hr =>
    intro z z' hz hz'
    obtain ⟨m, q, hq, rfl⟩ := hr
    obtain ⟨i, r⟩ := r
    obtain rfl : r = _ := hq
    have ho : ∀ a : {a // h.IsOuter e a}, h.Over e
        ((h.outerSide e a).1, stdSimplex.map (h.outerSide e a).2.succAbove q)
        (a.1.1, stdSimplex.map a.1.2.succAbove q) := fun a => by
      rcases h.outerSide_cases a with ⟨hj, ha⟩ | ⟨i, hi, ha⟩ <;> rw [ha]
      · exact .inl ⟨hj, rfl⟩
      · exact .inr ⟨_, i, rfl, hi, congrArg h.flat (tetraSide_predAbove i.1 a.1.2 q)⟩
    by_cases ha : h.IsOuter e (i, m)
    · exact (up (hz.eqvGen (ho ⟨_, ha⟩))).trans _ _ _ ((EqvGen.rel _ _ (.inr ⟨⟨_, ha⟩, q, rfl,
        rfl⟩)).trans _ _ _ (up ((ho ⟨_, h.isOuter_mate H ha⟩).eqvGen hz')))
    · simp only [IsOuter, not_forall] at ha
      obtain ⟨k, hk, hn⟩ := ha
      have hn := (h.slant.coord_ne _).lt_or_gt.resolve_right hn
      have h₁ := h.mate_eq_of_neg H hn
      rw [show e.symm (h.index k) = i from e.symm_apply_eq.2 hk] at h₁
      rw [h₁] at hz'
      refine up (Over.eqvGen (r := (i, stdSimplex.map m.succAbove q)) hz ?_)
      rcases hz' with ⟨hj, -⟩ | ⟨i', k', hi', hk', hq'⟩
      · exact absurd ⟨_, (e.apply_symm_apply _).symm⟩ hj
      · obtain rfl := h.index_injective (hk'.trans (e.apply_symm_apply _))
        exact .inr ⟨i', k, hi', hk, hq'.trans (congrArg h.flat (tetraSide_predAbove k.1 m q))⟩
  | refl r => exact fun hz hz' => up (hz.eqvGen hz')
  | symm r r' _ ih => exact fun hz hz' => (ih hz' hz).symm _ _
  | trans r r' r'' _ _ ih ih' =>
    intro z z' hz hz'
    obtain ⟨w, hw⟩ := h.exists_over_fresh r'
    exact (ih hz hw).trans _ _ _ (ih' hw hz')

/-- **The triangles after the exchange are a closed pattern.** -/
theorem exists_isPairedPattern : ∃ positive', IsPairedPattern
    (fun z => (⟨fun q => ⟨h.fresh z q, h.fresh_mem z q⟩, by fun_prop⟩ :
      C(stdSimplex ℝ (Fin 3), P.rim))) positive' h.freshMate (h.outerSide e)
        fun a => ⟨mate a.1, h.isOuter_mate H a.2⟩ := by
  obtain ⟨s, hs⟩ := h.exists_sign H
  let pos : h.Fresh → Bool :=
    Sum.elim (fun j => positive (e.symm j)) fun i => !(s == decide ((i.1 : ℕ) % 2 = 0))
  have hpos : ∀ a : {a // h.IsOuter e a}, (pos (h.outerSide e a).1 ==
      decide ((h.outerSide e a).2 = 1)) = (positive a.1.1 == decide (a.1.2 = 1)) := fun a => by
    rcases h.outerSide_cases a with ⟨hj, ha⟩ | ⟨i, hi, ha⟩ <;> rw [ha]
    · simp [pos]
    · rw [← e.symm_apply_eq.2 hi, hs]
      have key : ∀ (s : Bool) (i : Fin 4) (m : Fin 3),
          ((!(s == decide ((i.succAbove m : ℕ) % 2 = 0))) == decide (m.predAbove i = 1)) =
            ((s == decide ((i : ℕ) % 2 = 0)) == decide (m = 1)) := by
        decide
      exact key s i.1 a.1.2
  refine ⟨pos, fun a b hab => ?_, fun a ha => ?_, h.freshMate_eq_none_iff, h.outerSide_injective,
    fun a => Subtype.ext (H.mate_mate a.1), fun a ha => H.mate_ne a.1 (congrArg Subtype.val ha),
    fun a b hab q => Subtype.ext ?_, fun a q => Subtype.ext ?_, fun a b hab => ?_, fun a => ?_,
    fun z z' hz => ?_, fun p => ?_⟩
  · obtain ⟨i, m, hi, rfl, rfl⟩ := h.freshMate_cases hab
    have hs := Fin.succAbove_succAbove_predAbove i.1 m
    refine (dif_pos (hs.symm ▸ i.2)).trans (congrArg some (Prod.ext (congrArg Sum.inr
      (Subtype.ext hs)) (Fin.predAbove_predAbove_succAbove _ _)))
  · obtain ⟨i, m, hi, h₁, h₂⟩ := h.freshMate_cases ha
    have := congrArg Prod.fst (h₁.symm.trans h₂)
    exact Fin.succAbove_ne i.1 m (congrArg Subtype.val (Sum.inr_injective this)).symm
  · obtain ⟨i, m, hi, rfl, rfl⟩ := h.freshMate_cases hab
    exact congrArg h.flat (tetraSide_predAbove i.1 m q).symm
  · exact (h.fresh_outerSide a q).trans ((congrArg Subtype.val (H.tri_edge a.1 q)).trans
      (h.fresh_outerSide ⟨mate a.1, h.isOuter_mate H a.2⟩ q).symm)
  · obtain ⟨i, m, hi, rfl, rfl⟩ := h.freshMate_cases hab
    have key : ∀ (s : Bool) (i : Fin 4) (m : Fin 3),
        ((!(s == decide ((i : ℕ) % 2 = 0))) == decide (m = 1)) =
          !((!(s == decide ((i.succAbove m : ℕ) % 2 = 0))) == decide (m.predAbove i = 1)) := by
      decide
    exact key s i.1 m
  · exact (hpos a).trans ((H.direction a.1).trans
      (congrArg not (hpos ⟨mate a.1, h.isOuter_mate H a.2⟩).symm))
  · obtain ⟨r, hr⟩ := h.exists_over_old e z
    obtain ⟨r', hr'⟩ := h.exists_over_old e z'
    exact h.eqvGen_of_over H (H.glued r r' (Subtype.ext (hr.apply_eq.symm.trans
      ((congrArg Subtype.val hz).trans hr'.apply_eq)))) hr hr'
  · obtain ⟨i, q, hp⟩ := H.surjective p
    obtain ⟨z, hz⟩ := h.exists_over_fresh (e := e) (i, q)
    exact ⟨z.1, z.2, Subtype.ext (hz.apply_eq.trans (congrArg Subtype.val hp))⟩

end Pattern

include h in
/-- **The region stays regular** if the new vertices are off the graph. -/
theorem isRegular (hP : P.IsRegular) (hf : Injective f)
    (hv : ∀ l m, f l (stdSimplex.vertex m) ∉ P.graph) : (P.withTriangles f).IsRegular := by
  obtain ⟨n, e, positive, mate, H⟩ := hP.isClosedPattern
  obtain ⟨positive', H'⟩ := h.exists_isPairedPattern H
  have : Finite P.Index := .of_equiv _ e
  obtain ⟨N, ⟨e'⟩⟩ := Finite.exists_equiv_fin h.Fresh
  obtain ⟨pos, mate', K⟩ := H'.exists_isClosedPattern e'.symm
  have hg : ∀ z, ∃ l, f l = h.fresh z := fun z => by
    obtain j | i := z
    exacts [h.exists_old j j.2, h.exists_new i i.2]
  have hg' : ∀ l, ∃ z, f l = h.fresh z := fun l => by
    rcases h.face_cases l with ⟨j, hj, hl⟩ | ⟨i, hi, hl⟩
    exacts [⟨.inl ⟨j, hj⟩, hl⟩, ⟨.inr ⟨i, hi⟩, hl⟩]
  choose g hg using hg
  have hrim := h.rim_eq
  have hgb : Bijective g := by
    refine ⟨fun z z' e => ?_, fun l => ?_⟩
    · have e : h.fresh z = h.fresh z' := (hg z).symm.trans ((congrArg f e).trans (hg z'))
      refine e'.injective (FieldTheoryResults.RimSystem.eq_of_tri_eq K (ContinuousMap.ext fun q =>
        Subtype.ext ?_))
      show h.fresh (e'.symm (e' z)) q = h.fresh (e'.symm (e' z')) q
      rw [e'.symm_apply_apply, e'.symm_apply_apply, e]
    · obtain ⟨z, hz⟩ := hg' l
      exact ⟨z, hf ((hg z).trans hz.symm)⟩
  refine
    { nonempty_model := hP.nonempty_model.map fun D => ⟨D.cob, D.isEmpty_out, D.place,
        D.injective_place, D.range_place, D.image_boundary.trans hrim.symm, D.isLocalCycleAt_iff⟩
      isClosedPattern := ⟨N, e'.symm.trans (.ofBijective g hgb), pos, mate', ?_⟩
      inner_subset := hrim ▸ hP.inner_subset
      isOpen_inner := hrim ▸ hP.isOpen_inner
      graph_inter_subset := hrim ▸ hP.graph_inter_subset
      vertex_notMem := hv }
  have K' := K.comp_homeomorph (Homeomorph.setCongr hrim.symm)
  refine (congrArg (IsClosedPattern · pos mate')
    (funext fun i => ContinuousMap.ext fun q => ?_)).mpr K'
  exact Subtype.ext (DFunLike.congr_fun (hg (e'.symm i)) q)

end Region.Fold

end FurtherTheorems.GraphHQFT

end
