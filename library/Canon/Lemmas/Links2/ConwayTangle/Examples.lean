/-
Diagrams of a crossing and of two vertical strands.
-/
import Canon.Diagram.RationalTangle
import Canon.Lemmas.Tangle.EvenExamples
import Canon.Lemmas.Tangle.PlaneMove
import Canon.Tangle.Presents
import Canon.Tangle.UnorientedTangle

/-!
# Diagrams of a crossing and of two vertical strands

The code of the rational tangle of slope `∞` is a diagram of two vertical strands.  A code may be
shifted sideways and its crossings may be renamed.  This serves to compare the codes of rational
tangles with other codes of the same pictures.

## Main results

* `Published2.Links.ConwayTangle.presents_of_shift`: a tangle shifted sideways has the same codes.
* `Published2.Links.ConwayTangle.presents_of_relabel`: renaming the crossings of a code.
* `Published2.Links.ConwayTangle.exists_presents_inftyTangle`: the diagram of two vertical strands.
* `Published2.Links.ConwayTangle.isTangleOfType_integerCrossing`,
  `Published2.Links.ConwayTangle.isTangleOfType_integerStrands`: the ends of the two tangles.
-/

namespace Published2.Links.ConwayTangle

open Diagram TangleB TangleB.PD Set

variable {a b k : ℕ} {P : PD a b} {o : P.Orientation} {T T' : TangleB k 0}

/-- A code of a tangle is a code of the tangle shifted sideways. -/
theorem presents_of_shift (c : ℝ) (hh : T'.height = T.height)
    (h : ∀ i t, T'.arc i t = ((T.arc i t).1 + c, (T.arc i t).2)) (hP : P.Presents o T) :
    P.Presents o T' := by
  have hmove : T.IsPlaneMove T' (fun p => (p.1 + c, p.2)) := by
    refine ⟨fun i t _ => h i t, fun j => j.elim0, ?_, ?_⟩
    · intro p _ q _ e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      exact Prod.ext (add_right_cancel e1) e2
    · intro p _
      refine ⟨ContinuousLinearMap.id ℝ _, ?_, by simp [det2]⟩
      have := (hasFDerivAt_id (𝕜 := ℝ) p).add_const (c, (0 : ℝ))
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
      exact Prod.ext rfl (add_zero _).symm
  refine RawPD.Presents.planeMove_refl (P := P.toRaw) (o := o.toRaw) hP hmove fun comp par hM => ?_
  have hc : ∀ x : Fin k ⊕ Fin 0, ∀ t, T'.curve x t = ((T.curve x t).1 + c, (T.curve x t).2) := by
    rintro (i | j) t
    exacts [h i t, j.elim0]
  obtain ⟨-, -, -, -, -, -, h7, h8, -, h10, h11, -, -, -⟩ := hM
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨e, h1, h2, -, h3⟩ := h7 i
    rw [hc, h1, h2]
    exact h3
  · simp only [hc]
    exact add_lt_add_left (h8 hij) _
  · obtain ⟨e, h1, h2, -, h3⟩ := h10 i
    rw [hc, h1, h2, hh]
    exact h3
  · simp only [hc]
    exact add_lt_add_left (h11 hij) _


/-- The orientation of a code whose darts are renamed. -/
def relabelOrientation {P Q : PD a b} (φ : Q.Dart → P.Dart) (hE : ∀ d, φ (Q.edge d) = P.edge (φ d))
    (hO : ∀ x, ∃ y, φ (Sum.inl x) = Sum.inl y ∧ φ (Sum.inl (Q.opp x)) = Sum.inl (P.opp y))
    (o : P.Orientation) : Q.Orientation where
  out d := o.out (φ d)
  out_edge d := by rw [hE, o.out_edge]
  out_opp x := by
    obtain ⟨y, h1, h2⟩ := hO x
    rw [h1, h2, o.out_opp]
  loopDir _ := true

/-- A code stays a code of the same tangle when its crossings are renamed and the darts at some of
them are numbered after a half turn. -/
theorem presents_of_relabel {l : ℕ} {P Q : PD a b} {o : P.Orientation} {T : TangleB k l}
    (e : Q.Crossing ≃ P.Crossing) (r : Q.Crossing → Bool) (φ : Q.Dart → P.Dart)
    (hφ : ∀ c i, φ (Sum.inl (c, i)) = Sum.inl (e c, if r c then i + 2 else i))
    (hφ' : ∀ p, φ (Sum.inr p) = Sum.inr p) (hE : ∀ d, φ (Q.edge d) = P.edge (φ d))
    (hv : ∀ c, Q.oddOver c = P.oddOver (e c)) (hl : Q.loops = P.loops) (hP : P.Presents o T) :
    ∃ o' : Q.Orientation, Q.Presents o' T := by
  have hO : ∀ x, ∃ y, φ (Sum.inl x) = Sum.inl y ∧ φ (Sum.inl (Q.opp x)) = Sum.inl (P.opp y) := by
    rintro ⟨c, i⟩
    refine ⟨_, hφ c i, (hφ c (i + 2)).trans ?_⟩
    cases r c
    · rfl
    · rfl
  refine ⟨relabelOrientation φ hE hO o, hP.1, ?_⟩
  obtain ⟨hg, comp, par, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hP
  have hc : ∀ c i, comp (φ (Sum.inl (c, i))) = comp (Sum.inl (e c, i)) ∧
      par (φ (Sum.inl (c, i))) = par (Sum.inl (e c, i)) := fun c i => by
    rw [hφ]
    cases r c
    · exact ⟨rfl, rfl⟩
    · exact h1 (e c, i)
  refine ⟨comp ∘ φ, par ∘ φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨y, e1, e2⟩ := hO x
    simp only [Function.comp_apply, e1, e2]
    exact h1 y
  · exact fun d => h2 _
  · intro c
    simp only [Function.comp_apply, hc]
    exact h3 (e c)
  · intro c
    simp only [Function.comp_apply, hc, hv]
    exact h4 (e c)
  · intro c
    have ho : ∀ i, o.out (Sum.inl (P.opp (e c, i))) = !o.out (Sum.inl (e c, i)) := fun i =>
      o.out_opp _
    have hout : (o.out (φ (Sum.inl (c, 0))) = o.out (φ (Sum.inl (c, 1))) ↔
        o.out (Sum.inl (e c, 0)) = o.out (Sum.inl (e c, 1))) := by
      rw [hφ, hφ]
      cases r c
      · exact Iff.rfl
      · have e0 := ho 0
        have e1 := ho 1
        change o.out (Sum.inl (P.opp (e c, 0))) = o.out (Sum.inl (P.opp (e c, 1))) ↔ _
        rw [e0, e1, Bool.not_inj_iff]
    simp only [Function.comp_apply, hc]
    exact hout.trans (h5 (e c))
  · simp only [Function.comp_apply, hc]
    exact h6.comp (e.bijective.bijOn_univ)
  · intro i
    have := h7 i
    rw [← hφ'] at this
    exact this
  · simp only [Function.comp_apply, hφ']
    exact h8
  · simp only [Function.comp_apply, hφ']
    exact h9
  · intro i
    have := h10 i
    rw [← hφ'] at this
    exact this
  · simp only [Function.comp_apply, hφ']
    exact h11
  · simp only [Function.comp_apply, hφ']
    exact h12
  · intro d hd
    obtain ⟨δ, hδ, hs⟩ := h13 (φ d) hd
    rw [← hE] at hs
    exact ⟨δ, hδ, hs⟩
  · exact hl.trans h14

/-- A crossing has its four ends at the standard places. -/
theorem isTangleOfType_integerCrossing (pos : Bool) : (integerCrossing pos).IsTangleOfType 1 1 :=
  ⟨rfl, (range_endPoint_eq_iff (range_endPoint_integerCrossing pos) _ _).2
    ⟨((natCast_image_Icc_eq_pair_iff _).2 rfl).symm,
      ((natCast_image_Icc_eq_pair_iff _).2 rfl).symm⟩,
    fun i => ⟨1 / 4, by norm_num, integerCrossing_vertical pos i⟩⟩

/-- Two vertical strands have their four ends at the standard places. -/
theorem isTangleOfType_integerStrands : (integerStrands 2).IsTangleOfType 1 1 := by
  have hT : ∀ i, (integerStrands 2).arc i = Curve.strand (((i : ℕ) : ℝ) + 1) 1 true := fun _ => rfl
  have hr := range_endPoint_of_strands hT
  exact ⟨rfl, (range_endPoint_eq_iff hr _ _).2
    ⟨range_integerStrands_pos 2, range_integerStrands_pos 2⟩, fun i => ⟨1, one_pos, fun t _ => by
      rw [deriv_arc_of_strands hT]
      exact ⟨rfl, rfl⟩⟩⟩

/-- The code of the rational tangle of slope `∞` is a diagram of two vertical strands. -/
theorem exists_presents_inftyTangle : ∃ o, (rationalTangle []).Presents o (integerStrands 2) := by
  have hp : ∀ p ∈ (integerStrands 2).carrier, p.2.1 = 0 := by
    rintro p (hp | hp)
    · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hp
      rfl
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0
  have hg : (integerStrands 2).HasGenericProjection := by
    refine hasGenericProjection_of_planar hp ?_
    rintro j (⟨i, t, -, rfl⟩ | ⟨k, -⟩)
    · have h : deriv ((integerStrands 2).arc i) t = (0, 0, -1) := Curve.deriv_strand _ _ _ t
      rw [h]
      exact ⟨rfl, fun h0 => by simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0⟩
    · exact k.elim0
  have hcr := crossings_eq_empty_of_planar hp
  refine ⟨⟨Sum.elim (fun _ => false) (Sum.elim (fun _ => false) fun _ => true), by decide,
    fun x => x.1.elim0, fun _ => true⟩, hg, Sum.elim (fun x => x.1.elim0) (Sum.elim Sum.inl Sum.inl),
    Sum.elim (fun x => x.1.elim0) (Sum.elim (fun _ => 1) fun _ => 0), fun x => x.1.elim0, ?_,
    fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (x | i | i)
    exacts [x.1.elim0, ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩]
  · rw [hcr]
    exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun x hx => absurd hx (notMem_empty x)⟩
  · intro i
    refine ⟨(i, true), rfl, rfl, rfl, ?_⟩
    show ((integerStrands 2).arc i 1).2.2 = 0
    rw [integerStrands_arc, sub_self]
  · intro i j hij
    show ((integerStrands 2).arc i 1).1 < ((integerStrands 2).arc j 1).1
    rw [integerStrands_arc, integerStrands_arc]
    exact add_lt_add_left (by exact_mod_cast hij) 1
  · rintro ⟨i, b⟩ h0
    refine ⟨i, ?_⟩
    change ((integerStrands 2).arc i (if b then 1 else 0)).2.2 = 0 at h0
    rw [integerStrands_arc] at h0
    cases b
    · simp at h0
    · rfl
  · intro i
    refine ⟨(i, false), rfl, rfl, rfl, ?_⟩
    show ((integerStrands 2).arc i 0).2.2 = 1
    rw [integerStrands_arc, sub_zero]
  · intro i j hij
    show ((integerStrands 2).arc i 0).1 < ((integerStrands 2).arc j 0).1
    rw [integerStrands_arc, integerStrands_arc]
    exact add_lt_add_left (by exact_mod_cast hij) 1
  · rintro ⟨i, b⟩ h0
    refine ⟨i, ?_⟩
    change ((integerStrands 2).arc i (if b then 1 else 0)).2.2 = 1 at h0
    rw [integerStrands_arc] at h0
    cases b
    · rfl
    · simp at h0
  · rintro (x | i | i) hd
    · exact x.1.elim0
    · exact absurd hd Bool.false_ne_true
    · exact ⟨1, one_pos, rfl, (zero_add 1).symm, fun θ _ => by rw [hcr]; exact notMem_empty _⟩
  · exact Nat.card_of_isEmpty.symm

end Published2.Links.ConwayTangle
