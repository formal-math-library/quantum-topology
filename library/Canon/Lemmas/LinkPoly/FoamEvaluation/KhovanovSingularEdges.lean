/-
Counting the singular curves of Khovanov's foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ArcSplitting
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovBalance

/-!
# The singular curves of a closed foam

The singular edges of a closed foam are directed arcs that form circles, its singular curves.  A
property of sides that passes on along the singular curves selects some of these.

## Main results

* `KhovanovFoam.IsComplex.isArcSystem`: the selected singular edges form circles.
* `KhovanovFoam.IsComplex.card_singularCurve`: their number.
-/

namespace KhovanovFoam

open GlFoam GlFoam.Triangulation LinkPoly.FoamEvaluation

variable {T : ℕ} (vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ) (P : Fin T × Fin 3 → Prop)

/-- The singular edges, with their directions, along which a side has the property `P`. -/
abbrev SingularEdge : Type :=
  {x : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) × ℝ //
    ∃ s, IsBinding vertex s ∧ P s ∧ (tail vertex s, head vertex s) = x}

instance : Finite (SingularEdge vertex P) :=
  (Set.finite_range fun s => (tail vertex s, head vertex s)).subset fun _ ⟨s, _, _, h⟩ => ⟨s, h⟩

/-- The property `P` passes on along the singular curves: if a side has it, then so has a side along
each singular edge with a common end. -/
def IsAlongCurves : Prop :=
  ∀ s s', IsBinding vertex s → IsBinding vertex s' → P s →
    (∃ v, v ∈ edge vertex s ∧ v ∈ edge vertex s') → ∃ s'', edge vertex s'' = edge vertex s' ∧ P s''

namespace IsComplex

variable {vertex P} (h : IsComplex vertex)
include h

theorem singularEdge_eq {x y : SingularEdge vertex P} (he : x.1.1 = y.1.1 ∨ x.1.2 = y.1.2) :
    x = y := by
  obtain ⟨s, hs, -, hx⟩ := x.2
  obtain ⟨s', hs', -, hy⟩ := y.2
  rw [← hx, ← hy] at he
  rcases he with he | he
  · exact Subtype.ext (hx.symm.trans ((Prod.ext he (h.singular_out s s' hs hs' he)).trans hy))
  · exact Subtype.ext (hx.symm.trans ((Prod.ext (h.singular_in s s' hs hs' he) he).trans hy))

/-- The selected singular edges of a closed foam form circles. -/
theorem isArcSystem (hc : ∀ s, ¬ IsBoundary vertex s) (hP : IsAlongCurves vertex P) :
    IsArcSystem (fun x : SingularEdge vertex P => x.1.1) fun x => x.1.2 := by
  refine ⟨fun x y he => h.singularEdge_eq (Or.inl he), fun x y he => h.singularEdge_eq (Or.inr he),
    ?_⟩
  rintro ⟨_, s, hs, hp, rfl⟩
  obtain ⟨s', hs', he⟩ := h.exists_next hc hs
  obtain ⟨s'', he', hp'⟩ := hP s s' hs hs' hp
    ⟨head vertex s, Sym2.mem_mk_right _ _, he ▸ Sym2.mem_mk_left _ _⟩
  exact ⟨⟨_, s'', (isBinding_congr he').2 hs', hp', rfl⟩,
    (h.singular_parallel s' s'' he' hs').trans he⟩

/-- The selected singular curves of a closed foam are the circles of the selected singular edges. -/
theorem card_singularCurve (hP : IsAlongCurves vertex P) :
    Nat.card {C : SingularCurve vertex // ∃ s, Quot.mk _ s = C ∧ P s.1} =
      arcCircleCount (fun x : SingularEdge vertex P => x.1.1) fun x => x.1.2 := by
  classical
  let Q := Quot fun x y : SingularEdge vertex P => x.1.2 = y.1.1
  let q : {s // IsBinding vertex s} → Option Q := fun s =>
    if hs : ∃ s', edge vertex s' = edge vertex s.1 ∧ P s' then
      some (Quot.mk _ ⟨(tail vertex s.1, head vertex s.1), hs.choose,
        (isBinding_congr hs.choose_spec.1).2 s.2, hs.choose_spec.2,
        Prod.ext (h.singular_parallel _ _ hs.choose_spec.1 s.2)
          (h.head_eq_of_isBinding hs.choose_spec.1 s.2)⟩)
    else none
  have hq : ∀ s s', SingularMeet vertex s s' → q s = q s' := by
    rintro s s' ⟨v, hv, hv'⟩
    have hpq : (∃ x, edge vertex x = edge vertex s.1 ∧ P x) ↔
        ∃ x, edge vertex x = edge vertex s'.1 ∧ P x :=
      ⟨fun ⟨x, hx, hp⟩ => hP x s'.1 ((isBinding_congr hx).2 s.2) s'.2 hp ⟨v, hx ▸ hv, hv'⟩,
        fun ⟨x, hx, hp⟩ => hP x s.1 ((isBinding_congr hx).2 s'.2) s.2 hp ⟨v, hx ▸ hv', hv⟩⟩
    by_cases hs : ∃ x, edge vertex x = edge vertex s.1 ∧ P x
    · simp only [q, dif_pos hs, dif_pos (hpq.1 hs)]
      refine congrArg some ?_
      rcases Sym2.mem_iff.1 hv with rfl | rfl <;> rcases Sym2.mem_iff.1 hv' with he | he
      · exact congrArg _ (h.singularEdge_eq (Or.inl he))
      · exact (Quot.sound (r := fun x y : SingularEdge vertex P => x.1.2 = y.1.1) he.symm).symm
      · exact Quot.sound he
      · exact congrArg _ (h.singularEdge_eq (Or.inr he))
    · simp only [q, dif_neg hs, dif_neg (mt hpq.2 hs)]
  have meet : ∀ s s' : {s // IsBinding vertex s}, (tail vertex s.1, head vertex s.1) =
      (tail vertex s'.1, head vertex s'.1) → SingularMeet vertex s s' := fun s s' he =>
    ⟨_, Sym2.mem_mk_left _ _, by
      rw [show tail vertex s.1 = tail vertex s'.1 from congrArg Prod.fst he]
      exact Sym2.mem_mk_left _ _⟩
  let g : Q → {C : SingularCurve vertex // ∃ s, Quot.mk _ s = C ∧ P s.1} :=
    Quot.lift (fun x => ⟨Quot.mk _ ⟨x.2.choose, x.2.choose_spec.1⟩, _, rfl, x.2.choose_spec.2.1⟩)
      fun x y he => Subtype.ext <| Quot.sound ⟨x.1.2, by
        rw [← congrArg Prod.snd x.2.choose_spec.2.2]
        exact Sym2.mem_mk_right _ _, by
        rw [he, ← congrArg Prod.fst y.2.choose_spec.2.2]
        exact Sym2.mem_mk_left _ _⟩
  refine (Nat.card_congr (Equiv.ofBijective g ⟨fun a b hab => ?_, ?_⟩)).symm
  · have hg : ∀ a, Quot.lift q hq (g a).1 = some a := fun a => by
      induction a using Quot.inductionOn with
      | h x =>
        have hx := x.2.choose_spec
        show q ⟨x.2.choose, hx.1⟩ = _
        simp only [q, dif_pos (show ∃ s', edge vertex s' = edge vertex x.2.choose ∧ P s' from
          ⟨_, rfl, hx.2.1⟩)]
        exact congrArg (fun y => some (Quot.mk _ y)) (Subtype.ext hx.2.2)
    exact Option.some_injective _ (by rw [← hg a, hab, hg b])
  · rintro ⟨_, s, rfl, hs⟩
    refine ⟨Quot.mk _ ⟨_, s.1, s.2, hs, rfl⟩, Subtype.ext (Quot.sound (meet _ _ ?_))⟩
    exact (Exists.choose_spec (p := fun s' => IsBinding vertex s' ∧ P s' ∧
      (tail vertex s', head vertex s') = (tail vertex s.1, head vertex s.1)) _).2.2

end IsComplex

end KhovanovFoam
