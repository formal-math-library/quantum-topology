/-
The twist flows of representations in SU(2), in the proofs and officially.
-/
import Canon.Lemmas.SU2Rep.Ergodicity.TwistClass
import Canon.Published2.GoldmanTwist

/-!
# Twist flows along the standard curves of a surface

The proofs twist tuples of elements of `SU(2)`, the values of a representation at standard
generators of a surface group, along the generators and along the curves between neighbouring
handles.  These are the official twists of representations along the same loops.

## Main definitions and results

* `Published2.Links.GoldmanTwist.cutLoops`: the loops of the surface cut open along a curve.
* `Published2.Links.GoldmanTwist.isTwist_iff_twistMove`: twists of representations and of tuples.
* `Published2.Links.GoldmanTwist.isTwist_iff_twistFlow`: the twist flow on tuples.
* `Published2.Links.GoldmanTwist.isTwist_iff_twistHom`: the twist flow on representations.
* `Published2.Links.GoldmanTwist.twistClass_eq_iff`: the twist flow on classes of representations.
-/

open Matrix SU2Rep Published2.GoldmanTwist

noncomputable section

namespace Published2.Links.GoldmanTwist

section Group

variable {π G : Type*} [Group π] [Group G] {g : ℕ}

/-- Loops that generate the group of the surface cut open along a curve, for a tuple `x` of standard
generators of the surface. -/
def cutLoops (x : Fin g × Fin 2 → π) : TwistCurve g → Set π
  | .first i => x '' {(i, 1)}ᶜ ∪ {x (i, 1) * x (i, 0) * (x (i, 1))⁻¹}
  | .second i => x '' {(i, 0)}ᶜ ∪ {x (i, 0) * x (i, 1) * (x (i, 0))⁻¹}
  | .mix i j _ => x '' {(i, 0), (i, 1), (j, 0)}ᶜ ∪
      {x (i, 0) * x (j, 0), x (i, 0) * x (i, 1) * (x (i, 0))⁻¹, mixValue i j x}

/-- A loop that crosses a curve once and runs else in the surface cut open along the curve. -/
def crossingLoop (x : Fin g × Fin 2 → π) : TwistCurve g → π
  | .first i => x (i, 1)
  | .second i => x (i, 0)
  | .mix i _ _ => x (i, 0)

/-- **Twists of tuples.**  Let `x` be a tuple of standard generators, `φ` and `φ'` two
representations, and `h` an element that commutes with the value of `φ` at a curve.  Then `φ'` is
the official twist of `φ` along the curve by `h⁻¹` exactly if its values at the generators are the
twist of those of `φ` by `h` in the sense of the proofs. -/
theorem isTwist_iff_twistMove (x : Fin g × Fin 2 → π) (T : TwistCurve g) {h : G} {φ φ' : π →* G}
    (hc : Commute h (curveValue T (φ ∘ x))) :
    IsTwist (Subgroup.closure (cutLoops x T)) (crossingLoop x T) h⁻¹ φ φ' ↔
      φ' ∘ x = twistMove T h (φ ∘ x) := by
  have hcl : (∀ y ∈ Subgroup.closure (cutLoops x T), φ' y = φ y) ↔
      ∀ y ∈ cutLoops x T, φ' y = φ y :=
    Subgroup.closure_le (φ'.eqLocus φ)
  have e {γ : G} (hγ : Commute h γ) : h⁻¹ * γ * h = γ := by
    rw [mul_assoc, ← hγ.eq, inv_mul_cancel_left]
  -- a twist that changes only one generator
  have key (p q : Fin g × Fin 2) (hpq : p ≠ q) (hp : Commute h (φ (x p))) :
      ((∀ y ∈ x '' {q}ᶜ ∪ {x q * x p * (x q)⁻¹}, φ' y = φ y) ∧ φ' (x q) = φ (x q) * h⁻¹) ↔
        φ' ∘ x = Function.update (φ ∘ x) q (φ (x q) * h⁻¹) := by
    refine ⟨fun h' => Function.eq_update_iff.2 ⟨h'.2, fun r hr => h'.1 _ (.inl ⟨r, hr, rfl⟩)⟩,
      fun h' => ?_⟩
    obtain ⟨hq, hr⟩ := Function.eq_update_iff.1 h'
    refine ⟨?_, hq⟩
    rintro _ (⟨r, hr', rfl⟩ | rfl)
    · exact hr r hr'
    · have hq' : φ' (x q) = φ (x q) * h⁻¹ := hq
      have hp' : φ' (x p) = φ (x p) := hr p hpq
      rw [map_mul, map_mul, map_inv, hq', hp', map_mul, map_mul, map_inv, _root_.mul_inv_rev,
        inv_inv]
      calc _ = φ (x q) * (h⁻¹ * φ (x p) * h) * (φ (x q))⁻¹ := by group
        _ = _ := by rw [e hp]
  rw [IsTwist, hcl]
  cases T with
  | first i => exact key (i, 0) (i, 1) (by simp) hc
  | second i => exact key (i, 1) (i, 0) (by simp) hc
  | mix i j hij =>
    have hij' : ((i, 0) : Fin g × Fin 2) ≠ (j, 0) := by simp [TwistCurve.ne_of_mix hij]
    have hv : φ' ∘ x = twistMove (.mix i j hij) h (φ ∘ x) ↔
        φ' (x (j, 0)) = h * φ (x (j, 0)) ∧ φ' (x (i, 1)) = h * φ (x (i, 1)) * h⁻¹ ∧
          φ' (x (i, 0)) = φ (x (i, 0)) * h⁻¹ ∧
            ∀ p ∈ ({(i, 0), (i, 1), (j, 0)}ᶜ : Set (Fin g × Fin 2)), φ' (x p) = φ (x p) := by
      refine ⟨fun h' => ?_, fun ⟨h1, h2, h3, h4⟩ => funext fun p => ?_⟩
      · have h'' (p) : φ' (x p) = twistMove (.mix i j hij) h (φ ∘ x) p := congrFun h' p
        refine ⟨(h'' _).trans ?_, (h'' _).trans ?_, (h'' _).trans ?_, fun p hp => (h'' p).trans ?_⟩
        · simp [twistMove]
        · simp [twistMove]
        · simp [twistMove, hij']
        · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp
          simp [twistMove, hp]
      · by_cases hj : p = (j, 0)
        · subst hj
          simpa [twistMove] using h1
        by_cases hi1 : p = (i, 1)
        · subst hi1
          simpa [twistMove] using h2
        by_cases hi0 : p = (i, 0)
        · subst hi0
          simpa [twistMove, hij'] using h3
        · simpa [twistMove, hj, hi1, hi0] using h4 p (by simp [hj, hi1, hi0])
    constructor
    · rintro ⟨h1, h2⟩
      replace h2 : φ' (x (i, 0)) = φ (x (i, 0)) * h⁻¹ := h2
      have e1 := h1 (x (i, 0) * x (j, 0)) (.inr (.inl rfl))
      have e2 := h1 (x (i, 0) * x (i, 1) * (x (i, 0))⁻¹) (.inr (.inr (.inl rfl)))
      rw [map_mul, map_mul, h2, mul_assoc, mul_right_inj, inv_mul_eq_iff_eq_mul] at e1
      refine hv.2 ⟨e1, ?_, h2, fun p hp => h1 _ (.inl ⟨p, hp, rfl⟩)⟩
      have e3 := congrArg (fun z => h * (φ (x (i, 0)))⁻¹ * z * φ (x (i, 0)) * h⁻¹) e2
      simpa [h2, mul_assoc] using e3
    · intro h'
      obtain ⟨h1, h2, h3, h4⟩ := hv.1 h'
      refine ⟨?_, h3⟩
      rintro _ (⟨p, hp, rfl⟩ | rfl | rfl | rfl)
      · exact h4 p hp
      · simp [h1, h3, mul_assoc]
      · simp [h2, h3, mul_assoc]
      · have h5 := curveValue_twistMove (.mix i j hij) hc
        rw [← h', ← map_curveValue, ← map_curveValue] at h5
        exact h5

end Group

variable {g : ℕ}

/-- The inverse element of the one-parameter group belongs to the opposite time. -/
theorem inv_twistPower (t : ℝ) (γ : specialUnitaryGroup (Fin 2) ℂ) :
    (twistPower t γ)⁻¹ = twistPower (-t) γ :=
  inv_eq_of_mul_eq_one_left (by rw [← twistPower_add, neg_add_cancel, twistPower_zero])

/-- **The twist flow on tuples.**  The tuples are the representations of the free group, the
fundamental group of the surface with one hole.  The flow of the proofs is at the time `t` the
official twist along the curve by `exp (-t (γ - γ⁻¹) / 2)`, where `γ` is the value of the tuple at
the curve. -/
theorem isTwist_iff_twistFlow (T : TwistCurve g) (t : ℝ)
    (x y : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    IsTwist (Subgroup.closure (cutLoops FreeGroup.of T)) (crossingLoop FreeGroup.of T)
        (twistPower (-t) (curveValue T x)) (FreeGroup.lift x) (FreeGroup.lift y) ↔
      y = twistFlow T t x := by
  have h (z : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
      FreeGroup.lift z ∘ FreeGroup.of = z := funext fun p => FreeGroup.lift_apply_of ..
  rw [← inv_twistPower, isTwist_iff_twistMove, h, h, twistFlow]
  rw [h]
  exact commute_twistPower t _

variable {Γ : Type*} [Group Γ] {a b : Fin g → Γ}

/-- **The twist flow on representations.**  For every group with standard generators of a closed
surface, the flow of the proofs at the time `t` is the official twist along the curve by `exp (-t (γ
- γ⁻¹) / 2)`, where `γ` is the value of the representation at the curve. -/
theorem isTwist_iff_twistHom (hab : IsStandardGenerators a b) (T : TwistCurve g) (t : ℝ)
    (ρ ρ' : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    IsTwist (Subgroup.closure (cutLoops (standardTuple a b) T)) (crossingLoop (standardTuple a b) T)
        (twistPower (-t) (ρ (curveValue T (standardTuple a b)))) ρ ρ' ↔
      ρ' = hab.twistHom T t ρ := by
  rw [← inv_twistPower, map_curveValue, isTwist_iff_twistMove _ _ (commute_twistPower t _)]
  exact (eq_comm.trans (Eq.congr_left (hab.twistHom_comp T t ρ)).symm).trans
    ⟨fun h => hab.hom_ext_tuple h.symm, fun h => by rw [h]⟩

/-- **The twist flow on classes of representations.**  It sends the class of a representation to
that of its official twist, and to no other class. -/
theorem twistClass_eq_iff (hab : IsStandardGenerators a b) (T : TwistCurve g) (t : ℝ)
    (u v : RepSpace Γ) : hab.twistClass T t u = v ↔ ∃ ρ ρ', RepSpace.mk ρ = u ∧ RepSpace.mk ρ' = v ∧
      IsTwist (Subgroup.closure (cutLoops (standardTuple a b) T))
        (crossingLoop (standardTuple a b) T)
          (twistPower (-t) (ρ (curveValue T (standardTuple a b)))) ρ ρ' := by
  simp only [isTwist_iff_twistHom hab]
  constructor
  · rintro rfl
    obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective u
    exact ⟨ρ, _, rfl, rfl, rfl⟩
  · rintro ⟨ρ, _, rfl, rfl, rfl⟩
    rfl

end Published2.Links.GoldmanTwist
