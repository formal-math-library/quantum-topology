/-
Steps of a string in the theories of the group of order two.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.SignTheories
import Canon.Lemmas.FusionTheory.WalkerWang.SemionTheta

/-!
# Steps of a string in the theories of the group of order two

For any ribbon graph, a slide or a swing of a string in the theory `signTheory w` has
one outcome. The six kinds of slide are told apart by the root of the vertex and the direction of
the leg that the end leaves.
-/

namespace LatticeConjectures.SignModel

open FusionTheory CombinatorialMapB Matrix FusionTheory.WalkerWangTest

/-- A sum over a splitting space of a theory of `ℤˣ` has at most one term. -/
theorem sum_V_sign (w : Bool) {A : Type*} [AddCommMonoid A] (a b c : ℤˣ)
    (f : (signTheory w).V a b c → A) : ∑ i, f i = if h : a * b = c then f ⟨h⟩ else 0 := by
  split_ifs with h
  · exact Fintype.sum_eq_single _ fun i hi =>
      absurd (Subsingleton.elim (α := PLift (a * b = c)) i _) hi
  · exact Finset.sum_eq_zero fun i _ => absurd i.down h

/-- The F-symbols are the cocycle. -/
theorem signTheory_F (w : Bool) (a b c u : ℤˣ) (l r) :
    (signTheory w).F a b c u l r = signCocycle w a b c := rfl

/-- The state `(a, b; ab)`. -/
def sst (w : Bool) (a b : ℤˣ) : Σ a b c, (signTheory w).V a b c := ⟨a, b, a * b, ⟨rfl⟩⟩

/-- A state of a theory of `ℤˣ` is fixed by its first two labels. -/
theorem sign_state_ext (w : Bool) {z z' : Σ a b c, (signTheory w).V a b c} (h₁ : z.1 = z'.1)
    (h₂ : z.2.1 = z'.2.1) : z = z' := by
  obtain ⟨a, b, c, ⟨h⟩⟩ := z
  obtain ⟨a', b', c', ⟨h'⟩⟩ := z'
  dsimp only at h₁ h₂
  subst h₁ h₂ h h'
  rfl

variable {D : Type} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  (b : {dir : E → D // Γ.IsBranching dir}) {d : D} (w : Bool) (s x y : ℤˣ)

section

variable (hr : Γ.IsRoot b.1 d)
include hr

/-- The end leaves a root that comes in. -/
theorem slide_root_in (hd : ¬ b.1 (Γ.edge d) = d) :
    IsCol ((signTheory w).slideMatrix Γ b s d) (sst w x y, sst w (x * y) s)
      (sst w x (y * s), sst w y s) (signCocycle w x y s) := by
  intro Z
  rw [slideMatrix, if_pos hr, if_neg hd]
  simp only [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type, sum_V_sign,
    Finset.sum_dite_eq, Finset.sum_dite_irrel, Finset.sum_const_zero,
    UnitsInt.univ]
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or x with rfl | rfl <;>
    rcases Int.units_eq_one_or y with rfl | rfl <;>
    cases w <;> simp +decide [sst, Finset.sum_insert, signTheory_F, signCocycle, semionCocycle,
      Matrix.single_apply, eq_comm (a := Z)] <;> rfl

/-- The end leaves a root that goes out. -/
theorem slide_root_out (hd : b.1 (Γ.edge d) = d) :
    IsCol ((signTheory w).slideMatrix Γ b s d) (sst w x y, sst w s (s * (x * y)))
      (sst w (s * x) y, sst w s (s * x)) (star (signCocycle w s (s * x) y)) := by
  intro Z
  rw [slideMatrix, if_pos hr, if_pos hd]
  simp only [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type, sum_V_sign,
    Finset.sum_dite_eq, Finset.sum_dite_irrel, Finset.sum_const_zero,
    UnitsInt.univ]
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or x with rfl | rfl <;>
    rcases Int.units_eq_one_or y with rfl | rfl <;>
    cases w <;> simp +decide [sst, Finset.sum_insert, signTheory_F, signCocycle, semionCocycle,
      qdim_signTheory, Matrix.single_apply, eq_comm (a := Z)] <;> rfl

end

section

variable (hd₀ : ¬ Γ.IsRoot b.1 d) (hr : Γ.IsRoot b.1 (Γ.rot d))
include hd₀ hr

/-- The end leaves a leg that goes out, before the root. -/
theorem slide_before_out (hd : b.1 (Γ.edge d) = d) :
    IsCol ((signTheory w).slideMatrix Γ b s d) (sst w x y, sst w s (s * x))
      (sst w (s * x) y, sst w s (s * (x * y))) (signCocycle w s (s * x) y) := by
  intro Z
  rw [slideMatrix, if_neg hd₀, if_pos hr, if_pos hd]
  simp only [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type, sum_V_sign,
    Finset.sum_dite_eq, Finset.sum_dite_irrel, Finset.sum_const_zero,
    UnitsInt.univ]
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or x with rfl | rfl <;>
    rcases Int.units_eq_one_or y with rfl | rfl <;>
    cases w <;> simp +decide [sst, Finset.sum_insert, signTheory_F, signCocycle, semionCocycle,
      Matrix.single_apply, eq_comm (a := Z)] <;> rfl

/-- The end leaves a leg that comes in, before the root. -/
theorem slide_before_in (hd : ¬ b.1 (Γ.edge d) = d) :
    IsCol ((signTheory w).slideMatrix Γ b s d) (sst w x y, sst w y s)
      (sst w x (y * s), sst w (x * y) s) (star (signCocycle w x y s)) := by
  intro Z
  rw [slideMatrix, if_neg hd₀, if_pos hr, if_neg hd]
  simp only [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type, sum_V_sign,
    Finset.sum_dite_eq, Finset.sum_dite_irrel, Finset.sum_const_zero,
    UnitsInt.univ]
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or x with rfl | rfl <;>
    rcases Int.units_eq_one_or y with rfl | rfl <;>
    cases w <;> simp +decide [sst, Finset.sum_insert, signTheory_F, signCocycle, semionCocycle,
      qdim_signTheory, Matrix.single_apply, eq_comm (a := Z)] <;> rfl

end

section

variable (hd₀ : ¬ Γ.IsRoot b.1 d) (hr : ¬ Γ.IsRoot b.1 (Γ.rot d))
include hd₀ hr

/-- The end leaves a leg that goes out for another leg. -/
theorem slide_legs_out (hd : b.1 (Γ.edge d) = d) :
    IsCol ((signTheory w).slideMatrix Γ b s d) (sst w x y, sst w s (s * y))
      (sst w (x * s) (s * y), sst w x s) (star (signCocycle w x s (s * y))) := by
  intro Z
  rw [slideMatrix, if_neg hd₀, if_neg hr, if_pos hd]
  simp only [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type, sum_V_sign,
    Finset.sum_dite_eq, Finset.sum_dite_irrel, Finset.sum_const_zero,
    UnitsInt.univ]
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or x with rfl | rfl <;>
    rcases Int.units_eq_one_or y with rfl | rfl <;>
    cases w <;> simp +decide [sst, Finset.sum_insert, signTheory_F, signCocycle, semionCocycle,
      Matrix.single_apply, eq_comm (a := Z)] <;> rfl

/-- The end leaves a leg that comes in for another leg. -/
theorem slide_legs_in (hd : ¬ b.1 (Γ.edge d) = d) :
    IsCol ((signTheory w).slideMatrix Γ b s d) (sst w x y, sst w x s)
      (sst w (x * s) (s * y), sst w s (s * y)) (signCocycle w x s (s * y)) := by
  intro Z
  rw [slideMatrix, if_neg hd₀, if_neg hr, if_neg hd]
  simp only [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type, sum_V_sign,
    Finset.sum_dite_eq, Finset.sum_dite_irrel, Finset.sum_const_zero,
    UnitsInt.univ]
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or x with rfl | rfl <;>
    rcases Int.units_eq_one_or y with rfl | rfl <;>
    cases w <;> simp +decide [sst, Finset.sum_insert, signTheory_F, signCocycle, semionCocycle,
      qdim_signTheory, Matrix.single_apply, eq_comm (a := Z)] <;> rfl

end

/-- The configuration with the labels `l` on the edges. -/
def signConfig (l : E → ℤˣ) : (z : E ⊕ V) → (signTheory w).SiteBasis Γ z
  | Sum.inl e => ⟨fun _ => l e, fun _ => (Int.units_inv_eq_self _).symm⟩
  | Sum.inr _ => none

omit [DecidableEq D] in
/-- Every configuration is given by its labels. -/
theorem exists_eq_signConfig (c : (z : E ⊕ V) → (signTheory w).SiteBasis Γ z) :
    ∃ l : E → ℤˣ, c = signConfig w l := by
  classical
  refine ⟨fun e => if h : ∃ d, Γ.edge d = e then (c (Sum.inl e)).1 ⟨h.choose, h.choose_spec⟩
    else 1, funext fun z => ?_⟩
  cases z with
  | inl e =>
    refine Subtype.ext (funext fun ⟨d, hd⟩ => ?_)
    have h : ∃ d, Γ.edge d = e := ⟨d, hd⟩
    simp only [signConfig, dif_pos h]
    rcases (Γ.edge_eq_iff h.choose d).1 (h.choose_spec.trans hd.symm) with e' | e'
    · exact congrArg _ (Subtype.ext e')
    · refine Eq.trans ?_ (((c (Sum.inl e)).2 ⟨h.choose, h.choose_spec⟩).trans
        (Int.units_inv_eq_self _))
      exact congrArg _ (Subtype.ext e')
  | inr v =>
    match hc : c (Sum.inr v) with
    | none => rfl
    | some ⟨⟨_, _, _, ⟨_⟩⟩, h⟩ =>
      exact absurd h (not_lt_of_ge (Fintype.card_le_one_iff_subsingleton.2
        (inferInstanceAs (Subsingleton (PLift _)))))

/-- The state at a root of a configuration whose labels fuse there. -/
theorem isStateAt_signConfig (l : E → ℤˣ) {r : D} (hr : Γ.IsRoot b.1 r)
    (z : Σ a b c, (signTheory w).V a b c) :
    (signTheory w).IsStateAt Γ b.1 (signConfig w l) r z ↔
      z = sst w (l (Γ.edge (Γ.firstLeg b.1 r))) (l (Γ.edge (Γ.secondLeg b.1 r))) ∧
        l (Γ.edge (Γ.firstLeg b.1 r)) * l (Γ.edge (Γ.secondLeg b.1 r)) = l (Γ.edge r) := by
  have hl : (signTheory w).stateLabels Γ b.1 (signConfig w l) r =
      (l (Γ.edge (Γ.firstLeg b.1 r)), l (Γ.edge (Γ.secondLeg b.1 r)), l (Γ.edge r)) := by
    have hc : ∀ d, (signTheory w).dartLabel Γ (signConfig w l) d = l (Γ.edge d) := fun _ => rfl
    have hi : ∀ a, (signTheory w).dual a = a := fun a => Int.units_inv_eq_self a
    simp only [stateLabels, firstLeg, secondLeg, hc, hi, hr, true_and]
    split <;> rfl
  constructor
  · rintro ⟨h, -⟩
    obtain ⟨a, a', c, ⟨hm⟩⟩ := z
    rw [hl] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨sign_state_ext w rfl rfl, hm⟩
  · rintro ⟨rfl, hm⟩
    refine ⟨by rw [hl]; exact Prod.ext rfl (Prod.ext rfl hm), ?_⟩
    exact Fintype.card_eq_one_iff.2 ⟨⟨rfl⟩, fun _ => Subsingleton.elim (α := PLift _) _ _⟩

/-- A swing on an edge that leaves. -/
theorem cross_out (hd : b.1 (Γ.edge d) = d) (top back : Bool) :
    IsCol ((signTheory w).crossMatrix (signBraiding w) Γ b s d top back)
      (sst w x s) (sst w s x)
      (bif top then star (signPhase w s x) else signPhase w x s) := by
  intro Z
  rw [crossMatrix, if_pos hd]
  simp only [Matrix.sum_apply, sum_V_sign, UnitsInt.univ, signBraiding_R]
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or x with rfl | rfl <;>
    cases top <;> cases w <;>
    simp +decide [sst, Finset.sum_insert, signPhase, semionPhase, Matrix.single_apply,
      eq_comm (a := Z)] <;> rfl

/-- A swing on an edge that comes in, with the twist when the end turns back. -/
theorem cross_in (hd : ¬ b.1 (Γ.edge d) = d) (top back : Bool) :
    IsCol ((signTheory w).crossMatrix (signBraiding w) Γ b s d top back)
      (sst w s x) (sst w x s)
      ((bif top then signPhase w s x else star (signPhase w x s)) *
        (bif back then bif top then signPhase w s s else star (signPhase w s s)
          else 1)) := by
  intro Z
  rw [crossMatrix, if_neg hd]
  simp only [Matrix.sum_apply, sum_V_sign, UnitsInt.univ, signBraiding_R,
    topologicalSpin_signBraiding]
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or x with rfl | rfl <;>
    cases top <;> cases back <;> cases w <;>
    simp +decide [sst, Finset.sum_insert, signPhase, semionPhase, Matrix.single_apply,
      eq_comm (a := Z)] <;> rfl

end LatticeConjectures.SignModel
