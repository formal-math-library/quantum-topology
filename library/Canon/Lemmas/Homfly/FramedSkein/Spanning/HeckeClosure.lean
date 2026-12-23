/-
Closures of braids in the framed skein of the annulus as traces on the skein algebras of braids.
-/
import Canon.Lemmas.Braid.ClosedBraid.WordMoves
import Canon.Lemmas.Braid.WordInvariant
import Canon.Lemmas.Homfly.FramedSkein.AnnulusCommute
import Canon.Lemmas.Homfly.FramedSkein.Spanning.CurveRecursion
import Canon.Lemmas.Homfly.FramedSkein.Spanning.SideBySide
import Canon.Lemmas.Homfly.SkeinOfHecke

/-!
# The closure map into the framed skein of the annulus

The class of a closed braid depends only on the braid and is a trace; by the skein relation it
descends to the skein algebra of braids with `σ - σ⁻¹ = z`; and a braid beside a cycle closes to
the product of the closures.

## Main results

* `Homfly.FramedAnnulus.closure_eq_of_mk_eq`: the closure of a word depends only on its braid.
* `Homfly.FramedAnnulus.exists_closureTrace`: the family of traces on the skein algebras.
-/

noncomputable section

namespace Homfly.FramedAnnulus

open Braid Braid.ClosedBraid TorusLoop
open scoped ContDiff

variable {R : Type*} [CommRing R] (a z δ : R) {n : ℕ}

/-- Loops of configurations homotopic to closed braids give their closures. -/
theorem closure_eq_of_confHomotopic {w w' : List (Fin (n - 1) × Bool)}
    (hπ : strandPerm w' = strandPerm w)
    (h : ConfHomotopic (strandPerm w) (fun k θ => (strandPos w k θ).1)
      (fun k θ => (strandPos w k θ).2) (fun k θ => (strandPos w' k θ).1)
      fun k θ => (strandPos w' k θ).2) :
    closure a z δ w = closure a z δ w' := by
  refine TorusAlgebra.decorate_one_injective a z δ ?_
  have hc := isConfLoop_strandPos w'
  rw [element_word, element_word]
  rw [hπ] at hc
  refine (element_arctan_congr h (isConfLoop_strandPos w) hc).trans (element_congr ?_)
  exact (loopClass_relabel _ (Equiv.refl _) _ (fun k θ => rfl) fun k θ => rfl).symm

/-- A change of the end of a word between two layered words with one permutation. -/
theorem closure_append_eq (u : List (Fin (n - 1) × Bool)) {x y : List (Fin (n - 1) × Bool)}
    {ρ : Fin n → ℤ} (hx : StrictLayered x ρ) (hy : StrictLayered y ρ)
    (hperm : strandPerm x = strandPerm y) :
    closure a z δ (u ++ x) = closure a z δ (u ++ y) :=
  closure_eq_of_confHomotopic a z δ (by rw [strandPerm_append, strandPerm_append, hperm])
    (confHomotopic_strandPos_append u hx hy hperm)

/-- The closure is unchanged when the first letter is moved to the end. -/
theorem closure_rotate (x : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    closure a z δ (x :: w) = closure a z δ (w ++ [x]) := by
  refine TorusAlgebra.decorate_one_injective a z δ ?_
  have hφ : ContDiff ℝ ∞ fun θ : ℝ => θ + 2 * Real.pi / (w.length + 1) :=
    contDiff_id.add contDiff_const
  have hh := ConfHomotopic.comp_reparam (isConfLoop_strandPos (x :: w)) hφ (fun θ => by ring)
  rw [element_word, element_word]
  refine (element_arctan_congr hh (isConfLoop_strandPos (x :: w)) hh.isConfLoop_right).trans
    (element_congr (loopClass_relabel _ (BraidGroup.adjSwap n x.1) _ ?_ ?_))
  all_goals
    intro k θ
    simp only [wordY, wordH, strandPos_append_singleton x w, adjSwap_adjSwap]

/-- **The closure of a word depends only on its braid.** -/
theorem closure_eq_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    closure a z δ w = closure a z δ w' := by
  refine BraidGroup.wordInvariant (closure a z δ) (closure_rotate a z δ)
    (fun u i b => ?_) (fun u i j hij => ?_) (fun u i j hij => ?_) hw
  · have h := closure_append_eq a z δ u (strictLayered_cancel i b) (strictLayered_nil _)
      (strandPerm_cancel i b)
    rwa [List.append_nil] at h
  · exact closure_append_eq a z δ u (strictLayered_far hij) (strictLayered_far' hij)
      (strandPerm_far hij)
  · exact closure_append_eq a z δ u (strictLayered_braid hij) (strictLayered_braid' hij)
      (strandPerm_braid hij)

/-- Every braid is the braid of a word. -/
theorem exists_braidWord (β : BraidGroup n) :
    ∃ w : List (Fin (n - 1) × Bool), BraidGroup.mk n (FreeGroup.mk w) = β := by
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n β
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
  exact ⟨w, rfl⟩

/-- The closure of a braid. -/
def closureBraid (β : BraidGroup n) : FramedSkeinAlgebra Skein.annulusOrientation a z δ :=
  closure a z δ (exists_braidWord β).choose

/-- The closure of the braid of a word. -/
theorem closureBraid_mk (w : List (Fin (n - 1) × Bool)) :
    closureBraid a z δ (BraidGroup.mk n (FreeGroup.mk w)) = closure a z δ w :=
  closure_eq_of_mk_eq a z δ (exists_braidWord _).choose_spec

/-- The closure of a product does not depend on the order of the factors. -/
theorem closureBraid_mul_comm (α β : BraidGroup n) :
    closureBraid a z δ (α * β) = closureBraid a z δ (β * α) := by
  obtain ⟨u, rfl⟩ := exists_braidWord α
  obtain ⟨v, rfl⟩ := exists_braidWord β
  rw [← map_mul, ← map_mul, FreeGroup.mul_mk, FreeGroup.mul_mk, closureBraid_mk, closureBraid_mk]
  exact BraidGroup.wordInvariant_rotate (closure a z δ) (closure_rotate a z δ) u v

/-- The skein relation for closures of braids. -/
theorem closureBraid_crossing (i : Fin (n - 1)) (g h : BraidGroup n) :
    closureBraid a z δ (g * BraidGroup.σ i * h) -
        closureBraid a z δ (g * (BraidGroup.σ i)⁻¹ * h) =
      z • closureBraid a z δ (g * h) := by
  obtain ⟨u, rfl⟩ := exists_braidWord g
  obtain ⟨v, rfl⟩ := exists_braidWord h
  have e : BraidGroup.σ i = BraidGroup.mk n (FreeGroup.mk [(i, true)]) :=
    (BraidGroup.mk_of i).symm
  have e' : (BraidGroup.σ i)⁻¹ = BraidGroup.mk n (FreeGroup.mk [(i, false)]) := by
    rw [← BraidGroup.mk_of i, ← map_inv]
    rfl
  rw [e', e]
  simp only [← map_mul, FreeGroup.mul_mk, closureBraid_mk, List.append_assoc, List.cons_append,
    List.nil_append]
  exact closure_sub_closure a z δ u v i

/-- The closure of combinations of braids. -/
def closureComb (n : ℕ) :
    MonoidAlgebra R (BraidGroup n) →ₗ[R] FramedSkeinAlgebra Skein.annulusOrientation a z δ :=
  (MonoidAlgebra.basis (BraidGroup n) R).constr R fun β => closureBraid a z δ β

/-- The closure of a multiple of a braid. -/
theorem closureComb_single (β : BraidGroup n) (r : R) :
    closureComb a z δ n (MonoidAlgebra.single β r) = r • closureBraid a z δ β := by
  have h : closureComb a z δ n (MonoidAlgebra.single β 1) = closureBraid a z δ β := by
    rw [← MonoidAlgebra.basis_apply]
    exact Module.Basis.constr_basis _ _ _ _
  rw [← mul_one r, ← MonoidAlgebra.smul_single', map_smul, h, mul_one]

/-- The closure vanishes on the skein relations. -/
theorem closureComb_eq_zero (x : MonoidAlgebra R (BraidGroup n))
    (hx : RingQuot.mkAlgHom R (skeinRel R ((↑((1 : Rˣ)⁻¹)) : R) z n) x = 0) :
    closureComb a z δ n x = 0 := by
  suffices h : ∀ x y : MonoidAlgebra R (BraidGroup n),
      RingQuot.mkAlgHom R (skeinRel R ((↑((1 : Rˣ)⁻¹)) : R) z n) x =
        RingQuot.mkAlgHom R (skeinRel R ((↑((1 : Rˣ)⁻¹)) : R) z n) y →
      ∀ p q, closureComb a z δ n (p * (x - y) * q) = 0 by
    simpa using h x 0 (by simpa using hx) 1 1
  clear x hx
  intro x y hxy
  have hg : Relation.EqvGen (RingQuot.Rel (skeinRel R ((↑((1 : Rˣ)⁻¹)) : R) z n)) x y := by
    simpa [RingQuot.mkAlgHom_def, RingQuot.mkRingHom_def, Quot.eq] using hxy
  clear hxy
  induction hg with
  | refl a => simp
  | symm a b _ ih => exact fun p q => by rw [← neg_sub, mul_neg, neg_mul, map_neg, ih, neg_zero]
  | trans a b c _ _ ih ih' =>
    intro p q
    rw [← sub_add_sub_cancel a b c, mul_add, add_mul, map_add, ih, ih', add_zero]
  | rel a b hr =>
    induction hr with
    | @of a b h =>
      obtain ⟨i, rfl, rfl⟩ := h
      intro p q
      induction p using MonoidAlgebra.induction_linear with
      | zero => simp
      | add p p' hp hp' => simp only [add_mul, map_add, hp, hp', add_zero]
      | single g c =>
        induction q using MonoidAlgebra.induction_linear with
        | zero => simp
        | add q q' hq hq' => simp only [mul_add, map_add, hq, hq', add_zero]
        | single k d =>
          simp only [MonoidAlgebra.of_apply, inv_one, Units.val_one, Ring.inverse_one, one_smul,
            MonoidAlgebra.smul_single', mul_one, mul_sub, sub_mul,
            MonoidAlgebra.single_mul_single, map_sub, closureComb_single]
          rw [← smul_sub, closureBraid_crossing, smul_smul, sub_eq_zero]
          congr 1
          ring
    | @add_left a b c _ ih => intro p q; rw [add_sub_add_right_eq_sub]; exact ih p q
    | @mul_left a b c _ ih =>
      intro p q
      rw [← sub_mul, ← mul_assoc, mul_assoc (p * (a - b)) c q]
      exact ih p (c * q)
    | @mul_right a b c _ ih =>
      intro p q
      rw [← mul_sub, ← mul_assoc]
      exact ih (p * a) q

/-- A braid beside a cycle closes to the product of the closures. -/
theorem closureBraid_cast_mul_cycle (p m : ℕ) (hp : p ≤ m) (β : BraidGroup p) :
    closureBraid a z δ (SkeinAlgebra.castBraid (hp.trans (Nat.le_succ m)) β *
        SkeinAlgebra.cycleBraid m p) =
      closureBraid a z δ β * closure a z δ (crossingWord (m - p + 1) (m - p)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = p + j := ⟨m - p, by omega⟩
  rw [Nat.add_sub_cancel_left]
  obtain ⟨u, rfl⟩ := exists_braidWord β
  rw [closureBraid_mk, ← closure_sideBySide, ← closureBraid_mk]
  congr 1
  rw [sideBySide, ← FreeGroup.mul_mk, map_mul]
  congr 1
  · induction u with
    | nil => simp [← FreeGroup.one_eq_mk]
    | cons x u ih =>
      rw [List.map_cons, show (x :: u) = [x] ++ u from rfl,
        show (shiftLetter 0 _ x :: u.map _) = [shiftLetter 0 _ x] ++ u.map _ from rfl,
        ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, map_mul, ih]
      congr 1
      obtain ⟨i, b⟩ := x
      have hi : Fin.castLE (Nat.sub_le_sub_right (hp.trans (Nat.le_succ _)) 1) i =
          (shiftLetter 0 (show 0 + p ≤ p + (j + 1) by omega) (i, b)).1 :=
        Fin.ext (Nat.zero_add i.val).symm
      cases b
      · rw [show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv, map_inv,
          BraidGroup.mk_of, SkeinAlgebra.castBraid, BraidGroup.lift_σ, hi]
        exact (congrArg Inv.inv (BraidGroup.mk_of _).symm).trans (map_inv _ _).symm
      · rw [show FreeGroup.mk [(i, true)] = FreeGroup.of i from rfl,
          BraidGroup.mk_of, SkeinAlgebra.castBraid, BraidGroup.lift_σ, hi]
        exact (BraidGroup.mk_of _).symm
  · rw [SkeinAlgebra.cycleBraid]
    have e : ∀ l : List (Fin (p + (j + 1) - 1)),
        BraidGroup.mk _ (FreeGroup.mk (l.map fun i => (i, true))) = (l.map BraidGroup.σ).prod := by
      intro l
      induction l with
      | nil => simp [← FreeGroup.one_eq_mk]
      | cons i l ih =>
        rw [List.map_cons, List.map_cons, List.prod_cons, ← ih, ← BraidGroup.mk_of, ← map_mul]
        rfl
    refine (e ((List.finRange (p + j)).drop p)).symm.trans ?_
    refine congrArg (fun l => BraidGroup.mk _ (FreeGroup.mk l))
      (word_ext (List.ext_getElem ?_ fun l h₁ h₂ => ?_))
    · simp [crossingWord]
    · simp [crossingWord, shiftLetter] at h₁ ⊢

/-- **Closing up is a family of traces on the skein algebras of braids which multiplies when a
cycle is added beside a braid.** -/
theorem exists_closureTrace :
    ∃ τ : ∀ n, SkeinAlgebra R ((↑((1 : Rˣ)⁻¹)) : R) z n →ₗ[R]
        FramedSkeinAlgebra Skein.annulusOrientation a z δ,
      (∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)), τ n (SkeinAlgebra.ofBraid _ _
        (BraidGroup.mk n (FreeGroup.mk w))) = closure a z δ w) ∧
      (∀ (n : ℕ) (α β : BraidGroup n),
        τ n (SkeinAlgebra.ofBraid _ _ (α * β)) = τ n (SkeinAlgebra.ofBraid _ _ (β * α))) ∧
      ∀ (p m : ℕ) (hp : p ≤ m) (β : BraidGroup p),
        τ (m + 1) (SkeinAlgebra.ofBraid _ _
          (SkeinAlgebra.castBraid (hp.trans (Nat.le_succ m)) β * SkeinAlgebra.cycleBraid m p)) =
          τ p (SkeinAlgebra.ofBraid _ _ β) *
            closure a z δ (crossingWord (m - p + 1) (m - p)) := by
  have key : ∀ n, ∃ τ : SkeinAlgebra R ((↑((1 : Rˣ)⁻¹)) : R) z n →ₗ[R]
      FramedSkeinAlgebra Skein.annulusOrientation a z δ,
      ∀ β : BraidGroup n, τ (SkeinAlgebra.ofBraid _ _ β) = closureBraid a z δ β := by
    intro n
    let π : MonoidAlgebra R (BraidGroup n) →ₗ[R] SkeinAlgebra R ((↑((1 : Rˣ)⁻¹)) : R) z n :=
      (RingQuot.mkAlgHom R (skeinRel R ((↑((1 : Rˣ)⁻¹)) : R) z n)).toLinearMap
    have hπ : Function.Surjective π := RingQuot.mkAlgHom_surjective R _
    have hker : LinearMap.ker π ≤ LinearMap.ker (closureComb a z δ n) := fun x hx =>
      closureComb_eq_zero a z δ x hx
    refine ⟨((LinearMap.ker π).liftQ (closureComb a z δ n) hker).comp
      (LinearMap.quotKerEquivOfSurjective π hπ).symm.toLinearMap, fun β => ?_⟩
    have h : SkeinAlgebra.ofBraid ((↑((1 : Rˣ)⁻¹)) : R) z β =
        LinearMap.quotKerEquivOfSurjective π hπ
          (Submodule.Quotient.mk (MonoidAlgebra.of R (BraidGroup n) β)) := rfl
    rw [h]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Submodule.liftQ_apply, MonoidAlgebra.of_apply, closureComb_single, one_smul]
  choose τ hτ using key
  refine ⟨τ, fun n w => by rw [hτ, closureBraid_mk],
    fun n α β => by rw [hτ, hτ, closureBraid_mul_comm], fun p m hp β => ?_⟩
  rw [hτ, hτ, closureBraid_cast_mul_cycle a z δ p m hp β]

end Homfly.FramedAnnulus
