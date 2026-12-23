import Canon.AlgebraicTopology.Spectrum.StableStem
import Canon.Lemmas.QuadraticForm.SignedCount
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Quadratic refinements over `ℤ/2` and their Arf invariant

A quadratic refinement is the same as a function obeying the refinement law. A bilinear form
over `ℤ/2` has one exactly when it is alternating, and the
refinements of a form differ by linear functionals, each in exactly one way: a form on a space of
dimension `d` has `2 ^ d` refinements as soon as it has one. The Arf invariant separates the
isometry classes of the refinements of nondegenerate forms on spaces of equal cardinality.
-/

open QuadraticMap

namespace FoundationalLemmas.StableStem

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {b : LinearMap.BilinForm (ZMod 2) V}

/-- A form with a quadratic refinement is alternating: `q (x + x) = 0` forces `b x x = 0`. -/
theorem isAlt_of_refinement (r : b.QuadraticRefinement) : b.IsAlt := fun x => by
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [← r.polarBilin_eq, polarBilin_apply_apply, polar_self, nsmul_eq_mul]
  simp [h2]

/-- Every alternating form on a space with a basis has a quadratic refinement. -/
theorem exists_refinement_of_isAlt (hb : b.IsAlt) : Nonempty b.QuadraticRefinement := by
  classical
  let bm := Module.Free.chooseBasis (ZMod 2) V
  let _ : LinearOrder (Module.Free.ChooseBasisIndex (ZMod 2) V) := linearOrderOfSTO WellOrderingRel
  let B : LinearMap.BilinForm (ZMod 2) V := bm.constr (S := ZMod 2) fun i =>
    bm.constr (S := ZMod 2) fun j => if i < j then b (bm i) (bm j) else 0
  refine ⟨⟨B.toQuadraticMap, bm.ext fun i => bm.ext fun j => ?_⟩⟩
  rw [polarBilin_apply_apply, LinearMap.BilinMap.polar_toQuadraticMap]
  simp only [B, Module.Basis.constr_basis]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_pos h, if_neg h.asymm, add_zero]
  · rw [if_neg (lt_irrefl i), add_zero, hb]
  · rw [if_neg h.asymm, if_pos h, zero_add, ← LinearMap.IsAlt.neg hb, ZMod.neg_eq_self_mod_two]

/-- A bilinear form over `ℤ/2` has a quadratic refinement exactly when it is alternating. -/
theorem nonempty_refinement_iff : Nonempty b.QuadraticRefinement ↔ b.IsAlt :=
  ⟨fun ⟨r⟩ => isAlt_of_refinement r, exists_refinement_of_isAlt⟩

/-- A function with `f (x + y) = f x + f y + b x y` is the quadratic form of exactly one
refinement of `b`: over `ℤ/2` nothing is lost in asking for a quadratic form. -/
theorem existsUnique_refinement_of_add (f : V → ZMod 2)
    (hf : ∀ x y, f (x + y) = f x + f y + b x y) :
    ∃! r : b.QuadraticRefinement, ∀ x, r.toQuadraticForm x = f x := by
  have h0 : f 0 = 0 := by simpa using hf 0 0
  let q : QuadraticForm (ZMod 2) V :=
    { toFun := f
      toFun_smul := fun a x => by
        have h : a = 0 ∨ a = 1 := by revert a; decide
        rcases h with rfl | rfl <;> simp [h0]
      exists_companion' := ⟨b, hf⟩ }
  refine ⟨⟨q, LinearMap.ext₂ fun x y => ?_⟩, fun _ => rfl, ?_⟩
  · change f (x + y) - f x - f y = b x y
    linear_combination hf x y
  · rintro ⟨q', hq'⟩ h
    congr 1
    exact QuadraticMap.ext h

/-- The difference of two refinements of one form is a linear functional, and every linear
functional is such a difference exactly once: the refinements form a torsor under the dual
space. -/
theorem existsUnique_refinement_eq_add (r : b.QuadraticRefinement) (φ : Module.Dual (ZMod 2) V) :
    ∃! s : b.QuadraticRefinement, ∀ x, s.toQuadraticForm x = r.toQuadraticForm x + φ x := by
  have hsq : ∀ a : ZMod 2, a * a = a := by decide
  refine ⟨⟨r.toQuadraticForm + linMulLin φ φ, LinearMap.ext₂ fun x y => ?_⟩,
    fun x => by simp [hsq], ?_⟩
  · have h2 : (2 : ZMod 2) = 0 := rfl
    have h := DFunLike.congr_fun (DFunLike.congr_fun r.polarBilin_eq x) y
    simp only [polarBilin_apply_apply, polar, add_apply, linMulLin_apply, map_add]
      at h ⊢
    linear_combination h + φ x * φ y * h2
  · rintro ⟨q, hq⟩ h
    congr 1
    exact QuadraticMap.ext fun x => (h x).trans (by simp [hsq])

/-- Two refinements of one form differ by exactly one linear functional. -/
theorem existsUnique_dual_eq_add (r s : b.QuadraticRefinement) :
    ∃! φ : Module.Dual (ZMod 2) V, ∀ x, s.toQuadraticForm x = r.toQuadraticForm x + φ x := by
  refine ⟨AddMonoidHom.toZModLinearMap 2
    (AddMonoidHom.mk' (fun x => s.toQuadraticForm x - r.toQuadraticForm x) fun x y => ?_),
    fun x => (add_sub_cancel _ _).symm, fun φ h => LinearMap.ext fun x => ?_⟩
  · have hs := DFunLike.congr_fun
      (DFunLike.congr_fun (s.polarBilin_eq.trans r.polarBilin_eq.symm) x) y
    simp only [polarBilin_apply_apply, polar] at hs
    linear_combination hs
  · exact (sub_eq_of_eq_add' (h x)).symm

/-- The refinements of a form that has one are as many as the linear functionals: `2 ^ d` of them
on a space of dimension `d`. -/
theorem card_refinement [FiniteDimensional (ZMod 2) V] (hb : b.IsAlt) :
    Nat.card b.QuadraticRefinement = 2 ^ Module.finrank (ZMod 2) V := by
  obtain ⟨r⟩ := exists_refinement_of_isAlt hb
  choose add hadd hadd' using existsUnique_refinement_eq_add r
  have h : Function.Bijective add := ⟨fun φ ψ e => LinearMap.ext fun x => add_left_cancel
      ((hadd φ x).symm.trans ((congrArg (fun s => s.toQuadraticForm x) e).trans (hadd ψ x))),
    fun s => by
      obtain ⟨φ, hφ, -⟩ := existsUnique_dual_eq_add r s
      exact ⟨φ, (hadd' φ s hφ).symm⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective add h), Module.natCard_eq_pow_finrank (K := ZMod 2),
    Subspace.dual_finrank_eq, Nat.card_zmod]

/-- For a form with nondegenerate polar form the Arf invariant is the sign of the signed count of
its values. -/
theorem coe_arf_eq_signClass [Fintype V] (q : QuadraticForm (ZMod 2) V)
    (h : ∀ x, (∀ y, polar q x y = 0) → x = 0) :
    (q.arf : WithTop (ZMod 2)) = QuadraticForm.signClass (QuadraticForm.signedCount q) := by
  rw [← QuadraticForm.majority_eq_signClass, QuadraticMap.arf]
  split_ifs with h1 h2 <;> first | rfl | omega | skip
  exfalso
  have h0 : QuadraticForm.signedCount q = 0 := QuadraticForm.signClass_eq_top_iff.mp
    ((QuadraticForm.majority_eq_signClass q).symm.trans (by rw [if_neg, if_neg] <;> assumption))
  obtain ⟨x, hx, hx1⟩ := (QuadraticForm.signedCount_eq_zero_iff q).1 h0
  rw [h x hx, QuadraticMap.map_zero] at hx1
  exact zero_ne_one hx1

/-- Refinements of nondegenerate forms on spaces of equal cardinality have equal Arf invariants
exactly when they are isometric: the invariant is complete. -/
theorem arf_eq_iff_nonempty_isometryEquiv {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype V] [Fintype W] {c : LinearMap.BilinForm (ZMod 2) W}
    (r : b.QuadraticRefinement) (s : c.QuadraticRefinement) (hb : b.Nondegenerate)
    (hc : c.Nondegenerate) (hcard : Fintype.card V = Fintype.card W) :
    r.toQuadraticForm.arf = s.toQuadraticForm.arf ↔
      Nonempty (r.toQuadraticForm.IsometryEquiv s.toQuadraticForm) := by
  have hV : ∀ x, (∀ y, polar r.toQuadraticForm x y = 0) → x = 0 := fun x h =>
    hb.1 x fun y => by rw [← r.polarBilin_eq, polarBilin_apply_apply]; exact h y
  have hW : ∀ x, (∀ y, polar s.toQuadraticForm x y = 0) → x = 0 := fun x h =>
    hc.1 x fun y => by rw [← s.polarBilin_eq, polarBilin_apply_apply]; exact h y
  have hiff : r.toQuadraticForm.arf = s.toQuadraticForm.arf ↔
      QuadraticForm.signClass (QuadraticForm.signedCount r.toQuadraticForm) =
        QuadraticForm.signClass (QuadraticForm.signedCount s.toQuadraticForm) := by
    rw [← coe_arf_eq_signClass _ hV, ← coe_arf_eq_signClass _ hW, WithTop.coe_inj]
  rw [hiff]
  exact ⟨QuadraticForm.nonempty_isometryEquiv_of_signClass_eq _ _ hV hW hcard,
    fun ⟨e⟩ => congrArg _ (QuadraticForm.signedCount_congr _ _ e.toEquiv fun v => e.map_app v)⟩

end FoundationalLemmas.StableStem
