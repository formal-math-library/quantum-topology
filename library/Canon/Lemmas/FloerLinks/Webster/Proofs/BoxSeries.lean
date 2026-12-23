/-
The graded dimensions of the module of the box.
-/
import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxModule
import Canon.Lemmas.FloerLinks.Webster.PairClass
import Canon.Lemmas.FloerLinks.Webster.ProjectiveModules

/-!
# The graded dimensions of the module of the box

`L_λ` is killed by the triples with a black strand on the right of both red strands and is
simple. At a triple `t` between the red strands the diagrams from the triple of the letters of
the box split into copies of `e(t) L_λ`, one for each term of the product of the quantum
factorials of the box (Webster, Lemma 7.3).

## Main definitions

* `FloerLinks.Webster.boxObj`, `FloerLinks.Webster.boxClass`: those of `PairClass` at the
  dual weight.

## Main results

* `FloerLinks.Webster.idem_smul_boxObj_eq_zero`,
  `FloerLinks.Webster.pieceSeries_boxObj_eq_zero`
* `FloerLinks.Webster.exists_smul_eq_boxClass`: the module is simple.
* `FloerLinks.Webster.gram_boxTriple`
-/

noncomputable section

universe u v

open scoped LaurentPolynomial
open QuantumGroup KLR KLR.CupCap FoamCat.Webster LaurentPolynomial

namespace FloerLinks.Webster

variable {I : Type u} (C : CartanDatum I) (D : ℕ)

/-- The factor of a divided-power sequence is symmetric about half its top degree. -/
theorem invert_dividedFactor_form (L : List (I × ℕ)) :
    invert (dividedFactor (form C D) L) =
      T (-(2 * ((D : ℤ) * dividedShift C L))) * dividedFactor (form C D) L := by
  induction L with
  | nil => simp [dividedFactor, dividedShift]
  | cons p L ih =>
    have h1 : ∀ a : ℕ, invert (∏ j ∈ Finset.range a, ∑ s ∈ Finset.range (j + 1),
        (T (form C D p.1 p.1) : ℤ[T;T⁻¹]) ^ s) =
          T (-(2 * ((D : ℤ) * (C.d p.1 * a.choose 2 : ℕ)))) *
            ∏ j ∈ Finset.range a, ∑ s ∈ Finset.range (j + 1),
              (T (form C D p.1 p.1) : ℤ[T;T⁻¹]) ^ s := by
      intro a
      induction a with
      | zero => simp
      | succ a ih =>
        have hgeom : invert (∑ s ∈ Finset.range (a + 1), (T (form C D p.1 p.1) : ℤ[T;T⁻¹]) ^ s) =
            T (-((a : ℤ) * form C D p.1 p.1)) *
              ∑ s ∈ Finset.range (a + 1), (T (form C D p.1 p.1) : ℤ[T;T⁻¹]) ^ s := by
          rw [map_sum, Finset.mul_sum]
          conv_lhs => rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [T_pow, T_pow, invert_T, ← T_add]
          congr 1
          rw [show a + 1 - 1 - s = a - s from rfl,
            Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))]
          ring
        rw [Finset.prod_range_succ, map_mul, ih, hgeom, mul_mul_mul_comm, ← T_add]
        congr 2
        rw [(fact_form_self C D).out p.1, symmetrizer, Nat.choose_succ_succ' a 1,
          Nat.choose_one_right]
        push_cast
        ring
    simp only [dividedFactor, dividedShift, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
    rw [map_mul, ih, h1, mul_mul_mul_comm, ← T_add]
    congr 2
    push_cast
    ring

variable [Fintype I] {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] (w : List I) (lam : I → ℕ)

/-- The module of the box as a finite-dimensional graded module. -/
abbrev boxObj : Mod C Q D ![lam, dualWeight C w lam] (content C w lam) :=
  pairObj C D Q w lam (dualWeight C w lam)

/-- The class of a diagram in the module of the box. -/
abbrev boxClass := pairClass C D Q w lam (dualWeight C w lam)

omit [Fintype I] in
/-- A diagram has the class of its part at the box. -/
theorem boxClass_mul_boxElt (z : Block C Q w lam (dualWeight C w lam)) :
    boxClass C D Q w lam (z * boxElt C Q w lam) = boxClass C D Q w lam z := by
  refine (sub_eq_zero.1 ?_).symm
  rw [← map_sub, pairClass_eq_zero]
  exact one_sub_mul_mem_killedSpan C Q D w lam z

variable [DecidableEq I] (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
include hC hw

/-- The triples with a black strand on the right of both red strands kill the module. -/
theorem idem_smul_boxObj_eq_zero
    {s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam)}
    (hs : (s.kappa 1 : ℕ) < Multiset.card (content C w lam))
    (x : (boxObj C D Q w lam).obj.carrier) : TensorProductAlgebra.idem Q _ s • x = 0 := by
  obtain ⟨z, rfl⟩ := pairClass_surjective C D Q w lam (dualWeight C w lam) x
  refine (smul_pairClass C D Q w _ _ _ z).trans ((pairClass_eq_zero C D Q w _ _).2 ?_)
  refine (mem_killedSpan_iff C Q D w lam hC hw _).2 fun p => ?_
  rw [← mul_assoc]
  exact boxElt_mul_eq_zero C Q w lam hC hw hs p z

/-- The graded dimension at a triple with a black strand on the right of both red strands. -/
theorem pieceSeries_boxObj_eq_zero
    {s : StendhalTriple ![lam, dualWeight C w lam] (content C w lam)}
    (hs : (s.kappa 1 : ℕ) < Multiset.card (content C w lam)) :
    pieceSeries s (boxObj C D Q w lam) = 0 := by
  refine qSeries_ext fun j => ?_
  rw [coeff_pieceSeries]
  have h : pieceSubspace C Q D _ s j (boxObj C D Q w lam) = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun x hx =>
      hx.2.symm.trans (idem_smul_boxObj_eq_zero C D Q w lam hC hw hs (ofVector x))
  have h' : Module.finrank k (pieceSubspace C Q D _ s j (boxObj C D Q w lam)) = 0 := by
    rw [h, finrank_bot]
  exact congrArg Nat.cast h'

/-- The generator of the module is not zero. -/
theorem boxClass_boxElt_ne_zero : boxClass C D Q w lam (boxElt C Q w lam) ≠ 0 := fun h =>
  boxElt_notMem_killedSpan C Q D w lam hC hw ((pairClass_eq_zero C D Q w _ _).1 h)

/-- A nonzero element generates the module. -/
theorem exists_smul_eq_boxClass {x : (boxObj C D Q w lam).obj.carrier} (hx : x ≠ 0) :
    ∃ a : Block C Q w lam (dualWeight C w lam),
      a • x = ofVector (boxClass C D Q w lam (boxElt C Q w lam)) := by
  obtain ⟨z, rfl⟩ := pairClass_surjective C D Q w lam (dualWeight C w lam) x
  have hz : ¬ ∀ p, boxElt C Q w lam * p * z * boxElt C Q w lam = 0 := fun h =>
    hx ((pairClass_eq_zero C D Q w _ _).2 ((mem_killedSpan_iff C Q D w lam hC hw z).2 h))
  simp only [not_forall] at hz
  obtain ⟨p, hp⟩ := hz
  obtain ⟨t, t0, t1, tl, hsplit⟩ := exists_boxTriple C Q w lam
  obtain ⟨r, hr⟩ := exists_boxIdem_mul_eq_smul C Q w lam hC hw t0 t1 tl hsplit (p * z)
  rw [← mul_assoc] at hr
  have hr0 : r ≠ 0 := fun h => hp (by rw [hr, h, zero_smul])
  refine ⟨r⁻¹ • (boxElt C Q w lam * p), (smul_pairClass C D Q w _ _ _ z).trans ?_⟩
  rw [← boxClass_mul_boxElt, smul_mul_assoc, smul_mul_assoc, hr, smul_smul, inv_mul_cancel₀ hr0,
    one_smul]

/-- The module of the box is simple. -/
theorem isSimpleModule_boxObj :
    IsSimpleModule (Block C Q w lam (dualWeight C w lam)) (boxObj C D Q w lam).obj.carrier := by
  have : Nontrivial (Submodule (Block C Q w lam (dualWeight C w lam))
      (boxObj C D Q w lam).obj.carrier) := (Submodule.nontrivial_iff _).2
    ⟨⟨_, 0, boxClass_boxElt_ne_zero C D Q w lam hC hw⟩⟩
  refine { eq_bot_or_eq_top := fun N => ?_ }
  refine or_iff_not_imp_left.2 fun hN => Submodule.eq_top_iff'.2 fun y => ?_
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff N).1 hN
  obtain ⟨a, ha⟩ := exists_smul_eq_boxClass C D Q w lam hC hw hx0
  obtain ⟨z, rfl⟩ := pairClass_surjective C D Q w lam (dualWeight C w lam) y
  show ofVector (boxClass C D Q w lam z) ∈ N
  rw [← boxClass_mul_boxElt, ← smul_pairClass, ← ha]
  exact N.smul_mem z (N.smul_mem a hx)

/-- At a triple between the red strands the diagrams from the triple of the letters of the box
split into shifted copies of the module, one for each term of the product of quantum factorials
of the box. -/
theorem gram_boxTriple {t t₀ : StendhalTriple ![lam, dualWeight C w lam] (content C w lam)}
    (ht : (t.kappa 1 : ℕ) = Multiset.card (content C w lam)) (h0 : (t₀.kappa 0 : ℕ) = 0)
    (h1 : (t₀.kappa 1 : ℕ) = Multiset.card (content C w lam))
    (hl : List.ofFn t₀.seq.1 = letters (boxList C w lam)) :
    gram C Q D ![lam, dualWeight C w lam] t t₀ =
      shiftHom (T (-((D : ℤ) * boxShift C w lam)) * dividedFactor (form C D) (boxList C w lam)) *
        pieceSeries t (boxObj C D Q w lam) := by
  classical
  obtain ⟨t', g0, g1, gl, hsplit⟩ := exists_boxTriple_of C Q w lam (form C D)
    (fun i j => by simp only [form, CartanDatum.pairing, C.symm i j]) (symmetrizer C D)
    (fact_form_self C D).out
  obtain rfl : t' = t₀ := by
    obtain ⟨⟨f, hf⟩, κ⟩ := t'
    obtain ⟨⟨f₀, hf₀⟩, κ₀⟩ := t₀
    obtain rfl : f = f₀ := List.ofFn_injective (gl.trans (Eq.symm hl))
    obtain rfl : κ = κ₀ := by
      ext m
      fin_cases m
      · exact g0.trans h0.symm
      · exact g1.trans h1.symm
    rfl
  obtain ⟨ι, _, _, a, b, δ, hab, hba, hE, hP⟩ := hsplit
  set σ : ℤ := (D : ℤ) * boxShift C w lam with hσ
  set et := TensorProductAlgebra.idem Q ![lam, dualWeight C w lam] t
  set e₀ := TensorProductAlgebra.idem Q ![lam, dualWeight C w lam] t'
  set bE := boxElt C Q w lam
  set G := TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ![lam, dualWeight C w lam]
    (content C w lam)
  have hidem : bE * bE = bE := boxElt_mul_self C Q w lam
  have het : et * et = et := TensorProductAlgebra.idem_mul_idem Q ![lam, dualWeight C w lam] t
  have hbe : ∀ j, b j * e₀ = b j := fun j => by
    rw [← hE]
    erw [Finset.mul_sum]
    simp only [← mul_assoc, hba, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (hab j).2.2.2
  have hcut : ∀ m, ∀ y ∈ (G m).map (cutMap Q ![lam, dualWeight C w lam] t t'),
      et * y = y ∧ y * e₀ = y ∧ y ∈ G m := by
    rintro m _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · show et * (et * x * e₀) = et * x * e₀
      rw [← mul_assoc, ← mul_assoc, het]
    · show et * x * e₀ * e₀ = et * x * e₀
      rw [mul_assoc (et * x), TensorProductAlgebra.idem_mul_idem Q ![lam, dualWeight C w lam] t']
    · have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded
        (TensorProductAlgebra.idem_mem_grading (form C D) (symmetrizer C D) Q _ t) hx)
        (TensorProductAlgebra.idem_mem_grading (form C D) (symmetrizer C D) Q _ t')
      rwa [zero_add, add_zero] at h
  -- the diagrams from the triple of the letters are the families of elements of the module
  have hdim : ∀ m, gramDim C Q D t t' m =
      ∑ j, Module.finrank k
        (pieceSubspace C Q D ![lam, dualWeight C w lam] t (m + δ j - σ) (boxObj C D Q w lam)) := by
    intro m
    let f : ∀ j, (G m).map (cutMap Q ![lam, dualWeight C w lam] t t') →ₗ[k]
        pieceSubspace C Q D ![lam, dualWeight C w lam] t (m + δ j - σ) (boxObj C D Q w lam) :=
      fun j =>
      { toFun := fun y => ⟨boxClass C D Q w lam (y.1 * a j), by
          obtain ⟨hy, -, hyG⟩ := hcut m y.1 y.2
          refine ⟨(mem_pairObj_deg C D Q w lam (dualWeight C w lam)).2 ⟨y.1 * a j, ?_, rfl⟩, ?_⟩
          · rw [← hσ, sub_add_cancel]
            exact SetLike.mul_mem_graded hyG (hab j).1
          · refine (smul_pairClass C D Q w _ _ _ _).trans ?_
            show ofVector (boxClass C D Q w lam (et * (y.1 * a j))) = _
            rw [← mul_assoc, hy]⟩
        map_add' := fun y y' => Subtype.ext <|
          (congrArg (boxClass C D Q w lam) (add_mul y.1 y'.1 (a j))).trans (map_add _ _ _)
        map_smul' := fun r y => Subtype.ext <|
          (congrArg (boxClass C D Q w lam) (smul_mul_assoc r y.1 (a j))).trans (map_smul _ _ _) }
    have hbij : Function.Bijective (LinearMap.pi f) := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun x => ?_⟩
      · obtain ⟨hy1, hy2, -⟩ := hcut m y.1 y.2
        have hya : ∀ j, y.1 * a j = 0 := fun j =>
          eq_zero_of_mem_killedSpan C Q D w lam hC hw ht
            ((pairClass_eq_zero C D Q w _ _).1 (congrArg Subtype.val (congrFun hy j)))
            (by rw [← mul_assoc, hy1]) (by rw [mul_assoc, (hab j).2.2.1])
        refine Subtype.ext (hy2.symm.trans ?_)
        rw [← hE]
        erw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun j _ => by rw [← mul_assoc, hya j, zero_mul]
      · have hrep : ∀ j, ∃ z, z ∈ G (m + δ j) ∧ et * z = z ∧ z * bE = z ∧
            boxClass C D Q w lam z = (x j).1 := fun j => by
          obtain ⟨z, hz, hzx⟩ := (mem_pairObj_deg C D Q w lam (dualWeight C w lam)).1 (x j).2.1
          rw [← hσ, sub_add_cancel] at hz
          refine ⟨et * z * bE, ?_, ?_, ?_, ?_⟩
          · have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded
              (TensorProductAlgebra.idem_mem_grading (form C D) (symmetrizer C D) Q _ t) hz)
              (boxIdem_mem_grading C Q D w lam (dualWeight C w lam))
            rwa [zero_add, add_zero] at h
          · rw [← mul_assoc, ← mul_assoc, het]
          · rw [mul_assoc (et * z), hidem]
          · rw [boxClass_mul_boxElt]
            exact (smul_pairClass C D Q w _ _ et z).symm.trans
              ((congrArg (fun v => et • ofVector v) hzx).trans (x j).2.2)
        choose z hzG hze hzb hzx using hrep
        have hy : et * (∑ j, z j * b j) * e₀ = ∑ j, z j * b j := by
          erw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by
            rw [← mul_assoc, hze, mul_assoc, hbe]
        refine ⟨⟨∑ j, z j * b j, ∑ j, z j * b j, Submodule.sum_mem _ fun j _ => ?_, hy⟩,
          funext fun l => Subtype.ext ?_⟩
        · have h := SetLike.mul_mem_graded (hzG j) (hab j).2.1
          rwa [add_neg_cancel_right] at h
        · show boxClass C D Q w lam ((∑ j, z j * b j) * a l) = _
          erw [Finset.sum_mul]
          simp only [mul_assoc, hba, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            if_true]
          rw [hzb]
          exact hzx l
    have : ∀ j, Module.Finite k
        (pieceSubspace C Q D ![lam, dualWeight C w lam] t (m + δ j - σ) (boxObj C D Q w lam)) :=
      fun j => finite_pieceSubspace t _ (boxObj C D Q w lam)
    exact (LinearEquiv.ofBijective (LinearMap.pi f) hbij).finrank_eq.trans
      (Module.finrank_pi_fintype k)
  have hfac : T (-σ) * dividedFactor (form C D) (boxList C w lam) = ∑ j, T (σ - δ j) := by
    have h : invert (dividedFactor (form C D) (boxList C w lam)) =
        T (-(2 * σ)) * dividedFactor (form C D) (boxList C w lam) :=
      invert_dividedFactor_form C D _
    calc T (-σ) * dividedFactor (form C D) (boxList C w lam)
        = T σ * invert (dividedFactor (form C D) (boxList C w lam)) := by
          rw [h, ← mul_assoc, ← T_add]
          congr 2
          ring
      _ = ∑ j, T (σ - δ j) := by
          rw [← hP, map_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [invert_T, ← T_add, sub_eq_add_neg]
  rw [hfac, map_sum, Finset.sum_mul]
  refine qSeries_ext fun m => ?_
  rw [coeff_gram, hdim, Nat.cast_sum, coeff_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shiftHom_T]
  refine Eq.trans ?_ (HahnSeries.coeff_single_mul).symm
  rw [one_mul, show m - (σ - δ j) = m + δ j - σ by ring]
  rfl

end FloerLinks.Webster
