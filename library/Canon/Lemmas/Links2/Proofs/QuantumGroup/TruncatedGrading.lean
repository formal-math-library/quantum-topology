/-
The grading of the truncated quantum group of `sl₂` is induced by the official one.
-/
import Canon.Bridge.Proofs.HenningsSmall.Grading
import Canon.Lemmas.Links2.Proofs.QuantumGroup.QuantumSlTwo
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.QuantumGroup.Grading
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The grading of `U_q(sl₂) / (E^ℓ, F^ℓ)`

`UqSl2.TruncU q ℓ` is the quotient of `U_q(sl₂)` by `E^ℓ` and `F^ℓ`, graded by the integers with
`E` in degree `1` and `F` in degree `-1`.  This is the image of the official grading
`QuantumGroup.Uq.gradedPart` of the quantum group of `sl₂` by its root lattice.  The statements take
an isomorphism `e` of `UqSl2.U q` with the official algebra that matches the generators; there is
one exactly when `q² ≠ 1`, by `Published2.Links.QuantumGroup.exists_algEquiv_uq_iff`.

## Main statements

* `Published2.Links.QuantumGroup.eq_gradeU_iff`, `Published2.Links.QuantumGroup.eq_grade_iff`: the
  grading maps into Laurent polynomials.
* `Published2.Links.QuantumGroup.isHom_iff`: the homogeneous elements.
* `Published2.Links.QuantumGroup.hasWeight_iff`: the weights are eigenvalues.
-/

noncomputable section

universe u

namespace Published2.Links.QuantumGroup

open _root_.QuantumGroup
open UqSl2 (gen toTrunc TruncU)
open UqSl2.TruncU (gradeU grade IsHom HasWeight)

variable {k : Type u} [Field k] {q : kˣ} (ℓ : ℕ)
  {e : UqSl2.U q ≃ₐ[k] Uq k q (RootDatum.rootLattice CartanDatum.slTwo)}

variable (q) in
/-- The part of degree `d` times the simple root of the official quantum group of `sl₂`. -/
abbrev slTwoPart (d : ℤ) : Submodule k (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) :=
  Uq.gradedPart k q _ (Finsupp.single 0 d)

/-- The grading map on the powers of `K`. -/
private theorem gradeU_symm_K (he : ∀ g, e (gen g) = slTwoGen q g) (μ : Fin 1 →₀ ℤ) :
    gradeU q ℓ (e.symm (Uq.K k q _ μ)) = .single 0 (toTrunc q ℓ (e.symm (Uq.K k q _ μ))) := by
  have hg (g : UqSl2.Gen) : e.symm (slTwoGen q g) = gen g := by rw [← he, e.symm_apply_apply]
  have key (μ ν : Fin 1 →₀ ℤ)
      (hμ : gradeU q ℓ (e.symm (Uq.K k q _ μ)) = .single 0 (toTrunc q ℓ (e.symm (Uq.K k q _ μ))))
      (hν : gradeU q ℓ (e.symm (Uq.K k q _ ν)) = .single 0 (toTrunc q ℓ (e.symm (Uq.K k q _ ν)))) :
      gradeU q ℓ (e.symm (Uq.K k q _ (μ + ν))) =
        .single 0 (toTrunc q ℓ (e.symm (Uq.K k q _ (μ + ν)))) := by
    rw [← Uq.K_mul_K, map_mul, map_mul, hμ, hν, AddMonoidAlgebra.single_mul_single, add_zero,
      map_mul]
  have hK : gradeU q ℓ (e.symm (Uq.K k q _ (Finsupp.single 0 1))) =
      .single 0 (toTrunc q ℓ (e.symm (Uq.K k q _ (Finsupp.single 0 1)))) := by
    rw [show Uq.K k q _ (Finsupp.single 0 1) = slTwoGen q .K from rfl, hg,
      UqSl2.TruncU.gradeU_gen]
    rfl
  have hK' : gradeU q ℓ (e.symm (Uq.K k q _ (-Finsupp.single 0 1))) =
      .single 0 (toTrunc q ℓ (e.symm (Uq.K k q _ (-Finsupp.single 0 1)))) := by
    rw [show Uq.K k q _ (-Finsupp.single 0 1) = slTwoGen q .Kinv from rfl, hg,
      UqSl2.TruncU.gradeU_gen]
    rfl
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, μ = Finsupp.single 0 n :=
    ⟨μ 0, Finsupp.ext fun i => by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]⟩
  induction n using Int.induction_on with
  | zero =>
    rw [Finsupp.single_zero, Uq.K_zero, map_one, map_one, map_one]
    rfl
  | succ n ih =>
    rw [Finsupp.single_add]
    exact key _ _ ih hK
  | pred n ih =>
    rw [sub_eq_add_neg, Finsupp.single_add, Finsupp.single_neg (a := (0 : Fin 1)) (b := (1 : ℤ))]
    exact key _ _ ih hK'

/-- The grading map on a homogeneous element. -/
theorem gradeU_of_mem (he : ∀ g, e (gen g) = slTwoGen q g) {d : ℤ} {x : UqSl2.U q}
    (hx : e x ∈ slTwoPart q d) : gradeU q ℓ x = .single d (toTrunc q ℓ x) := by
  have hg (g : UqSl2.Gen) : e.symm (slTwoGen q g) = gen g := by rw [← he, e.symm_apply_apply]
  suffices ∀ y ∈ slTwoPart q d, gradeU q ℓ (e.symm y) = .single d (toTrunc q ℓ (e.symm y)) by
    simpa using this _ hx
  clear hx
  intro y hy
  induction hy using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, AddMonoidAlgebra.single_add]
  | smul c x _ hx => rw [map_smul, map_smul, hx, map_smul, AddMonoidAlgebra.smul_single]
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    obtain rfl : (l.map (Uq.symbolDegree _)).sum 0 = d := by rw [hl, Finsupp.single_eq_same]
    clear hl
    induction l with
    | nil =>
      rw [List.map_nil, List.prod_nil, map_one, map_one, map_one]
      rfl
    | cons s l ih =>
      have h : gradeU q ℓ (e.symm (Uq.generator k q _ s)) =
          .single (Uq.symbolDegree (RootDatum.rootLattice CartanDatum.slTwo) s 0)
            (toTrunc q ℓ (e.symm (Uq.generator k q _ s))) := by
        rcases s with i | i | μ
        · obtain rfl := Subsingleton.elim i 0
          rw [show Uq.generator k q _ (.inl 0) = slTwoGen q .E from rfl, hg,
            UqSl2.TruncU.gradeU_gen]
          exact congrArg (AddMonoidAlgebra.single · _) Finsupp.single_eq_same.symm
        · obtain rfl := Subsingleton.elim i 0
          rw [show Uq.generator k q _ (.inr (.inl 0)) = slTwoGen q .F from rfl, hg,
            UqSl2.TruncU.gradeU_gen]
          exact congrArg (AddMonoidAlgebra.single · _)
            (congrArg Neg.neg Finsupp.single_eq_same.symm)
        · exact gradeU_symm_K ℓ he μ
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, ih, h,
        AddMonoidAlgebra.single_mul_single, Finsupp.add_apply]

/-- Every element of the official quantum group of `sl₂` is a sum of homogeneous ones. -/
theorem iSup_slTwoPart : ⨆ d, slTwoPart q d = ⊤ := by
  classical
  obtain ⟨h⟩ := Uq.nonempty_gradedAlgebra_gradedPart k q (RootDatum.rootLattice CartanDatum.slTwo)
  rw [← (DirectSum.Decomposition.isInternal (Uq.gradedPart k q
    (RootDatum.rootLattice CartanDatum.slTwo))).submodule_iSup_eq_top]
  refine le_antisymm (iSup_le fun d => le_iSup (Uq.gradedPart k q _) _) (iSup_le fun μ => ?_)
  have hμ : μ = Finsupp.single 0 (μ 0) :=
    Finsupp.ext fun i => by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
  rw [hμ]
  exact le_iSup (slTwoPart q) (μ 0)

/-- **The grading map of `U_q(sl₂)`** is the only linear map that takes each element `x` of the
official degree `d` to `x T^d`. -/
theorem eq_gradeU_iff (he : ∀ g, e (gen g) = slTwoGen q g)
    (f : UqSl2.U q →ₗ[k] AddMonoidAlgebra (TruncU q ℓ) ℤ) :
    f = (gradeU q ℓ).toLinearMap ↔
      ∀ d x, e x ∈ slTwoPart q d → f x = .single d (toTrunc q ℓ x) := by
  constructor
  · rintro rfl d x hx
    exact gradeU_of_mem ℓ he hx
  · intro h
    refine LinearMap.ext fun x => ?_
    suffices ∀ y : Uq k q (RootDatum.rootLattice CartanDatum.slTwo),
        f (e.symm y) = gradeU q ℓ (e.symm y) by simpa using this (e x)
    intro y
    have hy : y ∈ ⨆ d, slTwoPart q d := iSup_slTwoPart.ge trivial
    induction hy using Submodule.iSup_induction' with
    | mem d y hy =>
      have hy' : e (e.symm y) ∈ slTwoPart q d := by rwa [e.apply_symm_apply]
      rw [h d _ hy', gradeU_of_mem ℓ he hy']
    | zero => simp
    | add y z _ _ hy hz => simp only [map_add, hy, hz]

/-- **The grading map of the truncated quantum group** is the only linear map that takes the class
of each element `x` of the official degree `d` to the product of this class and `T^d`. -/
theorem eq_grade_iff (he : ∀ g, e (gen g) = slTwoGen q g)
    (f : TruncU q ℓ →ₗ[k] AddMonoidAlgebra (TruncU q ℓ) ℤ) :
    f = (grade q ℓ).toLinearMap ↔
      ∀ d x, e x ∈ slTwoPart q d → f (toTrunc q ℓ x) = .single d (toTrunc q ℓ x) := by
  refine Iff.trans ?_ (eq_gradeU_iff ℓ he (f ∘ₗ (toTrunc q ℓ).toLinearMap))
  constructor
  · rintro rfl
    exact LinearMap.ext fun x => UqSl2.TruncU.grade_toTrunc x
  · intro h
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
    exact (LinearMap.congr_fun h x).trans (UqSl2.TruncU.grade_toTrunc x).symm

/-- **Homogeneous elements agree**: an element of the truncated quantum group is homogeneous of
degree `d` exactly when it is the class of an element of the official degree `d`. -/
theorem isHom_iff (he : ∀ g, e (gen g) = slTwoGen q g) {d : ℤ} {x : TruncU q ℓ} :
    IsHom d x ↔ ∃ u, e u ∈ slTwoPart q d ∧ toTrunc q ℓ u = x := by
  constructor
  · intro hx
    obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
    obtain ⟨f, hf, hfw⟩ := (Submodule.mem_iSup_iff_exists_finsupp (slTwoPart q) (e w)).1
      (iSup_slTwoPart.ge trivial)
    have hf' (i : ℤ) : e (e.symm (f i)) ∈ slTwoPart q i := by
      rw [e.apply_symm_apply]
      exact hf i
    refine ⟨e.symm (f d), hf' d, ?_⟩
    have h : gradeU q ℓ w = ∑ i ∈ f.support, .single i (toTrunc q ℓ (e.symm (f i))) := by
      rw [← e.symm_apply_apply w, ← hfw, Finsupp.sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => gradeU_of_mem ℓ he (hf' i)
    have h' := congrArg (fun p => p.coeff d)
      (h.symm.trans ((UqSl2.TruncU.grade_toTrunc w).symm.trans hx))
    simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.finsetSum_apply,
      Finsupp.single_apply, Finset.sum_ite_eq', if_true] at h'
    rw [← h', eq_comm, ite_eq_left_iff, Finsupp.notMem_support_iff]
    intro h0
    rw [h0, map_zero, map_zero]
  · rintro ⟨u, hu, rfl⟩
    rw [IsHom, UqSl2.TruncU.grade_toTrunc, gradeU_of_mem ℓ he hu]

variable (q) in
/-- Conjugation by `K` on the truncated quantum group. -/
def conjK : Module.End k (TruncU q ℓ) :=
  LinearMap.mulLeft k (toTrunc q ℓ (gen .K)) ∘ₗ LinearMap.mulRight k (toTrunc q ℓ (gen .Kinv))

/-- **Weights agree**: an element of the truncated quantum group has the weight `d` exactly when it
lies in the eigenspace of the conjugation by `K` for the eigenvalue `q^(2d)`. -/
theorem hasWeight_iff {d : ℤ} {x : TruncU q ℓ} :
    HasWeight q ℓ d x ↔ x ∈ Module.End.eigenspace (conjK q ℓ) ((q : k) ^ (2 * d)) := by
  have h1 : toTrunc q ℓ (gen .Kinv : UqSl2.U q) * toTrunc q ℓ (gen .K) = 1 := by
    rw [← map_mul, UqSl2.Kinv_mul_K, map_one]
  have h2 : toTrunc q ℓ (gen .K : UqSl2.U q) * toTrunc q ℓ (gen .Kinv) = 1 := by
    rw [← map_mul, UqSl2.K_mul_Kinv, map_one]
  rw [Module.End.mem_eigenspace_iff, HasWeight]
  show _ ↔ toTrunc q ℓ (gen .K) * (x * toTrunc q ℓ (gen .Kinv)) = _
  constructor
  · intro h
    rw [← mul_assoc, h, smul_mul_assoc, mul_assoc, h2, mul_one]
  · intro h
    rw [← smul_mul_assoc, ← h, mul_assoc, mul_assoc, h1, mul_one]

end Published2.Links.QuantumGroup
