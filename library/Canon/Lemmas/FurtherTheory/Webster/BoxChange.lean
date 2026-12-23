import Canon.Lemmas.FurtherTheory.Webster.BimoduleIso
import Canon.Lemmas.FurtherTheory.Webster.BoxExchange
import Canon.Lemmas.KhovanovStudies.WebsterCapDegree.Homogeneous

/-!
# Conjugate boxes of a cap give isomorphic bimodules

Let the box of a cap be an idempotent of the diagrams between its red ends. A diagram that leads
from one such idempotent to another, placed below the maxima at all places, takes the relations of
the cap with the one box to those with the other. Two diagrams of degree `0` that undo each other
give an isomorphism of the bimodules.

## Main definitions

* `FurtherTheory.Webster.changeBy`: a diagram below the maxima at all places.

## Main results

* `FurtherTheory.Webster.mul_changeBy_mem`: it takes relations to relations.
* `FurtherTheory.Webster.nonempty_quotientBimodule_iso_of_exchange`: the isomorphism.
-/

universe u v

open CategoryTheory
open scoped TensorProduct

namespace FurtherTheory.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup KhovanovStudies.WebsterCupWord
open KhovanovStudies.WebsterCapDegree FloerLinks.Webster.InsertDescent
open KLRAlgebra (Seq lo hi)

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ}
  {j : Fin (l + 1)} {ν g : Multiset I}

/-- A product of elements that take the generator to others. -/
theorem tensorBelow_mul_tensorBelow (a c : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (x y : CapPlace lamPlus j ν) (z z' : TensorProductAlgebra Q lamPlus (ν + g)) :
    tensorBelow Q g a x z * tensorBelow Q g c y z' =
      (a * TensorProductAlgebra.idem Q _ x.triple * (c * TensorProductAlgebra.idem Q _ y.triple)) ⊗ₜ
        TensorProductAlgebra.flip Q lamPlus (idemBelow Q y g * z' * (idemBelow Q x g * z)) := by
  have e : ∀ {A B : Type max u v} [Ring A] [Ring B] [Algebra k A] [Algebra k B] (a a' : A)
      (b b' : B), (a ⊗ₜ[k] b) * (a' ⊗ₜ[k] b') = (a * a') ⊗ₜ[k] (b * b') :=
    fun a a' b b' => Algebra.TensorProduct.tmul_mul_tmul a a' b b'
  rw [TensorProductAlgebra.flip_mul]
  exact e _ _ _ _

variable (lamPlus j ν) in
/-- A diagram of the strands of the cap, below the maxima at all places. -/
noncomputable def changeBy (r : KLRAlgebra Q g) :
    TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k] TensorProductAlgebra Q lamPlus (ν + g) :=
  ∑ᶠ x : CapPlace lamPlus j ν, tensorBelow Q g 1 x (belowHom Q x r)

/-- Below a cap, multiplying by the diagram puts it above the other diagrams. -/
theorem tensorBelow_mul_changeBy (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (x : CapPlace lamPlus j ν) (z : TensorProductAlgebra Q lamPlus (ν + g)) (r : KLRAlgebra Q g) :
    tensorBelow Q g a x z * changeBy lamPlus j ν r =
      tensorBelow Q g a x (belowHom Q x r * z) := by
  classical
  let _ : Fintype (CapPlace lamPlus j ν) := by unfold CapPlace; infer_instance
  rw [changeBy, finsum_eq_sum_of_fintype]
  refine (Finset.mul_sum _ _ _).trans ((Finset.sum_eq_single x (fun y _ hy => ?_) (by simp)).trans
    ?_) <;> refine (tensorBelow_mul_tensorBelow _ _ _ _ _ _).trans ?_ <;>
      rw [one_mul, mul_assoc a]
  · rcases eq_or_ne x.triple y.triple with h | h
    · rw [idemBelow_mul_belowHom, ← belowHom_mul_idemBelow, mul_assoc _ (idemBelow Q y g),
        ← mul_assoc (idemBelow Q y g), idemBelow_mul_idemBelow_of_ne h.symm hy, zero_mul, mul_zero,
        map_zero, TensorProduct.tmul_zero]
    · rw [TensorProductAlgebra.idem_mul_idem_of_ne Q _ h, mul_zero, TensorProduct.zero_tmul]
  · rw [TensorProductAlgebra.idem_mul_idem, mul_assoc (idemBelow Q x g),
      ← mul_assoc (belowHom _ _ _), belowHom_mul_idemBelow]

/-- The arrangements between the red ends lie in the frame. -/
theorem idemBelow_mul_frameIdem (x : CapPlace lamPlus j ν) :
    idemBelow Q x g * frameIdem g Q x = idemBelow Q x g := by
  classical
  rw [idemBelow, finsum_eq_sum_of_fintype]
  exact (Finset.sum_mul _ _ _).trans
    (Finset.sum_congr rfl fun s _ => (frameIdem_mul_idem Q x s.1).2)

/-- A diagram of the box above a placed one is a placed one. -/
theorem tensorBelow_belowHom (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (x : CapPlace lamPlus j ν) {r : KLRAlgebra Q g}
    {p : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) g)}
    (hp : StendhalAlgebra.mk Q _ p = betweenHom lamPlus j g Q r)
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) g))
    (z : TensorProductAlgebra Q lamPlus (ν + g)) :
    tensorBelow Q g a x (belowHom Q x r * (insertDiagram x v * z)) =
      tensorBelow Q g a x (insertDiagram x (p * v) * z) := by
  have h : belowHom Q x r = frameIdem g Q x * insertDiagram x p := by
    rw [← insertDiagram_commute, ← frameHom_mk, hp]
    rfl
  rw [tensorBelow, tensorBelow, h, ← mul_assoc, ← mul_assoc (idemBelow Q x g),
    idemBelow_mul_frameIdem, map_mul (insertDiagram x), mul_assoc, mul_assoc]

section Relations

variable [DecidableEq I] {e e' : TensorProductAlgebra Q (capPair lamPlus j) g}
  {r : KLRAlgebra Q g}

omit [DecidableEq I] in
/-- A diagram that leads from one idempotent of the box to another takes what is killed at the one
to what is killed at the other. -/
theorem mul_mem_killedBy {z U : TensorProductAlgebra Q (capPair lamPlus j) g}
    (hU : U ∈ grading C Q D (capPair lamPlus j) g 0) (h : e * U = U) (h' : U * e' = U)
    (hz : z ∈ killedBy C Q D (lamPlus j.castSucc) (lamPlus j.succ) g e) :
    z * U ∈ killedBy C Q D (lamPlus j.castSucc) (lamPlus j.succ) g e' := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl | ⟨t, ht, n, y, hy, rfl⟩
    · rw [sub_mul, one_mul, h, sub_self]
      exact zero_mem _
    · exact Submodule.subset_span (Or.inr ⟨t, ht, _, y * U,
        TensorProductAlgebra.mul_mem_grading Q _ _ _ hy hU, by
          rw [mul_assoc, h, mul_assoc, mul_assoc, mul_assoc y, h']⟩)
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ h h' => rw [add_mul]; exact add_mem h h'
  | smul r z _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h

/-- **Multiplying by a diagram that leads from one idempotent of the box to another takes the
relations of the one into the left ideal of those of the other.** -/
theorem mul_changeBy_mem
    (hr : TensorProductAlgebra.flip Q _ (boxHom lamPlus j g Q r) ∈
      grading C Q D (capPair lamPlus j) g 0)
    (h : e * TensorProductAlgebra.flip Q _ (boxHom lamPlus j g Q r) =
      TensorProductAlgebra.flip Q _ (boxHom lamPlus j g Q r))
    (h' : TensorProductAlgebra.flip Q _ (boxHom lamPlus j g Q r) * e' =
      TensorProductAlgebra.flip Q _ (boxHom lamPlus j g Q r))
    {z : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k] TensorProductAlgebra Q lamPlus (ν + g)}
    (hz : z ∈ relationSet C Q D lamPlus j ⟨g, e⟩ ν) :
    z * changeBy lamPlus j ν r ∈
      Submodule.span (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + g)) (relationSet C Q D lamPlus j ⟨g, e'⟩ ν) := by
  classical
  have hmove : ∀ (c : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) (x y : CapPlace lamPlus j ν)
      (Z : TensorProductAlgebra Q lamPlus (ν + g)),
      (tensorBelow Q g c x 1 - tensorBelow Q g 1 y (Z * idemBelow Q x g) ∈
        relationSet C Q D lamPlus j ⟨g, e'⟩ ν) →
      idemBelow Q y g * (Z * belowHom Q x r) = belowHom Q y r * Z * idemBelow Q x g →
      (tensorBelow Q g c x 1 - tensorBelow Q g 1 y (Z * idemBelow Q x g)) *
          changeBy lamPlus j ν r ∈
        Submodule.span (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
          TensorProductAlgebra Q lamPlus (ν + g)) (relationSet C Q D lamPlus j ⟨g, e'⟩ ν) := by
    intro c x y Z hrel hZ
    have h := Submodule.smul_mem _ ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) ⊗ₜ[k]
      TensorProductAlgebra.flip Q lamPlus (belowHom Q x r)) (Submodule.subset_span hrel)
    have e : ∀ (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) (p : CapPlace lamPlus j ν)
        (z' : TensorProductAlgebra Q lamPlus (ν + g)),
        ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) ⊗ₜ[k]
          TensorProductAlgebra.flip Q lamPlus (belowHom Q x r)) * tensorBelow Q g a p z' =
            tensorBelow Q g a p (z' * belowHom Q x r) := fun a p z' => by
      have e₀ : ∀ {A B : Type max u v} [Ring A] [Ring B] [Algebra k A] [Algebra k B] (a : A)
          (b b' : B), ((1 : A) ⊗ₜ[k] b) * (a ⊗ₜ[k] b') = a ⊗ₜ[k] (b * b') := fun a b b' => by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      refine (e₀ _ _ _).trans ?_
      rw [← TensorProductAlgebra.flip_mul, mul_assoc]
    rw [smul_eq_mul, mul_sub, e, e, one_mul] at h
    rw [sub_mul, tensorBelow_mul_changeBy, tensorBelow_mul_changeBy, mul_one]
    have e' : tensorBelow Q g 1 y (Z * idemBelow Q x g * belowHom Q x r) =
        tensorBelow Q g 1 y (belowHom Q y r * (Z * idemBelow Q x g)) := by
      rw [tensorBelow, tensorBelow, mul_assoc Z, idemBelow_mul_belowHom, hZ, mul_assoc,
        ← mul_assoc (idemBelow Q y g), idemBelow_mul_belowHom]
    rwa [e'] at h
  obtain ⟨p, hp⟩ := StendhalAlgebra.mk_surjective Q (capPair lamPlus j) (betweenHom lamPlus j g Q r)
  rcases hz with (((((((rfl | ⟨x, v, hv, rfl⟩) | ⟨x, a, rfl⟩) | ⟨x, y, a, h, hy, hpos, ha, rfl⟩) |
      ⟨x, y, m, h, hpos, rfl⟩) | ⟨x, y, m, h, hpos, rfl⟩) | ⟨x, y, a, v, hy, hq, rfl⟩) |
      ⟨x, y, a, v, hy, hq, rfl⟩)
  · let _ : Fintype (CapPlace lamPlus j ν) := by unfold CapPlace; infer_instance
    rw [sub_mul, one_mul, finsum_eq_sum_of_fintype, Finset.sum_mul]
    simp only [tensorBelow_mul_changeBy, mul_one]
    rw [changeBy, finsum_eq_sum_of_fintype, sub_self]
    exact zero_mem _
  · rw [tensorBelow_mul_changeBy, ← mul_one (insertDiagram x v), tensorBelow_belowHom 1 x hp,
      mul_one]
    refine Submodule.subset_span
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, _, ?_, rfl⟩)))))))
    rw [map_mul, map_mul, TensorProductAlgebra.flip_mul, hp]
    exact mul_mem_killedBy hr h h' hv
  · exact hmove _ x x _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, a, rfl⟩))))))
      (dotAt_mul_belowHom a r)
  · exact hmove _ x y _
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, y, a, h, hy, hpos, ha, rfl⟩)))))
      (crossAt_mul_belowHom ha h hy hpos r)
  · exact hmove _ x y _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, y, m, h, hpos, rfl⟩))))
      (redAt_mul_belowHom h hpos r).1
  · exact hmove _ y x _ (Or.inl (Or.inl (Or.inr ⟨x, y, m, h, hpos, rfl⟩)))
      (redAt_mul_belowHom h hpos r).2
  · rw [sub_mul, smul_mul_assoc, tensorBelow_mul_changeBy, tensorBelow_mul_changeBy,
      tensorBelow_belowHom 1 x hp, ← mul_one (insertDiagram y v), tensorBelow_belowHom 1 y hp,
      mul_one]
    exact Submodule.subset_span (Or.inl (Or.inr ⟨x, y, a, _, hy, hq, rfl⟩))
  · rw [sub_mul, tensorBelow_mul_changeBy, tensorBelow_mul_changeBy,
      tensorBelow_belowHom 1 x hp, ← mul_one (insertDiagram y v), tensorBelow_belowHom 1 y hp,
      mul_one]
    exact Submodule.subset_span (Or.inr ⟨x, y, a, _, hy, hq, rfl⟩)

omit [DecidableEq I] in
/-- One after the other, two such diagrams are multiplied in the opposite order. -/
theorem changeBy_mul_changeBy (r r' : KLRAlgebra Q g) :
    changeBy lamPlus j ν r * changeBy lamPlus j ν r' = changeBy lamPlus j ν (r' * r) := by
  classical
  let _ : Fintype (CapPlace lamPlus j ν) := by unfold CapPlace; infer_instance
  conv_lhs => rw [changeBy.eq_def, finsum_eq_sum_of_fintype, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun x _ => by rw [tensorBelow_mul_changeBy, map_mul]).trans
    (finsum_eq_sum_of_fintype _).symm

/-- The idempotent of the box, below the maxima at all places, fixes the generator. -/
theorem changeBy_sub_one_mem
    (h : TensorProductAlgebra.flip Q _ (boxHom lamPlus j g Q r) = e) :
    changeBy lamPlus j ν r - 1 ∈
      Submodule.span (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + g)) (relationSet C Q D lamPlus j ⟨g, e⟩ ν) := by
  classical
  let _ : Fintype (CapPlace lamPlus j ν) := by unfold CapPlace; infer_instance
  obtain ⟨p, hp⟩ := StendhalAlgebra.mk_surjective Q (capPair lamPlus j) (betweenHom lamPlus j g Q r)
  have hr : ∀ x : CapPlace lamPlus j ν, tensorBelow Q g 1 x (belowHom Q x r) =
      tensorBelow Q g 1 x 1 - tensorBelow Q g 1 x (insertDiagram x (1 - p)) := fun x => by
    have h1 := tensorBelow_belowHom (Q := Q) 1 x hp 1 1
    have h2 : ∀ {A B : Type max u v} [Ring A] [Ring B] [Algebra k A] [Algebra k B] (a : A)
        (b b' : B), a ⊗ₜ[k] (b - b') = a ⊗ₜ[k] b - a ⊗ₜ[k] b' :=
      fun a b b' => TensorProduct.tmul_sub a b b'
    rw [map_one, one_mul, mul_one, mul_one, mul_one] at h1
    rw [h1, map_sub, map_one, tensorBelow, tensorBelow, tensorBelow, mul_sub, map_sub, h2,
      sub_sub_cancel]
  have e2 : changeBy lamPlus j ν r - 1 = -(1 - ∑ᶠ x : CapPlace lamPlus j ν, tensorBelow Q g 1 x 1) -
      ∑ x : CapPlace lamPlus j ν, tensorBelow Q g 1 x (insertDiagram x (1 - p)) := by
    rw [changeBy, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    simp only [hr, Finset.sum_sub_distrib]
    abel
  rw [e2]
  refine sub_mem (neg_mem (Submodule.subset_span
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))))))) (sum_mem fun x _ =>
      Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨x, _, ?_, rfl⟩))))))))
  have h1 : TensorProductAlgebra.flip Q (capPair lamPlus j)
      (1 : TensorProductAlgebra Q (capPair lamPlus j) g) = 1 := by
    show MulOpposite.unop (TensorProductAlgebra.flipHom Q (capPair lamPlus j) 1) = 1
    rw [map_one, MulOpposite.unop_one]
  refine Submodule.subset_span (Or.inl ?_)
  show _ = _
  rw [map_sub, map_one, map_sub, map_one, map_sub, h1, hp]
  exact congrArg (1 - ·) h

omit [DecidableEq I] in
/-- In units of `1 / D` the degrees are multiplied by `D`. -/
theorem mem_grading_form {n : ℤ} (hr : r ∈ KLRAlgebra.grading C.pairing Q g n) :
    r ∈ KLRAlgebra.grading (form C D) Q g (D * n) := by
  refine Submodule.span_mono ?_ hr
  rintro _ ⟨L, rfl, rfl⟩
  refine ⟨L, ?_, rfl⟩
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
  rcases y with s | ⟨a, s⟩ | ⟨a, s⟩
  · exact (mul_zero _).symm
  · rfl
  · exact (mul_neg _ _).symm

omit [DecidableEq I] in
/-- A diagram of degree `0`, below the maxima at all places, has degree `0`. -/
theorem changeBy_mem (hr : r ∈ KLRAlgebra.grading C.pairing Q g 0) : changeBy lamPlus j ν r ∈
    sumGrading (grading C Q D (lamPlus ∘ gapSkip j) ν) (grading C Q D lamPlus (ν + g)) 0 := by
  refine finsum_induction _ (zero_mem _) (fun _ _ => add_mem) fun x => ?_
  have h1 : belowHom Q x r ∈ grading C Q D lamPlus (ν + g) 0 := by
    have h := mem_grading_form (D := D) hr
    rw [mul_zero] at h
    exact hom_mem_grading (frameHom_mk x)
      (StendhalAlgebra.blockHom_mem_grading Q _ _ _ (fact_form_self (C := C) (D := D)).out _ h)
  have h2 : ∀ {A B : Type max u v} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
      {P : ℤ → Submodule k A} {R : ℤ → Submodule k B} {a : A} {b : B}, a ∈ P 0 → b ∈ R 0 →
      a ⊗ₜ[k] b ∈ sumGrading P R 0 := fun {A B _ _ _ _ P R a b} ha hb => by
    have := Submodule.tmul_mem_tensorGrading (k := k) ha hb
    rwa [add_zero] at this
  rw [tensorBelow, one_mul, idemBelow_mul_belowHom]
  exact h2 (TensorProductAlgebra.mk_mem_grading Q _ _ _
      (StendhalAlgebra.idem_mem_grading Q _ (form C D) (symmetrizer C D) x.triple))
    (TensorProductAlgebra.flip_mem_grading Q lamPlus (form C D) (symmetrizer C D)
      (form_comm C D) h1)

attribute [local instance] KhovanovStudies.WebsterCupWord.gradedAlgebraBelow

/-- **Conjugate idempotents of the box of a cap give isomorphic bimodules.** -/
theorem nonempty_quotientBimodule_iso_of_exchange [Fact (IsParameterPolynomials C Q)]
    {E E' r r' : KLRAlgebra Q g} (hr : r ∈ KLRAlgebra.grading C.pairing Q g 0)
    (hr' : r' ∈ KLRAlgebra.grading C.pairing Q g 0)
    (h : boxHom lamPlus j g Q E * boxHom lamPlus j g Q r = boxHom lamPlus j g Q r ∧
      boxHom lamPlus j g Q r * boxHom lamPlus j g Q E' = boxHom lamPlus j g Q r ∧
      boxHom lamPlus j g Q E' * boxHom lamPlus j g Q r' = boxHom lamPlus j g Q r' ∧
      boxHom lamPlus j g Q r' * boxHom lamPlus j g Q E = boxHom lamPlus j g Q r' ∧
      boxHom lamPlus j g Q r * boxHom lamPlus j g Q r' = boxHom lamPlus j g Q E ∧
      boxHom lamPlus j g Q r' * boxHom lamPlus j g Q r = boxHom lamPlus j g Q E')
    (σ : ℤ) (ν : Multiset I) :
    Nonempty (quotientBimodule C Q D (⟨g, relationSet C Q D lamPlus j
        ⟨g, TensorProductAlgebra.flip Q _ (boxHom lamPlus j g Q E)⟩⟩ : RelationData Q lamPlus j)
          σ ν ≅
      quotientBimodule C Q D (⟨g, relationSet C Q D lamPlus j
        ⟨g, TensorProductAlgebra.flip Q _ (boxHom lamPlus j g Q E')⟩⟩ : RelationData Q lamPlus j)
          σ ν) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hdeg : ∀ {r : KLRAlgebra Q g}, r ∈ KLRAlgebra.grading C.pairing Q g 0 →
      TensorProductAlgebra.flip Q _ (boxHom lamPlus j g Q r) ∈
        grading C Q D (capPair lamPlus j) g 0 := fun hr => by
    have h := mem_grading_form (D := D) hr
    rw [mul_zero] at h
    exact TensorProductAlgebra.flip_mem_grading Q _ _ _ (form_comm C D)
      (TensorProductAlgebra.mk_mem_grading Q _ _ _ (StendhalAlgebra.blockHom_mem_grading Q _ _ _
        (fact_form_self (C := C) (D := D)).out _ h))
  have e := nonempty_quotObj_iso (changeBy_mem (D := D) (lamPlus := lamPlus) (j := j) (ν := ν) hr')
    (changeBy_mem (D := D) (lamPlus := lamPlus) (j := j) (ν := ν) hr)
    (fun z hz => mul_changeBy_mem (hdeg hr')
      (by rw [← TensorProductAlgebra.flip_mul, h4])
      (by rw [← TensorProductAlgebra.flip_mul, h3]) hz)
    (fun z hz => mul_changeBy_mem (hdeg hr)
      (by rw [← TensorProductAlgebra.flip_mul, h2])
      (by rw [← TensorProductAlgebra.flip_mul, h1]) hz)
    (by rw [changeBy_mul_changeBy]; exact changeBy_sub_one_mem (by rw [map_mul, h5]))
    (by rw [changeBy_mul_changeBy]; exact changeBy_sub_one_mem (by rw [map_mul, h6]))
  exact e.map (shiftFunctor _ σ).mapIso

end Relations

end FurtherTheory.Webster
