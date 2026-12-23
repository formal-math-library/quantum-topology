import Canon.Lemmas.KhovanovStudies.WebsterCupValue

/-!
# Internal degrees of the value of a cup on the ground field

For one letter and two fundamental ends all the diagrams have degree at least `0`, so at the block
without black strands a shifted cup gives nothing below minus its shift. With the nonzero class in
degree `-D d_i` this singles out the internal shift `2⟨μ, ρ⟩`.

## Main results

* `KhovanovStudies.WebsterCupValue.isZero_cohomology_isCup_fundamental_of_lt`: fundamental ends.
* `KhovanovStudies.WebsterCupValue.isZero_cohomology_shift_fundamental_of_lt`: with any shift
  `(a)[t]` in place of the cup's, nothing lies below internal degree `-a`.
-/

universe u v

open CategoryTheory Limits MulOpposite
open scoped TensorProduct

namespace KhovanovStudies.WebsterCupValue

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open TensorProductAlgebra (regularZero)
open RightGradedModuleCat.GradedBimodule (tmulHom)

section Generic

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)

/-- The tensor product of a module concentrated in degree `0` with a bimodule is zero in every
degree in which the bimodule is. -/
theorem eq_zero_of_mem_deg_bimoduleFunctor (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ)
    (M : GradedModuleCatB 𝒜) (hM : ∀ a : ℤ, a ≠ 0 → ∀ m ∈ M.deg a, m = 0) {d : ℤ}
    (hP : ∀ p ∈ P.deg d, p = 0) {x : (bimoduleFunctor φ hφ ψ hψ P).obj M}
    (hx : x ∈ ((bimoduleFunctor φ hφ ψ hψ P).obj M).deg d) : x = 0 := by
  refine AddSubgroup.closure_induction (p := fun y _ => y = 0) ?_ rfl
    (fun a b _ _ ha hb => by rw [ha, hb, add_zero]) (fun a _ ha => by rw [ha, neg_zero]) hx
  rintro y ⟨a, b, m, hm, p, hp, hab, rfl⟩
  by_cases ha : a = 0
  · rw [ha, zero_add] at hab
    rw [hP p (hab ▸ hp), map_zero]
    rfl
  · rw [show m = 0 from hM a ha m hm, map_zero, AddMonoidHom.zero_apply]
    rfl

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
/-- A tensor product of an algebra concentrated in degree `0` has no part in a degree in which
the second factor has none. -/
theorem eq_zero_of_mem_tensorGrading (hA : ∀ a : ℤ, a ≠ 0 → ∀ v ∈ 𝒜 a, v = 0) {n : ℤ}
    (hB : ∀ u ∈ ℬ n, u = 0) {z : A ⊗[k] B} (hz : z ∈ Submodule.tensorGrading 𝒜 ℬ n) : z = 0 := by
  refine (Submodule.eq_bot_iff _).1 (Submodule.span_eq_bot.2 ?_) z hz
  rintro _ ⟨a, b, hab, v, hv, u, hu, rfl⟩
  by_cases ha : a = 0
  · rw [ha, zero_add] at hab
    rw [hB u (hab ▸ hu), TensorProduct.tmul_zero]
  · rw [hA a ha v hv, TensorProduct.zero_tmul]

end Generic

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ)
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)]

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- With at most one black strand the algebra of two red ends has no part of negative degree. -/
theorem eq_zero_of_mem_grading_of_neg {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}
    (hν : Multiset.card ν ≤ 1) {n : ℤ} (hn : n < 0) {x : TensorProductAlgebra Q lam ν}
    (hx : x ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam ν n) : x = 0 := by
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
  suffices h : y = 0 by rw [h]; exact map_zero _
  refine (Submodule.eq_bot_iff _).1 ?_ y hy
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨gs, hgs, rfl⟩
  refine absurd hgs (ne_of_gt (hn.trans_le (List.sum_nonneg fun z hz => ?_)))
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hz
  have hd : ∀ i : I, 0 ≤ symmetrizer C D i := fun i =>
    mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  rcases g with s | y | y | y | y
  · exact le_rfl
  · exact mul_nonneg zero_le_two (hd _)
  · exact absurd y.1.1.isLt (by omega)
  all_goals exact mul_nonneg (hd _) (Int.natCast_nonneg _)

omit [Fintype I] [DecidableEq I] in
/-- With at most one strand at a cup below the empty sequence the bimodule has no part of
negative degree before the shift. -/
theorem eq_zero_of_mem_capGrading_of_neg (w : List I) (lamPlus : Fin 2 → I → ℕ)
    (hν : Multiset.card ((0 : Multiset I) + capContent C w lamPlus (0 : Fin 1)) ≤ 1) {n : ℤ}
    (hn : n < 0) {z : CapAlgebra C w Q lamPlus (0 : Fin 1)}
    (hz : z ∈ capGrading C Q D w lamPlus (0 : Fin 1) (0 : Multiset I) n) : z = 0 := by
  exact eq_zero_of_mem_tensorGrading
    (fun a ha v hv => TensorProductAlgebra.eq_zero_of_mem_grading_zero _ _ Q _ ha hv)
    (fun u hu => eq_zero_of_mem_grading_of_neg C D Q hν hn hu) hz

omit [Fintype I] in
/-- The tensor product of the ground field with the bimodule of two fundamental ends, shifted by
`(a)[t]`, has no cohomology below internal degree `-a`. -/
theorem isZero_cohomology_shift_fundamental_of_lt (i : I) (a t p : ℤ) {j : ℤ} (hj : j < -a)
    (s : StendhalTriple (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1))) :
    IsZero ((cohomology C Q D fundamentalEnds s p j).obj
      ((scaledQuasiIso C Q D _ _).Q.obj (fundamentalComplex C D i Q a t))) := by
  by_cases hp : p + t = 0
  swap
  · exact isZero_cohomology_shift_fundamental C D i Q a t p j hp s
  have := finite_cupBimodule C D Q [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0
  rw [isZero_cohomology_iff_of_d_eq_zero C D Q _ (fundamentalComplex_d C D i Q a t),
    fundamentalComplex_X, show (emptyUnit C D Q (fundamentalEnds (I := I))).obj.X (p + t) =
      regularZero (form C D) (symmetrizer C D) Q (fundamentalEnds ∘ gapSkip (0 : Fin 1)) from
    if_pos hp, ModuleCat.isZero_iff_subsingleton]
  let N := (gradingShift C Q D _ _ (-a)).obj
    ((tensorWith (cupBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0)).obj
      (regularZero (form C D) (symmetrizer C D) Q (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))))
  have hb : boxShift C [i] ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))) = 0 :=
    Nat.mul_zero (C.d i)
  have hP : ∀ x ∈ (cupBimodule C Q D [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0).deg (j - -a),
      x = 0 := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ (GradedModuleCatB.regular (capGrading C Q D [i] (fundamentalEnds (I := I))
        (0 : Fin 1) (0 : Multiset I))).deg (j - -a - -(D * (boxShift C [i]
          ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))) : ℕ) : ℤ)) := hz
    rw [hb, Nat.cast_zero, mul_zero, neg_zero, sub_zero] at hz'
    suffices hz0 : z = 0 by rw [hz0]; exact map_zero _
    exact eq_zero_of_mem_capGrading_of_neg C D Q [i] fundamentalEnds
      (le_of_eq (Multiset.card_singleton i)) (by omega) hz'
  have key : ∀ x : pieceSubspace C Q D fundamentalEnds s j N, x = 0 := fun x =>
    Subtype.ext (eq_zero_of_mem_deg_bimoduleFunctor (TensorProductAlgebra.flipHom Q _)
      (unop_flipHom_mem C Q D) (TensorProductAlgebra.flipHom Q _) (unop_flipHom_mem C Q D)
      (cupBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0)
      (regularZero (form C D) (symmetrizer C D) Q (fundamentalEnds ∘ gapSkip (0 : Fin 1))).obj
      (fun b hb m hm => TensorProductAlgebra.eq_zero_of_mem_grading_zero _ _ Q _ hb hm) hP x.2.1)
  exact ⟨fun x y => (key x).trans (key y).symm⟩

omit [Fintype I] in
/-- For two fundamental ends and one letter the image of the ground field under a cup has no
cohomology below internal degree `-D d_i`. -/
theorem isZero_cohomology_isCup_fundamental_of_lt (i : I)
    {Φ : Cat C Q D ((fundamentalEnds (I := I)) ∘ gapSkip (0 : Fin 1)) ⥤
      Cat C Q D fundamentalEnds}
    (h : IsCup C D Q [i] fundamentalEnds (0 : Fin 1) Φ) (p : ℤ) {j : ℤ}
    (hj : j < -(D * C.d i : ℤ))
    (s : StendhalTriple (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1))) :
    IsZero ((cohomology C Q D fundamentalEnds s p j).obj ((Φ.obj (unitObj C Q D _))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)))) := by
  have ha : (D * twoRho C [i] ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))) : ℤ) =
      (D * C.d i : ℤ) := by
    simp [twoRho, extremalSequence, fundamentalEnds]
  obtain ⟨K, hK, ⟨e⟩⟩ := h.1 0
  obtain ⟨f⟩ := nonempty_iso_shift_unitObj C D i Q hK
    (D * twoRho C [i] ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))))
    (-(twoRhoCheck C [i] ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))) : ℤ))
  exact (isZero_cohomology_shift_fundamental_of_lt C D Q i _ _ p (by omega) s).of_iso
    ((cohomology C Q D fundamentalEnds s p j).mapIso (e.app (unitObj C Q D _) ≪≫ f))

end KhovanovStudies.WebsterCupValue
