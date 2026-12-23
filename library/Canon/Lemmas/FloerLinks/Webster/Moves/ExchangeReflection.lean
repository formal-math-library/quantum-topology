/-
Reflected bimodules and their products.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.ExchangeBimodules

/-!
# Reflected bimodules

A bimodule over `A` and `B` is the reflection of one over `B` and `A` when an additive bijection
that keeps degrees turns each action into the other one through involutions of the algebras. The
reflection of a product is the product of the reflections in the other order, a cap is the
reflection of its cup, and isomorphisms and projectivity pass to reflections.

## Main definitions

* `FloerLinks.Webster.IsReflection`: the relation.

## Main results

* `FloerLinks.Webster.IsReflection.prod`: products.
* `FloerLinks.Webster.isReflection_cup_cap`: a cup and its cap.
* `FloerLinks.Webster.IsReflection.nonempty_iso`: isomorphisms.
-/

noncomputable section

universe u v w

open CategoryTheory MulOpposite RightGradedModuleCat RightGradedModuleCat.GradedBimodule
open scoped TensorProduct

namespace FloerLinks.Webster

variable {k : Type w} [CommRing k] {A B E : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring E] [Algebra k E] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  {ℰ : ℤ → Submodule k E} {sA : A → A} {sB : B → B} {sE : E → E}

/-- An additive bijection that turns each action into the other one and keeps degrees. -/
def Reflects (sA : A → A) (sB : B → B) {G : GradedBimodule 𝒜 ℬ ℤ} {G' : GradedBimodule ℬ 𝒜 ℤ}
    (e : G.carrier ≃+ G'.carrier) : Prop :=
  (∀ (a : A) x, e (a • x) = op (sA a) • e x) ∧
    (∀ (b : B) x, e (op b • x) = sB b • e x) ∧ ∀ z x, x ∈ G.deg z ↔ e x ∈ G'.deg z

/-- The bimodule `G'` is `G` reflected by `sA` and `sB`. -/
def IsReflection (sA : A → A) (sB : B → B) (G : GradedBimodule 𝒜 ℬ ℤ)
    (G' : GradedBimodule ℬ 𝒜 ℤ) : Prop :=
  ∃ e : G.carrier ≃+ G'.carrier, Reflects sA sB e

/-- Reflection by involutions is symmetric. -/
theorem Reflects.symm {G : GradedBimodule 𝒜 ℬ ℤ} {G' : GradedBimodule ℬ 𝒜 ℤ}
    {e : G.carrier ≃+ G'.carrier} (h : Reflects sA sB e) (hA : ∀ a, sA (sA a) = a)
    (hB : ∀ b, sB (sB b) = b) : Reflects sB sA e.symm := by
  obtain ⟨hl, hr, hd⟩ := h
  refine ⟨fun b y => e.injective ?_, fun a y => e.injective ?_, fun z y => ?_⟩
  · rw [hr, hB, e.apply_symm_apply, e.apply_symm_apply]
  · rw [hl, hA, e.apply_symm_apply, e.apply_symm_apply]
  · rw [hd z (e.symm y), e.apply_symm_apply]

variable {G : GradedBimodule 𝒜 ℬ ℤ} {G' : GradedBimodule ℬ 𝒜 ℤ}

/-- The reflection of a right projective bimodule's left algebra action is projective. -/
theorem IsReflection.projective (h : IsReflection sA sB G G') (hA : ∀ a, sA (sA a) = a)
    (hmul : ∀ a a', sA (a * a') = sA a' * sA a) (hadd : ∀ a a', sA (a + a') = sA a + sA a')
    [Module.Projective A G.carrier] : Module.Projective Aᵐᵒᵖ G'.carrier := by
  obtain ⟨e, hl, -, -⟩ := h
  let φ : A ≃+* Aᵐᵒᵖ :=
    { toFun := fun a => op (sA a)
      invFun := fun b => sA b.unop
      left_inv := hA
      right_inv := fun b => unop_injective (hA b.unop)
      map_mul' := fun a a' => (congrArg op (hmul a a')).trans (op_mul _ _)
      map_add' := fun a a' => (congrArg op (hadd a a')).trans (op_add _ _) }
  have := RingHomInvPair.of_ringEquiv φ
  have := RingHomInvPair.of_ringEquiv φ.symm
  let e' : G.carrier ≃ₛₗ[(φ : A →+* Aᵐᵒᵖ)] G'.carrier :=
    { e with map_smul' := hl }
  exact Module.Projective.of_equiv e'

section Products

variable [GradedAlgebra ℬ] {H : GradedBimodule ℬ ℰ ℤ} {H' : GradedBimodule ℰ ℬ ℤ}

/-- A property of elementary tensors that passes to sums holds on a product. -/
theorem prod_induction {G : GradedBimodule 𝒜 ℬ ℤ} {H : GradedBimodule ℬ ℰ ℤ}
    {motive : (prodBimodule G H).carrier → Prop} (zero : motive 0)
    (tmul : ∀ g h, motive (prodTmul G H g h))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (x : (prodBimodule G H).carrier) :
    motive x :=
  tmulHom_induction (motive := motive) zero tmul add x

/-- The map of a product onto the reversed product of reflections. -/
theorem exists_prod_reflection_hom {eG : G.carrier ≃+ G'.carrier} (hG : Reflects sA sB eG)
    {eH : H.carrier ≃+ H'.carrier} (hH : Reflects sB sE eH) :
    ∃ f : (prodBimodule G H).carrier →+ (prodBimodule H' G').carrier,
      (∀ g h, f (prodTmul G H g h) = prodTmul H' G' (eH h) (eG g)) ∧
        (∀ (a : A) x, f (a • x) = op (sA a) • f x) ∧ (∀ (c : E) x, f (op c • x) = sE c • f x) ∧
          ∀ z, ∀ x ∈ (prodBimodule G H).deg z, f x ∈ (prodBimodule H' G').deg z := by
  obtain ⟨hGl, hGr, hGd⟩ := hG
  obtain ⟨hHl, hHr, hHd⟩ := hH
  let f : (prodBimodule G H).carrier →+ (prodBimodule H' G').carrier :=
    BalancedTensorProduct.lift
      (AddMonoidHom.mk' (fun g => ((prodTmul H' G').flip (eG g)).comp eH.toAddMonoidHom)
        fun g g' => AddMonoidHom.ext fun h => by
          show prodTmul H' G' (eH h) (eG (g + g')) =
            prodTmul H' G' (eH h) (eG g) + prodTmul H' G' (eH h) (eG g')
          rw [map_add, map_add])
      fun g b h => by
        show prodTmul H' G' (eH h) (eG (op b • g)) = prodTmul H' G' (eH (b • h)) (eG g)
        rw [hGr, hHl]
        exact (tmulHom_smul (eH h) (sB b) (eG g)).symm
  refine ⟨f, fun _ _ => rfl, fun a x => ?_, fun c x => ?_, fun z x hx => ?_⟩
  · induction x using prod_induction with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul g h =>
      show prodTmul H' G' (eH h) (eG (a • g)) = prodTmul H' G' (eH h) (op (sA a) • eG g)
      rw [hGl]
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  · induction x using prod_induction with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul g h =>
      show prodTmul H' G' (eH (op c • h)) (eG g) = prodTmul H' G' (sE c • eH h) (eG g)
      rw [hHr]
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  · induction hx using AddSubgroup.closure_induction with
    | mem x hmem =>
      obtain ⟨c, d, g, hg, h, hh, rfl, rfl⟩ := hmem
      exact AddSubgroup.subset_closure
        ⟨d, c, eH h, (hHd d h).1 hh, eG g, (hGd c g).1 hg, add_comm d c, rfl⟩
    | zero => exact (map_zero f).symm ▸ zero_mem _
    | add x y _ _ hx hy => exact (map_add f x y).symm ▸ add_mem hx hy
    | neg x _ hx => exact (map_neg f x).symm ▸ neg_mem hx

/-- **Products.** The reflection of a product is the product of the reflections in the other
order. -/
theorem IsReflection.prod (hG : IsReflection sA sB G G') (hH : IsReflection sB sE H H')
    (hA : ∀ a, sA (sA a) = a) (hB : ∀ b, sB (sB b) = b) (hE : ∀ c, sE (sE c) = c) :
    IsReflection sA sE (prodBimodule G H) (prodBimodule H' G') := by
  obtain ⟨eG, hG⟩ := hG
  obtain ⟨eH, hH⟩ := hH
  obtain ⟨f, hf, hfa, hfc, hfd⟩ := exists_prod_reflection_hom hG hH
  obtain ⟨f', hf', -, -, hfd'⟩ :=
    exists_prod_reflection_hom (hH.symm hB hE) (hG.symm hA hB)
  have h₁ : ∀ x, f' (f x) = x := fun x => by
    induction x using prod_induction with
    | zero => rw [map_zero, map_zero]
    | tmul g h =>
      show f' (f (prodTmul G H g h)) = prodTmul G H g h
      rw [hf, hf', eG.symm_apply_apply, eH.symm_apply_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have h₂ : ∀ y, f (f' y) = y := fun y => by
    induction y using prod_induction with
    | zero => rw [map_zero, map_zero]
    | tmul h g =>
      show f (f' (prodTmul H' G' h g)) = prodTmul H' G' h g
      rw [hf', hf, eG.apply_symm_apply, eH.apply_symm_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  refine ⟨{ f with invFun := f', left_inv := h₁, right_inv := h₂ }, hfa, hfc,
    fun z x => ⟨hfd z x, fun hx => ?_⟩⟩
  rw [← h₁ x]
  exact hfd' z _ hx

end Products

/-- **Isomorphisms.** Reflections of isomorphic bimodules are isomorphic. -/
theorem IsReflection.nonempty_iso {P R : GradedBimodule 𝒜 ℬ ℤ} {P' R' : GradedBimodule ℬ 𝒜 ℤ}
    (hP : IsReflection sA sB P P') (hR : IsReflection sA sB R R') (hA : ∀ a, sA (sA a) = a)
    (hB : ∀ b, sB (sB b) = b) (h : Nonempty (P ≅ R)) : Nonempty (P' ≅ R') := by
  obtain ⟨eP, hP⟩ := hP
  obtain ⟨eR, hR⟩ := hR
  obtain ⟨φ⟩ := h
  have mem : ∀ {X Y : GradedBimodule 𝒜 ℬ ℤ} {X' Y' : GradedBimodule ℬ 𝒜 ℤ}
      {eX : X.carrier ≃+ X'.carrier} {eY : Y.carrier ≃+ Y'.carrier}, Reflects sA sB eX →
      Reflects sA sB eY → ∀ f : X ⟶ Y, (∀ (b : B) x, eY (f.1 (eX.symm (b • x))) =
        b • eY (f.1 (eX.symm x))) ∧ (∀ (a : Aᵐᵒᵖ) x, eY (f.1 (eX.symm (a • x))) =
        a • eY (f.1 (eX.symm x))) ∧ ∀ z, ∀ x ∈ X'.deg z, eY (f.1 (eX.symm x)) ∈ Y'.deg z := by
    intro X Y X' Y' eX eY hX hY f
    have hX' := hX.symm hA hB
    refine ⟨fun b x => ?_, fun a x => ?_, fun z x hx => ?_⟩
    · rw [hX'.1, f.2.2.1, hY.2.1, hB]
    · have h1 : eX.symm (a • x) = sA a.unop • eX.symm x := hX'.2.1 a.unop x
      rw [h1, f.2.1, hY.1, hA]
      rfl
    · exact (hY.2.2 z _).1 (f.2.2.2 z _ ((hX'.2.2 z x).1 hx))
  exact ⟨{
    hom := ⟨eR.toAddMonoidHom.comp (φ.hom.1.comp eP.symm.toAddMonoidHom), mem hP hR φ.hom⟩
    inv := ⟨eP.toAddMonoidHom.comp (φ.inv.1.comp eR.symm.toAddMonoidHom), mem hR hP φ.inv⟩
    hom_inv_id := GradedBimodule.hom_ext fun x => by
      show eP (φ.inv.1 (eR.symm (eR (φ.hom.1 (eP.symm x))))) = x
      rw [eR.symm_apply_apply, show φ.inv.1 (φ.hom.1 (eP.symm x)) = eP.symm x from
        congrArg (fun g : P ⟶ P => g.1 (eP.symm x)) φ.hom_inv_id, eP.apply_symm_apply]
    inv_hom_id := GradedBimodule.hom_ext fun x => by
      show eR (φ.hom.1 (eP.symm (eP (φ.inv.1 (eR.symm x))))) = x
      rw [eP.symm_apply_apply, show φ.hom.1 (φ.inv.1 (eR.symm x)) = eR.symm x from
        congrArg (fun g : R ⟶ R => g.1 (eR.symm x)) φ.inv_hom_id, eR.apply_symm_apply] }⟩

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

section Blocks

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ}

/-- A reflection stays one when read for equal rows and blocks. -/
theorem isReflection_castBimodule {l l' : ℕ} {ls ms : Fin l → I → ℕ} {ls' ms' : Fin l' → I → ℕ}
    {ν μ ν' μ' : Multiset I} (hs : ls = ms) (hν : ν = μ) (hs' : ls' = ms') (hν' : ν' = μ')
    {G : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
    {G' : RightGradedModuleCat.GradedBimodule (grading C Q D ls' ν') (grading C Q D ls ν) ℤ}
    (h : IsReflection (TensorProductAlgebra.flip Q ls) (TensorProductAlgebra.flip Q ls') G G') :
    IsReflection (TensorProductAlgebra.flip Q ms) (TensorProductAlgebra.flip Q ms')
      (castBimodule hs hν hs' hν' G) (castBimodule hs' hν' hs hν G') := by
  subst hs hν hs' hν'
  exact h

variable [Fintype I] [DecidableEq I] [NeZero D] [Fact (IsParameterPolynomials C Q)]

omit [Fintype I] [NeZero D] in
/-- **A cup and its cap** are reflections of one another. -/
theorem isReflection_cup_cap (w : List I) {l : ℕ} (lamPlus : Fin (l + 2) → I → ℕ)
    (j : Fin (l + 1)) (ν : Multiset I) :
    IsReflection (TensorProductAlgebra.flip Q (lamPlus ∘ gapSkip j))
      (TensorProductAlgebra.flip Q lamPlus) (cupBimodule C Q D w lamPlus j ν)
      (capBimodule C Q D w lamPlus j ν) := by
  let N := coevaluationBimodule C Q D w lamPlus j ν
  let φ := (Algebra.TensorProduct.comm k (TensorProductAlgebra Q lamPlus
    (ν + capContent C w lamPlus j)) (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)).toAlgHom
  let e : (cupBimodule C Q D w lamPlus j ν).carrier ≃+
      (capBimodule C Q D w lamPlus j ν).carrier :=
    { toFun := fun x => ⟨(show N from x), by
        show φ 1 • (show N from x) = x
        rw [map_one, one_smul]⟩
      invFun := fun y => (y.1 : N)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  refine ⟨e, fun a x => Subtype.ext ?_, fun b x => Subtype.ext ?_, fun _ _ => Iff.rfl⟩
  · show (a ⊗ₜ[k] (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))) •
        (show N from x) = φ ((1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
      ⊗ₜ[k] TensorProductAlgebra.flip Q _
      (TensorProductAlgebra.flip Q _ a)) • (show N from x)
    rw [TensorProductAlgebra.flip_flip]
    rfl
  · show ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) ⊗ₜ[k]
      TensorProductAlgebra.flip Q _ b) • (show N from x) = φ (TensorProductAlgebra.flip Q _ b ⊗ₜ[k]
        (1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)) •
        (show N from x)
    rfl

end Blocks

end FloerLinks.Webster

end
