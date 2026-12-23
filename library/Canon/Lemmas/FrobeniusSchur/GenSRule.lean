/-
The exchange formula for loops around the objects of the Drinfeld centre of a spherical fusion
category, and the S-rule for the generalized Frobenius–Schur indicators.
-/
import Canon.Lemmas.Center.ColoopInduction
import Canon.Lemmas.Center.ColoopTranspose
import Canon.Lemmas.Center.TubeTrace
import Canon.Lemmas.DrinfeldCenter.ColoopEncircle
import Canon.Lemmas.DrinfeldCenter.InductionYoneda
import Canon.Lemmas.DrinfeldCenter.TubeMate
import Canon.Lemmas.FrobeniusSchur.GenRotation
import Canon.Lemmas.TensorCat.SphericalDimNeZero
import Canon.Lemmas.TensorCat.TracePairing

/-!
# The S-rule for the generalized Frobenius–Schur indicators

Here `k` is algebraically closed with `CharZero k`, and `C` is a fusion category over `k` whose
pivotal structure is spherical.  Its Drinfeld centre `Z(C)` is modular with S-matrix `s`, and
`D` is the dimension of `C`.

* `TensorCat.DrinfeldCenter.coloop_comp_forget_map`: the loop `HalfBraiding.coloop` around the
  underlying object of an object of the centre is natural in that object.
* `TensorCat.DrinfeldCenter.finsum_sMatrix_mul_trace_coloopEnd`: the exchange formula.  For
  objects `L`, `P` of `C`, a crossing `g : L ⊗ P ⟶ P ⊗ L` and a class `b` of simple objects of
  the centre, `∑ a, s_{b,a} Tr (loop of L through g on Hom(P, U a))` is
  `D Tr (loop of P through g on Hom(L, U bᘁ))`.
* `FrobeniusSchur.finsum_sMatrix_mul_genIndicator`: the S-rule
  `∑ a, s_{b,a} ν^a_{m,-l}(V) = D ν^{bᘁ}_{l,m}(V)` for natural numbers `m`, `l`.

The exchange formula is proved by representing the natural family of operators
`Ψ_Y = (loop of U b) ∘ (loop of L)` on `Hom(P, U Y)` by an endomorphism `r` of the induction of
`P` to the centre.  On a simple object `a` the loop of `U b` is the scalar `s_{b,a} / dim a`
(`TensorCat.DrinfeldCenter.coloop_halfBraiding_eq_smul`), so the left side is
`∑ a, dim a Tr Ψ_a`, the trace of `r`
(`TensorCat.DrinfeldCenter.finsum_scalarDim_mul_trace_eq_scalarTrace`).  The restriction of `r`
along the unit of the induction is computed by `CenterInduction.coloop_comp_iota`, the trace of
`r` by the tube trace formula
(`TensorCat.DrinfeldCenter.scalarTrace_induction_eq_mul_trace_tubeEnd`), and the resulting tube
operator by `TensorCat.DrinfeldCenter.trace_tubeEnd_slotStep_slotStep`.

The S-rule is the exchange formula for `L = V^{⊗l}`, `P = V^{⊗m}` and the reassociation
`FrobeniusSchur.regroup V l m`: the iterated rotations are loops
(`FrobeniusSchur.genIndicator.rloop_regroup`, `FrobeniusSchur.genIndicator.loop_regroup`) and
the loops on `Hom(T, X)` are the transposes of the loops on `Hom(X, T)`
(`HalfBraiding.leftTrace_rloop_comp`, `HalfBraiding.leftTrace_loop_comp`,
`TensorCat.trace_eq_of_scalarTrace_comp_eq`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidRep TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace TensorCat

namespace DrinfeldCenter

section Natural

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The loop `HalfBraiding.coloop` around the underlying object of an object of the Drinfeld
centre is natural in that object: for a morphism `φ : Y ⟶ Y'` of the centre, the loop around
`Y'` of `f ≫ U φ` is the loop around `Y` of `f`, followed by `U φ`. -/
theorem coloop_comp_forget_map {Y Y' : DrinfeldCenter C} (φ : Y ⟶ Y') (S S' : C)
    [ExactPairing S S'] [ExactPairing S' S] {T : C} (g : S ⊗ T ⟶ T ⊗ S)
    (f : T ⟶ (forget C).obj Y) :
    (hb Y').coloop S S' g (f ≫ (forget C).map φ) =
      (hb Y).coloop S S' g f ≫ (forget C).map φ := by
  dsimp only [HalfBraiding.coloop]
  rw [← Pivotal.leftPartialTrace_comp_right, comp_whiskerRight, Category.assoc, Category.assoc,
    Category.assoc]
  exact congrArg (fun t => Pivotal.leftPartialTrace S S' (g ≫ f ▷ S ≫ t))
    (halfBraiding_comm φ S)

end Natural

section Exchange

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- **The exchange formula for loops around the objects of the centre.**  Let `k` be algebraically
closed with `CharZero k`, `C` a fusion category over `k` with a spherical pivotal structure,
`L` and `P` objects of `C`, `g : L ⊗ P ⟶ P ⊗ L` a crossing and `b` a class of simple objects
of the Drinfeld centre.  Then the sum over the classes `a` of simple objects of the centre of
`s_{b,a}` times the trace of the loop of `L` through `g` on `Hom(P, U a)` is the dimension of
`C` times the trace of the loop of `P` through `g` on `Hom(L, U bᘁ)`. -/
theorem finsum_sMatrix_mul_trace_coloopEnd (hC : IsFusion k C)
    (b : SimpleClass (DrinfeldCenter C)) (L P : C) (g : L ⊗ P ⟶ P ⊗ L) :
    ∑ᶠ a : SimpleClass (DrinfeldCenter C), sMatrix k (pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality) b a *
        LinearMap.trace k (P ⟶ (forget C).obj a.out)
          ((hb a.out).coloopEnd k L (Lᘁ : C) g) =
      PivotalCategoryB.categoryDim k (fun x : SimpleClass C => x.out) *
        LinearMap.trace k (L ⟶ (forget C).obj (b.outᘁ : DrinfeldCenter C))
          ((hb (b.outᘁ : DrinfeldCenter C)).rcoloopEnd k P (Pᘁ : C) g) := by
  classical
  have hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero k
  have hZ : IsFusion k (DrinfeldCenter C) := isFusion_of_isFusion k hC hdim
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have h := isSplitSemisimple_out k hC
  have h0 : ∀ i : SimpleClass C, 𝟙 i.out ≠ 0 := fun i => SimpleClass.id_out_ne_zero i
  -- the natural family of operators: the loop of `L`, then the loop of `U b`
  let Ψ : ∀ Y : DrinfeldCenter C, Module.End k (P ⟶ (forget C).obj Y) := fun Y =>
    (hb Y).coloopEnd k ((forget C).obj b.out) (((forget C).obj b.out)ᘁ : C)
        (halfBraiding b.out P).hom ∘ₗ
      (hb Y).coloopEnd k L (Lᘁ : C) g
  have hΨ : ∀ {Y Y' : DrinfeldCenter C} (φ : Y ⟶ Y') (f : P ⟶ (forget C).obj Y),
      Ψ Y' (f ≫ (forget C).map φ) = Ψ Y f ≫ (forget C).map φ := by
    intro Y Y' φ f
    change (hb Y').coloop _ _ _ ((hb Y').coloop L (Lᘁ : C) g (f ≫ (forget C).map φ)) =
      (hb Y).coloop _ _ _ ((hb Y).coloop L (Lᘁ : C) g f) ≫ (forget C).map φ
    rw [coloop_comp_forget_map, coloop_comp_forget_map]
  -- the endomorphism of the induction of `P` that represents it
  obtain ⟨r, hr⟩ : ∃ r : induction h P ⟶ induction h P,
      CenterInduction.inductionUnit (fun i : SimpleClass C => ((i.out)ᘁ : C)) P h ≫
          (forget C).map r =
        Ψ (induction h P)
          (CenterInduction.inductionUnit (fun i : SimpleClass C => ((i.out)ᘁ : C)) P h) :=
    ⟨(CenterInduction.inductionHomEquiv (fun i : SimpleClass C => ((i.out)ᘁ : C)) h
        (induction h P)).symm _,
      (CenterInduction.inductionHomEquiv (fun i : SimpleClass C => ((i.out)ᘁ : C)) h
        (induction h P)).apply_symm_apply _⟩
  have yon := finsum_scalarDim_mul_trace_eq_scalarTrace k hZ hC.unit_end h P Ψ hΨ r hr
  -- the two loops move into the slots of the coend
  have hu : CenterInduction.inductionUnit (fun i : SimpleClass C => ((i.out)ᘁ : C)) P h =
      unitSlot P ≫
        CenterInduction.iota (fun i : SimpleClass C => ((i.out)ᘁ : C)) P h (𝟙_ C) (𝟙_ C) := by
    unfold CenterInduction.inductionUnit unitSlot
    rw [Category.assoc]
  have hslot : Ψ (induction h P)
        (CenterInduction.inductionUnit (fun i : SimpleClass C => ((i.out)ᘁ : C)) P h) =
      CenterInduction.slotStep ((forget C).obj b.out) (((forget C).obj b.out)ᘁ : C)
          (halfBraiding b.out P).hom (CenterInduction.slotStep L (Lᘁ : C) g (unitSlot P)) ≫
        CenterInduction.iota (fun i : SimpleClass C => ((i.out)ᘁ : C)) P h
          ((𝟙_ C ⊗ L) ⊗ (forget C).obj b.out)
          ((((forget C).obj b.out)ᘁ : C) ⊗ ((Lᘁ : C) ⊗ 𝟙_ C)) := by
    rw [hu]
    refine (congrArg ((hb (induction h P)).coloop ((forget C).obj b.out)
      (((forget C).obj b.out)ᘁ : C) (halfBraiding b.out P).hom)
      (CenterInduction.coloop_comp_iota (fun i : SimpleClass C => ((i.out)ᘁ : C)) P h L
        (Lᘁ : C) g (𝟙_ C) (𝟙_ C) (unitSlot P))).trans ?_
    exact CenterInduction.coloop_comp_iota (fun i : SimpleClass C => ((i.out)ᘁ : C)) P h
      ((forget C).obj b.out) (((forget C).obj b.out)ᘁ : C) (halfBraiding b.out P).hom
      (𝟙_ C ⊗ L) ((Lᘁ : C) ⊗ 𝟙_ C) (CenterInduction.slotStep L (Lᘁ : C) g (unitSlot P))
  -- the tube trace formula and the tube operator of the two slot steps
  have hmates : Pivotal.MatesAgree ((𝟙_ C ⊗ L) ⊗ (forget C).obj b.out)
      ((((forget C).obj b.out)ᘁ : C) ⊗ ((Lᘁ : C) ⊗ 𝟙_ C))
      ((𝟙_ C ⊗ L) ⊗ (forget C).obj b.out) (((𝟙_ C ⊗ L) ⊗ (forget C).obj b.out)ᘁ : C) (𝟙 _) :=
    PivotalCategoryB.matesAgree_id_tensor
      (PivotalCategoryB.matesAgree_id_tensor PivotalCategoryB.matesAgree_id_unit
        (CenterInduction.matesAgree_id L (Lᘁ : C)))
      (CenterInduction.matesAgree_id ((forget C).obj b.out) (((forget C).obj b.out)ᘁ : C))
  have tt := scalarTrace_induction_eq_mul_trace_tubeEnd k hC.unit_end h h0 P
    ((𝟙_ C ⊗ L) ⊗ (forget C).obj b.out) ((((forget C).obj b.out)ᘁ : C) ⊗ ((Lᘁ : C) ⊗ 𝟙_ C))
    hmates _ r (hr.trans hslot)
  have mate := trace_tubeEnd_slotStep_slotStep k b.out L P g
  -- on a simple object the loop of `U b` is a scalar
  have hlhs : ∀ a : SimpleClass (DrinfeldCenter C),
      sMatrix k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) b a *
          LinearMap.trace k (P ⟶ (forget C).obj a.out) ((hb a.out).coloopEnd k L (Lᘁ : C) g) =
        PivotalCategoryB.scalarDim k a.out *
          LinearMap.trace k (P ⟶ (forget C).obj a.out) (Ψ a.out) := by
    intro a
    have hd : PivotalCategoryB.scalarDim k a.out ≠ 0 := by
      rw [← ribbonScalarDim_pivotalTwist]
      exact ribbonScalarDim_ne_zero k _ a.out
    have hΨa : Ψ a.out =
        (sMatrix k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) b a /
            PivotalCategoryB.scalarDim k a.out) •
          (hb a.out).coloopEnd k L (Lᘁ : C) g := by
      refine LinearMap.ext fun f => ?_
      exact coloop_halfBraiding_eq_smul k hC b a P _
    rw [hΨa, map_smul, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hd]
  rw [finsum_congr hlhs, yon, tt, mate]
  congr 1
  unfold PivotalCategoryB.categoryDim
  rw [finsum_eq_sum_of_fintype]

end Exchange

end DrinfeldCenter

end TensorCat

namespace FrobeniusSchur

section SRule

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- **The S-rule for the generalized Frobenius–Schur indicators.**  Let `k` be algebraically
closed with `CharZero k`, `C` a fusion category over `k` with a spherical pivotal structure,
`b` a class of simple objects of its Drinfeld centre, `V` an object of `C` and `m`, `l`
natural numbers.  Then
`∑ a, s_{b,a} ν^a_{m,-l}(V) = dim C · ν^{bᘁ}_{l,m}(V)`, the sum over the classes `a` of simple
objects of the centre. -/
theorem finsum_sMatrix_mul_genIndicator (hC : IsFusion k C)
    (b : SimpleClass (DrinfeldCenter C)) (V : C) (m l : ℕ) :
    ∑ᶠ a : SimpleClass (DrinfeldCenter C), sMatrix k (pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality) b a *
        genIndicator k (show Center C from a.out) V m (-(l : ℤ)) =
      PivotalCategoryB.categoryDim k (fun x : SimpleClass C => x.out) *
        genIndicator k (show Center C from (b.outᘁ : DrinfeldCenter C)) V l m := by
  have hL : ∀ a : SimpleClass (DrinfeldCenter C),
      genIndicator k (show Center C from a.out) V m (-(l : ℤ)) =
        LinearMap.trace k (tensorPow V m ⟶ (DrinfeldCenter.forget C).obj a.out)
          ((DrinfeldCenter.hb a.out).coloopEnd k (tensorPow V l) ((tensorPow V l)ᘁ : C)
            (regroup V l m)) := by
    intro a
    rw [genIndicator_natCast, genIndicator.rotationPow_neg_natCast]
    have h2 : genIndicator.rotationInv k (show Center C from a.out) V m ^ l =
        (DrinfeldCenter.hb a.out).rloopEnd k (tensorPow V l) ((tensorPow V l)ᘁ : C)
          (regroup V l m) := by
      refine LinearMap.ext fun f => ?_
      rw [Module.End.pow_apply]
      exact (genIndicator.rloop_regroup (show Center C from a.out) V m l f).symm
    rw [h2]
    exact trace_eq_of_scalarTrace_comp_eq k hC _ _ fun f g =>
      congrArg (endScalar k) (HalfBraiding.leftTrace_rloop_comp _ _ _ f g)
  have hR : genIndicator k (show Center C from (b.outᘁ : DrinfeldCenter C)) V l m =
      LinearMap.trace k
        (tensorPow V l ⟶ (DrinfeldCenter.forget C).obj (b.outᘁ : DrinfeldCenter C))
        ((DrinfeldCenter.hb (b.outᘁ : DrinfeldCenter C)).rcoloopEnd k (tensorPow V m)
          ((tensorPow V m)ᘁ : C) (regroup V l m)) := by
    rw [genIndicator_natCast, genIndicator.rotationPow_natCast]
    have h2 :
        genIndicator.rotation k (show Center C from (b.outᘁ : DrinfeldCenter C)) V l ^ m =
          (DrinfeldCenter.hb (b.outᘁ : DrinfeldCenter C)).loopEnd k (tensorPow V m)
            ((tensorPow V m)ᘁ : C) (regroup V l m) := by
      refine LinearMap.ext fun f => ?_
      rw [Module.End.pow_apply]
      exact (genIndicator.loop_regroup (show Center C from (b.outᘁ : DrinfeldCenter C)) V l m
        f).symm
    rw [h2]
    exact trace_eq_of_scalarTrace_comp_eq k hC _ _ fun f g =>
      congrArg (endScalar k) (HalfBraiding.leftTrace_loop_comp _ _ _ f g)
  rw [finsum_congr fun a => congrArg _ (hL a), hR]
  exact DrinfeldCenter.finsum_sMatrix_mul_trace_coloopEnd k hC b (tensorPow V l)
    (tensorPow V m) (regroup V l m)

end SRule

end FrobeniusSchur
