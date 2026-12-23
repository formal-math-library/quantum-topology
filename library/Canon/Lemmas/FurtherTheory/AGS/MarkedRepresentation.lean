import Canon.Lemmas.AGS.BoundaryCorner
import Canon.Lemmas.DefectTQFT.AGS.KirbyIntegral
import Canon.Lemmas.FurtherTheory.AGS.JointlyFaithful
import Canon.Lemmas.FurtherTheory.AGS.MarkedSum

/-!
# The representations of the graph algebra with marked points

The graph algebra of genus `g` with `m` marked points acts on `F^g ⊗ X₁ ⊗ ⋯ ⊗ X_m` for all objects
`X₁, …, X_m`: the loop around the `j`-th point acts by a loop around `X_j`, and the loop around the
cilium by one around everything.  In a modular category the actions at the simple objects are
jointly faithful.

## Main definitions

* `FurtherTheory.AGS.markedSpace`: the object `F^g ⊗ X₁ ⊗ ⋯ ⊗ X_m`.
* `FurtherTheory.AGS.IsMarkedAction`: the properties of the actions.

## Main results

* `FurtherTheory.AGS.exists_markedAction`: the actions exist.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory BraidedCategory MonObj TensorCat
open _root_.AGS

namespace FurtherTheory.AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The object `F^g ⊗ X₁ ⊗ ⋯ ⊗ X_m`. -/
def markedSpace (F : CoendAlgebra C) (g : ℕ) : ∀ {m : ℕ}, (Fin m → C) → C
  | 0, _ => GluingPattern.tensorPow F.X g
  | m + 1, X => markedSpace F g (fun j : Fin m => X j.castSucc) ⊗ X (Fin.last m)

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [RightRigidCategory C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- Actions of the graph algebra on the objects `F^g ⊗ X₁ ⊗ ⋯ ⊗ X_m` that are jointly faithful at
the simple objects, in which the loop around the cilium acts by the double braiding, and the one
around the `j`-th marked point by the scalar of the loop around `X_j`. -/
structure IsMarkedAction (θ : 𝟭 C ≅ 𝟭 C) (F : CoendAlgebra C) (g m : ℕ)
    (act : ∀ X : Fin m → C, (graphAlgebra F g m).X ⊗ markedSpace F g X ⟶ markedSpace F g X) :
    Prop where
  /-- A product acts by its factors. -/
  mul_comp : ∀ X, μ[(graphAlgebra F g m).X] ▷ markedSpace F g X ≫ act X =
    (α_ _ _ _).hom ≫ _ ◁ act X ≫ act X
  /-- The unit acts trivially. -/
  one_comp : ∀ X, η[(graphAlgebra F g m).X] ▷ markedSpace F g X ≫ act X = (λ_ _).hom
  /-- The actions at the simple objects are jointly faithful. -/
  faithful : IsJointlyFaithful fun K : Fin m → TensorCat.SimpleClass C => act fun j => (K j).out
  /-- The loop around the cilium acts by the double braiding. -/
  boundary : ∀ {κ : 𝟭 C ≅ 𝟭 C}, κ ≪≫ κ = θ.symm → ∀ {M : Monodromy (graphAlgebra F g m).X},
    IsBoundaryMonodromy κ F g m M → ∀ X (V : C),
      matrixOperator (act X) (Monodromy.scale κ 1 M V) = (β_ V _).hom ≫ (β_ _ V).hom
  /-- The `q`-traces of the loop around a marked point act by scalars. -/
  marked : ∀ (j : Fin m) (K : Fin m → TensorCat.SimpleClass C) (a : TensorCat.SimpleClass C),
    invariantOperator (act fun j => (K j).out)
        (quantumTrace θ (generator (graphPattern g m) F (Fin.natAdd (2 * g) j)) a.out) =
      (sMatrix k θ (K j) a / ribbonScalarDim k θ (K j).out) • 𝟙 _

variable {k} [IsAlgClosed k] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Fintype (TensorCat.SimpleClass C)] [HasFiniteBiproducts C]

/-- **The graph algebra acts on `F^g ⊗ X₁ ⊗ ⋯ ⊗ X_m`.** -/
theorem exists_markedAction {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) (F : CoendAlgebra C) (g : ℕ) :
    ∀ m, ∃ act, IsMarkedAction k θ F g m act
  | 0 => by
    obtain ⟨e, he⟩ := exists_biproduct_iso_coend k F
    obtain ⟨φ, hφ⟩ := exists_handleFamily F (t := fun V => θ.hom.app V ≫ θ.hom.app V)
      (coevaluation_comp_twist_sq h.1.2)
      (fun loop ω hloop hω => bijective_linkPairing h F e he loop ω hloop hω) g
    obtain ⟨act, M', hM', hmul, hone, hfaith, hop⟩ := exists_boundaryAction F h.1.2 hφ
    refine ⟨fun _ => act, fun _ => hmul, fun _ => hone, fun Z => ?_, fun hκ M hM _ V => ?_,
      fun j => j.elim0⟩
    · exact ⟨fun x y hxy => (hfaith.bijective Z).1 (congrFun hxy (fun j => j.elim0)), fun y =>
        ((hfaith.bijective Z).2 (y fun j => j.elim0)).imp fun x hx => funext fun K => by
          rw [Subsingleton.elim K fun j => j.elim0]
          exact hx⟩
    · obtain rfl := isBoundaryMonodromy_unique hM (hM' _ hκ)
      rw [Monodromy.scale_scale, add_neg_cancel, Monodromy.scale_zero]
      exact hop V
  | m + 1 => by
    obtain ⟨act, ih⟩ := exists_markedAction h F g m
    obtain ⟨loop, hloop, hfaith⟩ := exists_isJointlyFaithful_loop h F
    let _ := coendMonObj F
    have hlm : ∀ X : C, μ[F.X] ▷ X ≫ loop X = (α_ F.X F.X X).hom ≫ F.X ◁ loop X ≫ loop X :=
      fun X => (DefectTQFT.isActionFamily_monodromy X).mul_comp fun V _ => hloop V X
    have hl1 : ∀ X : C, η[F.X] ▷ X ≫ loop X = (λ_ X).hom :=
      fun X => (DefectTQFT.isActionFamily_monodromy X).one_comp fun V _ => hloop V X
    obtain ⟨hμ, hη⟩ := graphAlgebra_succ (F := F) g m
    refine ⟨fun X => productAction (act fun j => X j.castSucc) (loop (X (Fin.last m))),
      fun X => ?_, fun X => ?_, fun Z => ?_, fun hκ M hM X V => ?_, fun j K a => ?_⟩
    · rw [hμ]
      exact mul_comp_productAction (ih.mul_comp _) (hlm _)
    · rw [hη]
      exact one_comp_productAction (ih.one_comp _) (hl1 _)
    · let e : (Fin (m + 1) → TensorCat.SimpleClass C) ≃
          (Fin m → TensorCat.SimpleClass C) × TensorCat.SimpleClass C :=
        ⟨fun K => (fun j => K j.castSucc, K (Fin.last m)), fun p => Fin.snoc p.1 p.2,
          fun K => Fin.snoc_init_self K, fun p => by simp⟩
      exact (Equiv.piCongrLeft (fun p => Z ⊗ (markedSpace F g (fun j => (p.1 j).out) ⊗ p.2.out) ⟶
        markedSpace F g (fun j => (p.1 j).out) ⊗ p.2.out) e).symm.bijective.comp
          (ih.faithful.product hfaith Z)
    · obtain ⟨N, hN⟩ := exists_isBoundaryMonodromy h.1.2 hκ F g m
      obtain rfl := isBoundaryMonodromy_unique hM (isBoundaryMonodromy_succ hN)
      refine (congrArg (matrixOperator _) (comul_comp_tensorHom F _ (N V)).symm).trans ?_
      refine (matrixOperator_comul _ _).trans ?_
      rw [matrixOperator_eq (loop (X (Fin.last m))) _ (hloop V _)]
      refine (congrArg (_ ≫ extendRight _ ·) (ih.boundary hκ hN (fun j => X j.castSucc) V)).trans ?_
      exact (monodromy_tensor_right _).symm
    · induction j using Fin.lastCases with
      | last =>
        let ι : Monodromy F.X := fun V => F.ι V
        have hg : quantumTrace θ (generator (graphPattern g (m + 1)) F (Fin.natAdd (2 * g)
            (Fin.last m))) a.out = quantumTrace θ ι a.out ≫
              (λ_ F.X).inv ≫ η[(graphAlgebra F g m).X] ▷ F.X := by
          refine Eq.trans ?_ (Category.assoc _ _ _).symm
          exact congrArg (_ ≫ F.ι a.out ≫ ·) (factorIncl_last F.one (2 * g + m))
        have hι : invariantOperator (loop (K (Fin.last m)).out) (quantumTrace θ ι a.out) =
            loopAround θ a.out (K (Fin.last m)).out :=
          invariantOperator_quantumTrace θ _ ι a.out (matrixOperator_eq _ _ (hloop _ _))
        rw [hg]
        refine (invariantOperator_inr (ih.one_comp _) _).trans
          ((congrArg (_ ◁ ·) (hι.trans (loopAround_simple (k := k) h.1.2.1 _ _))).trans ?_)
        rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]
        rfl
      | cast j =>
        have hg : quantumTrace θ (generator (graphPattern g (m + 1)) F (Fin.natAdd (2 * g)
            j.castSucc)) a.out = quantumTrace θ (generator (graphPattern g m) F (Fin.natAdd (2 * g)
              j)) a.out ≫ (ρ_ (graphAlgebra F g m).X).inv ≫ (graphAlgebra F g m).X ◁ η[F.X] := by
          refine Eq.trans ?_ ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
          exact congrArg (_ ≫ F.ι a.out ≫ ·)
            (factorIncl_castSucc F.one (2 * g + m) (Fin.natAdd (2 * g) j))
        rw [hg]
        refine (invariantOperator_inl (hl1 _) _).trans ?_
        refine (congrArg (· ▷ (K (Fin.last m)).out)
          (ih.marked j (fun j => K j.castSucc) a)).trans ?_
        rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight]
        rfl

end FurtherTheory.AGS
