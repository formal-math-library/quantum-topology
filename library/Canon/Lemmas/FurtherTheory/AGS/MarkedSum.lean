import Canon.Lemmas.FurtherTheory.AGS.CoendCoproduct
import Canon.Lemmas.FurtherTheory.AGS.MarkedInclusion

/-!
# One marked point more

The graph algebra with one more marked point is the braided tensor product with the coend, and the
monodromy of the loop around the cilium is multiplied by the matrix of the new point.

## Main results

* `FurtherTheory.AGS.graphAlgebra_succ`: the graph algebra.
* `FurtherTheory.AGS.isBoundaryMonodromy_unique`, `FurtherTheory.AGS.exists_isBoundaryMonodromy`:
  the loop around the cilium has exactly one monodromy.
* `FurtherTheory.AGS.isBoundaryMonodromy_succ`: it with one more marked point.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory MonObj GluingPattern
open _root_.AGS

namespace FurtherTheory.AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {κ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C} [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- With one more marked point the graph algebra is the braided tensor product with the coend. -/
theorem graphAlgebra_succ (g m : ℕ) :
    letI := coendMonObj F
    μ[(graphAlgebra F g (m + 1)).X] = μ[(graphAlgebra F g m).X ⊗ F.X] ∧
      η[(graphAlgebra F g (m + 1)).X] = η[(graphAlgebra F g m).X ⊗ F.X] := by
  refine ⟨?_, rfl⟩
  let c : ∀ m, ℕ → ℕ → (F.X ⊗ F.X ⟶ F.X ⊗ F.X) := fun m =>
    (graphPattern g m).crossing F.linkedCrossing F.nestedCrossing
  have h₁ : passAcross (c (m + 1)) (2 * g + m) (2 * g + m) = (β_ F.X _).hom :=
    passAcross_braiding fun i hi => (crossing_graphPattern _ _ hi (by omega)).trans
      (if_neg (by omega))
  have h₂ : tensorPowMul (fun _ => F.mul) (c (m + 1)) (2 * g + m) =
      tensorPowMul (fun _ => F.mul) (c m) (2 * g + m) :=
    tensorPowMul_congr fun i j hij hj => (crossing_graphPattern _ _ hij (by omega)).trans
      (crossing_graphPattern _ _ hij hj).symm
  have key : ∀ {T : C} (p : T ⊗ T ⟶ T),
      passingMul p F.mul (β_ F.X T).hom = tensorμ T F.X T F.X ≫ (p ⊗ₘ F.mul) := fun {T} p => by
    simp only [passingMul, tensorμ, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine Eq.trans ?_ (key _)
  show passingMul (tensorPowMul (fun _ => F.mul) (c (m + 1)) (2 * g + m)) F.mul
    (passAcross (c (m + 1)) (2 * g + m) (2 * g + m)) = _
  rw [h₁, h₂]
  rfl

variable [RightRigidCategory C]

/-- The monodromy of the loop around the cilium is unique. -/
theorem isBoundaryMonodromy_unique {g m : ℕ} {M N : Monodromy (graphAlgebra F g m).X}
    (hM : IsBoundaryMonodromy κ F g m M) (hN : IsBoundaryMonodromy κ F g m N) : M = N := by
  obtain ⟨-, B, A, hB, hA, rfl⟩ := hM
  obtain ⟨-, B', A', hB', hA', rfl⟩ := hN
  obtain rfl : B = B' := funext fun i => Units.ext ((hB i).trans (hB' i).symm)
  obtain rfl : A = A' := funext fun i => Units.ext ((hA i).trans (hA' i).symm)
  rfl

/-- The loop around the cilium has a monodromy: the matrices of the loops are invertible. -/
theorem exists_isBoundaryMonodromy {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    (hκ : κ ≪≫ κ = θ.symm) (F : CoendAlgebra C) (g m : ℕ) : ∃ M, IsBoundaryMonodromy κ F g m M := by
  let u := fun i : Fin (2 * g + m) => (isUnit_loopMonodromy κ (graphPattern g m) F i).unit
  exact ⟨_, by rwa [hκ, Iso.symm_symm_eq], fun i => u (Fin.castAdd m ⟨2 * i, by omega⟩),
    fun i => u (Fin.castAdd m ⟨2 * i + 1, by omega⟩), fun _ => rfl, fun _ => rfl, rfl⟩

/-- With one more marked point the loop around the cilium is the product of the old one and the
coend's matrix of the new point. -/
theorem isBoundaryMonodromy_succ {g m : ℕ} {M : Monodromy (graphAlgebra F g m).X}
    (hM : IsBoundaryMonodromy κ F g m M) :
    IsBoundaryMonodromy κ F g (m + 1) fun V => (matrixComonoid V).comul ≫ (M V ⊗ₘ F.ι V) := by
  let _ := coendMonObj F
  obtain ⟨hμ, hη⟩ := graphAlgebra_succ (F := F) g m
  let T := (graphAlgebra F g m).X
  let j : T ⟶ (graphAlgebra F g (m + 1)).X := (ρ_ T).inv ≫ T ◁ F.one
  have hj : IsMonHom j := by
    have h := isMonHom_inl T F.X
    exact ⟨h.one_hom.trans hη.symm, h.mul_hom.trans (congrArg (_ ≫ ·) hμ.symm)⟩
  have hincl : ∀ i : Fin (2 * g + m), factorIncl F.one (2 * g + m + 1) i.castSucc =
      factorIncl F.one (2 * g + m) i ≫ j := factorIncl_castSucc F.one _
  have hpush : ∀ i : Fin (2 * g + m), pushHom j (loopMonodromy κ (graphPattern g m) F i) =
      loopMonodromy κ (graphPattern g (m + 1)) F i.castSucc := fun i => by
    rw [loopMonodromy_eq_scale hM.1, loopMonodromy_eq_scale hM.1]
    exact funext fun V => (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (F.ι V ≫ ·) (hincl i).symm)))
  let G : Monodromy (graphAlgebra F g (m + 1)).X :=
    generator (graphPattern g (m + 1)) F (Fin.last (2 * g + m))
  have hmul : ∀ N : Monodromy T,
      (fun V => (matrixComonoid V).comul ≫ (N V ⊗ₘ F.ι V)) = pushHom j N * G := fun N =>
    funext fun V => by
      have key : ∀ {X Y Z A B : C} (d : X ⟶ Y ⊗ Z) (f : Y ⟶ A) (g : Z ⟶ B) (p : A ⟶ A ⊗ B)
          (q : B ⟶ A ⊗ B) (x : (A ⊗ B) ⊗ (A ⊗ B) ⟶ A ⊗ B), (p ⊗ₘ q) ≫ x = 𝟙 _ →
          d ≫ (f ⊗ₘ g) = d ≫ (f ≫ p) ▷ Z ≫ (A ⊗ B) ◁ (g ≫ q) ≫ x := by
        intro X Y Z A B d f g p q x h
        rw [← MonoidalCategory.tensorHom_def_assoc, ← tensorHom_comp_tensorHom, Category.assoc, h,
          Category.comp_id]
      have hlast : factorIncl F.one (2 * g + m + 1) (Fin.last _) =
          (λ_ F.X).inv ≫ η[T] ▷ F.X := factorIncl_last F.one _
      exact key _ _ _ j _ _ ((congrArg₂ (fun q x => (j ⊗ₘ q) ≫ x) hlast hμ).trans
        (inl_inr_mul T F.X))
  obtain ⟨hκ, B, A, hB, hA, rfl⟩ := hM
  refine ⟨hκ, fun i => Units.map (pushHom j) (B i), fun i => Units.map (pushHom j) (A i),
    fun i => (congrArg (pushHom j) (hB i)).trans (hpush _),
    fun i => (congrArg (pushHom j) (hA i)).trans (hpush _), (hmul _).trans ?_⟩
  have hsc : ∀ (p : ℤ) (N : Monodromy T),
      pushHom j (Monodromy.scale κ p N) = Monodromy.scale κ p (pushHom j N) := fun p N =>
    funext fun V => Category.assoc _ _ _
  have hG : ∀ (p : ℤ) (N : Monodromy (graphAlgebra F g (m + 1)).X),
      Monodromy.scale κ p N * G = Monodromy.scale κ (p + 1) (N * Monodromy.scale κ (-1) G) :=
    fun p N => by
      rw [← Monodromy.mul_scale_one κ p N, _root_.mul_assoc,
        (commute_scale_one_generator F κ p _ _).eq, Monodromy.mul_scale_one,
        ← Monodromy.mul_scale_one κ (p + 1) (N * _), _root_.mul_assoc, Monodromy.mul_scale_one,
        Monodromy.scale_scale, add_neg_cancel_right]
  rw [hsc, hG, map_mul, List.finRange_succ_last, List.map_append, List.prod_append,
    _root_.mul_assoc, show (4 * g + m : ℤ) - 1 + 1 = 4 * g + (m + 1 : ℕ) - 1 by push_cast; ring]
  refine congrArg (Monodromy.scale κ _) (congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_))
  · refine (congrArg Units.val (map_list_prod (Units.map (pushHom j)) _)).trans ?_
    simp only [List.map_map, Function.comp_def, map_mul, map_inv]
  · rw [map_list_prod, List.map_map, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => hpush _)
  · rw [List.map_singleton, List.prod_singleton, loopMonodromy_eq_scale hκ]
    rfl

end FurtherTheory.AGS
