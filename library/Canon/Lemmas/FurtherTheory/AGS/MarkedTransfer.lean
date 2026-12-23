import Canon.FurtherTheory.AGS.CurveMonodromy
import Canon.Lemmas.DefectTQFT.AGS.SeparatingTwist
import Canon.Lemmas.FurtherTheory.AGS.LoopAlgebraAction
import Canon.Lemmas.FurtherTheory.AGS.MarkedInclusion

/-!
# Automorphisms that extend to the handles

The loop algebra of a surface with marked points lies in that of the surface with a handle for
each marked point.  When an automorphism of the free group on the loops extends to the loops of the
handles and the extension acts on the larger algebra, it acts on the smaller one.

## Main results

* `FurtherTheory.AGS.comp_inclusion`: the inclusion keeps the monodromies.
* `FurtherTheory.AGS.exists_monodromyEndomorphism_of_extension`: the restricted action.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory MonObj GluingPattern
open _root_.AGS
open DefectTQFT.AGS (letterSource letterTarget turnWeight turnSum)

namespace FurtherTheory.AGS

/-- Different loops stay different. -/
theorem handleIndex_injective (g m : ℕ) : Function.Injective (handleIndex g m) := fun i j h => by
  have := congrArg Fin.val h
  simp only [handleIndex] at this
  exact Fin.ext (by split_ifs at this <;> omega)

/-- The half-edges of the loops keep their order. -/
theorem letterSource_handleIndex (g m : ℕ) (x y : Fin (2 * g + m) × Bool) :
    letterSource (graphPattern (g + m) 0) (Prod.map (handleIndex g m) id x) <
        letterSource (graphPattern (g + m) 0) (Prod.map (handleIndex g m) id y) ↔
      letterSource (graphPattern g m) x < letterSource (graphPattern g m) y := by
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  have hi := foot_graphPattern g m i
  have hj := foot_graphPattern g m j
  have hi' := foot_graphPattern (g + m) 0 (handleIndex g m i)
  have hj' := foot_graphPattern (g + m) 0 (handleIndex g m j)
  have := i.isLt
  have := j.isLt
  simp only [handleIndex] at hi' hj'
  cases a <;> cases b <;>
    simp only [letterSource, Prod.map, id, Fin.lt_def, handleIndex, if_true, if_false,
      Bool.false_eq_true, hi, hj, hi', hj'] <;> split_ifs <;> omega

/-- The weights of a word are those of the word in the handles. -/
theorem turnSum_handleIndex (g m : ℕ) (w : FreeGroup (Fin (2 * g + m))) :
    turnSum (graphPattern (g + m) 0) (FreeGroup.map (handleIndex g m) w).toWord =
      turnSum (graphPattern g m) w.toWord := by
  have h : ∀ x y, turnWeight (graphPattern (g + m) 0) (Prod.map (handleIndex g m) id x)
      (Prod.map (handleIndex g m) id y) = turnWeight (graphPattern g m) x y := fun x y =>
    if_congr (letterSource_handleIndex g m (x.1, !x.2) y) rfl rfl
  rw [DefectTQFT.toWord_map_of_injective (handleIndex_injective g m), turnSum, turnSum,
    ← List.map_tail, List.zipWith_map]
  simp only [h]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] {F : CoendAlgebra C} {g m : ℕ}

/-- The inclusion carries the monodromies of the loops to those of the handles. -/
theorem comp_inclusion {κ : 𝟭 C ≅ 𝟭 C} {a : graphAlgebra F g m ⟶ graphAlgebra F (g + m)}
    (ha : ∀ i V, generator (graphPattern g m) F i V ≫ a.hom =
      generator (graphPattern (g + m) 0) F (handleIndex g m i) V) (w : FreeGroup (Fin (2 * g + m)))
    {M : Monodromy (graphAlgebra F g m).X} (hM : IsPathMonodromy κ (graphPattern g m) F w M)
    {N : Monodromy (graphAlgebra F (g + m)).X}
    (hN : IsPathMonodromy κ (graphPattern (g + m) 0) F (FreeGroup.map (handleIndex g m) w) N)
    (V : C) : M V ≫ a.hom = N V := by
  have hu : (Units.map (pushHom a.hom)).comp (FreeGroup.lift (loopUnit κ (graphPattern g m) F)) =
      (FreeGroup.lift (loopUnit κ (graphPattern (g + m) 0) F)).comp
        (FreeGroup.map (handleIndex g m)) := FreeGroup.ext_hom _ _ fun i => Units.ext <| by
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.map.of]
    funext V
    show loopMonodromy κ (graphPattern g m) F i V ≫ a.hom =
      loopMonodromy κ (graphPattern (g + m) 0) F (handleIndex g m i) V
    rw [loopMonodromy_apply hM.1, loopMonodromy_apply hM.1]
    exact (Category.assoc _ _ _).trans (congrArg ((Vᘁ : C) ◁ κ.inv.app V ≫ ·) (ha i V))
  have h := congrArg Units.val (DFunLike.congr_fun hu w)
  rw [hM.2, hN.2, turnSum_handleIndex, scale_comp]
  exact congrFun (congrArg (Monodromy.scale κ _) h) V

/-- **An automorphism of the loops with marked points that extends to the handles acts on the loop
algebra when the extension does.** -/
theorem exists_monodromyEndomorphism_of_extension {θ : 𝟭 C ≅ 𝟭 C}
    {ρ : FreeGroup (Fin (2 * g + m)) →* FreeGroup (Fin (2 * g + m))}
    {σ : FreeGroup (Fin (2 * (g + m))) →* FreeGroup (Fin (2 * (g + m)))}
    (h : ∀ w, σ (FreeGroup.map (handleIndex g m) w) = FreeGroup.map (handleIndex g m) (ρ w))
    {Φ : graphAlgebra F (g + m) ⟶ graphAlgebra F (g + m)}
    (hΦ : IsMonodromyEndomorphism θ (graphPattern (g + m) 0) F σ Φ) :
    ∃ φ, IsMonodromyEndomorphism θ (graphPattern g m) F ρ φ := by
  obtain ⟨κ, hκ, M, hM, hσ⟩ := hΦ
  obtain ⟨a, r, har, ha⟩ := exists_graphAlgebra_inclusion F g m
  let N : FreeGroup (Fin (2 * g + m)) → Monodromy (graphAlgebra F g m).X := fun w =>
    Monodromy.scale κ (turnSum (graphPattern g m) w.toWord)
      (FreeGroup.lift (loopUnit κ (graphPattern g m) F) w).1
  have hN : ∀ w, IsPathMonodromy κ (graphPattern g m) F w (N w) := fun w => ⟨(hM 1).1, rfl⟩
  have hNM : ∀ w V, N w V ≫ a.hom = M (FreeGroup.map (handleIndex g m) w) V := fun w V =>
    comp_inclusion ha w (hN w) (hM _) V
  -- the endomorphism of the handles maps the subalgebra to itself
  have hf : ∀ w V, N w V ≫ a.hom ≫ Φ.hom = N (ρ w) V ≫ a.hom := fun w V =>
    (Category.assoc (N w V) a.hom Φ.hom).symm.trans <| (congrArg (· ≫ Φ.hom) (hNM w V)).trans <|
      (hσ _ V).trans <| (congrArg (fun x => M x V) (h w)).trans (hNM (ρ w) V).symm
  have hfix : ∀ {X : C} (x : X ⟶ (graphAlgebra F g m).X), (x ≫ a.hom) ≫ r ≫ a.hom = x ≫ a.hom :=
    fun x => by rw [Category.assoc, reassoc_of% har]
  have hfa : (a.hom ≫ Φ.hom) ≫ r ≫ a.hom = a.hom ≫ Φ.hom := by
    refine tensorPow_hom_induction F.one_mul F.mul_one F.mul_assoc
      ((graphPattern g m).crossing F.linkedCrossing F.nestedCrossing)
      (fun Z => {x : Z ⟶ (graphAlgebra F (g + m)).X | x ≫ r ≫ a.hom = x}) ?_ ?_ (2 * g + m)
      (fun i j hij hj => isPassing_crossing F (graphPattern g m) (i := ⟨i, by omega⟩)
        (j := ⟨j, hj⟩) (by simp [Fin.ext_iff, hij.ne]))
      (fun i j l hij hjl hl => isBraided_crossing F (graphPattern g m) (i := ⟨i, by omega⟩)
        (j := ⟨j, by omega⟩) (l := ⟨l, hl⟩) (by simp [Fin.ext_iff, hij.ne])
        (by simp [Fin.ext_iff, (hij.trans hjl).ne]) (by simp [Fin.ext_iff, hjl.ne]))
      (a.hom ≫ Φ.hom) (IsMonHom.one_hom (a.hom ≫ Φ.hom)) (IsMonHom.mul_hom (a.hom ≫ Φ.hom))
      fun i => coend_hom_ext F fun V => ?_
    · show η[_] ≫ r ≫ a.hom = η[_]
      rw [← IsMonHom.one_hom a.hom, hfix]
    · intro Y Z y hy z hz
      have e : (y ⊗ₘ z) ≫ μ[(graphAlgebra F (g + m)).X] =
          ((y ≫ r ⊗ₘ z ≫ r) ≫ μ[(graphAlgebra F g m).X]) ≫ a.hom := by
        rw [Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc, Category.assoc,
          Category.assoc, hy, hz]
      show ((y ⊗ₘ z) ≫ μ[_]) ≫ r ≫ a.hom = (y ⊗ₘ z) ≫ μ[_]
      rw [e, hfix]
    · have h1 : N (.of i) = loopMonodromy κ (graphPattern g m) F i := by
        show Monodromy.scale κ (turnSum (graphPattern g m) (FreeGroup.of i).toWord) _ = _
        rw [FreeGroup.lift_apply_of, FreeGroup.toWord_of]
        exact Monodromy.scale_zero κ _
      have hι : F.ι V ≫ factorIncl F.one (2 * g + m) i =
          (Vᘁ : C) ◁ κ.hom.app V ≫ N (.of i) V := by
        rw [h1, loopMonodromy_apply (hM 1).1]
        exact ((whiskerLeftIso (Vᘁ : C) (κ.app V)).hom_inv_id_assoc _).symm
      have e : F.ι V ≫ factorIncl F.one (2 * g + m) i ≫ a.hom ≫ Φ.hom =
          ((Vᘁ : C) ◁ κ.hom.app V ≫ N (ρ (.of i)) V) ≫ a.hom := by
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.hom ≫ Φ.hom) hι).trans ?_)
        exact (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (hf (.of i) V)).trans (Category.assoc _ _ _).symm)
      show F.ι V ≫ (factorIncl F.one (2 * g + m) i ≫ a.hom ≫ Φ.hom) ≫ r ≫ a.hom = _
      rw [← Category.assoc, e, hfix]
  have : Mono a.hom := mono_of_mono_fac har
  have : IsMonHom ((a.hom ≫ Φ.hom) ≫ r) := by
    refine ⟨(cancel_mono a.hom).1 ?_, (cancel_mono a.hom).1 ?_⟩
    · rw [Category.assoc, Category.assoc, hfa, IsMonHom.one_hom, IsMonHom.one_hom]
    · rw [Category.assoc, Category.assoc, hfa, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
        tensorHom_comp_tensorHom_assoc, Category.assoc, hfa]
  refine ⟨⟨(a.hom ≫ Φ.hom) ≫ r⟩, κ, hκ, N, hN, fun w V => ?_⟩
  refine (Category.assoc (N w V) (a.hom ≫ Φ.hom) r).symm.trans
    ((congrArg (· ≫ r) (hf w V)).trans ?_)
  exact (Category.assoc (N (ρ w) V) a.hom r).trans
    ((congrArg (N (ρ w) V ≫ ·) har).trans (Category.comp_id (N (ρ w) V)))

end FurtherTheory.AGS
