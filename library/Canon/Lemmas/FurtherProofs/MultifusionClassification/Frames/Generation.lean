/-
The multiplications of realised algebroids split up to retracts.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Modules

/-!
# The multiplications of realised algebroids

The evaluation of a nonzero object with duals has a left adjoint, and the unit is a retract of the
composite of the two.  So the multiplications of algebroids of frames have sections up to retracts.

## Main results

* `Algebroid.IsRealized.exists_retract`: the identities of a realised algebroid are retracts of
  composites with its multiplications.
-/

universe w u

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs.MultifusionClassification

/-- Retracts do not depend on the names of the ends. -/
theorem nonempty_retract_of_arr {B : Type*} [Bicategory B] {a b a' b' : B} {f g : a ⟶ b}
    {f' g' : a' ⟶ b'} (e : Retract f g) (hf : arr f = arr f') (hg : arr g = arr g') :
    Nonempty (Retract f' g') := by
  cases hf
  cases hg
  exact ⟨e⟩

/-- A left adjoint of a nonzero 1-morphism has a nonzero unit. -/
theorem unit_ne_zero {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k} {y z : B} {f : y ⟶ z}
    {g : z ⟶ y} (A : Bicategory.Adjunction f g) (hg : ¬ IsZero g) : A.unit ≠ 0 := fun h => by
  have ht := A.right_triangle
  simp only [Bicategory.rightZigzag, bicategoricalComp] at ht
  have h₀ : g ◁ A.unit = 0 := by
    rw [h]
    simpa using LocallyLinear.whiskerLeft_smul (k := k) g (0 : k) (0 : 𝟙 y ⟶ f ≫ g)
  rw [h₀, zero_comp] at ht
  refine hg ((IsZero.iff_id_eq_zero _).2 ?_)
  calc 𝟙 g = (ρ_ g).inv ≫ ((ρ_ g).hom ≫ (λ_ g).inv) ≫ (λ_ g).hom := by simp
    _ = 0 := by rw [← ht, zero_comp, comp_zero]

variable {k : Type u} [Field k]

/-- The unit of an object is a retract of a composite with the evaluation of each frame. -/
theorem Frame.exists_retract {n : ℕ} {W : BimoduleContext k n} {a i : Fin (n + 1)}
    (y : Frame (gray W) a i) : ∃ (ev : (gray W).tensor y.obj y.dual ⟶ (gray W).unit a)
      (s : (gray W).unit a ⟶ (gray W).tensor y.obj y.dual), arr ev = y.ev ∧
        Nonempty (Retract (𝟙 ((gray W).unit a)) (s ≫ ev)) := by
  obtain ⟨ev, coev, h, -, ⟨e⟩⟩ := y.isEvaluation
  obtain ⟨-, s, ⟨A⟩⟩ := W.isInvertible.hasAdjoints ev
  have := W.isInvertible.isFusion a
  have hη : A.unit ≠ 0 := unit_ne_zero A fun h₀ => y.2.2 <| by
    have := (((gray W).right y.obj).linear ((gray W).tensor y.obj y.dual) ((gray W).unit a)).1
    exact IsZero.of_iso (LinearTwoCat.isZero_comp_left _ (LinearTwoCat.isZero_comp_left _
      (LinearTwoCat.isZero_comp_left _ (LinearTwoCat.isZero_comp_right _
        (Functor.map_isZero _ h₀))))) e.symm
  obtain ⟨r, hr⟩ := ShortProofs.FusionTwo.exists_retraction_of_unit (k := k)
    (C := (gray W).EndUnit a) A.unit hη
  exact ⟨ev, s, h, ⟨⟨A.unit, r, hr⟩⟩⟩

namespace Algebroid

variable {G : Type u} {z : BimoduleContext k 0} {A : Algebroid (gray z) G}

/-- **The identities of a realised algebroid are retracts of composites with its
multiplications.** -/
theorem IsRealized.exists_retract (h : IsRealized z A) (g l m : G) :
    ∃ t : A.obj g m ⟶ (gray z).tensor (A.obj g l) (A.obj l m),
      Nonempty (Retract (𝟙 (A.obj g m)) (t ≫ A.mulHom g l m)) := by
  induction h with
  | ofFrames W y =>
    obtain ⟨ev, s, hev, ⟨e⟩⟩ := (y l).exists_retract
    refine ⟨castArr (((gray W).left (y g).dual).map _ _ |>.obj
        (((gray W).right (y m).obj).map _ _ |>.obj s))
        (congrArg ((gray W).tensor _) ((gray W).unit_tensor _)) ?_,
      nonempty_retract_of_arr (e.map (((gray W).right (y m).obj).map _ _ ⋙
        ((gray W).left (y g).dual).map _ _)) ?_ ?_⟩
    · exact (congrArg ((gray W).tensor _) ((gray W).tensor_assoc _ _ _)).trans
        ((gray W).tensor_assoc _ _ _).symm
    · exact (congrArg arr ((congrArg _ (((gray W).right (y m).obj).map_id _)).trans
        (((gray W).left (y g).dual).map_id _))).trans
          (congrArg (fun x => arr (𝟙 ((gray W).tensor _ x))) ((gray W).unit_tensor _))
    · refine (congrArg arr ((congrArg _ (((gray W).right (y m).obj).map_comp _ _)).trans
        (((gray W).left (y g).dual).map_comp _ _))).trans ((arr_comp_eq _ _).trans
          ((congrArg₂ hcomp (arr_castArr _ _ _).symm ?_).trans (arr_comp_eq _ _).symm))
      exact (congrArg (fun e => leftArr (gray W) (y g).dual (rightArr (gray W) (y m).obj e))
        hev).trans (arr_castArr _ _ _).symm
  | map θ _ ih =>
    obtain ⟨t, ⟨e⟩⟩ := ih
    refine ⟨castArr ((θ.1.functor.fn 0 0).map _ _ |>.obj t) rfl (θ.1.functor.obj_tensor _ _),
      nonempty_retract_of_arr (e.map ((θ.1.functor.fn 0 0).map _ _))
        (congrArg arr ((θ.1.functor.fn 0 0).map_id _)) ?_⟩
    refine (congrArg arr ((θ.1.functor.fn 0 0).map_comp _ _)).trans ((arr_comp_eq _ _).trans
      ((congrArg₂ hcomp (arr_castArr _ _ _).symm ?_).trans (arr_comp_eq _ _).symm))
    exact (congrArg (mapArr (θ.1.functor.fn 0 0)) (arr_castArr _ _ _)).trans
      (arr_castArr _ _ _).symm
  | @of_map z z' θ _ A _ ih =>
    obtain ⟨t, ⟨e⟩⟩ := ih
    let F := θ.1.functor.fn 0 0
    have (x y : (gray z).hom 0 0) : (F.map x y).IsEquivalence := θ.2.isEquivalence 0 0 x y
    let t' : θ.1.functor.obj 0 0 (A.obj g m) ⟶
        θ.1.functor.obj 0 0 ((gray z).tensor (A.obj g l) (A.obj l m)) :=
      castArr t rfl (θ.1.functor.obj_tensor _ _).symm
    have h : arr (t ≫ (A.map θ.1.functor).mulHom g l m) =
        arr (t' ≫ (F.map _ _).obj (A.mulHom g l m)) :=
      (arr_comp_eq _ _).trans ((congrArg₂ hcomp (arr_castArr _ _ _).symm ((arr_castArr _ _ _).trans
        (congrArg (mapArr F) (arr_castArr _ _ _).symm))).trans (arr_comp_eq _ _).symm)
    obtain ⟨e'⟩ := nonempty_retract_of_arr (f' := (F.map (A.obj g m) (A.obj g m)).obj (𝟙 _)) e
      (congrArg arr (F.map_id _).symm) h
    obtain ⟨i, r, h'⟩ := e'.trans (.ofIso ((whiskerRightIso ((F.map _ _).objObjPreimageIso t').symm
      _).trans (eqToIso (F.map_comp _ _).symm)))
    exact ⟨(F.map _ _).objPreimage t', ⟨⟨(F.map _ _).preimage i, (F.map _ _).preimage r,
      (F.map _ _).map_injective (by simpa using h')⟩⟩⟩

end Algebroid

end FurtherProofs.MultifusionClassification
