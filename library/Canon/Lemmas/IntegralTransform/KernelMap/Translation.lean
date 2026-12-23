import Canon.Lemmas.IntegralTransform.KernelMap.Scalar

/-!
# Transforms turn translation in families into multiplication

Let `k` be a kernel on `X ⊗ Z`, multiplicative along `m : X ⊗ X ⟶ X`, and let `g : W ⟶ X` be a
family of points of `X`. Pushing forward along `(w, x) ↦ (w, g w · x)` becomes, after the
transform in the second variable, multiplication by the restriction of `k` along `g`. With `W` a
power of a curve, `X` a Picard stack, `g` a weighted Abel–Jacobi map and `k` a Poincaré bundle,
this is the compatibility of the Fourier transform with Hecke functors.

* `IntegralTransform.PushPull.whiskerLeft_kernelMap_box`: a transform with a parameter.
* `IntegralTransform.PushPull.translate_kernelMap`: translation becomes multiplication.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace IntegralTransform

variable {S : Type u₁} [Category.{v₁} S] [CartesianMonoidalCategory S]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]

namespace PushPull

/-- A transform with a parameter is the transform of the pulled back kernel. -/
theorem whiskerLeft_kernelMap_box {F : Sᵒᵖ ⥤ C} [F.Monoidal] (P : PushPull F) (W : S) {X Z : S}
    (k : 𝟙_ C ⟶ F.obj (op (X ⊗ Z))) :
    F.obj (op W) ◁ P.kernelMap X Z k ≫ (box F W Z).hom =
      (box F W X).hom ≫ F.map (W ◁ fst X Z).op ≫ mulBy (k ≫ F.map (snd W (X ⊗ Z)).op) ≫
        P.push (W ◁ snd X Z) := by
  simp only [kernelMap_eq_mulBy, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [P.push_box_left, whiskerLeft_mulBy_box_assoc, pull_box_left_assoc]

variable [BraidedCategory S] [BraidedCategory C] {F : Sᵒᵖ ⥤ C} [F.Braided] (P : PushPull F)

/-- Translation by a family of points becomes, after the transform in the second variable,
multiplication by the restriction of the kernel to the family. -/
theorem translate_kernelMap {W X Z : S} {m : X ⊗ X ⟶ X} {k : 𝟙_ C ⟶ F.obj (op (X ⊗ Z))}
    (hk : IsMultiplicativeKernel m k) (g : W ⟶ X) :
    (box F W X).hom ≫ P.push (lift (fst W X) (g ▷ X ≫ m)) ≫ (box F W X).inv ≫
        F.obj (op W) ◁ P.kernelMap X Z k ≫ (box F W Z).hom =
      F.obj (op W) ◁ P.kernelMap X Z k ≫ (box F W Z).hom ≫
        mulBy (k ≫ F.map (g ▷ Z).op) := by
  let σ : W ⊗ X ⟶ W ⊗ X := lift (fst W X) (g ▷ X ≫ m)
  let σ' : W ⊗ (X ⊗ Z) ⟶ W ⊗ (X ⊗ Z) :=
    lift (fst W (X ⊗ Z)) (lift (W ◁ fst X Z ≫ g ▷ X ≫ m) (snd W (X ⊗ Z) ≫ snd X Z))
  have hp : IsPullback (W ◁ fst X Z) σ' σ (W ◁ fst X Z) := by
    refine ⟨⟨by ext <;> simp [σ, σ']⟩, ⟨PullbackCone.IsLimit.mk _ (fun s =>
      lift (s.fst ≫ fst W X) (lift (s.fst ≫ snd W X) (s.snd ≫ snd W (X ⊗ Z) ≫ snd X Z))) ?_ ?_ ?_⟩⟩
    · intro s; ext <;> simp
    · intro s
      have h₁ := congrArg (fun t => t ≫ fst W X) s.condition
      have h₂ := congrArg (fun t => t ≫ snd W X) s.condition
      simp [σ] at h₁ h₂
      apply CartesianMonoidalCategory.hom_ext
      · simp [σ', h₁]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [σ', Category.assoc, lift_snd_assoc, lift_fst]
        rw [← h₂]
        simp only [← Category.assoc]
        congr 2
        ext <;> simp
      · simp [σ']
    · intro t n hn hn'
      ext <;> simp [← hn, ← hn', σ']
  have hpush : P.push σ' ≫ P.push (W ◁ snd X Z) = P.push (W ◁ snd X Z) := by
    rw [← P.push_comp]
    congr 1
    ext <;> simp [σ']
  have hkernel : k ≫ F.map (snd W (X ⊗ Z)).op ≫ F.map σ'.op =
      mulObj (k ≫ F.map ((W ◁ snd X Z) ≫ g ▷ Z).op) (k ≫ F.map (snd W (X ⊗ Z)).op) := by
    let u : W ⊗ (X ⊗ Z) ⟶ (X ⊗ X) ⊗ Z :=
      lift (W ◁ fst X Z ≫ g ▷ X) (snd W (X ⊗ Z) ≫ snd X Z)
    have hu : σ' ≫ snd W (X ⊗ Z) = u ≫ m ▷ Z := by ext <;> simp [σ', u]
    rw [← F.map_comp, ← op_comp, hu, op_comp, F.map_comp, reassoc_of% hk, ← F.map_comp,
      ← op_comp, kernelBox_pull]
    congr 4 <;> ext <;> simp [u]
  simp only [P.whiskerLeft_kernelMap_box, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (F.obj (op W) ◁ P.kernelMap X Z k), P.whiskerLeft_kernelMap_box]
  simp only [Category.assoc, cancel_epi]
  rw [show P.push (lift (fst W X) (g ▷ X ≫ m)) = P.push σ from rfl,
    reassoc_of% P.baseChange hp, P.push_mulBy_assoc, hpush, Category.assoc, hkernel,
    ← mulBy_mulBy_assoc, P.push_mulBy, ← reassoc_of% mulBy_comm]
  simp only [Category.assoc, ← F.map_comp, ← op_comp]

end PushPull

end IntegralTransform
