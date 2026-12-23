import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Calculus of pull–push functors in a bicategory

A correspondence `A ← H → B` with a kernel acts by pulling back to `H`, applying the endomorphism
“tensor with the kernel” and then applying the left adjoint of pullback from `B`. In a bicategory
we write such an action as `h ≫ t ≫ l`. Hecke functors are of this form, with parameters in the
kernel absorbed into the bicategory.

We construct the three invertible 2-cells that these functors satisfy as soon as the mates of the
commuting squares of pullbacks are invertible (base change and the projection formula):

* `pullPushCompIso`: two actions compose to the action of the convolved kernel;
* `pullPushRestrictIso`: an action commutes with restriction of the base;
* `pullPushUnitIso`: a kernel pushed forward from a section acts by pullback.
-/

universe w v u

noncomputable section

namespace CategoryTheory.Bicategory

variable {K : Type u} [Bicategory.{w, v} K]

/-- The 2-cell that moves a left adjoint past a square: the mate of an invertible 2-cell between
composites of right adjoints and vertical maps, when it is invertible. -/
def mateIso {c d e f : K} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
    {r₂ : f ⟶ e} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (β : r₁ ≫ g ≅ h ≫ r₂)
    [IsIso ((mateEquiv adj₁ adj₂).symm β.hom)] : g ≫ l₂ ≅ l₁ ≫ h :=
  asIso ((mateEquiv adj₁ adj₂).symm β.hom)

variable {A B C H₁ H₂ H M : K}

/-- Composition of two pull–push functors. The first goes through `H₁`, the second through `H₂`;
`M` is the correspondence of pairs and `H` the correspondence of composites. The hypotheses are
base change for the square over `B`, the projection formula for `M → H₂`, compatibility of
tensoring with pullback along `M → H₁`, the two comparisons of composite maps, and the expression
`τ` of the kernel on `H` as the convolution of the two kernels. -/
def pullPushCompIso {h₁ : A ⟶ H₁} {h₁' : B ⟶ H₁} {l₁ : H₁ ⟶ B} {t₁ : H₁ ⟶ H₁}
    {h₂ : B ⟶ H₂} {h₂' : C ⟶ H₂} {l₂ : H₂ ⟶ C} {t₂ : H₂ ⟶ H₂}
    {h : A ⟶ H} {h' : C ⟶ H} {l : H ⟶ C} {t : H ⟶ H}
    {p₁ : H₁ ⟶ M} {p₂ : H₂ ⟶ M} {lp : M ⟶ H₂} {q : H ⟶ M} {lq : M ⟶ H} {s₁ s₂ : M ⟶ M}
    (adj₁ : l₁ ⊣ h₁') (adj₂ : l₂ ⊣ h₂') (adj : l ⊣ h') (adjp : lp ⊣ p₂) (adjq : lq ⊣ q)
    (baseChange : h₁' ≫ p₁ ≅ h₂ ≫ p₂) [IsIso ((mateEquiv adj₁ adjp).symm baseChange.hom)]
    (projection : p₂ ≫ s₂ ≅ t₂ ≫ p₂) [IsIso ((mateEquiv adjp adjp).symm projection.hom)]
    (pullTensor : t₁ ≫ p₁ ≅ p₁ ≫ s₁) (source : h₁ ≫ p₁ ≅ h ≫ q)
    (target : h₂' ≫ p₂ ≅ h' ≫ q) (τ : q ≫ (s₁ ≫ s₂) ≫ lq ≅ t) :
    (h₁ ≫ t₁ ≫ l₁) ≫ h₂ ≫ t₂ ≫ l₂ ≅ h ≫ t ≫ l :=
  let bc : p₁ ≫ lp ≅ l₁ ≫ h₂ := mateIso adj₁ adjp baseChange
  let pf : s₂ ≫ lp ≅ lp ≫ t₂ := mateIso adjp adjp projection
  let push : lp ≫ l₂ ≅ lq ≫ l :=
    ((conjugateIsoEquiv (adjp.comp adj₂) (adjq.comp adj)).symm target).symm
  calc (h₁ ≫ t₁ ≫ l₁) ≫ h₂ ≫ t₂ ≫ l₂
      _ ≅ h₁ ≫ t₁ ≫ (l₁ ≫ h₂) ≫ t₂ ≫ l₂ :=
        α_ _ _ _ ≪≫ whiskerLeftIso h₁ (α_ _ _ _ ≪≫ whiskerLeftIso t₁ (α_ _ _ _).symm)
      _ ≅ h₁ ≫ (t₁ ≫ p₁) ≫ lp ≫ t₂ ≫ l₂ :=
        whiskerLeftIso h₁ (whiskerLeftIso t₁ (whiskerRightIso bc.symm _ ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm)
      _ ≅ h₁ ≫ (p₁ ≫ s₁) ≫ (lp ≫ t₂) ≫ l₂ :=
        whiskerLeftIso h₁ (whiskerRightIso pullTensor _ ≪≫
          whiskerLeftIso _ (α_ _ _ _).symm)
      _ ≅ h₁ ≫ (p₁ ≫ s₁) ≫ s₂ ≫ lp ≫ l₂ :=
        whiskerLeftIso h₁ (whiskerLeftIso _ (whiskerRightIso pf.symm _ ≪≫ α_ _ _ _))
      _ ≅ (h₁ ≫ p₁) ≫ (s₁ ≫ s₂) ≫ lq ≫ l :=
        whiskerLeftIso h₁ (α_ _ _ _ ≪≫
          whiskerLeftIso p₁ ((α_ _ _ _).symm ≪≫ whiskerLeftIso _ push)) ≪≫ (α_ _ _ _).symm
      _ ≅ h ≫ (q ≫ (s₁ ≫ s₂) ≫ lq) ≫ l :=
        whiskerRightIso source _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso h
          (whiskerLeftIso q (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm)
      _ ≅ h ≫ t ≫ l := whiskerLeftIso h (whiskerRightIso τ l)

/-- Changing the identification `τ` of the kernel by an automorphism `e` changes the composition
2-cell by the action of `e`. In particular two identifications that agree give the same
composition. -/
theorem pullPushCompIso_trans {h₁ : A ⟶ H₁} {h₁' : B ⟶ H₁} {l₁ : H₁ ⟶ B} {t₁ : H₁ ⟶ H₁}
    {h₂ : B ⟶ H₂} {h₂' : C ⟶ H₂} {l₂ : H₂ ⟶ C} {t₂ : H₂ ⟶ H₂}
    {h : A ⟶ H} {h' : C ⟶ H} {l : H ⟶ C} {t t' : H ⟶ H}
    {p₁ : H₁ ⟶ M} {p₂ : H₂ ⟶ M} {lp : M ⟶ H₂} {q : H ⟶ M} {lq : M ⟶ H} {s₁ s₂ : M ⟶ M}
    (adj₁ : l₁ ⊣ h₁') (adj₂ : l₂ ⊣ h₂') (adj : l ⊣ h') (adjp : lp ⊣ p₂) (adjq : lq ⊣ q)
    (baseChange : h₁' ≫ p₁ ≅ h₂ ≫ p₂) [IsIso ((mateEquiv adj₁ adjp).symm baseChange.hom)]
    (projection : p₂ ≫ s₂ ≅ t₂ ≫ p₂) [IsIso ((mateEquiv adjp adjp).symm projection.hom)]
    (pullTensor : t₁ ≫ p₁ ≅ p₁ ≫ s₁) (source : h₁ ≫ p₁ ≅ h ≫ q)
    (target : h₂' ≫ p₂ ≅ h' ≫ q) (τ : q ≫ (s₁ ≫ s₂) ≫ lq ≅ t) (e : t ≅ t') :
    pullPushCompIso adj₁ adj₂ adj adjp adjq baseChange projection pullTensor source target
        (τ ≪≫ e) =
      pullPushCompIso adj₁ adj₂ adj adjp adjq baseChange projection pullTensor source target τ ≪≫
        whiskerLeftIso h (whiskerRightIso e l) := by
  ext
  simp [pullPushCompIso, Trans.trans]

/-- A pull–push functor commutes with restriction of the base: `δ` restricts the target, `δA` the
source and `δH` the correspondence. -/
def pullPushRestrictIso {A' B' H' : K} {h : A ⟶ H} {h' : B ⟶ H} {l : H ⟶ B} {t : H ⟶ H}
    {k : A' ⟶ H'} {k' : B' ⟶ H'} {m : H' ⟶ B'} {t' : H' ⟶ H'}
    {δA : A ⟶ A'} {δ : B ⟶ B'} {δH : H ⟶ H'} (adj : l ⊣ h') (adj' : m ⊣ k')
    (baseChange : h' ≫ δH ≅ δ ≫ k') [IsIso ((mateEquiv adj adj').symm baseChange.hom)]
    (kernel : t ≫ δH ≅ δH ≫ t') (source : h ≫ δH ≅ δA ≫ k) :
    (h ≫ t ≫ l) ≫ δ ≅ δA ≫ k ≫ t' ≫ m :=
  calc (h ≫ t ≫ l) ≫ δ
      _ ≅ h ≫ t ≫ l ≫ δ := α_ _ _ _ ≪≫ whiskerLeftIso h (α_ _ _ _)
      _ ≅ h ≫ (t ≫ δH) ≫ m :=
        whiskerLeftIso h (whiskerLeftIso t (mateIso adj adj' baseChange).symm ≪≫ (α_ _ _ _).symm)
      _ ≅ (h ≫ δH) ≫ t' ≫ m :=
        whiskerLeftIso h (whiskerRightIso kernel m ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm
      _ ≅ δA ≫ k ≫ t' ≫ m := whiskerRightIso source _ ≪≫ α_ _ _ _

/-- A kernel which is pushed forward from a section `e` of the correspondence acts by pullback:
`le` is left adjoint to pullback `e` along the section, and `h' ≫ e` is the identity. -/
def pullPushUnitIso {h : A ⟶ H} {h' : B ⟶ H} {l : H ⟶ B} {t : H ⟶ H} {e : H ⟶ B} {le : B ⟶ H}
    {p : A ⟶ B} (adj : l ⊣ h') (adje : le ⊣ e) (section_ : h' ≫ e ≅ 𝟙 B) (source : h ≫ e ≅ p)
    (kernel : t ≅ e ≫ le) : h ≫ t ≫ l ≅ p :=
  calc h ≫ t ≫ l
      _ ≅ (h ≫ e) ≫ le ≫ l :=
        whiskerLeftIso h (whiskerRightIso kernel l ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm
      _ ≅ p ≫ 𝟙 B :=
        whiskerRightIso source _ ≪≫ whiskerLeftIso p
          ((conjugateIsoEquiv (adje.comp adj) (Adjunction.id B)).symm section_).symm
      _ ≅ p := ρ_ p

end CategoryTheory.Bicategory
