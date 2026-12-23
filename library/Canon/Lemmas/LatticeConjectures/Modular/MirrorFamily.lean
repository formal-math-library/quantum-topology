import Canon.Lemmas.LatticeConjectures.Modular.MirrorVertex
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VertexFamily

/-!
# Open vertices as families at splitting and fusion vertices

An open vertex whose root side is capped with the bundle of the root edge is a family at a
splitting vertex. Adjoints carry the families of splitting vertices to those of fusion vertices;
this respects composites and conjugates the kernels, so a statement at a fusion vertex follows
from its mirror at a splitting vertex.

## Main definitions and results

* `LatticeConjectures.SplitFamily.mirror`, `LatticeConjectures.SplitFamily.kernel_mirror`,
  `LatticeConjectures.SplitFamily.mirror_comp`
* `LatticeConjectures.Modular.openFamily`, `LatticeConjectures.Modular.mirrorFamily_app`
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {Xr X₁ X₂ Yr Y₁ Y₂ : T.Obj}

/-- The mirror of a family at a splitting vertex: the adjoints, a family at a fusion vertex. -/
noncomputable def SplitFamily.mirror (ν : SplitFamily Xr X₁ X₂) : FuseFamily Xr X₁ X₂ where
  app A B := adjointHom (ν.app A B)
  naturality {A A' B B'} f g := by
    have h := congrArg adjointHom (ν.naturality (adjointHom f) (adjointHom g))
    simp only [adjointHom_comp, adjointHom_whiskerLeft, adjointHom_tensorHom,
      adjointHom_adjointHom] at h
    exact h.symm

/-- The kernel of a mirrored family is the conjugate kernel. -/
theorem SplitFamily.kernel_mirror (ν : SplitFamily Xr X₁ X₂) (a b c : M) (ψ : T.V a b c) (u : M) :
    ν.mirror.kernel a b c ψ u = (ν.kernel a b c ψ u).map star := by
  simp only [FuseFamily.kernel, SplitFamily.kernel, SplitFamily.mirror,
    ← adjointHom_whiskerLeft, ← adjointHom_comp]
  rfl

/-- The mirror of two layers is the two layers of mirrors. -/
theorem SplitFamily.mirror_comp (ν : SplitFamily Xr X₁ X₂) (μ : SplitFamily Yr Y₁ Y₂) :
    (ν.comp μ).mirror.app = (ν.mirror.comp μ.mirror).app := by
  funext A B
  simp only [SplitFamily.mirror, SplitFamily.comp, FuseFamily.comp, adjointHom_comp,
    adjointHom_whiskerLeft, adjointHom_tensorHom, Category.assoc,
    Modular.adjointHom_associator_hom, Modular.adjointHom_associator_inv]

namespace Modular

variable (B : T.Braiding) {R K₀ A K₁ B' K₂ : T.Obj × T.Obj}

/-- The open vertex of a word as a family at a splitting vertex: the root side is capped by `e`
with the bundle `Zr` of the root edge. -/
noncomputable def openFamily (Zr : T.Obj)
    (e : letI := B.braidedCategory; Zr ⊗ (tensor T.Obj).obj R ⟶ 𝟙_ T.Obj)
    (n : 𝟙_ (T.Obj × T.Obj) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B' ⊗ K₂)))))
    (κ₀ : letI := B.braidedCategory; (tensor T.Obj).obj K₀ ⟶ 𝟙_ T.Obj)
    (κ₁ : letI := B.braidedCategory; (tensor T.Obj).obj K₁ ⟶ 𝟙_ T.Obj)
    (κ₂ : letI := B.braidedCategory; (tensor T.Obj).obj K₂ ⟶ 𝟙_ T.Obj) :
    letI := B.braidedCategory
    SplitFamily Zr ((tensor T.Obj).obj A) ((tensor T.Obj).obj B') :=
  letI := B.braidedCategory
  { app := fun a b => Zr ◁ openVertex n κ₀ κ₁ κ₂ a b ≫ (α_ _ _ _).inv ≫ e ▷ _ ≫ (λ_ _).hom
    naturality := fun f g => by
      rw [← whiskerLeft_comp_assoc, openVertex_naturality, whiskerLeft_comp_assoc,
        associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
      simp only [Category.assoc] }

/-- The family of a fusion vertex: the mirror of an open vertex creates the pair on the root edge
and lets the mirrored vertex receive the legs. -/
theorem mirrorFamily_app (Zr : T.Obj)
    (e : letI := B.braidedCategory; Zr ⊗ (tensor T.Obj).obj R ⟶ 𝟙_ T.Obj)
    (n : 𝟙_ (T.Obj × T.Obj) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B' ⊗ K₂)))))
    (κ₀ : letI := B.braidedCategory; (tensor T.Obj).obj K₀ ⟶ 𝟙_ T.Obj)
    (κ₁ : letI := B.braidedCategory; (tensor T.Obj).obj K₁ ⟶ 𝟙_ T.Obj)
    (κ₂ : letI := B.braidedCategory; (tensor T.Obj).obj K₂ ⟶ 𝟙_ T.Obj) (a b : T.Obj) :
    letI := B.braidedCategory
    (openFamily B Zr e n κ₀ κ₁ κ₂).mirror.app a b =
      (λ_ _).inv ≫ adjointHom e ▷ _ ≫ (α_ _ _ _).hom ≫
        Zr ◁ mirrorVertex (pairAdjoint n) (adjointHom κ₀) (adjointHom κ₁) (adjointHom κ₂) a b := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  simp only [SplitFamily.mirror, openFamily, adjointHom_comp, adjointHom_whiskerLeft,
    adjointHom_whiskerRight, adjointHom_leftUnitor, adjointHom_associator_inv,
    adjointHom_openVertex B, Category.assoc]

end Modular

end LatticeConjectures
