/-
The field theory of a surface family.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.FieldTheory.Bordism
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.Interface
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CotangentUnit

/-!
# The field theory of a surface family

A surface family whose member of genus zero with two legs, the second read through the involution,
is the cotangent bundle of the group gives a field theory through scheme-theoretic zero fibres: a
bordism goes to the product over its components of the members for the circles of its ends and the
genus of the component, the outgoing circles read through the involution.

## Main results

* `FurtherTheory.GinzburgKazhdan.SurfaceFamily.exists_isFieldTheory`: the field theory.
-/

noncomputable section

open scoped Manifold ContDiff
open CategoryTheory BordismB TensorProduct GarsideBaxter.MooreTachikawa
open HamiltonianAlgebra (isomorphic_iff)

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup}

namespace SurfaceFamily

variable (F : SurfaceFamily G)

/-- A surface family with the cotangent bundle as the cylinder gives a field theory in which a
connected bordism of genus zero goes to the member for its circles, the outgoing ones read through
the involution.  Its values are of finite type when the members are. -/
theorem exists_isFieldTheory [Algebra.Smooth ℂ G.functions]
    {μ : G.functions →ₗ[ℂ] ℂ} (hμ : RightComodule.IsNormalizedIntegral μ)
    (hcyl : (twist F.involution (F.value (Unit ⊕ Unit) 0) Sum.isRight).split.IsCotangent) :
    ∃ Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G,
      HamiltonianAlgebra.IsFieldTheory Z False ∧
        ((∀ (α : Type) [Finite α] g, Algebra.FiniteType ℂ (F.value α g).carrier) →
          ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), Algebra.FiniteType ℂ (Z f).carrier) ∧
        ∀ {M N : ClosedOrientedManifold 1} (V : BordismB M N)
          (hV : Unique (ConnectedComponents V.carrier)), genus V hV.default = 0 →
          ∀ {α : Type} [Finite α]
            (σ : α ≃ ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier),
            (twist F.involution (F.value α 0) (Sum.isRight ∘ σ)).Isomorphic
              ((Z (Hom.mk V)).reindex σ) := by
  have hrep : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), ∃ Z, ∃ W : BordismB M N,
      Hom.mk W = f ∧ F.IsBordismValue W Z := fun {M N} f ↦ by
    obtain ⟨W, hW⟩ := Hom.exists_rep f
    obtain ⟨Z, hZ, -⟩ := F.exists_isSurfaceValue (Sum.elim W.compIn W.compOut) (genus W)
    exact ⟨twist F.involution Z Sum.isRight, W, hW,
      hZ.of_isomorphic (isomorphic_symm (twist_twist_self F.involution Z _))⟩
  choose Z W hW hZ using @hrep
  -- every representative computes the value
  have hval : ∀ {M N : ClosedOrientedManifold 1} (V : BordismB M N),
      F.IsBordismValue V (Z (Hom.mk V)) := fun V ↦
    (hZ (Hom.mk V)).of_equiv (Quotient.exact (hW (Hom.mk V)))
  have hiso : ∀ {M N : ClosedOrientedManifold 1} (V : BordismB M N) {T}, F.IsBordismValue V T →
      (Z (Hom.mk V)).Isomorphic T := fun V T hT ↦
    isomorphic_of_twist F.involution (IsSurfaceValue.isomorphic (hval V) hT)
  refine ⟨@Z, HamiltonianAlgebra.isFieldTheory_iff.2
    ⟨⟨?_, ?_, fun {M N M' N'} f g ↦ ?_, fun {M M' N} f hf g ↦ ?_, False.elim⟩,
    fun {M N P} f g ↦ ?_⟩, fun hF M N f ↦
      IsSurfaceValue.finiteType (T := twist F.involution (Z f) Sum.isRight) (hZ f) hF,
    fun {_ _} V hV hg {_ _} σ ↦
      isomorphic_of_iso_reindex (hiso V (isBordismValue_of_unique (F := F) hg σ))⟩
  · -- the cylinder over the circle
    let _ : Unique (ConnectedComponents (cylinder circle).carrier) :=
      Equiv.unique ((_root_.Equiv.ofBijective _ (bijective_compIn_ofDiffeo
        (Diffeomorph.refl (𝓡 1) circle.carrier ∞) (Manifold.Orientation.Preserves.id _))).symm.trans
          circleComponent.symm)
    have hg : genus (cylinder circle) default = 0 :=
      genus_ofDiffeo (Diffeomorph.refl (𝓡 1) circle.carrier ∞)
        (Manifold.Orientation.Preserves.id _) _
    refine HamiltonianAlgebra.isCotangentValue_iff.2 (isCotangent_split_of_isomorphic ?_ hcyl)
    have h := isomorphic_of_iso_reindex
      (hiso _ (isBordismValue_of_unique (F := F) (W := cylinder circle) hg cylinderEnds))
    rwa [show Sum.isRight ∘ cylinderEnds = Sum.isRight from
      funext fun x ↦ by rcases x with u | u <;> rfl] at h
  · -- the empty bordism
    have := isEmpty_components_empty 1
    have : IsEmpty (ConnectedComponents (cylinder (ClosedOrientedManifold.empty 1)).carrier) :=
      (_root_.Equiv.ofBijective _ (bijective_compIn_ofDiffeo
        (Diffeomorph.refl (𝓡 1) (ClosedOrientedManifold.empty 1).carrier ∞)
        (Manifold.Orientation.Preserves.id _))).symm.isEmpty
    obtain ⟨e, -⟩ := isomorphic_iff.1 <|
      hiso (cylinder (ClosedOrientedManifold.empty 1)) (T := point G _)
      ((isSurfaceValue_point (F := F) _ _).of_isomorphic
        (isomorphic_symm (twist_of_eq_false F.involution _ fun a ↦ isEmptyElim a)))
    refine ⟨fun r s h ↦ ?_, fun x ↦ ⟨e x, e.injective ?_⟩⟩
    · exact ((e.commutes r).symm.trans (congrArg e h)).trans (e.commutes s)
    · exact (e.commutes (e x)).trans rfl
  · -- disjoint unions
    obtain ⟨V, rfl⟩ := Hom.exists_rep f
    obtain ⟨V', rfl⟩ := Hom.exists_rep g
    obtain ⟨e, he, hact, hmom⟩ :=
      isomorphic_iff.1 (isomorphic_symm (hiso _ ((hval V).sum (hval V'))))
    let P := GarsideBaxter.MooreTachikawa.prod (Z (Hom.mk V : M ⟶ N)) (Z (Hom.mk V' : M' ⟶ N'))
    let T := Z (Hom.tensor (Hom.mk V) (Hom.mk V') : M.sum M' ⟶ N.sum N')
    -- the isomorphism read on the factors of the product
    have hact' : ∀ x s z, e ((P.action x).act s z) =
        (T.action (sumEndEquiv M N M' N' x)).act s (e z) := fun x s z ↦ by
      have := hact (sumEndEquiv M N M' N' x) s z
      change e ((P.action ((sumEndEquiv M N M' N').symm (sumEndEquiv M N M' N' x))).act s z) = _
        at this
      rwa [Equiv.symm_apply_apply] at this
    have hmom' : ∀ x ξ, e ((P.action x).comoment ξ) =
        (T.action (sumEndEquiv M N M' N' x)).comoment ξ := fun x ξ ↦ by
      have := hmom (sumEndEquiv M N M' N' x) ξ
      change e ((P.action ((sumEndEquiv M N M' N').symm (sumEndEquiv M N M' N' x))).comoment ξ) = _
        at this
      rwa [Equiv.symm_apply_apply] at this
    refine isProduct_iff.2
        ⟨?_, e, he, fun i s a b ↦ ?_, fun i s a b ↦ ?_, fun i ξ ↦ ?_, fun i ξ ↦ ?_⟩
    · rw [show Sum.elim (Sum.map (componentsInl M M') (componentsInl N N'))
          (Sum.map (componentsInr M M') (componentsInr N N')) = sumEndEquiv M N M' N' from
        funext fun x ↦ by rcases x with (x | x) | (x | x) <;> rfl]
      exact Equiv.bijective _
    · refine ((congrArg e (DFunLike.congr_fun (prod_act_inl i s) (a ⊗ₜ b)).symm).trans
        (hact' _ s _)).trans ?_
      rcases i with i | i <;> rfl
    · refine ((congrArg e (DFunLike.congr_fun (prod_act_inr i s) (a ⊗ₜ b)).symm).trans
        (hact' _ s _)).trans ?_
      rcases i with i | i <;> rfl
    · refine ((congrArg e (prod_comoment_inl i ξ).symm).trans (hmom' _ ξ)).trans ?_
      rcases i with i | i <;> rfl
    · refine ((congrArg e (prod_comoment_inr i ξ).symm).trans (hmom' _ ξ)).trans ?_
      rcases i with i | i <;> rfl
  · -- relabelling the incoming end
    obtain ⟨V, rfl⟩ := Hom.exists_rep g
    have hc : ((Hom.ofDiffeo f hf : M ⟶ M') ≫ (Hom.mk V : M' ⟶ N) : M ⟶ N) =
        Hom.mk (V.relabelIn f hf) := Hom.ofDiffeo_comp_mk V f hf
    rw [hc]
    exact hiso _ ((hval V).relabelIn f hf)
  · -- gluing
    obtain ⟨V, rfl⟩ := Hom.exists_rep f
    obtain ⟨V', rfl⟩ := Hom.exists_rep g
    obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing V V'
    have hX : ((Hom.mk V : M ⟶ N) ≫ (Hom.mk V' : N ⟶ P) : M ⟶ P) = Hom.mk X :=
      Hom.mk_comp_mk_eq_of_isGluing h
    rw [hX]
    exact (hval V).isComposite hμ h (hval V') (hval X)

end SurfaceFamily

end FurtherTheory.GinzburgKazhdan
