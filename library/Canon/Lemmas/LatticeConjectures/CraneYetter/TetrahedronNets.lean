/-
The factor of a tetrahedron from the shapes of its two vertices.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.InnerJunction
import Canon.Lemmas.LatticeConjectures.CraneYetter.SymbolTrace
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.FamilyKernels

/-!
# The two vertices of a tetrahedron as one quantum trace

If the families at the two vertices of a tetrahedron are morphisms between simpler bundles, read
through changes of the bundles of the inner edge and of the legs, then their sum over the
junctions on the inner edge is a quantum trace: the junctions on the legs carried to the simpler
bundles, the two morphisms with the old coupon between them, closed by the new coupon reversed.
With the roles of the two vertices exchanged it is the conjugate.

## Main results

* `LatticeConjectures.SplitFamily.mirror_app_of_app`: the mirror of a family read through changes
  of bundles.
* `LatticeConjectures.FuseFamily.sum_kernelEntry_eq_qtrace`: the general pair of vertices.
* `LatticeConjectures.SplitFamily.sum_mirror_kernelEntry_eq_qtrace`,
  `LatticeConjectures.SplitFamily.sum_kernelEntry_mirror_eq_star_qtrace`: two families at
  splitting vertices, the first or the second of them mirrored.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures

open Modular Skein.Splittings

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {Zr X₁ X₂ Y₁ Y₂ Z P₁ P₂ Q₁ Q₂ : T.Obj} {a b a' b' c u u' a₁ b₁ a₂ b₂ : M}

/-- The mirror of a family at a splitting vertex that is a morphism through unitary changes of the
bundles of the legs is the adjoint morphism through the same changes. -/
theorem SplitFamily.mirror_app_of_app (A : SplitFamily Zr X₁ X₂) {A₁ A₂ : T.Obj} {k : Zr ⟶ Z}
    {e₁ : X₁ ≅ P₁} {e₂ : X₂ ≅ P₂} (h₁ : IsUnitaryIso e₁) (h₂ : IsUnitaryIso e₂)
    {G : Z ⊗ (A₁ ⊗ A₂) ⟶ (P₁ ⊗ A₁) ⊗ (P₂ ⊗ A₂)}
    (h : A.app A₁ A₂ ≫ ((e₁.hom ▷ A₁) ⊗ₘ (e₂.hom ▷ A₂)) = k ▷ _ ≫ G) :
    A.mirror.app A₁ A₂ =
      ((e₁.hom ▷ A₁) ⊗ₘ (e₂.hom ▷ A₂)) ≫ adjointHom G ≫ adjointHom k ▷ (A₁ ⊗ A₂) := by
  have h' := congrArg adjointHom h
  simp only [adjointHom_comp, adjointHom_tensorHom, adjointHom_whiskerRight] at h'
  rw [h₁, h₂] at h'
  rw [← h', ← Category.assoc, tensorHom_comp_tensorHom, ← comp_whiskerRight, ← comp_whiskerRight,
    e₁.hom_inv_id, e₂.hom_inv_id, id_whiskerRight, id_whiskerRight, id_tensorHom_id,
    Category.id_comp]
  rfl

/-- **Two vertices as a quantum trace.** The sum over the junctions on the inner edge of the
entries of a fusion vertex and of a splitting vertex that are morphisms through changes of
bundles; the changes on the inner edge undo each other. -/
theorem FuseFamily.sum_kernelEntry_eq_qtrace (ν : FuseFamily Zr X₁ X₂)
    (μ : SplitFamily Zr Y₁ Y₂) (ψ : T.V a b c) (ψ' : T.V a' b' c) (i : T.V a₁ b₁ u)
    (i' : T.V a₂ b₂ u') (x₁ : (X₁ ⊗ simpleObj T a).carrier a₁)
    (x₂ : (X₂ ⊗ simpleObj T b).carrier b₁) (y₁ : (Y₁ ⊗ simpleObj T a').carrier a₂)
    (y₂ : (Y₂ ⊗ simpleObj T b').carrier b₂) {k : Z ⟶ Zr} {k' : Zr ⟶ Z} (hk : k ≫ k' = 𝟙 Z)
    {g₁ : X₁ ⟶ P₁} {g₂ : X₂ ⟶ P₂} {g₁' : Q₁ ⟶ Y₁} {g₂' : Q₂ ⟶ Y₂}
    {F : (P₁ ⊗ simpleObj T a) ⊗ (P₂ ⊗ simpleObj T b) ⟶ Z ⊗ (simpleObj T a ⊗ simpleObj T b)}
    {G : Z ⊗ (simpleObj T a' ⊗ simpleObj T b') ⟶ (Q₁ ⊗ simpleObj T a') ⊗ (Q₂ ⊗ simpleObj T b')}
    (hν : ν.app (simpleObj T a) (simpleObj T b) =
      ((g₁ ▷ simpleObj T a) ⊗ₘ (g₂ ▷ simpleObj T b)) ≫ F ≫
        k ▷ (simpleObj T a ⊗ simpleObj T b))
    (hμ : μ.app (simpleObj T a') (simpleObj T b') =
      k' ▷ (simpleObj T a' ⊗ simpleObj T b') ≫ G ≫
        ((g₁' ▷ simpleObj T a') ⊗ₘ (g₂' ▷ simpleObj T b'))) :
    ∑ j : Junction T Zr,
        kernelEntry ν.kernel ⟨a, b, c, ψ⟩
            (⟨a₁, b₁, u, i⟩, j, ⟨a₁, a, x₁⟩, ⟨b₁, b, x₂⟩) *
          kernelEntry μ.kernel ⟨a', b', c, ψ'⟩
            (⟨a₂, b₂, u', i'⟩, j, ⟨a₂, a', y₁⟩, ⟨b₂, b', y₂⟩) =
      if h : u' = u then
        (T.qdim u : ℂ)⁻¹ * qtrace
          (((component x₁ ≫ g₁ ▷ simpleObj T a) ⊗ₘ (component x₂ ≫ g₂ ▷ simpleObj T b)) ≫ F ≫
            Z ◁ theoryCoupon ⟨c, ψ, ψ'⟩ ≫ G ≫
            ((g₁' ▷ simpleObj T a' ≫ coordinate y₁) ⊗ₘ (g₂' ▷ simpleObj T b' ≫ coordinate y₂)) ≫
            theoryCouponDual ⟨u, i, h ▸ i'⟩)
      else 0 := by
  rw [FuseFamily.sum_kernelEntry_mul_kernelEntry]
  split_ifs with h
  · subst h
    rw [eq_inv_mul_iff_mul_eq₀ (Complex.ofReal_ne_zero.2 (T.qdim_pos u').ne')]
    refine (qdim_mul_apply (T := T) (X := (X₁ ⊗ simpleObj T a) ⊗ (X₂ ⊗ simpleObj T b))
      (Y := (Y₁ ⊗ simpleObj T a') ⊗ (Y₂ ⊗ simpleObj T b')) _ ⟨(a₁, b₁), (x₁, x₂), i⟩
      ⟨(a₂, b₂), (y₁, y₂), i'⟩).trans ?_
    have hX : component (X := (X₁ ⊗ simpleObj T a) ⊗ (X₂ ⊗ simpleObj T b))
        ⟨(a₁, b₁), (x₁, x₂), i⟩ = splitting i ≫ (component x₁ ⊗ₘ component x₂) :=
      component_tensor x₁ x₂ i
    have hY : coordinate (X := (Y₁ ⊗ simpleObj T a') ⊗ (Y₂ ⊗ simpleObj T b'))
        ⟨(a₂, b₂), (y₁, y₂), i'⟩ =
        (coordinate y₁ ⊗ₘ coordinate y₂) ≫ adjointHom (splitting i') := by
      rw [← adjointHom_component y₁, ← adjointHom_component y₂, ← adjointHom_tensorHom,
        ← adjointHom_comp]
      exact (adjointHom_component _).symm.trans
        (congrArg adjointHom (component_tensor y₁ y₂ i'))
    have hmid : k ▷ (simpleObj T a ⊗ simpleObj T b) ≫
        Zr ◁ (adjointHom (splitting ψ) ≫ splitting ψ') ≫
          k' ▷ (simpleObj T a' ⊗ simpleObj T b') =
        Z ◁ (adjointHom (splitting ψ) ≫ splitting ψ') := by
      rw [← whisker_exchange_assoc, ← comp_whiskerRight, hk, id_whiskerRight, Category.comp_id]
    rw [hX, hY, hν, hμ, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    rw [reassoc_of% hmid, qtrace_comp_comm (component x₁ ⊗ₘ component x₂)]
    simp only [Category.assoc, theoryCoupon]
  · rfl

/-- **The factor of a tetrahedron, the first family mirrored**: both families are morphisms
through unitary changes of bundles, one change on the inner edge. -/
theorem SplitFamily.sum_mirror_kernelEntry_eq_qtrace (A : SplitFamily Zr X₁ X₂)
    (μ : SplitFamily Zr Y₁ Y₂) (ψ : T.V a b c) (ψ' : T.V a' b' c) (i : T.V a₁ b₁ u)
    (i' : T.V a₂ b₂ u') (x₁ : (X₁ ⊗ simpleObj T a).carrier a₁)
    (x₂ : (X₂ ⊗ simpleObj T b).carrier b₁) (y₁ : (Y₁ ⊗ simpleObj T a').carrier a₂)
    (y₂ : (Y₂ ⊗ simpleObj T b').carrier b₂) {e₀ : Zr ≅ Z} (he₀ : IsUnitaryIso e₀)
    {e₁ : X₁ ≅ P₁} {e₂ : X₂ ≅ P₂} (he₁ : IsUnitaryIso e₁) (he₂ : IsUnitaryIso e₂)
    {f₁ : Y₁ ≅ Q₁} {f₂ : Y₂ ≅ Q₂}
    {F : (P₁ ⊗ simpleObj T a) ⊗ (P₂ ⊗ simpleObj T b) ⟶ Z ⊗ (simpleObj T a ⊗ simpleObj T b)}
    {G : Z ⊗ (simpleObj T a' ⊗ simpleObj T b') ⟶ (Q₁ ⊗ simpleObj T a') ⊗ (Q₂ ⊗ simpleObj T b')}
    (hA : A.app (simpleObj T a) (simpleObj T b) ≫
        ((e₁.hom ▷ simpleObj T a) ⊗ₘ (e₂.hom ▷ simpleObj T b)) =
      e₀.hom ▷ (simpleObj T a ⊗ simpleObj T b) ≫ adjointHom F)
    (hμ : μ.app (simpleObj T a') (simpleObj T b') ≫
        ((f₁.hom ▷ simpleObj T a') ⊗ₘ (f₂.hom ▷ simpleObj T b')) =
      e₀.hom ▷ (simpleObj T a' ⊗ simpleObj T b') ≫ G) :
    ∑ j : Junction T Zr,
        kernelEntry A.mirror.kernel ⟨a, b, c, ψ⟩
            (⟨a₁, b₁, u, i⟩, j, ⟨a₁, a, x₁⟩, ⟨b₁, b, x₂⟩) *
          kernelEntry μ.kernel ⟨a', b', c, ψ'⟩
            (⟨a₂, b₂, u', i'⟩, j, ⟨a₂, a', y₁⟩, ⟨b₂, b', y₂⟩) =
      if h : u' = u then
        (T.qdim u : ℂ)⁻¹ * qtrace
          (((component x₁ ≫ e₁.hom ▷ simpleObj T a) ⊗ₘ
              (component x₂ ≫ e₂.hom ▷ simpleObj T b)) ≫ F ≫
            Z ◁ theoryCoupon ⟨c, ψ, ψ'⟩ ≫ G ≫
            ((f₁.inv ▷ simpleObj T a' ≫ coordinate y₁) ⊗ₘ
              (f₂.inv ▷ simpleObj T b' ≫ coordinate y₂)) ≫
            theoryCouponDual ⟨u, i, h ▸ i'⟩)
      else 0 := by
  refine A.mirror.sum_kernelEntry_eq_qtrace μ ψ ψ' i i' x₁ x₂ y₁ y₂ e₀.inv_hom_id ?_ ?_
  · rw [A.mirror_app_of_app he₁ he₂ hA, adjointHom_adjointHom, he₀]
  · rw [← Category.assoc, ← hμ, Category.assoc, tensorHom_comp_tensorHom, ← comp_whiskerRight,
      ← comp_whiskerRight, f₁.hom_inv_id, f₂.hom_inv_id, id_whiskerRight, id_whiskerRight,
      id_tensorHom_id, Category.comp_id]

/-- **The factor of a tetrahedron, the second family mirrored**: the conjugate. -/
theorem SplitFamily.sum_kernelEntry_mirror_eq_star_qtrace (A : SplitFamily Zr X₁ X₂)
    (μ : SplitFamily Zr Y₁ Y₂) (ψ : T.V a b c) (ψ' : T.V a' b' c) (i : T.V a₁ b₁ u)
    (i' : T.V a₂ b₂ u') (x₁ : (X₁ ⊗ simpleObj T a).carrier a₁)
    (x₂ : (X₂ ⊗ simpleObj T b).carrier b₁) (y₁ : (Y₁ ⊗ simpleObj T a').carrier a₂)
    (y₂ : (Y₂ ⊗ simpleObj T b').carrier b₂) {e₀ : Zr ≅ Z} (he₀ : IsUnitaryIso e₀)
    {e₁ : X₁ ≅ P₁} {e₂ : X₂ ≅ P₂} (he₁ : IsUnitaryIso e₁) (he₂ : IsUnitaryIso e₂)
    {f₁ : Y₁ ≅ Q₁} {f₂ : Y₂ ≅ Q₂}
    {F : (P₁ ⊗ simpleObj T a) ⊗ (P₂ ⊗ simpleObj T b) ⟶ Z ⊗ (simpleObj T a ⊗ simpleObj T b)}
    {G : Z ⊗ (simpleObj T a' ⊗ simpleObj T b') ⟶ (Q₁ ⊗ simpleObj T a') ⊗ (Q₂ ⊗ simpleObj T b')}
    (hA : A.app (simpleObj T a) (simpleObj T b) ≫
        ((e₁.hom ▷ simpleObj T a) ⊗ₘ (e₂.hom ▷ simpleObj T b)) =
      e₀.hom ▷ (simpleObj T a ⊗ simpleObj T b) ≫ adjointHom F)
    (hμ : μ.app (simpleObj T a') (simpleObj T b') ≫
        ((f₁.hom ▷ simpleObj T a') ⊗ₘ (f₂.hom ▷ simpleObj T b')) =
      e₀.hom ▷ (simpleObj T a' ⊗ simpleObj T b') ≫ G) :
    ∑ j : Junction T Zr,
        kernelEntry A.kernel ⟨a, b, c, ψ⟩
            (⟨a₁, b₁, u, i⟩, j, ⟨a₁, a, x₁⟩, ⟨b₁, b, x₂⟩) *
          kernelEntry μ.mirror.kernel ⟨a', b', c, ψ'⟩
            (⟨a₂, b₂, u', i'⟩, j, ⟨a₂, a', y₁⟩, ⟨b₂, b', y₂⟩) =
      if h : u' = u then
        (T.qdim u : ℂ)⁻¹ * star (qtrace
          (((component x₁ ≫ e₁.hom ▷ simpleObj T a) ⊗ₘ
              (component x₂ ≫ e₂.hom ▷ simpleObj T b)) ≫ F ≫
            Z ◁ theoryCoupon ⟨c, ψ, ψ'⟩ ≫ G ≫
            ((f₁.inv ▷ simpleObj T a' ≫ coordinate y₁) ⊗ₘ
              (f₂.inv ▷ simpleObj T b' ≫ coordinate y₂)) ≫
            theoryCouponDual ⟨u, i, h ▸ i'⟩))
      else 0 := by
  have key := congrArg star
    (A.sum_mirror_kernelEntry_eq_qtrace μ ψ ψ' i i' x₁ x₂ y₁ y₂ he₀ he₁ he₂ hA hμ)
  simp only [star_sum, star_mul', SplitFamily.kernelEntry_mirror, apply_dite star,
    star_zero, star_inv₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj] at key ⊢
  exact key

end LatticeConjectures
