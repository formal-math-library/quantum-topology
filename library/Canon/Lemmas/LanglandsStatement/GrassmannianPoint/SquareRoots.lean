import Mathlib.RingTheory.PicardGroup

/-!
# Square roots of a line

A square root of a line is a line with its square identified with it.  Two square roots of one line
differ by a line with trivial square, and a map from a root to its product with such a line is the
product with an element of square one.

## Main results

* `LanglandsStatement.SquareRoots.exists_semilinear_twistSquare_eq`: roots of a line and of its base
  change differ by a line with trivial square.
* `LanglandsStatement.SquareRoots.exists_eq_tmul`: maps to the product with such a line.
-/

noncomputable section

universe u

open scoped TensorProduct

namespace LanglandsStatement.SquareRoots

variable {R L M N D : Type u} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup D] [Module R D]

/-- The square of the product of two lines, the first with trivial square. -/
def twistSquare (σ : L ⊗[R] L ≃ₗ[R] R) (f : M ⊗[R] M →ₗ[R] D) :
    (L ⊗[R] M) ⊗[R] (L ⊗[R] M) →ₗ[R] D :=
  f ∘ₗ (TensorProduct.tensorTensorTensorComm R L M L M ≪≫ₗ
    TensorProduct.congr σ (.refl R (M ⊗[R] M)) ≪≫ₗ TensorProduct.lid R (M ⊗[R] M)).toLinearMap

theorem twistSquare_tmul (σ : L ⊗[R] L ≃ₗ[R] R) (f : M ⊗[R] M →ₗ[R] D) (a b : L) (x y : M) :
    twistSquare σ f ((a ⊗ₜ x) ⊗ₜ (b ⊗ₜ y)) = σ (a ⊗ₜ b) • f (x ⊗ₜ y) := by
  simp [twistSquare]

/-- Two square roots of one line differ by a line with trivial square. -/
theorem exists_twistSquare_eq [Module.Invertible R M] [Module.Invertible R N]
    (s : M ⊗[R] M ≃ₗ[R] D) (t : N ⊗[R] N ≃ₗ[R] D) :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module R L) (σ : L ⊗[R] L ≃ₗ[R] R)
      (ψ : L ⊗[R] M ≃ₗ[R] N), ∀ z w, t (ψ z ⊗ₜ ψ w) = twistSquare σ s.toLinearMap (z ⊗ₜ w) := by
  let L := N ⊗[R] Module.Dual R M
  let ψ : L ⊗[R] M ≃ₗ[R] N :=
    Module.Invertible.rightCancelEquiv N (Module.Invertible.linearEquiv R M)
  let τ : (L ⊗[R] L) ⊗[R] (M ⊗[R] M) ≃ₗ[R] R ⊗[R] (M ⊗[R] M) :=
    TensorProduct.tensorTensorTensorComm R L L M M ≪≫ₗ TensorProduct.congr ψ ψ ≪≫ₗ t ≪≫ₗ s.symm ≪≫ₗ
      (TensorProduct.lid R (M ⊗[R] M)).symm
  let e := TensorProduct.comm R _ _ ≪≫ₗ Module.Invertible.linearEquiv R (M ⊗[R] M)
  let σ₀ := (Module.Invertible.rTensorEquiv (L ⊗[R] L) R e).symm τ.toLinearMap
  have h : σ₀.rTensor (M ⊗[R] M) = τ.toLinearMap :=
    (Module.Invertible.rTensorEquiv (L ⊗[R] L) R e).apply_symm_apply _
  have hσ : Function.Bijective σ₀ :=
    (Module.Invertible.rTensor_bijective_iff (M := M ⊗[R] M)).1 (h ▸ τ.bijective)
  refine ⟨L, inferInstance, inferInstance, .ofBijective σ₀ hσ, ψ, fun z w => ?_⟩
  have key : t.toLinearMap ∘ₗ TensorProduct.map ψ.toLinearMap ψ.toLinearMap =
      twistSquare (.ofBijective σ₀ hσ) s.toLinearMap := by
    refine TensorProduct.ext_fourfold' fun a x b y => ?_
    have h' := congrArg s (congrArg (TensorProduct.lid R _)
      (LinearMap.congr_fun h ((a ⊗ₜ b) ⊗ₜ (x ⊗ₜ y))))
    rw [twistSquare_tmul]
    simpa [τ] using h'.symm
  exact LinearMap.congr_fun key (z ⊗ₜ w)

/-- A square root of a line and one of its base change differ by a line with trivial square. -/
theorem exists_semilinear_twistSquare_eq {S N E : Type u} [CommRing S] [AddCommGroup N] [Module S N]
    [AddCommGroup E] [Module S E] [Module.Invertible R M] [Module.Invertible S N] {f : R →+* S}
    {s : M ⊗[R] M →ₗ[R] D} (hs : Function.Bijective s) {t : N ⊗[S] N →ₗ[S] E}
    (ht : Function.Bijective t) {p : D →ₛₗ[f] E} (hp : Submodule.span S (Set.range p) = ⊤) :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module S L) (σ : L ⊗[S] L ≃ₗ[S] S)
      (r : M →ₛₗ[f] L ⊗[S] N), Submodule.span S (Set.range r) = ⊤ ∧
        ∀ x y, twistSquare σ t (r x ⊗ₜ r y) = p (s (x ⊗ₜ y)) := by
  let _ := f.toAlgebra
  let _ : Module R E := Module.compHom E f
  have : IsScalarTower R S E := .of_algebraMap_smul fun _ _ => rfl
  let p' : D →ₗ[R] E := { p with map_smul' := p.map_smulₛₗ }
  let q : S ⊗[R] (M ⊗[R] M) →ₗ[S] E := (p' ∘ₗ s).liftBaseChange S
  have : Module.Invertible S E := .congr (.ofBijective t ht)
  have hq : Function.Bijective q := Module.Invertible.bijective_of_surjective <| by
    rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange, LinearMap.range_comp,
      LinearMap.range_eq_top.2 hs.2, Submodule.map_top]
    exact hp
  obtain ⟨L, _, _, σ, ψ, h⟩ := exists_twistSquare_eq (.ofBijective t ht)
    ((TensorProduct.AlgebraTensorModule.distribBaseChange R S M M).symm ≪≫ₗ .ofBijective q hq)
  refine ⟨L, _, _, σ,
    { toFun := fun x => ψ.symm (1 ⊗ₜ x)
      map_add' := fun x y => by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun r x => by
        rw [TensorProduct.tmul_smul, ← algebraMap_smul S r, map_smul]
        rfl }, ?_, fun x y => ?_⟩
  · have h1 : Submodule.span S (Set.range (TensorProduct.mk R S M 1)) = ⊤ := by
      rw [← LinearMap.coe_range, ← Submodule.map_top, ← Submodule.baseChange_eq_span,
        Submodule.baseChange_top]
    have h2 := congrArg (Submodule.map ψ.symm.toLinearMap) h1
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at h2
    exact h2
  · have h1 := h (ψ.symm (1 ⊗ₜ x)) (ψ.symm (1 ⊗ₜ y))
    rw [ψ.apply_symm_apply, ψ.apply_symm_apply] at h1
    refine h1.symm.trans ?_
    simp [q, p']

/-- A map to the product with a line that respects the squares is the product with an element of
square one. -/
theorem exists_eq_tmul [Module.Invertible R M] {σ : L ⊗[R] L ≃ₗ[R] R} {s : M ⊗[R] M →ₗ[R] D}
    (hs : Function.Bijective s) {r : M →ₗ[R] L ⊗[R] M}
    (hr : ∀ x y, twistSquare σ s (r x ⊗ₜ r y) = s (x ⊗ₜ y)) :
    ∃ a, σ (a ⊗ₜ a) = 1 ∧ ∀ x, r x = a ⊗ₜ x := by
  let e := TensorProduct.comm R _ _ ≪≫ₗ Module.Invertible.linearEquiv R M
  obtain ⟨g, hg⟩ := (Module.Invertible.rTensorEquiv R L e).surjective
    (r ∘ₗ (TensorProduct.lid R M).toLinearMap)
  have ha x : r x = g 1 ⊗ₜ x :=
    (congrArg r ((TensorProduct.lid_tmul x 1).trans (one_smul R x))).symm.trans
      (LinearMap.congr_fun hg (1 ⊗ₜ x)).symm
  refine ⟨g 1, FaithfulSMul.eq_of_smul_eq_smul (α := M ⊗[R] M) fun z => hs.1 ?_, ha⟩
  rw [one_smul, map_smul]
  have key : σ (g 1 ⊗ₜ g 1) • s = s := TensorProduct.ext' fun x y => by
    have h := hr x y
    rwa [ha, ha, twistSquare_tmul] at h
  exact LinearMap.congr_fun key z

/-- The products with an element of square one span. -/
theorem span_range_mk_eq_top {σ : L ⊗[R] L ≃ₗ[R] R} {a : L} (ha : σ (a ⊗ₜ a) = 1) :
    Submodule.span R (Set.range (TensorProduct.mk R L M a)) = ⊤ := by
  have : Module.Invertible R L := .left σ
  let g : L →ₗ[R] R := σ.toLinearMap ∘ₗ (TensorProduct.mk R L L).flip a
  have hg : Function.Bijective g :=
    Module.Invertible.bijective_of_surjective fun c => ⟨c • a, by simp [g, ha]⟩
  refine top_unique fun z _ => ?_
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul b x =>
    have hb : g b • a ⊗ₜ[R] x = b ⊗ₜ x := congrArg (· ⊗ₜ[R] x) (hg.1 (by simp [g, ha]))
    exact hb ▸ Submodule.smul_mem _ (g b) (Submodule.subset_span (Set.mem_range_self x))
  | add z w hz hw => exact add_mem (hz trivial) (hw trivial)

end LanglandsStatement.SquareRoots

end
