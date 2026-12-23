/-
Naturality of the conjugation of a unitary theory, and the laws of the vectors.
-/
import Canon.Lemmas.Bordism.BentCylinderReverse
import Canon.Lemmas.FurtherTheory.UnitaryTQFT3.Bending
import Canon.Lemmas.FurtherTheory.UnitaryTQFT3.Conjugation

/-!
# The laws of the conjugation and of the vectors

The maps of diffeomorphisms of a unitary theory with values in Hilbert spaces commute with the
comparison maps and with the conjugation; the vectors of bordisms out of the empty manifold are
multiplicative, are conjugated by the change of orientation, and are contracted by gluing.

## Main results

* `FurtherTheory.FunctorForm.diffMap_conjEquiv`, `conjEquiv_conjEquiv`, `conjEquiv_tensor`.
* `FurtherTheory.FunctorForm.vector_opposite`, `vector_sum`, `vector_glueAlong`.
-/

open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold
open Functor.LaxMonoidal
open scoped TensorProduct

noncomputable section

namespace FurtherTheory.FunctorForm

section Diffeo

open scoped Manifold ContDiff

variable {m : ℕ} (Z : TQFT m (ModuleCat.{0} ℂ)) {M N M' N' P : ClosedOrientedManifold m}

/-- The map of a diffeomorphism. -/
def diffMap (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) : Z.obj M →ₗ[ℂ] Z.obj N :=
  mapHom Z (Hom.ofDiffeo f hf)

/-- The maps of diffeomorphisms compose. -/
theorem diffMap_trans (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hg : N.orientation.Preserves P.orientation g) (x : Z.obj M) :
    diffMap Z (f.trans g) (preserves_trans hf hg) x = diffMap Z g hg (diffMap Z f hf x) := by
  rw [diffMap, diffMap, diffMap, ← mapHom_comp, Hom.ofDiffeo_comp_ofDiffeo]

/-- The maps of disjoint unions act on both factors. -/
theorem diffMap_sumCongr (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f)
    (g : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hg : M'.orientation.Preserves N'.orientation g) (x : Z.obj M) (y : Z.obj M') :
    diffMap Z (sumCongr f g) (preserves_sumCongr hf hg) (tensor Z M M' (x ⊗ₜ[ℂ] y)) =
      tensor Z N N' (diffMap Z f hf x ⊗ₜ[ℂ] diffMap Z g hg y) := by
  rw [diffMap, ← Hom.ofDiffeo_tensor_ofDiffeo]
  exact TQFT.map_tensorHom_μ_apply Z _ _ x y

/-- The identity diffeomorphism acts as the identity. -/
theorem diffMap_refl (x : Z.obj M) :
    diffMap Z (Diffeomorph.refl (𝓡 m) M.carrier ∞) (preserves_refl M) x = x := by
  rw [diffMap, Hom.ofDiffeo_refl]
  exact congrArg (fun φ : Z.obj M ⟶ Z.obj M => φ.hom x) (Z.toFunctor.map_id M)

/-- The exchange of two parts exchanges the factors. -/
theorem diffMap_sumComm (x : Z.obj M) (y : Z.obj N) :
    diffMap Z (sumComm M N) (preserves_sumComm M N) (tensor Z M N (x ⊗ₜ[ℂ] y)) =
      tensor Z N M (y ⊗ₜ[ℂ] x) :=
  TQFT.map_braiding_μ_apply Z x y

/-- The regrouping of three parts regroups the factors. -/
theorem diffMap_sumAssoc (x : Z.obj M) (y : Z.obj N) (z : Z.obj P) :
    diffMap Z (sumAssoc M N P) (preserves_sumAssoc M N P)
        (tensor Z (M.sum N) P (tensor Z M N (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) =
      tensor Z M (N.sum P) (x ⊗ₜ[ℂ] tensor Z N P (y ⊗ₜ[ℂ] z)) :=
  TQFT.map_associator_μ_apply Z x y z

/-- An empty part multiplies by its scalar. -/
theorem diffMap_sumEmpty (x : Z.obj M) (y : Z.obj (empty m)) :
    diffMap Z (sumEmpty M) (preserves_sumEmpty M) (tensor Z M (empty m) (x ⊗ₜ[ℂ] y)) =
      value Z y • x := by
  conv_lhs => rw [← value_smul_one Z y, ← ε_apply]
  exact TQFT.map_rightUnitor_μ_apply Z x _

/-- A diffeomorphism and its inverse act as inverse maps. -/
theorem diffMap_symm_apply (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (x : Z.obj M) :
    diffMap Z f.symm (preserves_symm f hf) (diffMap Z f hf x) = x := by
  rw [← diffMap_trans]
  refine Eq.trans ?_ (diffMap_refl Z x)
  exact congrArg (fun φ => mapHom Z φ x) (Hom.ofDiffeo_congr _ _ (fun a => f.symm_apply_apply a))

/-- The inverse regrouping. -/
theorem diffMap_sumAssoc_symm (x : Z.obj M) (y : Z.obj N) (z : Z.obj P) :
    diffMap Z (sumAssoc M N P).symm (preserves_symm _ (preserves_sumAssoc M N P))
        (tensor Z M (N.sum P) (x ⊗ₜ[ℂ] tensor Z N P (y ⊗ₜ[ℂ] z))) =
      tensor Z (M.sum N) P (tensor Z M N (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) := by
  rw [← diffMap_sumAssoc]
  exact diffMap_symm_apply Z _ _ _

/-- A diffeomorphism of the second part followed by another diffeomorphism. -/
theorem diffMap_right_trans (g : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hg : M'.orientation.Preserves N'.orientation g)
    (r : (M.sum N').carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hr : (M.sum N').orientation.Preserves P.orientation r) (x : Z.obj M) (y : Z.obj M') :
    diffMap Z ((sumCongr (M := M) (N := M) (Diffeomorph.refl (𝓡 m) M.carrier ∞) g).trans r)
        (preserves_trans (preserves_sumCongr (preserves_refl M) hg) hr)
        (tensor Z M M' (x ⊗ₜ[ℂ] y)) =
      diffMap Z r hr (tensor Z M N' (x ⊗ₜ[ℂ] diffMap Z g hg y)) := by
  rw [diffMap_trans _ _ (preserves_sumCongr (preserves_refl M) hg) _ hr,
    diffMap_sumCongr Z _ (preserves_refl M) g hg, diffMap_refl]

variable {Z} {h : ∀ S : ClosedOrientedManifold m, Z.obj S →ₗ⋆[ℂ] Z.obj S →ₗ[ℂ] ℂ}
  (hZ : Z.IsHilbertUnitary h)

/-- The bent cylinder is natural in diffeomorphisms. -/
theorem diffMap_copairing (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    diffMap Z (sumCongr (M := M) (N := N) (M' := M.reverse) (N' := N.reverse) f f)
        (preserves_sumCongr hf (preserves_reverse hf)) (copairing Z M) = copairing Z N := by
  rw [copairing, copairing, vector, diffMap]
  refine (mapHom_comp Z (Hom.mk (cylinder M).bendIn) _ (one Z)).symm.trans ?_
  rw [Bending.bentCylinder_map f hf]
  rfl

include hZ

/-- The maps of diffeomorphisms are isometries. -/
theorem form_diffMap (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (x y : Z.obj M) :
    h N (diffMap Z f hf x) (diffMap Z f hf y) = h M x y :=
  hZ.map_ofDiffeo f hf x y

/-- The conjugation is natural in diffeomorphisms. -/
theorem diffMap_conjEquiv (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (x : Z.obj M) :
    conjEquiv hZ N (diffMap Z f hf x) =
      diffMap Z (M := M.reverse) (N := N.reverse) f (preserves_reverse hf) (conjEquiv hZ M x) := by
  refine (eq_conjEquiv hZ fun y => ?_).symm
  obtain ⟨y, rfl⟩ : ∃ z, diffMap Z f hf z = y := by
    refine ⟨diffMap Z f.symm (preserves_symm f hf) y, ?_⟩
    exact diffMap_symm_apply Z f.symm (preserves_symm f hf) y
  have ht := diffMap_sumCongr Z (M := M) (N := N) (M' := M.reverse) (N' := N.reverse) f hf f
    (preserves_reverse hf) y (conjEquiv hZ M x)
  refine (form_copairing hZ _ _).symm.trans ?_
  rw [← ht, ← diffMap_copairing f hf, form_diffMap hZ, form_copairing hZ, pairing_conjEquiv,
    form_diffMap hZ]

/-- Conjugating twice is the identity. -/
theorem conjEquiv_conjEquiv (x : Z.obj M) :
    conjEquiv hZ M.reverse (conjEquiv hZ M x) =
      diffMap Z (M := M) (N := M.reverse.reverse) (Diffeomorph.refl (𝓡 m) M.carrier ∞)
        (preserves_refl_reverse_reverse M) x := by
  refine (eq_conjEquiv hZ fun w => ?_).symm
  obtain ⟨z, rfl⟩ := (conjEquiv hZ M).surjective w
  have hc : copairing Z M.reverse =
      diffMap Z (Bending.swapDiffeo M) (Bending.preserves_swapDiffeo M) (copairing Z M) := by
    rw [copairing, copairing, vector, vector, diffMap]
    refine Eq.trans ?_ (mapHom_comp Z (Hom.mk (cylinder M).bendIn) _ (one Z))
    rw [Bending.bentCylinder_reverse]
    rfl
  have ht : tensor Z M.reverse M.reverse.reverse (conjEquiv hZ M z ⊗ₜ[ℂ]
      diffMap Z (M := M) (N := M.reverse.reverse) (Diffeomorph.refl (𝓡 m) M.carrier ∞)
        (preserves_refl_reverse_reverse M) x) =
      diffMap Z (Bending.swapDiffeo M) (Bending.preserves_swapDiffeo M)
        (tensor Z M M.reverse (x ⊗ₜ[ℂ] conjEquiv hZ M z)) := by
    refine Eq.symm ((diffMap_trans Z _ (preserves_sumComm M M.reverse) _
      (preserves_sumCongr (preserves_refl M.reverse)
        (preserves_refl_reverse_reverse M)) _).trans ?_)
    rw [diffMap_sumComm]
    refine (diffMap_sumCongr Z (M := M.reverse) (N := M.reverse) (M' := M)
      (N' := M.reverse.reverse) _ (preserves_refl M.reverse) _ (preserves_refl_reverse_reverse M)
      _ _).trans ?_
    rw [diffMap_refl]
  rw [← form_copairing hZ, hc, ht, form_diffMap hZ, form_copairing hZ, pairing_conjEquiv,
    form_conjEquiv]

/-- The conjugate of a tensor is the tensor of the conjugates. -/
theorem conjEquiv_tensor (x : Z.obj M) (y : Z.obj N) :
    conjEquiv hZ (M.sum N) (tensor Z M N (x ⊗ₜ[ℂ] y)) =
      diffMap Z (M := M.reverse.sum N.reverse) (N := (M.sum N).reverse)
        (Diffeomorph.refl (𝓡 m) (M.carrier ⊕ N.carrier) ∞) (preserves_refl_reverse_sum M N)
        (tensor Z M.reverse N.reverse (conjEquiv hZ M x ⊗ₜ[ℂ] conjEquiv hZ N y)) := by
  have hc : copairing Z (M.sum N) =
      diffMap Z (Bending.regroupDiffeo M M N N) (Bending.preserves_regroupDiffeo M M N N)
        (tensor Z (M.sum M.reverse) (N.sum N.reverse)
          (copairing Z M ⊗ₜ[ℂ] copairing Z N)) := by
    rw [copairing, vector, ← Bending.bentCylinder_sum, Functor.map_comp, Functor.map_comp,
      ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, one,
      TQFT.map_leftUnitor_inv_ε_apply, TQFT.map_tensorHom_μ_apply]
    rfl
  refine (eq_conjEquiv hZ fun v => ?_).symm
  obtain ⟨u, rfl⟩ := (tensor Z M N).surjective v
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    have ht : ∀ (a' : Z.obj M.reverse) (b' : Z.obj N.reverse),
        diffMap Z (Bending.regroupDiffeo M M N N) (Bending.preserves_regroupDiffeo M M N N)
          (tensor Z (M.sum M.reverse) (N.sum N.reverse)
            (tensor Z M M.reverse (a ⊗ₜ[ℂ] a') ⊗ₜ[ℂ] tensor Z N N.reverse (b ⊗ₜ[ℂ] b'))) =
          tensor Z (M.sum N) (M.sum N).reverse (tensor Z M N (a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ]
            diffMap Z (M := M.reverse.sum N.reverse) (N := (M.sum N).reverse)
              (Diffeomorph.refl (𝓡 m) (M.carrier ⊕ N.carrier) ∞) (preserves_refl_reverse_sum M N)
              (tensor Z M.reverse N.reverse (a' ⊗ₜ[ℂ] b'))) := fun a' b' => by
      refine (diffMap_trans Z _ (preserves_sumAssoc M M.reverse (N.sum N.reverse)) _
        (preserves_trans (preserves_sumCongr (preserves_refl M) (preserves_sumComm _ _)) <|
         preserves_trans (preserves_sumCongr (preserves_refl M) (preserves_sumAssoc _ _ _)) <|
         preserves_trans (preserves_sumCongr (preserves_refl M)
           (preserves_sumCongr (preserves_refl N) (preserves_sumComm _ _))) <|
         preserves_trans (preserves_symm _ (preserves_sumAssoc _ _ _))
           (preserves_sumCongr (preserves_refl (M.sum N))
             (preserves_refl_reverse_sum M N))) _).trans
        ?_
      rw [diffMap_sumAssoc]
      refine (diffMap_right_trans Z _ (preserves_sumComm _ _) _
        (preserves_trans (preserves_sumCongr (preserves_refl M) (preserves_sumAssoc _ _ _)) <|
         preserves_trans (preserves_sumCongr (preserves_refl M)
           (preserves_sumCongr (preserves_refl N) (preserves_sumComm _ _))) <|
         preserves_trans (preserves_symm _ (preserves_sumAssoc _ _ _))
           (preserves_sumCongr (preserves_refl (M.sum N)) (preserves_refl_reverse_sum M N)))
        a _).trans ?_
      rw [diffMap_sumComm]
      refine (diffMap_right_trans Z _ (preserves_sumAssoc _ _ _) _
        (preserves_trans (preserves_sumCongr (preserves_refl M)
           (preserves_sumCongr (preserves_refl N) (preserves_sumComm _ _))) <|
         preserves_trans (preserves_symm _ (preserves_sumAssoc _ _ _))
           (preserves_sumCongr (preserves_refl (M.sum N)) (preserves_refl_reverse_sum M N)))
        a _).trans ?_
      rw [diffMap_sumAssoc]
      refine (diffMap_right_trans Z _
        (preserves_sumCongr (preserves_refl N) (preserves_sumComm _ _)) _
        (preserves_trans (preserves_symm _ (preserves_sumAssoc _ _ _))
          (preserves_sumCongr (preserves_refl (M.sum N)) (preserves_refl_reverse_sum M N)))
        a _).trans ?_
      rw [diffMap_sumCongr Z _ (preserves_refl N) _ (preserves_sumComm _ _), diffMap_refl,
        diffMap_sumComm]
      refine (diffMap_trans Z _ (preserves_symm _ (preserves_sumAssoc _ _ _)) _
        (preserves_sumCongr (preserves_refl (M.sum N)) (preserves_refl_reverse_sum M N)) _).trans ?_
      rw [diffMap_sumAssoc_symm]
      refine (diffMap_sumCongr Z (M := M.sum N) (N := M.sum N) (M' := M.reverse.sum N.reverse)
        (N' := (M.sum N).reverse) _ (preserves_refl (M.sum N)) _ (preserves_refl_reverse_sum M N)
        _ _).trans ?_
      exact congrArg (fun z => tensor Z _ _ (z ⊗ₜ[ℂ] _)) (diffMap_refl Z _)
    rw [← form_copairing hZ, hc, ← ht, form_diffMap hZ, form_tensor hZ, form_tensor hZ,
      form_copairing hZ, form_copairing hZ, pairing_conjEquiv, pairing_conjEquiv]

end Diffeo

variable {m : ℕ} {Z : TQFT m (ModuleCat.{0} ℂ)}
  {h : ∀ S : ClosedOrientedManifold m, Z.obj S →ₗ⋆[ℂ] Z.obj S →ₗ[ℂ] ℂ}
  {M N : ClosedOrientedManifold m}

/-- The opposite bordism has the conjugate vector. -/
theorem vector_opposite (hZ : Z.IsHilbertUnitary h) (s : Hom (empty m) M) :
    vector Z s.opposite = conjEquiv hZ M (vector Z s) := by
  refine eq_conjEquiv hZ fun y => ?_
  rw [form_vector hZ, pairing_apply]
  refine congrArg (value Z) (Eq.symm ?_)
  refine (congrArg (fun f : M ⟶ 𝟙_ (ClosedOrientedManifold m) => (Z.map f).hom y)
    (Bending.reverse_eq_opposite_comp_evaluation s)).trans ?_
  rw [Functor.map_comp, Functor.map_comp, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply]
  refine congrArg (mapHom Z (Hom.mk (cylinder M).bendOut)) ?_
  have hl : (Z.map (λ_ M).inv).hom y = tensor Z (empty m) M (one Z ⊗ₜ[ℂ] y) := by
    have hl' : (Z.map (λ_ M).hom).hom (tensor Z (empty m) M (one Z ⊗ₜ[ℂ] y)) = y :=
      (congrArg (fun φ : 𝟙_ (ModuleCat.{0} ℂ) ⊗ Z.obj M ⟶ Z.obj M => φ.hom ((1 : ℂ) ⊗ₜ[ℂ] y))
        (left_unitality Z.toFunctor M)).symm.trans
        ((ModuleCat.MonoidalCategory.leftUnitor_hom_apply (1 : ℂ) y).trans (one_smul ℂ y))
    conv_lhs => rw [← hl']
    exact congrArg (fun φ : Z.obj (𝟙_ (ClosedOrientedManifold m) ⊗ M) ⟶
        Z.obj (𝟙_ (ClosedOrientedManifold m) ⊗ M) => φ.hom _)
      (Z.toFunctor.mapIso (λ_ M)).hom_inv_id
  rw [hl]
  exact congrArg (fun φ : Z.obj (empty m) ⊗ Z.obj M ⟶ Z.obj (M.reverse ⊗ M) =>
    φ.hom (one Z ⊗ₜ[ℂ] y)) (μ_natural_left Z.toFunctor
      (s.opposite : 𝟙_ (ClosedOrientedManifold m) ⟶ M.reverse) M).symm

/-- The vector of a disjoint union is the tensor of the vectors. -/
theorem vector_sum (s : Hom (empty m) M) (t : Hom (empty m) N) :
    vector Z (CategoryStruct.comp (λ_ (𝟙_ (ClosedOrientedManifold m))).inv
        ((s : 𝟙_ (ClosedOrientedManifold m) ⟶ M) ⊗ₘ (t : 𝟙_ (ClosedOrientedManifold m) ⟶ N))) =
      tensor Z M N (vector Z s ⊗ₜ[ℂ] vector Z t) := by
  rw [vector, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, one,
    TQFT.map_leftUnitor_inv_ε_apply, TQFT.map_tensorHom_μ_apply]
  rfl

/-- Gluing along a part of the boundaries contracts the vectors with the pairing. -/
theorem vector_glueAlong {M₁ M₂ M₃ : ClosedOrientedManifold m}
    (s₁ : Hom (empty m) (M₁.sum M₃)) (s₂ : Hom (empty m) (M₂.sum M₃.reverse)) :
    vector Z (s₁.glueAlong s₂) = tensor Z M₁ M₂ (tensorContract
      (LinearMap.flip (pairing Z M₃).toLinearMap)
      ((tensor Z M₁ M₃).symm (vector Z s₁) ⊗ₜ[ℂ]
        (tensor Z M₂ M₃.reverse).symm (vector Z s₂))) := by
  set c : (M₁ ⊗ M₃) ⊗ (M₂ ⊗ M₃.reverse) ⟶ M₁ ⊗ M₂ :=
    CategoryStruct.comp (α_ M₁ M₃ (M₂ ⊗ M₃.reverse)).hom
      (M₁ ◁ (CategoryStruct.comp (β_ M₃ (M₂ ⊗ M₃.reverse)).hom <|
        CategoryStruct.comp (α_ M₂ M₃.reverse M₃).hom <|
        CategoryStruct.comp (M₂ ◁ (Hom.mk (cylinder M₃).bendOut :
          M₃.reverse ⊗ M₃ ⟶ 𝟙_ (ClosedOrientedManifold m))) (ρ_ M₂).hom)) with hc
  have key : ∀ u₁ u₂, mapHom Z c (tensor Z (M₁.sum M₃) (M₂.sum M₃.reverse)
      (tensor Z M₁ M₃ u₁ ⊗ₜ[ℂ] tensor Z M₂ M₃.reverse u₂)) =
      tensor Z M₁ M₂ (tensorContract (LinearMap.flip (pairing Z M₃).toLinearMap)
        (u₁ ⊗ₜ[ℂ] u₂)) := by
    intro u₁ u₂
    induction u₁ using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
    | tmul a z =>
      induction u₂ using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
      | tmul b w =>
        rw [hc, show tensorContract (LinearMap.flip (pairing Z M₃).toLinearMap)
          ((a ⊗ₜ[ℂ] z) ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] w)) = pairing Z M₃ w z • (a ⊗ₜ[ℂ] b) by
            simp [tensorContract], map_smul, mapHom, Functor.map_comp, ModuleCat.hom_comp,
          LinearMap.comp_apply]
        refine (congrArg (Z.map _).hom (TQFT.map_associator_μ_apply Z a z _)).trans ?_
        refine (TQFT.map_whiskerLeft_μ_apply Z _ a _).trans ?_
        rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ModuleCat.hom_comp,
          ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearMap.comp_apply]
        refine Eq.trans ?_ ((congrArg (tensor Z M₁ M₂) (TensorProduct.tmul_smul _ a b)).trans
          (map_smul _ _ _))
        refine congrArg (fun v => tensor Z M₁ M₂ (a ⊗ₜ[ℂ] v)) ?_
        refine (congrArg (fun v => (Z.map (ρ_ M₂).hom).hom ((Z.map _).hom ((Z.map _).hom v)))
          (TQFT.map_braiding_μ_apply Z z _)).trans ?_
        refine (congrArg (fun v => (Z.map (ρ_ M₂).hom).hom ((Z.map _).hom v))
          (TQFT.map_associator_μ_apply Z b w z)).trans ?_
        refine (congrArg (Z.map (ρ_ M₂).hom).hom (TQFT.map_whiskerLeft_μ_apply Z _ b _)).trans ?_
        rw [pairing_apply]
        conv_rhs => rw [← TQFT.map_rightUnitor_μ_apply Z b]
        rw [ε_apply, value_smul_one]
        rfl
  rw [← key, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [vector, Hom.glueAlong, Functor.map_comp, Functor.map_comp, ModuleCat.hom_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, one,
    TQFT.map_leftUnitor_inv_ε_apply, TQFT.map_tensorHom_μ_apply]
  rfl

end FurtherTheory.FunctorForm

end
