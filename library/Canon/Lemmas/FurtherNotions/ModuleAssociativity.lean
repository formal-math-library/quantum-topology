import Canon.Lemmas.Checks.ModulePullback

/-!
# Associativity of the tensor product of modules

The tensor product of sheaves of modules on a scheme is associative, without a condition of
quasi-coherence. A section of the third factor over an open `D` turns a map out of a triple product
into one out of a product of two factors, with values in the extension from `D`.

## Main definitions

* `FurtherNotions.ModuleAssociativity.assoc`: the isomorphism `(M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)`.

## Main results

* `FurtherNotions.ModuleAssociativity.hom_ext`: maps out of triple products.
* `FurtherNotions.ModuleAssociativity.pullback_hom_ext`: maps out of their inverse images.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Checks.ModulePullback
open ClassicalLanglands.CurveBridge (tensorMap_app_tmul)

namespace FurtherNotions.ModuleAssociativity

variable {X Y : Scheme.{u}} {M N P Q : X.Modules}

/-- Maps out of a triple tensor product agree if they agree on products of sections. -/
theorem hom_ext {φ ψ : tensorObj (Scheme.Modules.tensorObj M N) P ⟶ Q}
    (h : ∀ (U : X.Opens) (m : Γ(M, U)) (n : Γ(N, U)) (p : Γ(P, U)),
      φ.app U (tmul (tmul m n) p) = ψ.app U (tmul (tmul m n) p)) : φ = ψ := by
  refine tensorObj_hom_ext fun W t p => ?_
  obtain ⟨f, hf⟩ := exists_applyRight φ p
  obtain ⟨f', hf'⟩ := exists_applyRight ψ p
  have he : f = f' := tensorObj_hom_ext fun U m n => by
    apply (extendEquiv _ _ _).injective
    rw [hf, hf', res_pure]
    exact h _ _ _ _
  have key := congrArg (Q.res (le_inf le_rfl le_rfl : W ≤ W ⊓ W)) ((hf W t).symm.trans
    ((congrArg (fun f => extendEquiv W Q W (f.app W t)) he).trans (hf' W t)))
  rw [← app_res, ← app_res, res_pure, res_res, res_res, res_self, res_self] at key
  exact key

/-- A section of the third factor gives a map out of the product of the first two. -/
theorem exists_applyThird {D : X.Opens} (p : Γ(P, D)) :
    ∃ f : tensorObj M N ⟶ extendOpen D (tensorObj M (Scheme.Modules.tensorObj N P)),
      ∀ (W : X.Opens) (m : Γ(M, W)) (n : Γ(N, W)), extendEquiv D _ W (f.app W (tmul m n)) =
        tmul (M.res inf_le_right m) (tmul (N.res inf_le_right n) (P.res inf_le_left p)) := by
  refine ⟨tensorDesc (fun W => LinearMap.mk₂ Γ(X, W) (fun m n => (extendEquiv D _ W).symm
    (tmul (M.res inf_le_right m) (tmul (N.res inf_le_right n) (P.res inf_le_left p))))
      ?_ ?_ ?_ ?_) ?_, fun W m n => ?_⟩
  · intro m m' n
    rw [← map_add]
    exact congrArg _ ((congrArg (tmul · _) (map_add _ _ _)).trans (add_tmul_left _ _ _))
  · intro r m n
    apply (extendEquiv D _ W).injective
    rw [extendEquiv_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, res_smul,
      smul_tmul_left]
  · intro m n n'
    rw [← map_add]
    refine congrArg _ (Eq.trans (congrArg (tmul _) ?_) (tmul_add_right _ _ _))
    exact (congrArg (tmul · _) (map_add _ _ _)).trans (add_tmul_left _ _ _)
  · intro r m n
    apply (extendEquiv D _ W).injective
    rw [extendEquiv_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, res_smul,
      smul_tmul_left, tmul_smul_right]
  · intro W V h m n
    apply (extendEquiv D _ V).injective
    rw [extendEquiv_res]
    refine (congrArg _ ((extendEquiv D _ W).apply_symm_apply _)).trans
      (Eq.trans ?_ ((extendEquiv D _ V).apply_symm_apply _).symm)
    change _ = tmul (M.res _ (M.res h m)) (tmul (N.res _ (N.res h n)) _)
    rw [res_pure, res_pure, res_res, res_res, res_res, res_res, res_res]
  · refine (congrArg (extendEquiv D _ W)
      (ClassicalLanglands.CurveBridge.tensorDesc_app_tmul _ _ m n)).trans ?_
    exact (extendEquiv D _ W).apply_symm_apply _

variable (M N P) in
/-- The map of associativity. -/
theorem exists_assoc :
    ∃ φ : tensorObj (Scheme.Modules.tensorObj M N) P ⟶ tensorObj M (Scheme.Modules.tensorObj N P),
      ∀ (U : X.Opens) (m : Γ(M, U)) (n : Γ(N, U)) (p : Γ(P, U)),
        φ.app U (tmul (tmul m n) p) = tmul m (tmul n p) := by
  choose α hα using fun (D : X.Opens) (p : Γ(P, D)) => exists_applyThird (M := M) (N := N) p
  have hW : ∀ W : X.Opens, W ≤ W ⊓ W := fun W => le_inf le_rfl le_rfl
  have hα_add : ∀ (D : X.Opens) (p p' : Γ(P, D)), α D (p + p') = α D p + α D p' := fun D p p' =>
    tensorObj_hom_ext fun W m n => by
      apply (extendEquiv _ _ _).injective
      refine (hα D _ W m n).trans (Eq.trans ?_ (map_add (extendEquiv D _ W)
        ((α D p).app W (tmul m n)) ((α D p').app W (tmul m n))).symm)
      rw [hα, hα, ← tmul_add_right, ← tmul_add_right]
      exact congrArg (tmul _) (congrArg (tmul _) (map_add _ _ _))
  have hα_smul : ∀ (D : X.Opens) (r : Γ(X, D)) (p : Γ(P, D)), α D (r • p) = α D p ≫ scale _ r :=
    fun D r p => tensorObj_hom_ext fun W m n => by
      apply (extendEquiv _ _ _).injective
      refine (hα D _ W m n).trans (Eq.trans ?_ (extendEquiv_scale r W
        ((α D p).app W (tmul m n))).symm)
      rw [hα, res_smul, tmul_smul_right, tmul_smul_right]
  have hα_res : ∀ {D D' : X.Opens} (i : D' ≤ D) (p : Γ(P, D)),
      α D' (P.res i p) = α D p ≫ extendMap i _ := fun {D D'} i p =>
    tensorObj_hom_ext fun W m n => by
      apply (extendEquiv _ _ _).injective
      refine (hα D' _ W m n).trans (Eq.trans ?_ (extendEquiv_map i
        ((α D p).app W (tmul m n))).symm)
      rw [hα, res_pure, res_pure, res_res, res_res, res_res, res_res]
  refine ⟨tensorDesc (fun W => LinearMap.mk₂ Γ(X, W) (fun t p =>
    (tensorObj M (Scheme.Modules.tensorObj N P)).res (hW W)
      (extendEquiv W _ W ((α W p).app W t))) ?_ ?_ ?_ ?_) ?_, fun U m n p => ?_⟩
  · intro t t' p
    rw [map_add]
    exact (congrArg _ (map_add (extendEquiv W _ W) _ _)).trans (map_add _ _ _)
  · intro r t p
    rw [Hom.app_smul, extendEquiv_smul, res_smul, map_map]
    exact congrArg (· • _) (ConcreteCategory.congr_hom (X.presheaf.map_id (op W)) r)
  · intro t p p'
    rw [hα_add]
    exact (congrArg _ (map_add (extendEquiv W _ W) ((α W p).app W t) ((α W p').app W t))).trans
      (map_add _ _ _)
  · intro r t p
    rw [hα_smul]
    refine (congrArg (Scheme.Modules.res _ (hW W))
      (extendEquiv_scale r W ((α W p).app W t))).trans ?_
    rw [res_smul, map_map]
    exact congrArg (· • _) (ConcreteCategory.congr_hom (X.presheaf.map_id (op W)) r)
  · intro W V i t p
    change Scheme.Modules.res _ i
        (Scheme.Modules.res _ (hW W) (extendEquiv W _ W ((α W p).app W t))) =
      Scheme.Modules.res _ (hW V)
        (extendEquiv V _ V ((α V (P.res i p)).app V (Scheme.Modules.res _ i t)))
    rw [hα_res]
    refine Eq.trans ?_ (congrArg (Scheme.Modules.res _ (hW V)) (extendEquiv_map i ((α W p).app V
      (Scheme.Modules.res _ i t)))).symm
    rw [app_res, extendEquiv_res, res_res, res_res, res_res]
  · refine (ClassicalLanglands.CurveBridge.tensorDesc_app_tmul _ _ _ _).trans ?_
    change Scheme.Modules.res _ (hW U) (extendEquiv U _ U ((α U p).app U (tmul m n))) = _
    rw [hα, res_pure, res_pure, res_res, res_res, res_res, res_self, res_self, res_self]

/-- Maps out of `M ⊗ (N ⊗ P)` agree if they agree on products of sections. -/
theorem hom_ext_right {φ ψ : tensorObj M (Scheme.Modules.tensorObj N P) ⟶ Q}
    (h : ∀ (U : X.Opens) (m : Γ(M, U)) (n : Γ(N, U)) (p : Γ(P, U)),
      φ.app U (tmul m (tmul n p)) = ψ.app U (tmul m (tmul n p))) : φ = ψ := by
  rw [← cancel_epi (tensorSwap (Scheme.Modules.tensorObj N P) M).hom]
  refine hom_ext fun U n p m => ?_
  have key : ∀ χ : tensorObj M (Scheme.Modules.tensorObj N P) ⟶ Q,
      ((tensorSwap (Scheme.Modules.tensorObj N P) M).hom ≫ χ).app U (tmul (tmul n p) m) =
        χ.app U (tmul m (tmul n p)) := fun χ =>
    congrArg (χ.app U) (tensorSwapHom_tmul _ _)
  rw [key, key, h]

variable (M N P) in
/-- The isomorphism `(M ⊗ N) ⊗ P ⟶ M ⊗ (N ⊗ P)`. -/
def assocHom :
    tensorObj (Scheme.Modules.tensorObj M N) P ⟶ tensorObj M (Scheme.Modules.tensorObj N P) :=
  (exists_assoc M N P).choose

theorem assocHom_tmul {U : X.Opens} (m : Γ(M, U)) (n : Γ(N, U)) (p : Γ(P, U)) :
    (assocHom M N P).app U (tmul (tmul m n) p) = tmul m (tmul n p) :=
  (exists_assoc M N P).choose_spec U m n p

variable (M N P) in
/-- The inverse of the isomorphism `(M ⊗ N) ⊗ P ⟶ M ⊗ (N ⊗ P)`. -/
def assocInv :
    tensorObj M (Scheme.Modules.tensorObj N P) ⟶ tensorObj (Scheme.Modules.tensorObj M N) P :=
  tensorSwapHom _ _ ≫ tensorMap (tensorSwapHom N P) (𝟙 M) ≫ assocHom P N M ≫
    tensorMap (𝟙 P) (tensorSwapHom N M) ≫ tensorSwapHom _ _

theorem assocInv_tmul {U : X.Opens} (m : Γ(M, U)) (n : Γ(N, U)) (p : Γ(P, U)) :
    (assocInv M N P).app U (tmul m (tmul n p)) = tmul (tmul m n) p := by
  have h : (tensorMap (tensorSwapHom N P) (𝟙 M)).app U (tmul (tmul n p) m) = tmul (tmul p n) m :=
    (tensorMap_app_tmul _ _ _ _).trans (congrArg (tmul · m) (tensorSwapHom_tmul n p))
  have h' : (tensorMap (𝟙 P) (tensorSwapHom N M)).app U (tmul p (tmul n m)) = tmul p (tmul m n) :=
    (tensorMap_app_tmul _ _ _ _).trans (congrArg (tmul p) (tensorSwapHom_tmul n m))
  simp only [assocInv, Hom.comp_app, ConcreteCategory.comp_apply, tensorSwapHom_tmul, h,
    assocHom_tmul, h']

variable (M N P) in
/-- **The tensor product is associative.** -/
def assoc :
    tensorObj (Scheme.Modules.tensorObj M N) P ≅ tensorObj M (Scheme.Modules.tensorObj N P) where
  hom := assocHom M N P
  inv := assocInv M N P
  hom_inv_id := hom_ext fun U m n p =>
    (congrArg ((assocInv M N P).app U) (assocHom_tmul m n p)).trans (assocInv_tmul m n p)
  inv_hom_id := hom_ext_right fun U m n p =>
    (congrArg ((assocHom M N P).app U) (assocInv_tmul m n p)).trans (assocHom_tmul m n p)

/-- Maps out of the inverse image of a triple tensor product agree if they agree on products of
sections pulled back. -/
theorem pullback_hom_ext {g : X ⟶ Y} {M N P : Y.Modules} {T : X.Modules}
    {φ ψ : (pullback g).obj (tensorObj (Scheme.Modules.tensorObj M N) P) ⟶ T}
    (h : ∀ (U : Y.Opens) (m : Γ(M, U)) (n : Γ(N, U)) (p : Γ(P, U)),
      φ.app (g ⁻¹ᵁ U) (pullbackSec g _ U (tmul (tmul m n) p)) =
        ψ.app (g ⁻¹ᵁ U) (pullbackSec g _ U (tmul (tmul m n) p))) : φ = ψ := by
  refine ((pullbackPushforwardAdjunction g).homEquiv _ _).injective (hom_ext fun U m n p => ?_)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact h U m n p

end FurtherNotions.ModuleAssociativity
