/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.CompactThom.ThomCompose
import Canon.Lemmas.KTheory.FHT.PairingTransport
import Canon.Lemmas.KTheory.FHT.ThomInjective
import Canon.Lemmas.FurtherProofs.PushForward.ThomForm

/-!
# Exterior products of untwisted classes as functions of two variables

Untwisted classes with compact supports over `V` are classes of continuous functions on the
compactification of `V`.  The exterior product of classes over `V` and `W` is computed in the
functions of two variables on the two compactifications.

## Main results

* `KTheory.pairSection`: the functions of two variables in the algebra of products.
* `KTheory.isProduct_of_collapseCurry`: a criterion for exterior products.
-/

noncomputable section

open Filter Matrix Topology
open scoped OnePoint

namespace KTheory

open CompactOperatorBundle

section pair

variable (G V W : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace V] [T2Space V]
  [MulAction G V] [ContinuousSMul G V] [TopologicalSpace W] [T2Space W]
  [MulAction G W] [ContinuousSMul G W]

/-- A function on the compactification as a section with a unit adjoined. -/
def valuesInv : C(OnePoint V, ℂ) →ₐ[ℂ] Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra :=
  (AlgEquiv.ofBijective (scalarValues G V) (bijective_scalarValues G V)).symm.toAlgHom

/-- The section of the function of a section. -/
theorem valuesInv_scalarValues (a : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra) :
    valuesInv G V (scalarValues G V a) = a :=
  (AlgEquiv.ofBijective (scalarValues G V) (bijective_scalarValues G V)).symm_apply_apply a

/-- A function of two variables on the compactifications, in the algebra in which products are
compared. -/
def pairAmbient : C(OnePoint V, C(OnePoint W, ℂ)) →ₐ[ℂ]
    Pairing.Ambient ℂ (trivialTwisting G V ℂ) (trivialTwisting G W ℂ) :=
  ((valuesInv G V).comp ((evalHom (∞ : OnePoint W)).compLeftContinuous ℂ
    (continuous_eval_const _))).prod
    (((valuesInv G W).comp (evalHom (∞ : OnePoint V))).prod
      (AlgHom.pi fun p => AlgHom.pi fun q =>
        (Algebra.ofId ℂ (ℂ →L[ℂ] ℂ)).comp
          ((evalHom (q.1 : OnePoint W)).comp (evalHom (p.1 : OnePoint V)))))

variable {G V W}

/-- The value of a section at a frame is the scalar of the function. -/
theorem apply_eq_algebraMap_scalarValues (s : (trivialTwisting G V ℂ).sectionAlgebra)
    (p : (trivialProjectiveRep G ℂ).Frames V) :
    algebraMap ℂ (ℂ →L[ℂ] ℂ) (scalarValues G V (s : Unitization ℂ _) (p.1 : OnePoint V)) =
      s.1 p := by
  have h : scalarValues G V (s : Unitization ℂ _) (p.1 : OnePoint V) = s.1 p 1 := by
    refine (valueAt_apply _ _ _).trans ?_
    rw [Unitization.fst_inr, Unitization.snd_inr, zero_add]
    exact congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) ((trivialTwisting G V ℂ).apply_eq_of_proj_eq s rfl)
  refine ContinuousLinearMap.ext_ring ?_
  rw [h, Algebra.algebraMap_eq_smul_one]
  simp

/-- The functions of the first variable are the sections of the first factor. -/
theorem pairAmbient_scalarFun (a : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra) :
    pairAmbient G V W (scalarFun C(OnePoint W, ℂ) V (scalarValues G V a)) =
      Unitization.lift (trivialPairing G V W).ofLeft a := by
  refine DFunLike.congr_fun (Unitization.algHom_ext'' (R := ℂ)
    (φ := (pairAmbient G V W).comp ((scalarFun C(OnePoint W, ℂ) V).comp (scalarValues G V)))
    (ψ := Unitization.lift (trivialPairing G V W).ofLeft) fun s => ?_) a
  have h : Unitization.lift (trivialPairing G V W).ofLeft (s : Unitization ℂ _) =
      (trivialPairing G V W).ofLeft s := by simp [Unitization.lift_apply]
  refine Eq.trans ?_ h.symm
  refine Prod.ext ?_ (Prod.ext ?_ (funext fun p => funext fun q => ?_))
  · exact valuesInv_scalarValues G V _
  · change valuesInv G W (algebraMap ℂ C(OnePoint W, ℂ)
      (scalarValues G V (s : Unitization ℂ _) ∞)) = 0
    rw [scalarValues_infty, Unitization.fst_inr, map_zero, map_zero]
  · exact apply_eq_algebraMap_scalarValues s p

/-- The functions of the second variable are the sections of the second factor. -/
theorem pairAmbient_constAlgHom (b : Unitization ℂ (trivialTwisting G W ℂ).sectionAlgebra) :
    pairAmbient G V W (constAlgHom (scalarValues G W b)) =
      Unitization.lift (trivialPairing G V W).ofRight b := by
  refine DFunLike.congr_fun (Unitization.algHom_ext'' (R := ℂ)
    (φ := (pairAmbient G V W).comp ((constAlgHom (X := V)).comp (scalarValues G W)))
    (ψ := Unitization.lift (trivialPairing G V W).ofRight) fun s => ?_) b
  have h : Unitization.lift (trivialPairing G V W).ofRight (s : Unitization ℂ _) =
      (trivialPairing G V W).ofRight s := by simp [Unitization.lift_apply]
  refine Eq.trans ?_ h.symm
  refine Prod.ext ?_ (Prod.ext ?_ (funext fun p => funext fun q => ?_))
  · change valuesInv G V (algebraMap ℂ C(OnePoint V, ℂ)
      (scalarValues G W (s : Unitization ℂ _) ∞)) = 0
    rw [scalarValues_infty, Unitization.fst_inr, map_zero, map_zero]
  · exact valuesInv_scalarValues G W _
  · refine (apply_eq_algebraMap_scalarValues s q).trans (ContinuousLinearMap.ext_ring ?_)
    change s.1 q 1 = (algebraMap ℂ (ℂ →L[ℂ] ℂ) (s.1 q 1)) 1
    rw [Algebra.algebraMap_eq_smul_one]
    simp

/-- The functions on the product are the sections of the target. -/
theorem pairAmbient_collapseCurry [LocallyCompactSpace V] [LocallyCompactSpace W]
    (c : Unitization ℂ (trivialTwisting G (V × W) ℂ).sectionAlgebra) :
    pairAmbient G V W (collapseCurry V W (scalarValues G (V × W) c)) =
      Unitization.lift (trivialPairing G V W).ofTarget c := by
  refine DFunLike.congr_fun (Unitization.algHom_ext'' (R := ℂ)
    (φ := (pairAmbient G V W).comp ((collapseCurry V W).comp (scalarValues G (V × W))))
    (ψ := Unitization.lift (trivialPairing G V W).ofTarget) fun s => ?_) c
  have h : Unitization.lift (trivialPairing G V W).ofTarget (s : Unitization ℂ _) =
      (trivialPairing G V W).ofTarget s := by simp [Unitization.lift_apply]
  refine Eq.trans ?_ h.symm
  refine Prod.ext ?_ (Prod.ext ?_ (funext fun p => funext fun q => ?_))
  · change valuesInv G V ((evalHom (∞ : OnePoint W)).compLeftContinuous ℂ _
      (collapseCurry V W (scalarValues G (V × W) (s : Unitization ℂ _)))) = 0
    rw [← map_zero (valuesInv G V)]
    refine congrArg _ (ContinuousMap.ext fun z => ?_)
    change scalarValues G (V × W) (s : Unitization ℂ _) (onePointCollapse V W (z, ∞)) = 0
    rw [onePointCollapse_infty_right, scalarValues_infty, Unitization.fst_inr]
  · change valuesInv G W (collapseCurry V W (scalarValues G (V × W) (s : Unitization ℂ _)) ∞) = 0
    rw [← map_zero (valuesInv G W)]
    refine congrArg _ (ContinuousMap.ext fun z => ?_)
    change scalarValues G (V × W) (s : Unitization ℂ _) (onePointCollapse V W (∞, z)) = 0
    rw [onePointCollapse_infty_left, scalarValues_infty, Unitization.fst_inr]
  · exact apply_eq_algebraMap_scalarValues s ((trivialPairing G V W).frame p q)

/-- A function of two variables is a sum of functions of one variable and one that vanishes at
infinity in each. -/
theorem pairAmbient_mem [LocallyCompactSpace V] [LocallyCompactSpace W]
    (F : C(OnePoint V, C(OnePoint W, ℂ))) :
    pairAmbient G V W F ∈ (trivialPairing G V W).productAlgebra := by
  let f₁ : C(OnePoint V, ℂ) := (evalHom (∞ : OnePoint W)).compLeftContinuous ℂ
    (continuous_eval_const _) F
  let R : C(OnePoint V, C(OnePoint W, ℂ)) := F - scalarFun C(OnePoint W, ℂ) V f₁ -
    (constAlgHom (F ∞) - algebraMap ℂ _ (F ∞ ∞))
  have hR : ∀ z w, R z w = F z w - F z ∞ - (F ∞ w - F ∞ ∞) := fun _ _ => rfl
  obtain ⟨f, hf⟩ := AlgAction.exists_zeroAtInfty_of_faces R.uncurry
    (fun w => (hR ∞ w).trans (by ring)) fun z => (hR z ∞).trans (by ring)
  obtain ⟨a, ha⟩ := (bijective_scalarValues G V).2 f₁
  obtain ⟨b, hb⟩ := (bijective_scalarValues G W).2 (F ∞ - algebraMap ℂ _ (F ∞ ∞))
  obtain ⟨c, hc⟩ := (bijective_scalarValues G (V × W)).2 (OnePoint.continuousMapMk f.1 0 (by
    rw [coclosedCompact_eq_cocompact]
    exact f.2))
  have hRc : R = collapseCurry V W (scalarValues G (V × W) c) := by
    rw [hc]
    refine ContinuousMap.ext fun z => ContinuousMap.ext fun w => ?_
    rw [collapseCurry_apply]
    induction z using OnePoint.rec with
    | infty =>
      rw [onePointCollapse_infty_left]
      exact (hR ∞ w).trans (by ring : _ = (0 : ℂ))
    | coe v =>
      induction w using OnePoint.rec with
      | infty =>
        rw [onePointCollapse_infty_right]
        exact (hR v ∞).trans (by ring : _ = (0 : ℂ))
      | coe w => exact (hf v w).symm
  have hF : F = scalarFun C(OnePoint W, ℂ) V (scalarValues G V a) +
      constAlgHom (scalarValues G W b) + collapseCurry V W (scalarValues G (V × W) c) := by
    rw [ha, hb, ← hRc]
    refine ContinuousMap.ext fun z => ContinuousMap.ext fun w => ?_
    change F z w = F z ∞ + (F ∞ w - F ∞ ∞) + R z w
    rw [hR]
    ring
  rw [hF, map_add, map_add, pairAmbient_scalarFun, pairAmbient_constAlgHom,
    pairAmbient_collapseCurry]
  refine add_mem (add_mem ?_ ?_) ?_
  · exact le_sup_left (b := (Unitization.lift (trivialPairing G V W).ofTarget).range)
      (le_sup_left (b := (Unitization.lift (trivialPairing G V W).ofRight).range) ⟨a, rfl⟩)
  · exact le_sup_left (b := (Unitization.lift (trivialPairing G V W).ofTarget).range)
      (le_sup_right (a := (Unitization.lift (trivialPairing G V W).ofLeft).range) ⟨b, rfl⟩)
  · exact le_sup_right (a := (Unitization.lift (trivialPairing G V W).ofLeft).range ⊔
      (Unitization.lift (trivialPairing G V W).ofRight).range) ⟨c, rfl⟩

variable (G V W) in
/-- A function of two variables on the compactifications, in the algebra of products. -/
def pairSection [LocallyCompactSpace V] [LocallyCompactSpace W] :
    C(OnePoint V, C(OnePoint W, ℂ)) →ₐ[ℂ] (trivialPairing G V W).productAlgebra :=
  (pairAmbient G V W).codRestrict _ pairAmbient_mem

/-- A function on the compactification and its section move together. -/
theorem valuesInv_action (g : G) (F : C(OnePoint V, ℂ)) :
    valuesInv G V (onePointAction V (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g F) =
      (trivialTwisting G V ℂ).action g (valuesInv G V F) := by
  obtain ⟨a, rfl⟩ := (bijective_scalarValues G V).2 F
  rw [← scalarValues_action, valuesInv_scalarValues, valuesInv_scalarValues]

variable [LocallyCompactSpace V] [LocallyCompactSpace W]

/-- The algebra of products and the functions of two variables move together. -/
theorem pairSection_action (g : G) (F : C(OnePoint V, C(OnePoint W, ℂ))) :
    pairSection G V W (onePointAction V (onePointAction W (1 : G →* (ℂ →ₐ[ℂ] ℂ))
        fun _ => continuous_id) (continuous_onePointAction W (1 : G →* (ℂ →ₐ[ℂ] ℂ))
          fun _ => continuous_id) g F) =
      (trivialPairing G V W).productAction g (pairSection G V W F) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ (funext fun p => funext fun q => ?_)))
  · refine Eq.trans ?_ (valuesInv_action g ((evalHom (∞ : OnePoint W)).compLeftContinuous ℂ
      (continuous_eval_const _) F))
    exact congrArg (valuesInv G V) (ContinuousMap.ext fun z => rfl)
  · refine Eq.trans ?_ (valuesInv_action g (F ∞))
    exact congrArg (valuesInv G W) (ContinuousMap.ext fun z => rfl)
  · rfl

/-- A map that takes scalar functions and constants to two commuting maps takes exterior products to
products. -/
theorem map_exteriorMul_eq_cross {G A B D R X : Type*} [Group G] [TopologicalSpace G]
    [Semiring A] [Algebra ℂ A] [Semiring B] [Algebra ℂ B] [Semiring D] [Algebra ℂ D]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [NormedRing R]
    [NormedAlgebra ℂ R] {α : G →* (A →ₐ[ℂ] A)} {β : G →* (B →ₐ[ℂ] B)} {δ : G →* (D →ₐ[ℂ] D)}
    {σ : G →* (R →ₐ[ℂ] R)} (i : CommutingMaps α β δ) (φ : C(OnePoint X, R) →ₐ[ℂ] D)
    {hσ : ∀ g, Continuous (σ g)} (hφ : ∀ g F, φ (onePointAction X σ hσ g F) = δ g (φ F))
    (l : A →ₐ[ℂ] C(OnePoint X, ℂ)) (hl : ∀ g a, l (α g a) =
      onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g (l a))
    (r : B →ₐ[ℂ] R) (hr : ∀ g b, r (β g b) = σ g (r b))
    (hfl : ∀ a, φ (scalarFun R X (l a)) = i.left a) (hfr : ∀ b, φ (constAlgHom (r b)) = i.right b)
    (x : equivariantK0 α) (y : equivariantK0 β) :
    equivariantK0.map φ hφ (exteriorMul X σ hσ (equivariantK0.map l hl x)
      (equivariantK0.map r hr y)) = equivariantK0.cross i x y := by
  have h := isCommutingPair_scalarFun X σ hσ
  have h₁ : IsCommutingPair (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) σ δ
      (φ.comp (scalarFun R X)) (φ.comp (constAlgHom (X := X))) :=
    ⟨fun a b => (h.commute a b).map φ,
      fun g a => (congrArg φ (h.equivariant_left g a)).trans (hφ g _),
      fun g b => (congrArg φ (h.equivariant_right g b)).trans (hφ g _)⟩
  have h₂ : IsCommutingPair α β δ ((φ.comp (scalarFun R X)).comp l)
      ((φ.comp (constAlgHom (X := X))).comp r) := by
    rw [show (φ.comp (scalarFun R X)).comp l = i.left from AlgHom.ext hfl,
      show (φ.comp (constAlgHom (X := X))).comp r = i.right from AlgHom.ext hfr]
    exact i.isCommutingPair
  rw [exteriorMul, map_k0Product h φ hφ h₁, k0Product_map h₁ l hl r hr h₂,
    CommutingMaps.cross_eq_k0Product]
  exact k0Product_congr (AlgHom.ext hfl) (AlgHom.ext hfr) _ _ _ _

/-- Exterior multiplication in the algebra of products. -/
theorem map_pairSection_exteriorMul (x : equivariantK0 (trivialTwisting G V ℂ).action)
    (y : equivariantK0 (trivialTwisting G W ℂ).action) :
    equivariantK0.map (pairSection G V W) pairSection_action
      (exteriorMul V (onePointAction W (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        (continuous_onePointAction W (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        (equivariantK0.map (scalarValues G V) scalarValues_action x)
        (equivariantK0.map (scalarValues G W) scalarValues_action y)) =
      equivariantK0.cross (trivialPairing G V W).commutingMaps x y :=
  map_exteriorMul_eq_cross (trivialPairing G V W).commutingMaps _ pairSection_action _
    scalarValues_action _ scalarValues_action (fun a => Subtype.ext (pairAmbient_scalarFun a))
    (fun b => Subtype.ext (pairAmbient_constAlgHom b)) x y

/-- A class of functions on a product is an exterior product if it is one as a class of functions of
two variables. -/
theorem isProduct_of_collapseCurry {x : equivariantK0 (trivialTwisting G V ℂ).action}
    {y : equivariantK0 (trivialTwisting G W ℂ).action}
    {z : equivariantK0 (trivialTwisting G (V × W) ℂ).action}
    (hx : (trivialTwisting G V ℂ).augmentation x = 0)
    (hy : (trivialTwisting G W ℂ).augmentation y = 0)
    (h : equivariantK0.map (collapseCurry V W)
        (collapseCurry_onePointAction V W (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        (equivariantK0.map (scalarValues G (V × W)) scalarValues_action z) =
      exteriorMul V (onePointAction W (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        (continuous_onePointAction W (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        (equivariantK0.map (scalarValues G V) scalarValues_action x)
        (equivariantK0.map (scalarValues G W) scalarValues_action y)) :
    (trivialPairing G V W).IsProduct x y z := by
  have hk : ∀ g a, (collapseCurry V W).comp (scalarValues G (V × W))
      ((trivialTwisting G (V × W) ℂ).action g a) =
      onePointAction V (onePointAction W (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        (continuous_onePointAction W (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) g
        ((collapseCurry V W).comp (scalarValues G (V × W)) a) := fun g a =>
    (congrArg (collapseCurry V W) (scalarValues_action g a)).trans
      (collapseCurry_onePointAction V W (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g _)
  refine (trivialPairing G V W).isProduct_of_map_eq IsHomeomorph.id hx hy (Eq.trans ?_
    ((congrArg (equivariantK0.map (pairSection G V W) pairSection_action) h).trans
      (map_pairSection_exteriorMul x y)))
  rw [k0_map_map_eq (scalarValues G (V × W)) scalarValues_action (collapseCurry V W)
    (collapseCurry_onePointAction V W (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) _ hk
    fun _ => rfl]
  exact (k0_map_map_eq _ hk (pairSection G V W) pairSection_action _
    (trivialPairing G V W).targetMap_action
    (fun c => Subtype.ext (pairAmbient_collapseCurry c)) z).symm

end pair

end KTheory
