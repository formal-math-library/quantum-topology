/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.PeriodicityRestrict
import Canon.Lemmas.KTheory.FHT.ThomInjective
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.Restriction
import Canon.Lemmas.FurtherProofs.PushForward.ThomHom

/-!
# Exterior multiplication and subgroups

Exterior multiplication by a class of scalar functions that vanishes at infinity commutes with the
change of group.  For a compact group with coherent states it is bijective when it is so for a
subgroup that contains all elements which keep the line of the state.

## Main results

* `KTheory.AlgAction.thomHom_k0Restrict`: the change of group.
* `KTheory.AlgAction.thomHom_bijective_of_restrict`: the reduction to the subgroup.
-/

noncomputable section

open Filter Topology
open scoped OnePoint ZeroAtInfty

namespace KTheory

section Continuity

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  {V : Type*} [TopologicalSpace V] [T2Space V] [MulAction K V] [ContinuousSMul K V]

/-- The action of a compact group on a one-point compactification is continuous. -/
theorem continuous_onePointTranslation :
    Continuous fun q : K × OnePoint V => onePointTranslation V q.1 q.2 := by
  refine continuous_def.2 fun s hs => ?_
  set e : K × V → K × OnePoint V := Prod.map id (↑)
  have he : IsOpenEmbedding e := IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
  have hs' := OnePoint.isOpen_def.1 hs
  have hopen : IsOpen (e '' ((fun q : K × V => q.1 • q.2) ⁻¹' ((↑) ⁻¹' s))) :=
    he.isOpenMap _ (hs'.2.preimage continuous_smul)
  by_cases h : (∞ : OnePoint V) ∈ s
  · set C := (fun q : K × V => q.1⁻¹ • q.2) '' (Set.univ ×ˢ ((↑) ⁻¹' s)ᶜ)
    have hC : IsCompact C := (isCompact_univ.prod (hs'.1 h)).image
      (continuous_fst.inv.smul continuous_snd)
    have hpre : (fun q : K × OnePoint V => onePointTranslation V q.1 q.2) ⁻¹' s =
        e '' ((fun q : K × V => q.1 • q.2) ⁻¹' ((↑) ⁻¹' s)) ∪
          Prod.snd ⁻¹' (((↑) : V → OnePoint V) '' C)ᶜ := by
      ext ⟨k, z⟩
      induction z using OnePoint.rec with
      | infty => simp [h]
      | coe v =>
        refine ⟨fun hv => Or.inl ⟨(k, v), hv, rfl⟩, ?_⟩
        rintro (⟨⟨k', v'⟩, hv, hq⟩ | hv)
        · obtain ⟨rfl, hv'⟩ := Prod.ext_iff.1 hq
          obtain rfl := OnePoint.coe_injective hv'
          exact hv
        · by_contra hk
          exact hv ⟨v, ⟨(k, k • v), ⟨trivial, hk⟩, inv_smul_smul k v⟩, rfl⟩
    rw [hpre]
    exact hopen.union ((OnePoint.isOpen_compl_image_coe.2 ⟨hC.isClosed, hC⟩).preimage
      continuous_snd)
  · have hpre : (fun q : K × OnePoint V => onePointTranslation V q.1 q.2) ⁻¹' s =
        e '' ((fun q : K × V => q.1 • q.2) ⁻¹' ((↑) ⁻¹' s)) := by
      ext ⟨k, z⟩
      induction z using OnePoint.rec <;> simp [e, h]
    rw [hpre]
    exact hopen

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

/-- The action on the functions on a one-point compactification is jointly continuous. -/
theorem continuous_onePointAction_uncurry {σ : K →* (R →ₐ[ℂ] R)} (hσ : ∀ g, Continuous (σ g))
    (hσ' : Continuous fun q : K × R => σ q.1 q.2) :
    Continuous fun q : K × C(OnePoint V, R) => onePointAction V σ hσ q.1 q.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact hσ'.comp ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp
    continuous_fst).eval (continuous_onePointTranslation.comp
      ((continuous_fst.comp continuous_fst).inv.prodMk continuous_snd))))

end Continuity

section ChangeGroup

variable {K H : Type*} [Group K] [TopologicalSpace K] [Group H] [TopologicalSpace H] {φ : H →* K}
  (hφ : Continuous φ) {V : Type*} [TopologicalSpace V] [MulAction K V] [ContinuousConstSMul K V]
  [MulAction H V] [ContinuousConstSMul H V] (hV : ∀ (h : H) (v : V), h • v = φ h • v)
  {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {σ : K →* (R →ₐ[ℂ] R)}
  {hσ : ∀ g, Continuous (σ g)} {τ : H →* (R →ₐ[ℂ] R)} {hτ : ∀ h, Continuous (τ h)}

include hV in
omit [TopologicalSpace K] [TopologicalSpace H] in
/-- The action on the functions on a one-point compactification after a change of group. -/
theorem onePointAction_restrict (he : ∀ h r, AlgHom.id ℂ R (σ (φ h) r) = τ h (AlgHom.id ℂ R r))
    (h : H) (F : C(OnePoint V, R)) : AlgHom.id ℂ _ (onePointAction V σ hσ (φ h) F) =
      onePointAction V τ hτ h (AlgHom.id ℂ _ F) := by
  refine ContinuousMap.ext fun z => (he h _).trans (congrArg (fun w => τ h (F w)) ?_)
  induction z using OnePoint.rec with
  | infty => rfl
  | coe v => exact congrArg _ ((congrArg (· • v) (map_inv φ h).symm).trans (hV h⁻¹ v).symm)

/-- The change of group of classes of scalar functions. -/
def restrictScalarFun : equivariantK0
      (onePointAction V (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) →+
    equivariantK0 (onePointAction V (1 : H →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) :=
  restrictMap (onePointAction_restrict hV fun _ _ => rfl) hφ

/-- The change of group keeps the classes that vanish at infinity. -/
theorem map_infty_restrictScalarFun
    {b : equivariantK0 (onePointAction V (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)}
    (hb : equivariantK0.map (evalHom (∞ : OnePoint V))
      (evalInfty_onePointAction (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) b = 0) :
    equivariantK0.map (evalHom (∞ : OnePoint V))
      (evalInfty_onePointAction (1 : H →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        (restrictScalarFun hφ hV b) = 0 := by
  have h₁ : ∀ h F, (evalHom (∞ : OnePoint V)).comp (AlgHom.id ℂ C(OnePoint V, ℂ))
      (onePointAction V (1 : K →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) (φ h) F) =
        (1 : H →* (ℂ →ₐ[ℂ] ℂ)) h ((evalHom (∞ : OnePoint V)).comp (AlgHom.id ℂ _) F) :=
    fun _ _ => rfl
  have h₂ : ∀ h F, (AlgHom.id ℂ ℂ).comp (evalHom (∞ : OnePoint V))
      (onePointAction V (1 : K →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) (φ h) F) =
        (1 : H →* (ℂ →ₐ[ℂ] ℂ)) h ((AlgHom.id ℂ ℂ).comp (evalHom (∞ : OnePoint V)) F) :=
    fun _ _ => rfl
  refine (map_restrictMap hφ _ _ _ h₁ b).trans ((restrictMap_congr hφ (AlgHom.ext fun _ => rfl)
    h₁ h₂ b).trans ((restrictMap_map hφ _ (evalInfty_onePointAction _ _) (fun _ _ => rfl)
      h₂ b).symm.trans ?_))
  rw [hb, map_zero]

/-- Exterior multiplication commutes with the change of group. -/
theorem restrictMap_exteriorMul
    (he : ∀ h r, AlgHom.id ℂ R (σ (φ h) r) = τ h (AlgHom.id ℂ R r))
    (b : equivariantK0 (onePointAction V (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id))
    (r : equivariantK0 σ) :
    restrictMap (onePointAction_restrict (hσ := hσ) (hτ := hτ) hV he) hφ
        (exteriorMul V σ hσ b r) =
      exteriorMul V τ hτ (restrictScalarFun hφ hV b) (restrictMap he hφ r) :=
  restrictMap_k0Product (h := isCommutingPair_scalarFun V σ hσ)
    (h' := isCommutingPair_scalarFun V τ hτ) hφ (onePointAction_restrict hV he)
    (onePointAction_restrict hV fun _ _ => rfl) he (fun _ => rfl) (fun _ => rfl) b r

end ChangeGroup

namespace AlgAction

variable {K H : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (α : AlgAction K A) {φ : H →* K} (hφ : Continuous φ)
  {V : Type*} [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V] [MulAction K V]
  [ContinuousSMul K V] [MulAction H V] [ContinuousSMul H V]
  (hV : ∀ (h : H) (v : V), h • v = φ h • v)

include hV in
omit [T2Space V] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The two actions of a subgroup on the functions vanishing at infinity agree. -/
theorem isEquivariant_id_comap : ((α.zeroAtInftySpace V).comap φ hφ).IsEquivariant
    ((α.comap φ hφ).zeroAtInftySpace V) (NonUnitalAlgHom.id ℂ C₀(V, A)) := fun h F =>
  ZeroAtInftyContinuousMap.ext fun v => by
    show α.toFun (φ h) (F ((φ h)⁻¹ • v)) = α.toFun (φ h) (F (h⁻¹ • v))
    rw [hV, map_inv]

omit [IsTopologicalGroup K] [IsTopologicalGroup H] in
/-- The change of group of classes over the algebra with a unit adjoined. -/
theorem restrictMap_k0ToL1 (he : ∀ h r, AlgHom.id ℂ _ (α.l1Action (φ h) r) =
      (α.comap φ hφ).l1Action h (AlgHom.id ℂ _ r)) (x : equivariantK0 α.unitAction) :
    restrictMap he hφ (α.k0ToL1 x) = (α.comap φ hφ).k0ToL1 (α.unitK0Restrict φ hφ x) := by
  refine DFunLike.congr_fun (k0_hom_ext
    (φ := (restrictMap he hφ).comp α.k0ToL1)
    (ψ := (α.comap φ hφ).k0ToL1.comp (α.unitK0Restrict φ hφ)) fun P => ?_) x
  simp only [AddMonoidHom.comp_apply, k0ToL1, unitK0Restrict, equivariantK0.map,
    equivariantK0.lift_of, restrictMap_of]
  rfl

/-- The functions on the one-point compactification after a change of group. -/
theorem sectionsHom_k0Restrict (he : ∀ h r, AlgHom.id ℂ _ (α.l1Action (φ h) r) =
      (α.comap φ hφ).l1Action h (AlgHom.id ℂ _ r)) (x : (α.zeroAtInftySpace V).k0) :
    (α.comap φ hφ).sectionsHom V (k0Map (NonUnitalAlgHom.id ℂ C₀(V, A))
        (α.isEquivariant_id_comap hφ hV) ((α.zeroAtInftySpace V).k0Restrict φ hφ x)) =
      restrictMap (onePointAction_restrict (hσ := α.continuous_l1Action)
        (hτ := (α.comap φ hφ).continuous_l1Action) hV he) hφ (α.sectionsHom V x) := by
  rw [sectionsHom, sectionsHom, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    AddSubgroup.coe_subtype, AddSubgroup.coe_subtype, coe_k0Map_k0Restrict]
  have hcomm : (onePointHom (A := A) V).comp (unitMap (NonUnitalAlgHom.id ℂ C₀(V, A))) =
      (AlgHom.id ℂ _).comp (onePointHom (A := A) V) := by
    have h : unitMap (NonUnitalAlgHom.id ℂ C₀(V, A)) = AlgHom.id ℂ _ :=
      AlgHom.ext fun F => by ext <;> simp
    rw [h, AlgHom.comp_id, AlgHom.id_comp]
  have hsq : ∀ k F, (onePointHom (A := A) V).comp (unitMap (NonUnitalAlgHom.id ℂ C₀(V, A)))
        ((α.zeroAtInftySpace V).unitAction (φ k) F) =
      onePointAction V (α.comap φ hφ).l1Action (α.comap φ hφ).continuous_l1Action k
        ((onePointHom (A := A) V).comp (unitMap (NonUnitalAlgHom.id ℂ C₀(V, A))) F) := fun k F =>
    (congrArg _ ((α.isEquivariant_id_comap hφ hV).unitMap k F)).trans
      ((α.comap φ hφ).onePointHom_equivariant V k _)
  have hsq' : ∀ k F, (AlgHom.id ℂ _).comp (onePointHom (A := A) V)
        ((α.zeroAtInftySpace V).unitAction (φ k) F) =
      onePointAction V (α.comap φ hφ).l1Action (α.comap φ hφ).continuous_l1Action k
        ((AlgHom.id ℂ _).comp (onePointHom (A := A) V) F) := fun k F => by
    rw [← hcomm]
    exact hsq k F
  refine (map_restrictMap hφ _ (onePointHom (A := A) V) ((α.comap φ hφ).onePointHom_equivariant V)
    hsq _).trans ((restrictMap_congr hφ hcomm hsq hsq' _).trans ?_)
  exact (restrictMap_map hφ (onePointHom (A := A) V) (α.onePointHom_equivariant V)
    (onePointAction_restrict hV he) hsq' _).symm

variable {b : equivariantK0 (onePointAction V (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)}
  (hb : equivariantK0.map (evalHom (∞ : OnePoint V))
    (evalInfty_onePointAction (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) b = 0)

/-- **Exterior multiplication commutes with the change of group.** -/
theorem thomHom_k0Restrict (y : α.k0) :
    k0Map (NonUnitalAlgHom.id ℂ C₀(V, A)) (α.isEquivariant_id_comap hφ hV)
        ((α.zeroAtInftySpace V).k0Restrict φ hφ (α.thomHom hb y)) =
      (α.comap φ hφ).thomHom (map_infty_restrictScalarFun hφ hV hb) (α.k0Restrict φ hφ y) := by
  refine (α.comap φ hφ).sectionsHom_injective V ?_
  have he : ∀ h r, AlgHom.id ℂ _ (α.l1Action (φ h) r) =
      (α.comap φ hφ).l1Action h (AlgHom.id ℂ _ r) := fun _ _ => rfl
  rw [α.sectionsHom_k0Restrict hφ hV he, sectionsHom_thomHom, sectionsHom_thomHom,
    restrictMap_exteriorMul hφ hV he, α.restrictMap_k0ToL1 hφ he]
  rfl

omit [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MulAction H V] [ContinuousSMul H V] in
/-- The classes of functions vanishing at infinity are killed by the scalar part. -/
theorem map_scalarEmb_sectionsHom (x : (α.zeroAtInftySpace V).k0) :
    equivariantK0.map (scalarEmb A V) (α.scalarEmb_equivariant V) (α.sectionsHom V x) = 0 := by
  have hsplit : ∀ g c, (onePointHom (A := A) V).comp (Algebra.ofId ℂ _)
      ((1 : K →* (ℂ →ₐ[ℂ] ℂ)) g c) = onePointAction V α.l1Action α.continuous_l1Action g
        ((onePointHom (A := A) V).comp (Algebra.ofId ℂ _) c) := fun g c =>
    (congrArg (onePointHom V) (ofId_unitAction (α := α.zeroAtInftySpace V) g c)).trans
      (α.onePointHom_equivariant V g _)
  have hk : ∀ g F, (scalarEmb A V).comp (onePointHom V) ((α.zeroAtInftySpace V).unitAction g F) =
      onePointAction V α.l1Action α.continuous_l1Action g
        ((scalarEmb A V).comp (onePointHom V) F) := fun g F =>
    (congrArg (scalarEmb A V) (α.onePointHom_equivariant V g F)).trans
      (α.scalarEmb_equivariant V g _)
  refine (k0_map_map_eq _ (α.onePointHom_equivariant V) _ _ _ hk (fun _ => rfl) _).trans
    ((k0_map_map_eq (Unitization.fstHom ℂ C₀(V, A)) (α.zeroAtInftySpace V).fstHom_unitAction _
      hsplit _ hk (fun F => (scalarEmb_onePointHom V F).symm) _).symm.trans ?_)
  exact (congrArg _ (show (α.zeroAtInftySpace V).augmentation x = 0 from x.2)).trans (map_zero _)

omit [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MulAction H V] [ContinuousSMul H V] in
/-- A class that is an exterior product is one with a class of rank zero. -/
theorem exists_thomHom_eq {w : equivariantK0 α.l1Action} {z : (α.zeroAtInftySpace V).k0}
    (hw : exteriorMul V α.l1Action α.continuous_l1Action b w = α.sectionsHom V z) :
    ∃ y, α.thomHom hb y = z := by
  set s := equivariantK0.map (l1ScalarEmb (A := A)) α.l1ScalarEmb_equivariant with hs
  have hss : s (s w) = s w := k0_map_map_eq _ α.l1ScalarEmb_equivariant _ α.l1ScalarEmb_equivariant
    _ α.l1ScalarEmb_equivariant (fun r => congrArg (algebraMap ℂ _) (l1Scalar.commutes _)) w
  have hmem : α.k0OfL1 (w - s w) ∈ α.k0 := by
    rw [← map_l1ScalarEmb_k0ToL1_eq_zero_iff, k0ToL1_k0OfL1, ← hs, map_sub, hss, sub_self]
  refine ⟨⟨_, hmem⟩, α.sectionsHom_injective V ?_⟩
  rw [sectionsHom_thomHom, k0ToL1_k0OfL1, map_sub, hw, sub_eq_self, hs,
    ← map_exteriorMul α.l1Action α.continuous_l1Action α.l1Action α.continuous_l1Action b
      l1ScalarEmb continuous_l1ScalarEmb α.l1ScalarEmb_equivariant, hw]
  exact α.map_scalarEmb_sectionsHom z

variable [CompactSpace K] [CompleteSpace A] {S : CoherentStates K}

/-- **Reduction to a subgroup.**  Exterior multiplication is bijective for a compact group with
coherent states when it is so for a subgroup that contains the elements which keep the line of the
state. -/
theorem thomHom_bijective_of_restrict (hS : S.GeneratesUnit)
    (hL : ∀ g, ‖S.overlap g‖ = 1 → g ∈ Set.range φ) (hsum : HasRestrictedSummands φ)
    (h : Function.Bijective
      ((α.comap φ hφ).thomHom (map_infty_restrictScalarFun hφ hV hb))) :
    Function.Bijective (α.thomHom hb) := by
  have he : ∀ h r, AlgHom.id ℂ _ (α.l1Action (φ h) r) =
      (α.comap φ hφ).l1Action h (AlgHom.id ℂ _ r) := fun _ _ => rfl
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun y hy => Subtype.ext ?_
    have h₁ := α.thomHom_k0Restrict hφ hV hb y
    rw [hy, map_zero, map_zero] at h₁
    have h₂ : α.k0Restrict φ hφ y = 0 := h.1 (h₁.symm.trans (map_zero _).symm)
    have h₃ : restrictMap he hφ (α.k0ToL1 y) = 0 := by
      rw [α.restrictMap_k0ToL1 hφ he,
        show α.unitK0Restrict φ hφ y = 0 from congrArg Subtype.val h₂, map_zero]
    rw [← α.k0OfL1_k0ToL1 y, CoherentStates.eq_zero_of_restrictMap_eq_zero hS hL hsum hφ
      α.continuous_l1Action_uncurry he h₃, map_zero]
    rfl
  · intro z
    obtain ⟨x, hx⟩ := h.2 (k0Map (NonUnitalAlgHom.id ℂ C₀(V, A)) (α.isEquivariant_id_comap hφ hV)
      ((α.zeroAtInftySpace V).k0Restrict φ hφ z))
    have h₁ := α.sectionsHom_k0Restrict hφ hV he z
    rw [← hx, sectionsHom_thomHom, exteriorMul, ← k0Product_comm _ (isCommutingPair_constAlgHom V
      (α.comap φ hφ).l1Action (α.comap φ hφ).continuous_l1Action)] at h₁
    obtain ⟨w, hw⟩ := CoherentStates.exists_k0Product_eq hS hL hsum hφ
      (continuous_onePointAction_uncurry α.continuous_l1Action α.continuous_l1Action_uncurry)
      α.continuous_l1Action_uncurry ContinuousMap.continuous_const'
      (isCommutingPair_constAlgHom V α.l1Action α.continuous_l1Action)
      (isCommutingPair_constAlgHom V _ _) (onePointAction_restrict hV he) he
      (onePointAction_restrict hV fun _ _ => rfl) b _ h₁.symm
    refine α.exists_thomHom_eq hb (w := w) ?_
    rw [← hw]
    exact (k0Product_comm _ _ _ _).symm

end AlgAction

end KTheory

end
