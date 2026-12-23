/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass
import Canon.Lemmas.KTheory.Banach.FaceProduct
import Canon.Lemmas.KTheory.FHT.Charts
import Canon.Lemmas.KTheory.FHT.PairingTransport
import Canon.Lemmas.KTheory.FHT.ProductAssoc
import Canon.Lemmas.KTheory.FHT.PushforwardRestrict
import Canon.Lemmas.KTheory.ScalarTwisting
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.Maps

/-!
# Exterior products with untwisted classes

The products of a twisted class with two untwisted classes are its products with their product.
Over a fixed point of the second factor the product with an untwisted class is the multiple by the
class of representations to which the untwisted class restricts.

## Main results

* `KTheory.CompactOperatorBundle.isProduct_scalarPairing_assoc`: associativity.
* `KTheory.CompactOperatorBundle.slicePull_of_isProduct`: the restriction to a fixed point.
-/

noncomputable section

open Topology

namespace KTheory

/-- A map of algebras that is the identity on the first of two commuting factors and a number on the
second takes the products to multiples by classes of representations. -/
theorem map_eq_repAct_of_cross {G R S D T : Type*} [Group G] [TopologicalSpace G] [Semiring R]
    [Algebra ℂ R] [Semiring S] [Algebra ℂ S] [Semiring D] [Algebra ℂ D] [Semiring T] [Algebra ℂ T]
    {α : G →* (R →ₐ[ℂ] R)} {β : G →* (S →ₐ[ℂ] S)} {δ : G →* (D →ₐ[ℂ] D)} {γ : G →* (T →ₐ[ℂ] T)}
    (i : CommutingMaps α β δ) {t : T →ₐ[ℂ] D} (ht : ∀ g u, t (γ g u) = δ g (t u)) {Ψ : D →ₐ[ℂ] R}
    (hΨ : ∀ g u, Ψ (δ g u) = α g (Ψ u)) {e : S →ₐ[ℂ] ℂ}
    (he : ∀ g u, e (β g u) = (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (e u)) (hl : ∀ a, Ψ (i.left a) = a)
    (hr : ∀ b, Ψ (i.right b) = algebraMap ℂ R (e b)) {p : T →ₐ[ℂ] R}
    (hp : ∀ g u, p (γ g u) = α g (p u)) (hpt : ∀ u, Ψ (t u) = p u) {x : equivariantK0 α}
    {y : equivariantK0 β} {z : equivariantK0 γ}
    (h : equivariantK0.map t ht z = equivariantK0.cross i x y) :
    equivariantK0.map p hp z = repAct (equivariantK0.map e he y) x := by
  have h₁ : IsCommutingPair α β α (AlgHom.id ℂ R) ((Algebra.ofId ℂ R).comp e) :=
    ⟨fun a b => (Algebra.commutes (e b) a).symm, fun _ _ => rfl, fun g b =>
      (congrArg (algebraMap ℂ R) (he g b)).trans ((α g).commutes _).symm⟩
  have h₂ : IsCommutingPair β α α ((Algebra.ofId ℂ R).comp e) (AlgHom.id ℂ R) :=
    ⟨fun b a => Algebra.commutes (e b) a, h₁.equivariant_right, fun _ _ => rfl⟩
  have h₃ : IsCommutingPair α β α (Ψ.comp i.left) (Ψ.comp i.right) := by
    rwa [show Ψ.comp i.left = AlgHom.id ℂ R from AlgHom.ext hl,
      show Ψ.comp i.right = (Algebra.ofId ℂ R).comp e from AlgHom.ext hr]
  rw [← k0_map_map_eq t ht Ψ hΨ p hp hpt, h, i.cross_eq_k0Product, map_k0Product _ Ψ hΨ h₃,
    k0Product_congr (AlgHom.ext hl) (AlgHom.ext hr) h₃ h₁, repAct,
    k0Product_map_left _ h₂ e he fun _ => rfl, k0Product_comm]

namespace CompactOperatorBundle

section slice

variable {G Y Z V H Q Q' : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace Q] [MulAction G Q]
  [TopologicalSpace Q'] [MulAction G Q'] {τ : CompactOperatorBundle G Y H Q}
  {σ : CompactOperatorBundle G Z H Q'} {f : EquivariantMap G (Y × V) Z}

variable (τ) in
/-- The value of a function at a point, as a constant section with a unit adjoined. -/
def constantAt (v : V) :
    (trivialTwisting G V ℂ).sectionAlgebra →ₙₐ[ℂ] Unitization ℂ τ.sectionAlgebra :=
  (AlgHom.toNonUnitalAlgHom ((Algebra.ofId ℂ _).comp scalarOf)).comp
    ((trivialTwisting G V ℂ).sectionEval (v, Frame.one))

variable (τ) in
/-- The value of a function with a unit adjoined at a point, as a constant. -/
theorem lift_constantAt (v : V) (b : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra) :
    Unitization.lift (constantAt τ v) b =
      algebraMap ℂ _ ((trivialTwisting G V ℂ).valueAt (v, Frame.one) b) := by
  refine DFunLike.congr_fun (Unitization.algHom_ext'' (R := ℂ)
    (φ := Unitization.lift (constantAt τ v))
    (ψ := (Algebra.ofId ℂ _).comp ((trivialTwisting G V ℂ).valueAt (v, Frame.one))) fun s => ?_) b
  have h : (trivialTwisting G V ℂ).valueAt (v, Frame.one) (s : Unitization ℂ _) =
      scalarOf (s.1 (v, Frame.one)) := by
    refine (valueAt_apply _ _ _).trans ?_
    rw [Unitization.fst_inr, zero_add]
    rfl
  refine Eq.trans ?_ (congrArg (algebraMap ℂ _) h).symm
  simp [Unitization.lift_apply]
  rfl

/-- The restriction to a slice extends to the algebra of products with untwisted functions. -/
theorem Pairing.exists_sliceMap {μ : Pairing τ (trivialTwisting G V ℂ) σ f} (hf : IsHomeomorph f.1)
    (hl : ∀ T, μ.left T = T) (hr : ∀ T, μ.right T = algebraMap ℂ _ (scalarOf T)) (v : V)
    {φ : σ.sectionAlgebra →ₙₐ[ℂ] τ.sectionAlgebra}
    (hφ : ∀ s p, (φ s).1 p = s.1 (μ.frame p (v, Frame.one))) :
    ∃ Ψ : μ.productAlgebra →ₐ[ℂ] Unitization ℂ τ.sectionAlgebra,
      (∀ a, Ψ (μ.commutingMaps.left a) = a) ∧
      (∀ b, Ψ (μ.commutingMaps.right b) =
        algebraMap ℂ _ ((trivialTwisting G V ℂ).valueAt (v, Frame.one) b)) ∧
      ∀ c, Ψ (μ.targetMap c) = sectionUnitMap φ c := by
  let iA := Unitization.inrNonUnitalAlgHom ℂ τ.sectionAlgebra
  have eA : ∀ a p, τ.faceEval (some p) (iA a) = a.1 p := fun a p =>
    (faceEval_some _ p _).trans (by simp [iA])
  have eA' : ∀ a p, τ.faceEval (some p) (iA a) = (μ.ofLeft a).2.2 p (v, Frame.one) := fun a p =>
    (eA a p).trans (hl _).symm
  have eB : ∀ b p, τ.faceEval (some p) (constantAt τ v b) = (μ.ofRight b).2.2 p (v, Frame.one) :=
    fun b p => (AlgHom.commutes _ _).trans (hr _).symm
  have eC : ∀ c p, τ.faceEval (some p) (iA (φ c)) = (μ.ofTarget c).2.2 p (v, Frame.one) :=
    fun c p => (eA _ p).trans (hφ c p)
  have key : ∀ {u w : Unitization ℂ τ.sectionAlgebra}
      {a b : Ambient H τ (trivialTwisting G V ℂ)} {c},
      (∀ p, τ.faceEval (some p) u = a.2.2 p (v, Frame.one)) →
      (∀ p, τ.faceEval (some p) w = b.2.2 p (v, Frame.one)) →
      u.fst * w.fst = 0 → a * b = μ.ofTarget c → u * w = iA (φ c) := fun {u w _ _ c} hu hw h₀ h => by
    refine Unitization.ext h₀ (Subtype.ext (funext fun p => ?_))
    have h₁ := (faceEval_some _ p (u * w)).symm.trans (map_mul _ u w)
    rw [Unitization.fst_mul, h₀, map_zero, zero_add, hu, hw] at h₁
    exact h₁.trans ((hφ c p).trans (apply_frame_of_mul_eq h p _)).symm
  obtain ⟨Φ, hΦl, hΦr, hΦt⟩ := exists_algHom_of_graph μ.ofLeft μ.ofRight μ.ofTarget iA
    (constantAt τ v) (iA.comp φ)
    (fun a b => (μ.exists_mul_eq_ofTarget hf a b 0).1.imp fun c hc =>
      ⟨hc, key (eA' a) (eB b) (zero_mul _) hc⟩)
    (fun a b => (μ.exists_mul_eq_ofTarget hf a b 0).2.1.imp fun c hc =>
      ⟨hc, key (eB b) (eA' a) (mul_zero _) hc⟩)
    (fun a c => (μ.exists_mul_eq_ofTarget hf a 0 c).2.2.1.imp fun _ hc =>
      ⟨hc, key (eA' a) (eC c) (zero_mul _) hc⟩)
    (fun a c => (μ.exists_mul_eq_ofTarget hf a 0 c).2.2.2.1.imp fun _ hc =>
      ⟨hc, key (eC c) (eA' a) (zero_mul _) hc⟩)
    (fun b c => (μ.exists_mul_eq_ofTarget hf 0 b c).2.2.2.2.1.imp fun _ hc =>
      ⟨hc, key (eB b) (eC c) (mul_zero _) hc⟩)
    (fun b c => (μ.exists_mul_eq_ofTarget hf 0 b c).2.2.2.2.2.imp fun _ hc =>
      ⟨hc, key (eC c) (eB b) (zero_mul _) hc⟩)
    (fun z a b c h => μ.decomposition_eq_zero hf.surjective h) μ.productAlgebra rfl
    ⊤ (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
  refine ⟨(Subalgebra.val ⊤).comp Φ, fun a => (hΦl a (μ.commutingMaps.left a).2).trans ?_,
    fun b => (hΦr b (μ.commutingMaps.right b).2).trans ?_, fun c => hΦt c (μ.targetMap c).2⟩
  · simp [iA, Unitization.lift_apply, Unitization.algebraMap_eq_inl,
      Unitization.inl_fst_add_inr_snd_eq]
  · exact lift_constantAt τ v b

/-- **The restriction of a product** with an untwisted class to a slice over a fixed point is the
multiple by the class of representations that the untwisted class restricts to. -/
theorem Pairing.IsProduct.map_slice {μ : Pairing τ (trivialTwisting G V ℂ) σ f}
    (hl : ∀ T, μ.left T = T)
    (hr : ∀ T, μ.right T = algebraMap ℂ _ (scalarOf T)) {v : V} (hv : ∀ g : G, g • v = v)
    {φ : σ.sectionAlgebra →ₙₐ[ℂ] τ.sectionAlgebra}
    (hφ : ∀ s p, (φ s).1 p = s.1 (μ.frame p (v, Frame.one)))
    (hφg : ∀ g s, φ (σ.translate g s) = τ.translate g (φ s)) {x : equivariantK0 τ.action}
    {y : equivariantK0 (trivialTwisting G V ℂ).action} {z : equivariantK0 σ.action}
    (h : μ.IsProduct x y z) :
    equivariantK0.map (sectionUnitMap φ) (sectionUnitMap_action φ hφg) z =
      repAct ((trivialTwisting G V ℂ).restrictPoint (v, Frame.one) hv y) x := by
  obtain ⟨Ψ, hΨl, hΨr, hΨt⟩ := μ.exists_sliceMap h.isHomeomorph hl hr v hφ
  refine map_eq_repAct_of_cross μ.commutingMaps μ.targetMap_action (fun g r => ?_)
    ((trivialTwisting G V ℂ).valueAt_action (p := (v, Frame.one)) hv) hΨl hΨr _ hΨt h.map_eq_cross
  obtain ⟨z, a, b, c, h⟩ := μ.exists_eq_of_mem_productAlgebra h.isHomeomorph r.2
  exact action_comm_of_decomposition μ.commutingMaps.left_comm μ.commutingMaps.right_comm
    μ.targetMap_action (u' := AlgHom.id ℂ _) (v' := Algebra.ofId ℂ _) (w' := AlgHom.id ℂ _)
    (α' := τ.action) (β' := (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (γ' := τ.action)
    (φA := AlgHom.id ℂ _) (φC := sectionUnitMap φ)
    (fun _ _ => rfl) (fun _ _ => (AlgHom.commutes _ _).symm) (fun _ _ => rfl) (fun _ _ => rfl)
    ((trivialTwisting G V ℂ).valueAt_action (p := (v, Frame.one)) hv) (sectionUnitMap_action φ hφg)
    Ψ hΨl hΨr hΨt g (μ.eq_decomposition h)

end slice

section zero

variable {G X Y V H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  (f : EquivariantMap G Y X) {v : V} (hv : ∀ g : G, g • v = v)

include hv in
/-- The frames over the points `(y, v)`, for a fixed point `v`, are those over the points `y`. -/
theorem isBundleMapAlong_slice :
    IsBundleMapAlong (MonoidHom.id G) (τ.pullback f) (τ.pullback (compFst (V := V) f))
      (fun y => (y, v)) (fun p => ⟨((p.1.1, v), p.1.2), p.2⟩) where
  continuous_map := by fun_prop
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g p := Subtype.ext (Prod.ext (Prod.ext rfl (hv g).symm) rfl)

variable (Y) in
/-- The inclusion of a slice is proper. -/
theorem isProperMap_slice [T1Space V] (v : V) : IsProperMap fun y : Y => (y, v) := by
  refine IsClosedEmbedding.isProperMap ⟨isEmbedding_prodMkLeft v, ?_⟩
  convert isClosed_singleton.preimage (continuous_snd (X := Y) (Y := V)) (t := {v}) using 1
  ext ⟨y, w⟩
  simp [eq_comm]

/-- The restriction of classes to the slice over a fixed point of the second factor. -/
def slicePull [T1Space V] : equivariantK0 (τ.pullback (compFst (V := V) f)).action →+
    equivariantK0 (τ.pullback f).action :=
  (τ.isBundleMapAlong_slice f hv).pullClass (isProperMap_slice Y v) continuous_id

/-- **The restriction of a product** with an untwisted class to a fixed point of the second factor
is the multiple by the class of representations that the untwisted class restricts to. -/
theorem slicePull_of_isProduct [T1Space V] {x : equivariantK0 (τ.pullback f).action}
    {y : equivariantK0 (trivialTwisting G V ℂ).action}
    {z : equivariantK0 (τ.pullback (compFst (V := V) f)).action}
    (h : (τ.scalarPairing f).IsProduct x y z) :
    τ.slicePull f hv z =
      repAct ((trivialTwisting G V ℂ).restrictPoint (v, Frame.one) hv y) x :=
  (restrictMap_id_eq_map _ _ _ z).trans (h.map_slice (fun _ => rfl) (fun _ => rfl) hv
    (φ := (τ.isBundleMapAlong_slice f hv).pullSections (isProperMap_slice Y v))
    (fun _ _ => rfl) ((τ.isBundleMapAlong_slice f hv).pullSections_translate _))

end zero

section assoc

attribute [local instance high] pullbackFramesAction

variable {G V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
  {X Y H P : Type*} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  [T2Space V] [T2Space W] [T2Space Y]

/-- Two untwisted factors are one untwisted factor. -/
theorem isProduct_scalarPairing_assoc (f : EquivariantMap G Y X)
    {x : equivariantK0 (τ.pullback f).action}
    {t : equivariantK0 (trivialTwisting G V ℂ).action}
    {s : equivariantK0 (trivialTwisting G W ℂ).action}
    {p : equivariantK0 (trivialTwisting G (V × W) ℂ).action}
    {a : equivariantK0 (τ.pullback (compFst (V := V) f)).action}
    {z : equivariantK0 (τ.pullback (compFst (V := W) (compFst (V := V) f))).action}
    (hp : (trivialPairing G V W).IsProduct t s p)
    (hxt : (τ.scalarPairing f).IsProduct x t a)
    (hz : (τ.scalarPairing (compFst (V := V) f)).IsProduct a s z) :
    (τ.scalarPairing f).IsProduct x p (τ.pushOpen (compFst (V := W) (compFst (V := V) f))
      (compFst (V := V × W) f)
      (EquivariantMap.prodAssoc G Y V W) (fun _ => rfl)
      EquivariantMap.isHomeomorph_prodAssoc.isOpenEmbedding z) := by
  have hb := τ.isBundleMap_frameMap (compFst (V := W) (compFst (V := V) f))
    (compFst (V := V × W) f) (EquivariantMap.prodAssoc G Y V W) fun _ => rfl
  have hc : Pairing.IsAssociated (τ.scalarPairing f)
      ((τ.scalarPairing (compFst (V := V) f)).mapTarget hb
        (f' := EquivariantMap.prodAssoc G Y V W) fun _ => rfl)
      (trivialPairing G V W) (τ.scalarPairing f) :=
    { frame_eq := fun _ _ _ => Subtype.ext rfl
      left_eq := fun _ => rfl
      middle_eq := fun _ => rfl
      right_eq := fun T => (congrArg (algebraMap ℂ (H →L[ℂ] H))
        (AlgHom.commutes scalarOf (scalarOf T))).symm }
  exact .assoc hc IsHomeomorph.id hxt hp (hz.mapTarget hb (fun _ => rfl)
    EquivariantMap.isHomeomorph_prodAssoc.isOpenEmbedding EquivariantMap.isHomeomorph_prodAssoc)

end assoc

end CompactOperatorBundle

end KTheory
