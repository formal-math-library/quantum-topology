/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ProductNatural
import Canon.Lemmas.KTheory.FHT.PushOpen

/-!
# Push-forwards along maps of twistings over open embeddings

A map of twistings over an open embedding of the bases extends sections by zero, so it gives a
map of `K_0` with a unit adjoined.  These maps compose, agree with `pushOpen` for the maps of
frames over a map over `X`, agree along isotopies of maps of twistings, and take exterior
products to exterior products.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMap.push`: the map of `K_0`.
* `KTheory.CompactOperatorBundle.IsBundleMap.push_eq_of_isotopy`: invariance under isotopies.
* `KTheory.CompactOperatorBundle.Pairing.IsProduct.push`: products are preserved.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

namespace IsBundleMap

variable {X' X H P' P : Type*} [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P'] [MulAction G P'] [TopologicalSpace P] [MulAction G P]
  {τ' : CompactOperatorBundle G X' H P'} {τ : CompactOperatorBundle G X H P}
  {f : X' → X} {F : P' → P} (hb : IsBundleMap τ' τ f F) (hf : IsOpenEmbedding f)

/-- The extension by zero along a map of twistings, on the algebras of sections. -/
def extendSection : τ'.sectionAlgebra →ₙₐ[ℂ] τ.sectionAlgebra where
  toFun s := hb.extend hf s
  map_smul' c s := _root_.map_smul (hb.extend hf) c s
  map_zero' := _root_.map_zero (hb.extend hf)
  map_add' s t := _root_.map_add (hb.extend hf) s t
  map_mul' s t := _root_.map_mul (hb.extend hf) s t

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The values of the extension. -/
theorem extendSection_val (s : τ'.sectionAlgebra) :
    (hb.extendSection hf s).1 = Function.extend F s.1 0 :=
  rfl

/-- The extension by zero commutes with the translations. -/
theorem extendSection_translate (g : G) (s : τ'.sectionAlgebra) :
    hb.extendSection hf (τ'.translate g s) = τ.translate g (hb.extendSection hf s) :=
  hb.isEquivariant_extend hf g s

/-- The **push-forward along a map of twistings** over an open embedding. -/
def push : equivariantK0 τ'.action →+ equivariantK0 τ.action :=
  equivariantK0.map (sectionUnitMap (hb.extendSection hf))
    (sectionUnitMap_action _ (hb.extendSection_translate hf))

/-- The push-forward depends only on the maps. -/
theorem push_congr {f₁ : X' → X} {F₁ : P' → P} (hb₁ : IsBundleMap τ' τ f₁ F₁)
    (hf₁ : IsOpenEmbedding f₁) (hF : ∀ p, F p = F₁ p) (z : equivariantK0 τ'.action) :
    hb.push hf z = hb₁.push hf₁ z := by
  obtain rfl : F = F₁ := funext hF
  rfl

-- The twisted group and the `K_0` of the Banach algebra of sections agree by unfolding.
set_option maxHeartbeats 1000000 in
/-- The push-forward of a class in a twisted group is in the twisted group. -/
theorem push_mem_twistedK {z : equivariantK0 τ'.action} (hz : z ∈ τ'.twistedK) :
    hb.push hf z ∈ τ.twistedK :=
  (τ.twistedKEquiv
    (AlgAction.k0Map (hb.extend hf) (hb.isEquivariant_extend hf) ⟨z, hz⟩)).2

-- The twisted group and the `K_0` of the Banach algebra of sections agree by unfolding.
set_option maxHeartbeats 1000000 in
/-- **Isotopic maps of twistings have equal push-forwards on the twisted groups.** -/
theorem push_eq_of_isotopy {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [PreconnectedSpace T] {j : T → X' → X} {F : T → P' → P}
    (hb : ∀ t, IsBundleMap τ' τ (j t) (F t)) (hj : ∀ t, IsOpenEmbedding (j t))
    (hF : Continuous fun q : P' × T => F q.2 q.1)
    (hJ : IsOpenEmbedding fun q : X' × T => (j q.2 q.1, q.2))
    {z : equivariantK0 τ'.action} (hz : z ∈ τ'.twistedK) (s t : T) :
    (hb s).push (hj s) z = (hb t).push (hj t) z := by
  have h := AlgAction.k0Map_eq_of_homotopy (fun t => (hb t).extend (hj t))
    (fun σ => IsBundleMap.continuous_extend_of_isotopy hb hj hF hJ σ)
    (fun t => (hb t).isEquivariant_extend (hj t)) s t
  exact congrArg Subtype.val (DFunLike.congr_fun h ⟨z, hz⟩)

variable {X'' P'' : Type*} [TopologicalSpace X''] [MulAction G X''] [ContinuousSMul G X'']
  [T2Space X'] [TopologicalSpace P''] [MulAction G P''] {τ'' : CompactOperatorBundle G X'' H P''}
  {f' : X'' → X'} {F' : P'' → P'} (hb' : IsBundleMap τ'' τ' f' F') (hf' : IsOpenEmbedding f')

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The extension along a composite is the composite of the extensions. -/
theorem extendSection_comp (s : τ''.sectionAlgebra) :
    hb.extendSection hf (hb'.extendSection hf' s) =
      (hb.comp hb').extendSection (hf.comp hf') s := by
  have hF := (hb.isOpenEmbedding hf).injective
  have hF' := (hb'.isOpenEmbedding hf').injective
  refine Subtype.ext (funext fun p => ?_)
  simp only [extendSection_val]
  by_cases h : ∃ q, F q = p
  · obtain ⟨q, rfl⟩ := h
    rw [hF.extend_apply]
    by_cases h' : ∃ r, F' r = q
    · obtain ⟨r, rfl⟩ := h'
      rw [hF'.extend_apply]
      exact ((hF.comp hF').extend_apply _ _ r).symm
    · exact (Function.extend_apply' _ _ _ h').trans
        (Function.extend_apply' (f := F ∘ F') s.1 0 (F q) fun ⟨r, hr⟩ => h' ⟨r, hF hr⟩).symm
  · exact (Function.extend_apply' _ _ _ h).trans
      (Function.extend_apply' (f := F ∘ F') s.1 0 p fun ⟨r, hr⟩ => h ⟨F' r, hr⟩).symm

/-- The push-forward along a composite is the composite of the push-forwards. -/
theorem push_push (z : equivariantK0 τ''.action) :
    hb.push hf (hb'.push hf' z) = (hb.comp hb').push (hf.comp hf') z := by
  refine k0_map_map_eq _ _ _ _ _ _ (fun r => ?_) z
  have he : ((Unitization.inrNonUnitalAlgHom ℂ τ.sectionAlgebra).comp
      (hb.extendSection hf)).comp (hb'.extendSection hf') =
      (Unitization.inrNonUnitalAlgHom ℂ τ.sectionAlgebra).comp
        ((hb.comp hb').extendSection (hf.comp hf')) :=
    NonUnitalAlgHom.ext fun s => congrArg Unitization.inr (hb.extendSection_comp hf hb' hf' s)
  refine (lift_comp_eq _ _ r).symm.trans ?_
  rw [he]
  rfl

end IsBundleMap

section pushOpen

variable {X Y Z H P : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  (a : EquivariantMap G Y X) (b : EquivariantMap G Z X) (j : EquivariantMap G Y Z)
  (hab : ∀ y, b.1 (j.1 y) = a.1 y) (hj : IsOpenEmbedding j.1)

/-- `pushOpen` is the push-forward along the map of frames. -/
theorem pushOpen_eq_push (z : equivariantK0 (τ.pullback a).action) :
    τ.pushOpen a b j hab hj z = (τ.isBundleMap_frameMap a b j hab).push hj z :=
  rfl

end pushOpen

namespace Pairing

variable {X₁ X₂ X X₁' X₂' X' H₁ H₂ H P₁ P₂ P P₁' P₂' P' : Type*}
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X₁'] [MulAction G X₁'] [ContinuousSMul G X₁'] [T2Space X₁']
  [TopologicalSpace X₂'] [MulAction G X₂'] [ContinuousSMul G X₂'] [T2Space X₂']
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X'] [T2Space X']
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₁'] [MulAction G P₁']
  [TopologicalSpace P₂'] [MulAction G P₂'] [TopologicalSpace P'] [MulAction G P']
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  {τ₁' : CompactOperatorBundle G X₁' H₁ P₁'} {τ₂' : CompactOperatorBundle G X₂' H₂ P₂'}
  {τ' : CompactOperatorBundle G X' H P'} {f' : EquivariantMap G (X₁' × X₂') X'}
  {μ : Pairing τ₁ τ₂ τ f} {μ' : Pairing τ₁' τ₂' τ' f'}
  {j₁ : X₁ → X₁'} {j₂ : X₂ → X₂'} {j : X → X'} {F₁ : P₁ → P₁'} {F₂ : P₂ → P₂'} {F : P → P'}

/-- **Push-forwards along compatible maps of twistings take exterior products to exterior
products.** -/
theorem IsProduct.push (hb₁ : IsBundleMap τ₁ τ₁' j₁ F₁) (hb₂ : IsBundleMap τ₂ τ₂' j₂ F₂)
    (hb : IsBundleMap τ τ' j F) (hj₁ : IsOpenEmbedding j₁) (hj₂ : IsOpenEmbedding j₂)
    (hj : IsOpenEmbedding j) (hl : μ'.left = μ.left) (hr : μ'.right = μ.right)
    (hF : ∀ p q, μ'.frame (F₁ p) (F₂ q) = F (μ.frame p q)) (hf' : IsHomeomorph f'.1)
    (hcomm : ∀ y, f'.1 (j₁ y.1, j₂ y.2) = j (f.1 y))
    {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action} {z : equivariantK0 τ.action}
    (h : μ.IsProduct x y z) :
    μ'.IsProduct (hb₁.push hj₁ x) (hb₂.push hj₂ y) (hb.push hj z) :=
  IsProduct.map (isPairingMap_of_extend (φ₁ := hb₁.extendSection hj₁)
      (φ₂ := hb₂.extendSection hj₂) (φ := hb.extendSection hj) hl hr hF
      (mem_range_of_frame_mem_range hb₁ hb₂ hb h.isHomeomorph.surjective hf'.injective hcomm)
      (hb₁.isOpenEmbedding hj₁).injective (hb₂.isOpenEmbedding hj₂).injective
      (hb.isOpenEmbedding hj).injective (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
    hf' (hb₁.extendSection_translate hj₁) (hb₂.extendSection_translate hj₂)
    (hb.extendSection_translate hj) h

end Pairing

end KTheory.CompactOperatorBundle
