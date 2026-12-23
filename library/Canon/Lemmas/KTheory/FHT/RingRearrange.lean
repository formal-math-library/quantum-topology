/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Charts
import Canon.Lemmas.KTheory.FHT.ConstantFrames
import Canon.Lemmas.KTheory.FHT.PairingTransport
import Canon.Lemmas.KTheory.FHT.ProductAssoc
import Canon.Lemmas.KTheory.FHT.ProductComm
import Canon.Lemmas.KTheory.FHT.ThomRank

/-!
# Rebracketing the products at the unit

Over constant twistings the products with untwisted classes commute with one another and with the
products of a multiplicative structure, and all of them with push-forwards.  So the product of
two classes times Thom classes, times the Thom class of the matrices, is the product of the two
classes times the three Thom classes, up to the order of the coordinates.

## Main results

* `KTheory.ConjugationTwisting.isProduct_constSquare_left`: untwisted factors leave the product.
* `KTheory.ConjugationTwisting.constScalar_swap`: untwisted factors commute.
* `KTheory.ConjugationTwisting.pushOpen_rearrange_of_map`: the rearrangement.
-/

open Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory.ConjugationTwisting

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section constant

variable {G H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) H P}
  {Y Y' Z V V' : Type*}
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [T2Space Y]
  [TopologicalSpace Y'] [MulAction G Y'] [ContinuousSMul G Y'] [T2Space Y']
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] [T2Space V]
  [TopologicalSpace V'] [MulAction G V'] [ContinuousSMul G V'] [T2Space V']

omit [T2Space Y] in
/-- A class on a constant twisting, pushed forward along a map, has rank zero with the class. -/
theorem augmentation_pushOpen
    (j : EquivariantMap G Y Z) (hj : IsOpenEmbedding j.1)
    {x : equivariantK0 (τ.pullback (Conjugation.oneMap Y)).action}
    (hx : (τ.pullback (Conjugation.oneMap Y)).augmentation x = 0) :
    (τ.pullback (Conjugation.oneMap Z)).augmentation
      (τ.pushOpen (Conjugation.oneMap Y) (Conjugation.oneMap Z) j (fun _ => rfl) hj x) = 0 :=
  (τ.isBundleMap_frameMap (Conjugation.oneMap Y) (Conjugation.oneMap Z) j
    fun _ => rfl).push_mem_twistedK hj hx

omit [T2Space Y] in
/-- Push-forwards take products with untwisted classes to such products. -/
theorem constScalar_pushOpen (j : EquivariantMap G Y Z) (hj : IsOpenEmbedding j.1)
    {x : equivariantK0 (τ.pullback (Conjugation.oneMap Y)).action}
    {t : equivariantK0 (trivialTwisting G V ℂ).action}
    {z : equivariantK0 (τ.pullback (Conjugation.oneMap (Y × V))).action}
    (h : (constScalar τ Y V).IsProduct x t z) :
    (constScalar τ Z V).IsProduct (τ.pushOpen _ (Conjugation.oneMap Z) j (fun _ => rfl) hj x) t
      (τ.pushOpen _ (Conjugation.oneMap (Z × V))
        (j.prodMap ⟨ContinuousMap.id V, fun _ _ => rfl⟩) (fun _ => rfl)
        (hj.prodMap IsOpenEmbedding.id) z) := by
  have h₂ : IsBundleMap (trivialTwisting G V ℂ) (trivialTwisting G V ℂ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have e := h.push (μ' := constScalar τ Z V) (τ.isBundleMap_frameMap _ _ j fun _ => rfl) h₂
    (τ.isBundleMap_frameMap _ _
      (j.prodMap (⟨ContinuousMap.id V, fun _ _ => rfl⟩ : EquivariantMap G V V)) fun _ => rfl)
    hj IsOpenEmbedding.id (hj.prodMap IsOpenEmbedding.id) rfl rfl (fun _ _ => rfl)
    IsHomeomorph.id fun _ => rfl
  rwa [h₂.push_eq_self _ fun _ => rfl] at e

/-- **An untwisted factor on the right leaves the product.** -/
theorem isProduct_constSquare_right (μ : MultiplicationIso τ)
    {x : equivariantK0 (τ.pullback (Conjugation.oneMap Y)).action}
    {y : equivariantK0 (τ.pullback (Conjugation.oneMap Y')).action}
    {t : equivariantK0 (trivialTwisting G V ℂ).action}
    {a : equivariantK0 (τ.pullback (Conjugation.oneMap (Y × Y'))).action}
    {b : equivariantK0 (τ.pullback (Conjugation.oneMap (Y' × V))).action}
    {z : equivariantK0 (τ.pullback (Conjugation.oneMap ((Y × Y') × V))).action}
    (hxy : (constSquare Y Y' μ).IsProduct x y a) (hyt : (constScalar τ Y' V).IsProduct y t b)
    (h : (constScalar τ (Y × Y') V).IsProduct a t z) :
    (constSquare Y (Y' × V) μ).IsProduct x b (τ.pushOpen _ (Conjugation.oneMap (Y × (Y' × V)))
      (EquivariantMap.prodAssoc G Y Y' V) (fun _ => rfl)
      EquivariantMap.isHomeomorph_prodAssoc.isOpenEmbedding z) := by
  have hb := τ.isBundleMap_frameMap (Conjugation.oneMap ((Y × Y') × V))
    (Conjugation.oneMap (Y × (Y' × V))) (EquivariantMap.prodAssoc G Y Y' V) fun _ => rfl
  refine Pairing.IsProduct.assoc (ν := (constScalar τ (Y × Y') V).mapTarget hb
      (f' := EquivariantMap.prodAssoc G Y Y' V) fun _ => rfl)
    ⟨fun _ _ _ => Subtype.ext rfl, fun _ => rfl, fun _ => rfl,
      fun _ => (AlgHom.commutes μ.right _).symm⟩
    IsHomeomorph.id hxy hyt (h.mapTarget hb (fun _ => rfl)
      EquivariantMap.isHomeomorph_prodAssoc.isOpenEmbedding EquivariantMap.isHomeomorph_prodAssoc)

/-- The change of brackets followed by a regrouping of four factors. -/
def rightToSwap : EquivariantMap G (Y × (Y' × V)) ((Y × V) × Y') :=
  ⟨⟨fun q => ((q.1, q.2.2), q.2.1), by fun_prop⟩, fun _ _ => rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space Y] [T2Space Y']
  [T2Space V] [ContinuousSMul G Y] [ContinuousSMul G Y'] [ContinuousSMul G V] in
/-- The regrouping is a homeomorphism. -/
theorem isHomeomorph_rightToSwap :
    IsHomeomorph (rightToSwap : EquivariantMap G (Y × (Y' × V)) ((Y × V) × Y')).1 :=
  (((Homeomorph.refl Y).prodCongr (Homeomorph.prodComm Y' V)).trans
    (Homeomorph.prodAssoc Y V Y').symm).isHomeomorph

omit [CompactSpace G] [T2Space Y] [T2Space Y'] [T2Space V] in
-- The products over the rearranged spaces agree by unfolding long instance paths.
set_option maxHeartbeats 800000 in
/-- The bracketing behind the move of an untwisted factor on the left. -/
theorem isProduct_constSquare_exchange (μ : MultiplicationIso τ)
    {x : equivariantK0 (τ.pullback (Conjugation.oneMap Y)).action}
    {y : equivariantK0 (τ.pullback (Conjugation.oneMap Y')).action}
    {t : equivariantK0 (trivialTwisting G V ℂ).action}
    {b : equivariantK0 (τ.pullback (Conjugation.oneMap (Y × V))).action}
    {c : equivariantK0 (τ.pullback (Conjugation.oneMap (Y' × V))).action}
    {w : equivariantK0 (τ.pullback (Conjugation.oneMap ((Y × V) × Y'))).action}
    (hxt : (constScalar τ Y V).IsProduct x t b) (hc : (constScalar τ Y' V).IsProduct y t c)
    (hw : (constSquare (Y × V) Y' μ).IsProduct b y w) :
    ((constSquare Y (Y' × V) μ).mapTarget (τ.isBundleMap_frameMap
      (Conjugation.oneMap (Y × (Y' × V))) (Conjugation.oneMap ((Y × V) × Y')) rightToSwap
      fun _ => rfl)
      (f' := rightToSwap) fun _ => rfl).IsProduct x c w := by
  let sw : EquivariantMap G (V × Y') (Y' × V) :=
    ⟨⟨Prod.swap, continuous_swap⟩, fun _ _ => rfl⟩
  have hty : ((constScalar τ Y' V).exchange (f' := sw) fun _ _ => rfl).IsProduct t y c :=
    hc.comm (fun _ _ => rfl) rfl rfl
  have hc' : Pairing.IsAssociated (constScalar τ Y V) (constSquare (Y × V) Y' μ)
      ((constScalar τ Y' V).exchange (f' := sw) fun _ _ => rfl)
      ((constSquare Y (Y' × V) μ).mapTarget (τ.isBundleMap_frameMap
        (Conjugation.oneMap (Y × (Y' × V))) (Conjugation.oneMap ((Y × V) × Y')) rightToSwap
        fun _ => rfl) (f' := rightToSwap) fun _ => rfl) :=
    { frame_eq := fun _ _ _ => Subtype.ext rfl
      left_eq := fun _ => rfl
      middle_eq := fun _ => (AlgHom.commutes μ.left _).trans (AlgHom.commutes μ.right _).symm
      right_eq := fun _ => rfl }
  exact hxt.assoc hc' isHomeomorph_rightToSwap hty hw

-- The products over the rearranged spaces agree by unfolding long instance paths.
set_option maxHeartbeats 800000 in
/-- **An untwisted factor on the left leaves the product.** -/
theorem isProduct_constSquare_left (μ : MultiplicationIso τ)
    {x : equivariantK0 (τ.pullback (Conjugation.oneMap Y)).action}
    {y : equivariantK0 (τ.pullback (Conjugation.oneMap Y')).action}
    {t : equivariantK0 (trivialTwisting G V ℂ).action}
    {a : equivariantK0 (τ.pullback (Conjugation.oneMap (Y × Y'))).action}
    {b : equivariantK0 (τ.pullback (Conjugation.oneMap (Y × V))).action}
    {z : equivariantK0 (τ.pullback (Conjugation.oneMap ((Y × Y') × V))).action}
    (hxy : (constSquare Y Y' μ).IsProduct x y a) (hxt : (constScalar τ Y V).IsProduct x t b)
    (h : (constScalar τ (Y × Y') V).IsProduct a t z) :
    (constSquare (Y × V) Y' μ).IsProduct b y (τ.pushOpen _ (Conjugation.oneMap ((Y × V) × Y'))
      (EquivariantMap.swapRight G Y Y' V) (fun _ => rfl)
      EquivariantMap.isHomeomorph_swapRight.isOpenEmbedding z) := by
  obtain ⟨c, hc⟩ := ((constScalar τ Y' V).existsUnique_isProduct IsHomeomorph.id
    hxy.augmentation_right hxt.augmentation_right).exists
  obtain ⟨w, hw⟩ := ((constSquare (Y × V) Y' μ).existsUnique_isProduct IsHomeomorph.id
    hxt.augmentation_product hxy.augmentation_right).exists
  have h₁ := isProduct_constSquare_exchange μ hxt hc hw
  have h₂ := (isProduct_constSquare_right μ hxy hc h).mapTarget
    (τ.isBundleMap_frameMap (Conjugation.oneMap (Y × (Y' × V)))
      (Conjugation.oneMap ((Y × V) × Y')) rightToSwap fun _ => rfl) (f' := rightToSwap)
    (fun _ => rfl) isHomeomorph_rightToSwap.isOpenEmbedding isHomeomorph_rightToSwap
  have e := h₁.unique h₂
  have hs := push_frameMap_pushOpen τ (Conjugation.oneMap ((Y × Y') × V))
    (Conjugation.oneMap (Y × (Y' × V))) (Conjugation.oneMap ((Y × V) × Y'))
    (EquivariantMap.prodAssoc G Y Y' V) rightToSwap (fun _ => rfl) (fun _ => rfl)
    EquivariantMap.isHomeomorph_prodAssoc.isOpenEmbedding isHomeomorph_rightToSwap.isOpenEmbedding
    (EquivariantMap.swapRight G Y Y' V) (fun _ => rfl) (fun _ => rfl)
    EquivariantMap.isHomeomorph_swapRight.isOpenEmbedding z
  exact (congrArg ((constSquare (Y × V) Y' μ).IsProduct b y) (e.trans hs)).mp hw

/-- The regrouping `(y, a, b) ↦ (y, b, a)` of three factors. -/
def leftToSwap : EquivariantMap G ((Y × V') × V) (Y × (V × V')) :=
  ⟨⟨fun q => (q.1.1, (q.2, q.1.2)), by fun_prop⟩, fun _ _ => rfl⟩

/-- The inverse regrouping. -/
def swapToLeft : EquivariantMap G (Y × (V × V')) ((Y × V') × V) :=
  ⟨⟨fun q => ((q.1, q.2.2), q.2.1), by fun_prop⟩, fun _ _ => rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space Y] [T2Space V]
  [T2Space V'] [ContinuousSMul G Y] [ContinuousSMul G V] [ContinuousSMul G V'] in
/-- The regrouping is a homeomorphism. -/
theorem isHomeomorph_leftToSwap :
    IsHomeomorph (leftToSwap : EquivariantMap G ((Y × V') × V) (Y × (V × V'))).1 :=
  ((Homeomorph.prodAssoc Y V' V).trans
    ((Homeomorph.refl Y).prodCongr (Homeomorph.prodComm V' V))).isHomeomorph

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space Y] [T2Space V]
  [T2Space V'] [ContinuousSMul G Y] [ContinuousSMul G V] [ContinuousSMul G V'] in
/-- The inverse regrouping is a homeomorphism. -/
theorem isHomeomorph_swapToLeft :
    IsHomeomorph (swapToLeft : EquivariantMap G (Y × (V × V')) ((Y × V') × V)).1 :=
  (((Homeomorph.refl Y).prodCongr (Homeomorph.prodComm V V')).trans
    (Homeomorph.prodAssoc Y V' V).symm).isHomeomorph

-- The products over the rearranged spaces agree by unfolding long instance paths.
set_option maxHeartbeats 800000 in
/-- Two untwisted factors are one untwisted factor, in either order. -/
theorem constScalar_bracket {x : equivariantK0 (τ.pullback (Conjugation.oneMap Y)).action}
    {t : equivariantK0 (trivialTwisting G V ℂ).action}
    {s : equivariantK0 (trivialTwisting G V' ℂ).action}
    {p : equivariantK0 (trivialTwisting G (V × V') ℂ).action}
    {a : equivariantK0 (τ.pullback (Conjugation.oneMap (Y × V))).action}
    {z : equivariantK0 (τ.pullback (Conjugation.oneMap ((Y × V) × V'))).action}
    (hp : (trivialPairing G V V').IsProduct t s p)
    (hxt : (constScalar τ Y V).IsProduct x t a)
    (hz : (constScalar τ (Y × V) V').IsProduct a s z) :
    (constScalar τ Y (V × V')).IsProduct x p (τ.pushOpen _ (Conjugation.oneMap (Y × (V × V')))
      (EquivariantMap.prodAssoc G Y V V') (fun _ => rfl)
      EquivariantMap.isHomeomorph_prodAssoc.isOpenEmbedding z) := by
  have hb := τ.isBundleMap_frameMap (Conjugation.oneMap ((Y × V) × V'))
    (Conjugation.oneMap (Y × (V × V'))) (EquivariantMap.prodAssoc G Y V V') fun _ => rfl
  have hc : Pairing.IsAssociated (constScalar τ Y V)
      ((constScalar τ (Y × V) V').mapTarget hb
        (f' := EquivariantMap.prodAssoc G Y V V') fun _ => rfl)
      (trivialPairing G V V') (constScalar τ Y (V × V')) :=
    { frame_eq := fun _ _ _ => Subtype.ext rfl
      left_eq := fun _ => rfl
      middle_eq := fun _ => rfl
      right_eq := fun T => (congrArg (algebraMap ℂ (H →L[ℂ] H))
        (AlgHom.commutes scalarOf (scalarOf T))).symm }
  exact hxt.assoc hc IsHomeomorph.id hp (hz.mapTarget hb (fun _ => rfl)
    EquivariantMap.isHomeomorph_prodAssoc.isOpenEmbedding EquivariantMap.isHomeomorph_prodAssoc)

-- The products over the rearranged spaces agree by unfolding long instance paths.
set_option maxHeartbeats 800000 in
/-- Two untwisted factors in the exchanged order are the same untwisted factor. -/
theorem constScalar_bracket_exchange
    {x : equivariantK0 (τ.pullback (Conjugation.oneMap Y)).action}
    {t : equivariantK0 (trivialTwisting G V ℂ).action}
    {s : equivariantK0 (trivialTwisting G V' ℂ).action}
    {p : equivariantK0 (trivialTwisting G (V × V') ℂ).action}
    {a' : equivariantK0 (τ.pullback (Conjugation.oneMap (Y × V'))).action}
    {z' : equivariantK0 (τ.pullback (Conjugation.oneMap ((Y × V') × V))).action}
    (hp : (trivialPairing G V V').IsProduct t s p)
    (hxs : (constScalar τ Y V').IsProduct x s a')
    (hz' : (constScalar τ (Y × V') V).IsProduct a' t z') :
    (constScalar τ Y (V × V')).IsProduct x p (τ.pushOpen _ (Conjugation.oneMap (Y × (V × V')))
      leftToSwap (fun _ => rfl) isHomeomorph_leftToSwap.isOpenEmbedding z') := by
  let sw : EquivariantMap G (V' × V) (V × V') :=
    ⟨⟨Prod.swap, continuous_swap⟩, fun _ _ => rfl⟩
  have hp' : ((trivialPairing G V V').exchange (f' := sw) fun _ _ => rfl).IsProduct s t p :=
    hp.comm (fun _ _ => rfl) rfl rfl
  have hb' := τ.isBundleMap_frameMap (Conjugation.oneMap ((Y × V') × V))
    (Conjugation.oneMap (Y × (V × V'))) leftToSwap fun _ => rfl
  have hc : Pairing.IsAssociated (constScalar τ Y V')
      ((constScalar τ (Y × V') V).mapTarget hb' (f' := leftToSwap) fun _ => rfl)
      ((trivialPairing G V V').exchange (f' := sw) fun _ _ => rfl)
      (constScalar τ Y (V × V')) :=
    { frame_eq := fun _ _ _ => Subtype.ext rfl
      left_eq := fun _ => rfl
      middle_eq := fun T => (congrArg (algebraMap ℂ (H →L[ℂ] H))
        (AlgHom.commutes scalarOf (scalarOf T))).symm
      right_eq := fun _ => rfl }
  exact hxs.assoc hc IsHomeomorph.id hp' (hz'.mapTarget hb' (fun _ => rfl)
    isHomeomorph_leftToSwap.isOpenEmbedding isHomeomorph_leftToSwap)

-- The products over the rearranged spaces agree by unfolding long instance paths.
set_option maxHeartbeats 800000 in
/-- **Untwisted factors commute.** -/
theorem constScalar_swap {x : equivariantK0 (τ.pullback (Conjugation.oneMap Y)).action}
    {t : equivariantK0 (trivialTwisting G V ℂ).action}
    {s : equivariantK0 (trivialTwisting G V' ℂ).action}
    {a : equivariantK0 (τ.pullback (Conjugation.oneMap (Y × V))).action}
    {z : equivariantK0 (τ.pullback (Conjugation.oneMap ((Y × V) × V'))).action}
    {a' : equivariantK0 (τ.pullback (Conjugation.oneMap (Y × V'))).action}
    {z' : equivariantK0 (τ.pullback (Conjugation.oneMap ((Y × V') × V))).action}
    (hxt : (constScalar τ Y V).IsProduct x t a)
    (hz : (constScalar τ (Y × V) V').IsProduct a s z)
    (hxs : (constScalar τ Y V').IsProduct x s a')
    (hz' : (constScalar τ (Y × V') V).IsProduct a' t z') :
    z' = τ.pushOpen _ (Conjugation.oneMap ((Y × V') × V)) (EquivariantMap.swapRight G Y V V')
      (fun _ => rfl) EquivariantMap.isHomeomorph_swapRight.isOpenEmbedding z := by
  obtain ⟨p, hp⟩ := ((trivialPairing G V V').existsUnique_isProduct IsHomeomorph.id
    hxt.augmentation_right hxs.augmentation_right).exists
  have e := (constScalar_bracket hp hxt hz).unique (constScalar_bracket_exchange hp hxs hz')
  refine (pushOpen_eq_self τ _ (j := ⟨ContinuousMap.id _, fun _ _ => rfl⟩) (fun _ => rfl)
    IsOpenEmbedding.id (fun _ => rfl) z').symm.trans ?_
  rw [← pushOpen_pushOpen τ _ (Conjugation.oneMap (Y × (V × V'))) _ leftToSwap swapToLeft
    (fun _ => rfl) (fun _ => rfl) isHomeomorph_leftToSwap.isOpenEmbedding
    isHomeomorph_swapToLeft.isOpenEmbedding _ (fun _ => rfl) (fun _ => rfl) IsOpenEmbedding.id z',
    ← e]
  exact pushOpen_pushOpen τ _ _ _ _ _ _ _ _ _ _ (fun _ => rfl) _ _ z

/-- The regrouping `(y, y', v, v') ↦ (y, v, y', v')` of four factors. -/
def fourMap : EquivariantMap G (((Y × Y') × V) × V') ((Y × V) × (Y' × V')) :=
  ⟨⟨fun q => ((q.1.1.1, q.1.2), (q.1.1.2, q.2)), by fun_prop⟩, fun _ _ => rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space Y] [T2Space Y']
  [T2Space V] [T2Space V'] [ContinuousSMul G Y] [ContinuousSMul G Y'] [ContinuousSMul G V]
  [ContinuousSMul G V'] in
/-- The regrouping of four factors is an open embedding. -/
theorem isOpenEmbedding_fourMap : IsOpenEmbedding
    (fourMap : EquivariantMap G (((Y × Y') × V) × V') ((Y × V) × (Y' × V'))).1 :=
  (EquivariantMap.isHomeomorph_prodAssoc (G := G) (A := Y × V) (B := Y') (C := V')
    ).isOpenEmbedding.comp ((EquivariantMap.isHomeomorph_swapRight (G := G) (A := Y) (B := Y')
      (C := V)).isOpenEmbedding.prodMap IsOpenEmbedding.id)

-- The products over the rearranged spaces agree by unfolding long instance paths.
set_option maxHeartbeats 800000 in
/-- **Two untwisted factors leave a product.** -/
theorem isProduct_constSquare_both (μ : MultiplicationIso τ)
    {x : equivariantK0 (τ.pullback (Conjugation.oneMap Y)).action}
    {y : equivariantK0 (τ.pullback (Conjugation.oneMap Y')).action}
    {t : equivariantK0 (trivialTwisting G V ℂ).action}
    {s : equivariantK0 (trivialTwisting G V' ℂ).action}
    {a : equivariantK0 (τ.pullback (Conjugation.oneMap (Y × Y'))).action}
    {b : equivariantK0 (τ.pullback (Conjugation.oneMap (Y × V))).action}
    {c : equivariantK0 (τ.pullback (Conjugation.oneMap (Y' × V'))).action}
    {a₁ : equivariantK0 (τ.pullback (Conjugation.oneMap ((Y × Y') × V))).action}
    {a₂ : equivariantK0 (τ.pullback (Conjugation.oneMap (((Y × Y') × V) × V'))).action}
    (hxy : (constSquare Y Y' μ).IsProduct x y a) (hxt : (constScalar τ Y V).IsProduct x t b)
    (hys : (constScalar τ Y' V').IsProduct y s c)
    (h₁ : (constScalar τ (Y × Y') V).IsProduct a t a₁)
    (h₂ : (constScalar τ ((Y × Y') × V) V').IsProduct a₁ s a₂) :
    (constSquare (Y × V) (Y' × V') μ).IsProduct b c (τ.pushOpen _
      (Conjugation.oneMap ((Y × V) × (Y' × V'))) fourMap (fun _ => rfl)
      isOpenEmbedding_fourMap a₂) := by
  have hr := isProduct_constSquare_right μ (isProduct_constSquare_left μ hxy hxt h₁) hys
    (constScalar_pushOpen (EquivariantMap.swapRight G Y Y' V)
      EquivariantMap.isHomeomorph_swapRight.isOpenEmbedding h₂)
  have he := pushOpen_pushOpen τ (Conjugation.oneMap (((Y × Y') × V) × V'))
    (Conjugation.oneMap (((Y × V) × Y') × V')) (Conjugation.oneMap ((Y × V) × (Y' × V')))
    ((EquivariantMap.swapRight G Y Y' V).prodMap ⟨ContinuousMap.id V', fun _ _ => rfl⟩)
    (EquivariantMap.prodAssoc G (Y × V) Y' V') (fun _ => rfl) (fun _ => rfl)
    (EquivariantMap.isHomeomorph_swapRight.isOpenEmbedding.prodMap IsOpenEmbedding.id)
    EquivariantMap.isHomeomorph_prodAssoc.isOpenEmbedding fourMap (fun _ => rfl) (fun _ => rfl)
    isOpenEmbedding_fourMap a₂
  exact (congrArg ((constSquare (Y × V) (Y' × V') μ).IsProduct b c) he).mp hr

variable {W M : Type*} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
  [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M] [T2Space M]

-- The products over the rearranged spaces agree by unfolding long instance paths.
set_option maxHeartbeats 800000 in
/-- **The rearrangement** for any spaces: the product of two classes times untwisted classes,
times a third one, is the product of the classes times the three, pushed forward. -/
theorem pushOpen_rearrange_of_map (μ : MultiplicationIso τ)
    {x : equivariantK0 (τ.pullback (Conjugation.oneMap Y)).action}
    {y : equivariantK0 (τ.pullback (Conjugation.oneMap Y')).action}
    {t : equivariantK0 (trivialTwisting G W ℂ).action}
    {m : equivariantK0 (trivialTwisting G M ℂ).action}
    {a : equivariantK0 (τ.pullback (Conjugation.oneMap (Y × Y'))).action}
    (hxy : (constSquare Y Y' μ).IsProduct x y a)
    (e : EquivariantMap G (Y × Y') Z) (he : IsOpenEmbedding e.1)
    {b : equivariantK0 (τ.pullback (Conjugation.oneMap (Y × W))).action}
    {c : equivariantK0 (τ.pullback (Conjugation.oneMap (Y' × W))).action}
    {u : equivariantK0 (τ.pullback (Conjugation.oneMap (Z × W))).action}
    (hxt : (constScalar τ Y W).IsProduct x t b) (hyt : (constScalar τ Y' W).IsProduct y t c)
    (hu : (constScalar τ Z W).IsProduct
      (τ.pushOpen _ (Conjugation.oneMap Z) e (fun _ => rfl) he a) t u)
    {p : equivariantK0 (τ.pullback (Conjugation.oneMap ((Y × W) × (Y' × W)))).action}
    (hp : (constSquare (Y × W) (Y' × W) μ).IsProduct b c p)
    {pE : equivariantK0 (τ.pullback (Conjugation.oneMap (((Y × W) × (Y' × W)) × M))).action}
    (hpE : (constScalar τ _ M).IsProduct p m pE)
    {uM : equivariantK0 (τ.pullback (Conjugation.oneMap ((Z × W) × M))).action}
    (huM : (constScalar τ _ M).IsProduct u m uM)
    {uF : equivariantK0 (τ.pullback (Conjugation.oneMap (((Z × W) × M) × W))).action}
    (huF : (constScalar τ _ W).IsProduct uM t uF)
    (X : EquivariantMap G (((Y × W) × (Y' × W)) × M) (((Z × W) × M) × W))
    (hX : IsOpenEmbedding X.1)
    (hXv : ∀ q, X.1 q = (((e.1 (q.1.1.1, q.1.2.1), q.1.1.2), q.2), q.1.2.2)) :
    τ.pushOpen (Conjugation.oneMap _) (Conjugation.oneMap _) X (fun _ => rfl) hX pE = uF := by
  have ht := hxt.augmentation_right
  have hm := hpE.augmentation_right
  obtain ⟨a₁, ha₁⟩ := ((constScalar τ (Y × Y') W).existsUnique_isProduct
    IsHomeomorph.id hxy.augmentation_product ht).exists
  obtain ⟨a₂, ha₂⟩ := ((constScalar τ ((Y × Y') × W) W).existsUnique_isProduct
    IsHomeomorph.id ha₁.augmentation_product ht).exists
  obtain ⟨b₂, hb₂⟩ := ((constScalar τ ((Y × Y') × W) M).existsUnique_isProduct
    IsHomeomorph.id ha₁.augmentation_product hm).exists
  obtain ⟨a₃, ha₃⟩ := ((constScalar τ (((Y × Y') × W) × W) M).existsUnique_isProduct
    IsHomeomorph.id ha₂.augmentation_product hm).exists
  obtain ⟨b₃, hb₃⟩ := ((constScalar τ (((Y × Y') × W) × M) W).existsUnique_isProduct
    IsHomeomorph.id hb₂.augmentation_product ht).exists
  let iW : EquivariantMap G W W := ⟨ContinuousMap.id W, fun _ _ => rfl⟩
  let iM : EquivariantMap G M M := ⟨ContinuousMap.id M, fun _ _ => rfl⟩
  have eP := Pairing.IsProduct.unique (μ := constSquare (Y × W) (Y' × W) μ) hp
    (isProduct_constSquare_both μ hxy hxt hyt ha₁ ha₂)
  subst eP
  have hB := constScalar_pushOpen (τ := τ) fourMap isOpenEmbedding_fourMap ha₃
  have eE := Pairing.IsProduct.unique (μ := constScalar τ ((Y × W) × (Y' × W)) M) hpE hB
  subst eE
  have hD := constScalar_pushOpen (τ := τ) e he ha₁
  have eU := Pairing.IsProduct.unique (μ := constScalar τ Z W) hu hD
  subst eU
  have hi := he.prodMap (IsOpenEmbedding.id (X := W))
  have hD' := constScalar_pushOpen (τ := τ) (e.prodMap iW) hi hb₂
  have eM := Pairing.IsProduct.unique (μ := constScalar τ (Z × W) M) huM hD'
  subst eM
  have hj := hi.prodMap (IsOpenEmbedding.id (X := M))
  have hD'' := constScalar_pushOpen (τ := τ) ((e.prodMap iW).prodMap iM) hj hb₃
  have eF := Pairing.IsProduct.unique (μ := constScalar τ ((Z × W) × M) W) huF hD''
  subst eF
  have eS := constScalar_swap ha₂ ha₃ hb₂ hb₃
  subst eS
  let l := EquivariantMap.compMap (((e.prodMap iW).prodMap iM).prodMap iW)
    (EquivariantMap.swapRight G ((Y × Y') × W) W M)
  have hl : IsOpenEmbedding l.1 := (hj.prodMap IsOpenEmbedding.id).comp
    (EquivariantMap.isHomeomorph_swapRight (G := G) (A := (Y × Y') × W) (B := W)
      (C := M)).isOpenEmbedding
  have e₁ := pushOpen_pushOpen τ (Conjugation.oneMap ((((Y × Y') × W) × W) × M))
    (Conjugation.oneMap (((Y × W) × (Y' × W)) × M)) (Conjugation.oneMap (((Z × W) × M) × W))
    (fourMap.prodMap iM) X (fun _ => rfl) (fun _ => rfl)
    (isOpenEmbedding_fourMap.prodMap IsOpenEmbedding.id) hX l
    (fun q => (hXv ((fourMap.prodMap iM).1 q)).symm)
    (fun _ => rfl) hl a₃
  have e₂ := pushOpen_pushOpen τ (Conjugation.oneMap ((((Y × Y') × W) × W) × M))
    (Conjugation.oneMap ((((Y × Y') × W) × M) × W)) (Conjugation.oneMap (((Z × W) × M) × W))
    (EquivariantMap.swapRight G ((Y × Y') × W) W M) (((e.prodMap iW).prodMap iM).prodMap iW)
    (fun _ => rfl) (fun _ => rfl) EquivariantMap.isHomeomorph_swapRight.isOpenEmbedding
    (hj.prodMap IsOpenEmbedding.id) l (fun _ => rfl) (fun _ => rfl) hl a₃
  exact e₁.trans e₂.symm

end constant

end KTheory.ConjugationTwisting

end
