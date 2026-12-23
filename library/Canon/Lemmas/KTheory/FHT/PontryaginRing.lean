/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PushforwardAdditive
import Canon.Lemmas.KTheory.FHT.RingProduct
import Canon.Lemmas.KTheory.FHT.TubeProductIff

/-!
# The push-forward from the identity element is a ring homomorphism

For every compact group and every isomorphism over the multiplication the push-forward from the
identity element takes the products of the representation ring to Pontryagin products.

## Main results

* `KTheory.ConjugationTwisting.exists_isProduct_isFibreClass`: the product at the identity.
* `KTheory.ConjugationTwisting.isPontryaginProduct_of_isPushforwardFromOne`: the homomorphism.
-/

noncomputable section

open Topology Metric Set
open scoped Kronecker Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

open CompactOperatorBundle FurtherNotions.RepresentationClass

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
-- Products and conjugations first: the search through the ambient unitary group is slow.
attribute [local instance high] Prod.mulAction Prod.continuousSMul Conjugation.instMulAction
  Conjugation.instContinuousSMulOfIsTopologicalGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {d : ℕ} {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {μ : MultiplicationIso τ}
  {S : SpinOrientation G d} {k l m : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ}
  {W : G →* Matrix (Fin l) (Fin l) ℂ} {U : G →* Matrix (Fin (k * l)) (Fin (k * l)) ℂ}
  {u v w : τ.TwistedKDegree d}

set_option maxHeartbeats 400000 in
-- the twisted groups of the products of points agree by unfolding the pull-backs
/-- **The product of the classes at the identity of two representations is that of their tensor
product.** -/
theorem exists_isProduct_isFibreClass
    (hU : ∀ g, U g = (V g ⊗ₖ W g).reindex finProdFinEquiv finProdFinEquiv)
    {cV cW cU : (fibreTwisting τ).twistedK} (hV : IsFibreClass μ V cV) (hW : IsFibreClass μ W cW)
    (hc : IsFibreClass μ U cU) (e : EquivariantMap G (FixedPoint G × FixedPoint G) (FixedPoint G))
    (he : IsOpenEmbedding e.1) :
    ∃ cP, (constSquare (FixedPoint G) (FixedPoint G) μ).IsProduct cV.1 cW.1 cP ∧
      τ.pushOpen _ (Conjugation.oneMap (FixedPoint G)) e (fun _ => rfl) he cP = cU.1 := by
  obtain ⟨p, π, w, U', hπc, hπ, hw, hs, hU', h⟩ := hc
  have h := isClassFor_of_isRepresentationClass hπ hU' h
  have hb := τ.isBundleMap_frameMap (Conjugation.oneMap (FixedPoint G × FixedPoint G))
    (Conjugation.oneMap (FixedPoint G)) e fun _ => rfl
  have hh : IsHomeomorph e.1 := ⟨e.1.continuous, he.isOpenMap, he.injective,
    fun z => ⟨default, Subsingleton.elim _ _⟩⟩
  have hcP := ((constSquare (FixedPoint G) (FixedPoint G) μ).existsUnique_isProduct
    IsHomeomorph.id cV.2 cW.2).exists
  obtain ⟨cP, hcP⟩ := hcP
  let ν := (constSquare (FixedPoint G) (FixedPoint G) μ).mapTarget hb (f' := e) fun _ => rfl
  have hz := ν.exists_isProduct_isClassFor hh hU (isClassFor_of_isFibreClass hV hπc hπ hw hs)
    (isClassFor_of_isFibreClass hW hπc hπ hw hs)
  obtain ⟨z, hz, hzU⟩ := hz
  have hm := hcP.mapTarget hb (f' := e) (fun _ => rfl) he hh
  refine ⟨cP, hcP, ?_⟩
  rw [τ.pushOpen_eq_push _ _ e (fun _ => rfl) he cP, hm.unique hz]
  have hfr : ν.frame p p = (fibreTwisting τ).act p w :=
    Subtype.ext (Prod.ext (Subsingleton.elim _ _) hw)
  rw [hfr] at hzU
  have hz' := hzU.smulRep (χ := 1) (π := π) fun g v => by
    rw [MonoidHom.one_apply, one_smul]
    exact congrArg (fun T : H →L[ℂ] H => T v) (hs g)
  rw [show smulRep 1 U = U from MonoidHom.ext fun g => one_smul Circle (U g)] at hz'
  have hΦ := exists_addEquiv_isClassFor hπc hπ
  obtain ⟨Φ, hΦ⟩ := hΦ
  have hUc := h.continuous hπc
  exact ((hΦ U hUc z).1 hz').trans ((hΦ U hUc cU.1).1 h).symm

/-- A section of frames on a smaller ball. -/
theorem IsFrameSection.mono {r r' : ℝ} {p : P} {π : G →* unitary (H →L[ℂ] H)}
    {s : lieSubmodule G → P} (hs : IsFrameSection τ r p π s) (h : r' ≤ r) :
    IsFrameSection τ r' p π s where
  continuousOn := hs.continuousOn.mono (ball_subset_ball h)
  proj_eq X hX := hs.proj_eq X (hX.trans_le h)
  map_zero := hs.map_zero
  smul_base := hs.smul_base
  smul_eq g X hX := hs.smul_eq g X (hX.trans_le h)

/-- The push-forwards of two representations have that of their tensor product as product through a
tube. -/
theorem isTubeProduct_kronecker {cV cW cU : (fibreTwisting τ).twistedK}
    (hV : IsFibreClass μ V cV) (hW : IsFibreClass μ W cW) (hUc : IsFibreClass μ U cU)
    (hu : IsFibrePushforward S.lie cV u) (hv : IsFibrePushforward S.lie cW v)
    (hw : IsFibrePushforward S.lie cU w)
    (hU : ∀ g, U g = (V g ⊗ₖ W g).reindex finProdFinEquiv finProdFinEquiv) :
    IsTubeProduct τ μ S u v w := by
  have hu₀ := hu
  refine hu.elim fun jV hu => hu.elim fun hjV hu => hu.elim fun κV hu => ?_
  refine hv.elim fun jW hv => hv.elim fun hjW hv => hv.elim fun κW hv => ?_
  refine hw.elim fun jU hw => hw.elim fun hjU hw => hw.elim fun κU hw => ?_
  refine hUc.elim fun p hp => hp.elim fun π hp => hp.elim fun w₀ hp => hp.elim fun U₀ hp => ?_
  refine (hu₀.exists_isFrameSection hp.2.1).elim fun r₁ h₁ => h₁.2.elim fun s hs => ?_
  refine (exists_injOn_expGroup_ball (G := G)).elim fun r₂ h₂ => ?_
  have hr : 0 < min r₁ r₂ := lt_min h₁.1 h₂.1
  have hs := hs.mono (min_le_left r₁ r₂)
  have hinj := h₂.2.mono (ball_subset_ball (min_le_right r₁ r₂))
  refine (isTubeProduct_of_exchange (d := d) hs hr hinj μ S).elim fun ε hε => ?_
  refine (exists_expEmbedding_of_injOn (d := d) hε.1
    (hinj.mono (ball_subset_ball hε.2.1))).elim fun je hje => ?_
  refine (hs.exists_push_eq hr hε.1 hε.2.1 hje.1 hje.2.1).elim fun κ hκ => hκ.elim fun F hκ =>
    hκ.elim fun hF hκ => ?_
  have hth := S.lie.augmentation_thomClass_eq_zero
  have hM := S.matrices.augmentation_thomClass_eq_zero
  let ν := constScalar τ (FixedPoint G) (ThomSpace G d)
  refine (ν.existsUnique_isProduct IsHomeomorph.id cV.2 hth).exists.elim fun zV hzV => ?_
  refine (ν.existsUnique_isProduct IsHomeomorph.id cW.2 hth).exists.elim fun zW hzW => ?_
  refine (ν.existsUnique_isProduct IsHomeomorph.id cU.2 hth).exists.elim fun zU hzU => ?_
  let e : EquivariantMap G (FixedPoint G × FixedPoint G) (FixedPoint G) := EquivariantMap.fst
  have he : IsOpenEmbedding e.1 := IsOpenEmbedding.of_continuous_injective_isOpenMap
    continuous_fst (fun a b _ => Subsingleton.elim a b) isOpenMap_fst
  refine (exists_isProduct_isFibreClass hU hV hW hUc e he).elim fun cP hcP => ?_
  refine ((constSquare (FixedPoint G × ThomSpace G d) (FixedPoint G × ThomSpace G d)
    μ).existsUnique_isProduct IsHomeomorph.id hzV.augmentation_product
      hzW.augmentation_product).exists.elim fun zP hzP => ?_
  refine ((constScalar τ ((FixedPoint G × ThomSpace G d) × (FixedPoint G × ThomSpace G d))
      (MatrixConj G)).existsUnique_isProduct IsHomeomorph.id
      hzP.augmentation_product hM).exists.elim fun zE hzE => ?_
  refine ((constScalar τ (FixedPoint G × ThomSpace G d)
    (MatrixConj G)).existsUnique_isProduct IsHomeomorph.id
      hzU.augmentation_product hM).exists.elim fun zM hzM => ?_
  refine ((constScalar τ ((FixedPoint G × ThomSpace G d) × MatrixConj G)
    (ThomSpace G d)).existsUnique_isProduct IsHomeomorph.id
      hzM.augmentation_product hth).exists.elim fun zF hzF => ?_
  let X : EquivariantMap G (RingSource G d) (RingTarget G d) :=
    ⟨⟨exchangeHomeomorph G d, (exchangeHomeomorph G d).continuous⟩, fun _ _ => rfl⟩
  have hX : IsOpenEmbedding X.1 := (exchangeHomeomorph G d).isOpenEmbedding
  have hzU' : ν.IsProduct (τ.pushOpen _ (Conjugation.oneMap (FixedPoint G)) e (fun _ => rfl) he cP)
      S.lie.thomClass zU := by
    rw [hcP.2]
    exact hzU
  have hpush := pushOpen_rearrange_of_map μ hcP.1 e he hzV hzW hzU' hzP hzE hzM hzF X hX
    fun q => Prod.ext (Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl) rfl
  have hval : ∀ {c : (fibreTwisting τ).twistedK} {j} (hj : IsOpenEmbedding j.1) (κ' : FibreIso τ j)
      (hf : ∃ f : AdjointSpace G → ℝ, Continuous f ∧ ∀ y, 0 < f y.2.1 ∧ (j.1 y).2 = y.2.2 ∧
        toMatrix G (j.1 y).1.out = NormedSpace.exp (f y.2.1 • y.2.1.out.out))
      (hκ' : ∀ p r, r.1 = 0 → ∃ w : unitary (H →L[ℂ] H),
        (∀ v, (w : H →L[ℂ] H) (κ'.tensor v 1) = v) ∧ (κ'.frame p r).1.2 = τ.act p.1.2 w)
      {x : τ.TwistedKDegree d} (hx : τ.tubularPushforward (EquivariantMap.fst : EquivariantMap G
        (Suspended G (Conjugation G) d) (Conjugation G)) j hj κ' S.lie c = x) {z}
      (hz : ν.IsProduct c.1 S.lie.thomClass z), x.val = hF.push hje.1 z :=
    fun {c j} hj κ' hf hκ' {x} hx {z} hz => (congrArg TwistedKDegree.val (hx.symm.trans
      (tubularPushforward_eq_tubularPushforward hj hje.1 κ' κ hf hje.2.2 hκ' hκ.1 S.lie c))).trans
        (hκ.2.2 S.lie c hz)
  exact hε.2.2 ε hε.1 le_rfl je hje.1 hje.2.1 F hF hκ.2.1 zV zW zU zP zE zM zF hzP hzE hzM hzF X hX
    (fun _ => rfl) hpush u v w (hval hjV κV hu.1 hu.2.1 hu.2.2 hzV)
    (hval hjW κW hv.1 hv.2.1 hv.2.2 hzW) (hval hjU κU hw.1 hw.2.1 hw.2.2 hzU)

/-- The class at the identity depends only on the character. -/
theorem IsFibreClass.of_trace_eq {V : G →* Matrix (Fin k) (Fin k) ℂ}
    {W : G →* Matrix (Fin l) (Fin l) ℂ} {c : (fibreTwisting τ).twistedK} (h : IsFibreClass μ V c)
    (hW : Continuous W) (htr : ∀ g, (W g).trace = (V g).trace) : IsFibreClass μ W c := by
  refine (exists_addEquiv_isFibreClass μ).elim fun Φ hΦ => (hΦ W hW c).2 ?_
  refine ((hΦ V h.continuous c).1 h).trans (congrArg Φ (equivariantK0.eq_of_character_eq fun g => ?_))
  rw [equivariantK0.character_of_ofRep, equivariantK0.character_of_ofRep, htr]

/-- **The push-forward from the identity element is a ring homomorphism**, for every compact group:
a representation whose character is the product of the characters of two others goes to the
Pontryagin product of their push-forwards. -/
theorem isPontryaginProduct_of_isPushforwardFromOne (hμ : μ.IsAssociative)
    (hd : d = Module.finrank ℝ (AdjointSpace G)) {U : G →* Matrix (Fin m) (Fin m) ℂ}
    (hu : IsPushforwardFromOne μ S V u) (hv : IsPushforwardFromOne μ S W v)
    (hw : IsPushforwardFromOne μ S U w) (h : ∀ g, (U g).trace = (V g).trace * (W g).trace) :
    IsPontryaginProduct τ μ S u v w := by
  obtain ⟨cV, hV, hu⟩ := isPushforwardFromOne_iff_isFibreClass.1 hu
  obtain ⟨cW, hW, hv⟩ := isPushforwardFromOne_iff_isFibreClass.1 hv
  obtain ⟨cU, hU, hw⟩ := isPushforwardFromOne_iff_isFibreClass.1 hw
  have hc : Continuous (CommutingMaps.prodRep V W) := continuous_matrix fun i j => by
    simp only [CommutingMaps.prodRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    exact (hV.continuous.matrix_elem _ _).mul (hW.continuous.matrix_elem _ _)
  refine (FurtherNotions.PontryaginProduct.isPontryaginProduct_iff hμ hd).2
    (isTubeProduct_kronecker (U := CommutingMaps.prodRep V W) hV hW
      (hU.of_trace_eq hc fun g => ?_) hu hv hw fun _ => rfl)
  rw [h, ← Matrix.trace_kronecker]
  exact finProdFinEquiv.symm.sum_comp fun i => (V g ⊗ₖ W g).diag i

end KTheory.ConjugationTwisting

end
