/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PushforwardExists

/-!
# The push-forward from the identity along a section of frames

An automorphism of the twisting on a product fixes the product with the Thom class, so all maps
of twistings over one embedding give one push-forward.  For a section of frames near the unit
the push-forward of a representation is therefore the image of the product of its class with the
Thom class under the map that the section gives along a standard tube.

## Main results

* `KTheory.CompactOperatorBundle.push_prod_congr`: one push-forward for one embedding.
* `KTheory.ConjugationTwisting.IsFrameSection.exists_push_eq_of_isPushforwardOfSplitClass`: the
  push-forward along the section.
-/

open Topology Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory

namespace CompactOperatorBundle

variable {G Y Z V H P Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [T2Space Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [T2Space V] [ContinuousSMul ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {τ : CompactOperatorBundle G Z H P} {σ : CompactOperatorBundle G Y H Q} {q : V → ℝ}
  (S : SpinorModule G V q)

/-- **Maps of twistings over one embedding give one push-forward** of the product with the Thom
class. -/
theorem push_prod_congr (hlin : ∀ (g : G) (t : ℝ) (v : V), g • (t • v) = t • (g • v))
    {c : equivariantK0 σ.action}
    (hfix : ∀ (F : Q → Q) (hF : IsBundleMap σ σ id F), hF.push IsOpenEmbedding.id c = c)
    {w : equivariantK0 (σ.prodSpace V).action}
    (hw : (σ.prodPairing V).IsProduct c S.thomClass w) {j : Y × V → Z} (hj : IsOpenEmbedding j)
    {A B : Q × V → P} (hA : IsBundleMap (σ.prodSpace V) τ j A)
    (hB : IsBundleMap (σ.prodSpace V) τ j B) : hA.push hj w = hB.push hj w := by
  have hAo := hA.isOpenEmbedding hj
  have hrange : ∀ p, ∃ p', A p' = B p := fun p => by
    show B p ∈ Set.range A
    rw [hA.range_eq]
    exact ⟨(σ.prodSpace V).proj p, (hB.proj_map p).symm⟩
  choose D hD using hrange
  have hDb : IsBundleMap (σ.prodSpace V) (σ.prodSpace V) id D :=
    { continuous_map := hAo.isInducing.continuous_iff.2
        (hB.continuous_map.congr fun p => (hD p).symm)
      proj_map := fun p => hj.injective ((hA.proj_map (D p)).symm.trans
        ((congrArg τ.proj (hD p)).trans (hB.proj_map p)))
      map_act := fun p u => hAo.injective (by rw [hD, hA.map_act, hD, hB.map_act])
      map_smul := fun g p => hAo.injective (by rw [hD, hA.map_smul, hD, hB.map_smul]) }
  have h : hA.push hj (hDb.push IsOpenEmbedding.id w) = hB.push hj w := by
    rw [hA.push_push hj hDb IsOpenEmbedding.id]
    exact IsBundleMap.push_congr _ _ hB _ hD w
  rwa [push_prod_eq_self S hlin hw hDb fun F hF _ => hfix F hF] at h

variable {X PX : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace PX] [MulAction G PX] {τX : CompactOperatorBundle G X H PX}

omit [ContinuousSMul ℝ V] in
/-- **Products in a pairing with no twisting are images of products in the product.** -/
theorem exists_eq_push_of_isProduct {a : EquivariantMap G (Y × V) X}
    (μ : Pairing σ (trivialTwisting G V ℂ) (τX.pullback a)
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)))
    {c : equivariantK0 σ.action} {w : equivariantK0 (σ.prodSpace V).action}
    (hw : (σ.prodPairing V).IsProduct c S.thomClass w)
    {z : equivariantK0 (τX.pullback a).action} (hz : μ.IsProduct c S.thomClass z) :
    ∃ (F : Q × V → τX.PullbackFrames a) (hF : IsBundleMap (σ.prodSpace V) (τX.pullback a) id F),
      z = hF.push IsOpenEmbedding.id w := by
  obtain ⟨F, W, hF, hfr, hl, hr, -⟩ := τX.exists_isBundleMap_of_pairing σ μ
  have h := Pairing.IsProduct.map (isPairingMap_of_conj τX σ hF hfr hl hr) hz.isHomeomorph
    (fun _ _ => rfl) (fun _ _ => rfl) (hF.extendSection_translate _) hw
  rw [map_sectionUnitMap_id, map_sectionUnitMap_id] at h
  exact ⟨F, hF, hz.unique h⟩

end CompactOperatorBundle

namespace ConjugationTwisting

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {d : ℕ} {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {r : ℝ} {p : P}
  {π : G →* unitary (H →L[ℂ] H)} {s : lieSubmodule G → P}

-- The frames of the pull-backs carry their actions through several layers of products.
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
/-- **A push-forward from the identity is the image of the product with the Thom class along the
section of frames.** -/
theorem IsFrameSection.exists_push_eq_of_isPushforwardOfSplitClass (hs : IsFrameSection τ r p π s)
    (hr : 0 < r) (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v)
    (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1)
    (hinj : InjOn (expGroup : lieSubmodule G → G) (Metric.ball 0 r)) {ε : ℝ} (hε : 0 < ε)
    (hεr : ε ≤ r) (S : SpinOrientation G d) {k : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ}
    (hV : Continuous V) {x : τ.TwistedKDegree d} (hx : IsPushforwardOfSplitClass τ S V x) :
    ∃ (je : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d))
      (hje : IsOpenEmbedding je.1)
      (E : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G)) × ThomSpace G d →
        τ.PullbackFrames (EquivariantMap.fst :
          EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G)))
      (hE : IsBundleMap ((fibreTwisting τ).prodSpace (ThomSpace G d)) (τ.suspension d) je.1 E)
      (p₀ : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G)))
      (e : EquivariantIdempotent (fibreTwisting τ).action)
      (T : (Fin k → ℂ) →ₗ[ℂ] (Fin e.rank → H))
      (w₀ : equivariantK0 ((fibreTwisting τ).prodSpace (ThomSpace G d)).action),
      (∀ y, je.1 y = (Conjugation.mk (expGroup (squeeze ε (liePoint y.2.1))), y.2.2)) ∧
      p₀.1.2 = p ∧ (∀ g, g • p₀ = (fibreTwisting τ).act p₀ (π g)) ∧
      (∀ (q : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G))) (v : ThomSpace G d)
          (u : unitary (H →L[ℂ] H)), q.1.2 = τ.act p u →
        (E (q, v)).1 = (je.1 (q.1.1, v), τ.act (s (squeeze ε (liePoint v.1))) u)) ∧
      (∀ i j, (e.matrix i j).fst = 0) ∧ Function.Injective T ∧
      Set.range T = Set.range (matrixOperator p₀ e.matrix) ∧
      (∀ g w, T ((V g).mulVec w) = tensorAction e.rep π g (T w)) ∧
      ((fibreTwisting τ).prodPairing (ThomSpace G d)).IsProduct (equivariantK0.of e)
        S.lie.thomClass w₀ ∧
      x.val = hE.push hje w₀ := by
  have : ContinuousSMul ℝ (MatrixConj G) := inferInstanceAs (ContinuousSMul ℝ (Matrix n n ℂ))
  have : ContinuousSMul ℝ (AdjointSpace G) :=
    inferInstanceAs (ContinuousSMul ℝ (adjointSubspace G))
  have : ContinuousSMul ℝ (WithTrivialAction G (EuclideanSpace ℝ (Fin d))) :=
    inferInstanceAs (ContinuousSMul ℝ (EuclideanSpace ℝ (Fin d)))
  refine (hs.exists_isPushforwardOfSplitClass hr hchar hπc hinj hε hεr S V hV).elim fun c h => ?_
  refine h.elim fun je h => h.elim fun hje h => h.elim fun F h => h.elim fun hF h => ?_
  refine h.elim fun zc h => h.elim fun x' h => ?_
  have hc := h.1
  have hxx : x = x' := IsPushforwardOfSplitClass.unique hchar hx h.2.2.2.2.2
  let p₀ : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G)) :=
    ⟨(WithTrivialAction.mk PUnit.unit, p), (hs.proj_base hr).symm⟩
  have hπ : ∀ g, g • p₀ = (fibreTwisting τ).act p₀ (π g) := fun g =>
    Subtype.ext (Prod.ext rfl (hs.smul_base g))
  refine (hc.exists_realisation hchar hπc hπ).elim fun e he => he.elim fun T he => ?_
  have hc0 := hc.augmentation_eq_zero
  have hid : IsHomeomorph (id : FixedPoint G × ThomSpace G d → FixedPoint G × ThomSpace G d) :=
    IsHomeomorph.id
  refine Exists.elim (((fibreTwisting τ).prodPairing (ThomSpace G d)).existsUnique_isProduct hid
    hc0 S.lie.augmentation_thomClass_eq_zero).exists fun w₀ hw₀ => ?_
  -- the product in the constant twisting is the image of that on the product
  let a := Conjugation.oneMap (G := G) (FixedPoint G × ThomSpace G d)
  refine (exists_eq_push_of_isProduct S.lie (σ := fibreTwisting τ)
    (constScalar τ (FixedPoint G) (ThomSpace G d)) hw₀ h.2.2.2.1).elim fun D hD =>
      hD.elim fun hD hzc => ?_
  -- the map along the section
  let D₀ : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G)) × ThomSpace G d →
      τ.PullbackFrames a := fun y => ⟨((y.1.1.1, y.2), y.1.1.2), y.1.2⟩
  have hD₀ : IsBundleMap ((fibreTwisting τ).prodSpace (ThomSpace G d)) (τ.pullback a) id D₀ :=
    { continuous_map := (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd).prodMk (continuous_snd.comp
          (continuous_subtype_val.comp continuous_fst))).subtype_mk _
      proj_map := fun _ => rfl
      map_act := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  refine ⟨je, hje, F ∘ D₀, hF.comp hD₀, p₀, e, T, w₀, h.2.1, rfl, hπ,
    fun q v u hq => h.2.2.1 (D₀ (q, v)) u hq, he.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2, ?_, ?_⟩
  · rw [← he.2.1]
    exact hw₀
  · refine ((congrArg Subtype.val hxx).trans (h.2.2.2.2.1.trans ((congrArg (hF.push hje) hzc).trans
      (hF.push_push hje hD IsOpenEmbedding.id w₀)))).trans ?_
    refine push_prod_congr S.lie (fun g t v => ?_) (fun F hF => ?_) hw₀ hje _ _
    · exact Prod.ext (adjoint_smul_comm t g v.1).symm rfl
    · exact (hc.map_extend hF).unique hchar hc

end ConjugationTwisting

end KTheory

end
