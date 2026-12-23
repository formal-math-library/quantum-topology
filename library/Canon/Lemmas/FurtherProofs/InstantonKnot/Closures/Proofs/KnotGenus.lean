/-
Closures of a knot exterior of every genus.
-/
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.SurfaceType
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ClosureTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CrossGluingExists
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.HandledTorusExists
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.HandledTorusProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.CrossGluingExcision
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.KnotInsertion
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.PreferredClosure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Stretch
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Official

/-!
# Closures of a knot exterior of every genus

A closure of the exterior of a knot by an annulus and the product of a torus with handles and the
circle are cut along a torus each and glued crosswise.  The new manifold is a closure of the
exterior by a surface of higher genus.  If the knot bounds a surface, the surface capped off along
it and the grading of the product make up the one of the new closure.  The knot may lie in any
closed connected oriented 3-manifold.

## Main results

* `InstantonKnot.exists_handledClosure`: the crosswise gluing as a closure.
* `InstantonKnot.exists_isTorusSum`: closures of every genus that are joined to one by an annulus.
-/

open scoped Manifold ContDiff
open Set Topology Function Real
open Manifold (FlatTorus)
open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open FurtherProofs.PropertyP (IsCircleMap)
open InstantonFloer.Admissible
open Sutured

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] finrank_real_complex_fact'

/-- The crossings of two curves with two surfaces, put together. -/
theorem ncard_image_sum_inter {Y₁ Y₂ Z : Type*} (Ψ : Y₁ ⊕ Y₂ ≃ Z) {θ₁ : Y₁ → ℂ} {θ₂ : Y₂ → ℂ}
    {w₁ : Set Y₁} {w₂ : Set Y₂} (h₁ : (w₁ ∩ {y | θ₁ y = 1}).Finite)
    (h₂ : (w₂ ∩ {y | θ₂ y = 1}).Finite) :
    (Ψ '' (Sum.inl '' w₁ ∪ Sum.inr '' w₂) ∩ {z | (Sum.elim θ₁ θ₂ ∘ Ψ.symm) z = 1}).ncard =
      (w₁ ∩ {y | θ₁ y = 1}).ncard + (w₂ ∩ {y | θ₂ y = 1}).ncard := by
  have h3 : Ψ '' (Sum.inl '' w₁ ∪ Sum.inr '' w₂) ∩ {z | (Sum.elim θ₁ θ₂ ∘ Ψ.symm) z = 1} =
      Ψ '' (Sum.inl '' (w₁ ∩ {y | θ₁ y = 1}) ∪ Sum.inr '' (w₂ ∩ {y | θ₂ y = 1})) := by
    ext z
    obtain ⟨y | y, rfl⟩ := Ψ.surjective z <;> simp
  rw [h3, ncard_image_of_injective _ Ψ.injective, ncard_union_eq ?_ (h₁.image _) (h₂.image _),
    ncard_image_of_injective _ Sum.inl_injective, ncard_image_of_injective _ Sum.inr_injective]
  rw [disjoint_left]
  rintro _ ⟨y, -, rfl⟩ ⟨y', -, h⟩
  exact Sum.inr_ne_inl h

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {oM : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}
  {T : Knot.Tube K} {S : Set M} {δ : ℝ} {θ : M → ℂ} {g : ℕ}

theorem IsSeifertMap.isCircleMap_cappedDual (h : IsSeifertMap T S δ θ oM) :
    IsCircleMap (cappedDual T δ θ) :=
  ⟨h.contMDiff_cappedDual, h.norm_cappedDual⟩

theorem IsSeifertMap.cappedDual_middleCollar (h : IsSeifertMap T S δ θ oM) (p : FlatTorus 2 × ℝ) :
    cappedDual T δ θ (middleCollar T p) = collapse δ (FlatTorus.piCircle p.1 0) :=
  (h.cappedDual_inr _).trans (congrArg (fun z : Circle => collapse δ z) (torusCoord_zero _ _ _))

variable [CompactSpace M] {oY : Manifold.Orientation (𝓡 3) (Closed T)}

/-- **The crosswise gluing is a closure of the exterior.**  For every Seifert map it has a capped
Seifert surface, which is made of that of the first closure and the fibre of `κ`. -/
theorem exists_handledClosure (hT : T.PreservesOrientation oM)
    (hY : (oM.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl) (hg : 0 < g)
    {F P Z : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
    [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
    [T2Space Z] {N : Set (Circle × Circle)} {J : Circle × Circle → F} (hJ : IsHandledTorus g N J)
    {Q : F × Circle → P} (hQ : Bijective Q)
    (hQ' : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ Q) {oP : Manifold.Orientation (𝓡 3) P}
    {oZ : Manifold.Orientation (𝓡 3) Z} {v₁ v₂ : FlatTorus 2 × ℝ → Z} {Ψ : Closed T ⊕ P ≃ Z}
    (X : IsCrossGluing oY oP oZ (middleCollar T) (handleCollar J Q) v₁ v₂ Ψ) {η : P → ℂ}
    (hη : IsCircleMap η) (hη' : ∀ y b, η (Q (y, b)) = -b) :
    ∃ C : (meridianSutures T oM hT).Closure oZ, C.genus = g + 1 ∧
      C.dual = Sum.elim (surfaceDual T) η ∘ Ψ.symm ∧ C.HasNonseparatingCurve ∧
      (∀ x, C.inclM x = Ψ (.inl ((annulusClosure hT hY).inclM x))) ∧
      ∀ {S : Set M} {δ : ℝ} {θ : M → ℂ}, IsSeifertMap T S δ θ oM → ∀ {κ : P → ℂ}, IsCircleMap κ →
        (∀ y, κ y = 1 → Manifold.angularForm (𝓡 3) κ y ≠ 0) →
        (∀ x ∉ N, ∀ b, κ (Q (J x, b)) = collapse δ x.1) → (∀ y ∉ J '' Nᶜ, ∀ b, κ (Q (y, b)) = -1) →
          C.IsSeifertCapping K Shell.val S (Sum.elim (cappedDual T δ θ) κ ∘ Ψ.symm) oM := by
  obtain ⟨G, hI, hcol⟩ := exists_isInsertion hT hY hJ hQ hQ' X hη hη'
  have hE := hJ.isOfType_compl_handleBand.1
  obtain ⟨c, hc1, hc2, hc3⟩ := hE.exists_isEmbedding_isConnected_compl hg
  refine ⟨hI.closure hE, ?_, rfl, (hI.closure hE).hasNonseparatingCurve_of_isConnected_compl
    (meets_annuli_of_isKnotExterior (isKnotExterior_meridianSutures hT)) c hc1 hc2 hc3,
    fun _ => rfl, fun {S δ θ} h {κ} hκ hκ' hκ1 hκ2 => ?_⟩
  · have h2 := (annulusClosure hT hY).genus_eq
    have h3 := (hI.closure hE).genus_eq
    have h4 := genus_annulusClosure hT hY
    have h5 : (annulusClosure hT hY).genusT = 0 := rfl
    have h6 : (hI.closure hE).genusT = g := rfl
    rw [h4, h5] at h2
    rw [h3, h6]
    omega
  have hc₂ : ∀ p, κ (handleCollar J Q p) = collapse δ (FlatTorus.piCircle p.1 0) :=
    fun p => hκ1 _ (hJ.notMem_torusBand p) _
  have h1 := X.isCircleMap h.isCircleMap_cappedDual hκ fun p =>
      .of_forall fun x => (h.cappedDual_middleCollar x).trans (hc₂ x).symm
  have : Fact (∃ F, Knot.IsSeifertSurface K F) := ⟨S, h.isSeifertSurface⟩
  refine hI.isSeifertCapping_closure hE (seifertClosure h).isSeifertCapping (fun x hx => ?_)
    h1.1 (h1.2 (fun _ => h.angularForm_cappedDual_ne_zero) hκ')
    (fun y _ => congrArg (Sum.elim (cappedDual T δ θ) κ) (Ψ.symm_apply_apply _))
    (isEmbedding_handleArc hJ) (handleArc_mem_boundary_iff hJ) (exists_handleArc_mem_range hJ)
    fun b y => ?_
  · exact (h.eq_one_iff _ (notMem_carrier (x : ↥T.exterior).2)).1
      ((h.cappedDual_inclM x).symm.trans hx)
  · refine (iff_of_eq (congrArg (· = 1) (hcol (k := fun x => collapse δ (FlatTorus.piCircle x 0))
      h.cappedDual_middleCollar hc₂ b y))).trans ?_
    by_cases hy : (y : F) ∈ J '' Nᶜ
    · obtain ⟨x, hx, hxy⟩ := hy
      rw [← hxy, hκ1 x hx, collapse_eq_one_iff h.pos h.le_one (Circle.norm_coe _),
        Circle.coe_eq_one, mem_range_handleArc_iff hJ hx y hxy]
    · rw [hκ2 y hy]
      refine iff_of_false (by norm_num) ?_
      rintro ⟨s, rfl⟩
      exact hy ⟨_, hJ.one_notMem _, rfl⟩

/-- **The exterior of a tube has closures of every genus**, joined to the one by an annulus by a
torus.  For every Seifert map this holds with the gradings by capped Seifert surfaces. -/
theorem exists_isTorusSum [ConnectedSpace M] [ConnectedSpace (Closed T)]
    (hT : T.PreservesOrientation oM)
    (hY : (oM.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl) {w : Set (Closed T)}
    (hw : MeetsOddly (annulusClosure hT hY).fibreSurface w)
    (hw' : ∀ y : piece, (torusCoord 1 y.1 : ℂ).re ≤ 0 →
      ((gluing T).inr y ∈ w ↔ torusCoord 0 y.1 = Circle.exp π ∧ torusCoord 2 y.1 = 1))
    (hg : 0 < g) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z)
      (_ : IsManifold (𝓡 3) ∞ Z) (_ : T2Space Z) (_ : CompactSpace Z) (_ : ConnectedSpace Z)
      (oZ : Manifold.Orientation (𝓡 3) Z) (C : (meridianSutures T oM hT).Closure oZ) (v : Set Z)
      (hv : MeetsOddly C.fibreSurface v), C.genus = g + 1 ∧ C.HasNonseparatingCurve ∧
        (∀ x, C.inclM x ∈ v ↔ (annulusClosure hT hY).inclM x ∈ w) ∧
        (Marked.ofClosure (annulusClosure hT hY) hw isCircleMap_neg_one).IsTorusSum
          (.ofClosure C hv isCircleMap_neg_one) ∧
        ∀ {S : Set M} {θ : M → ℂ} (h : IsSeifertMap T S δ θ oM), ∃ (κ : Z → ℂ) (hκ : IsCircleMap κ),
          C.IsSeifertCapping K Shell.val S κ oM ∧
            (Marked.ofClosure (annulusClosure hT hY) hw h.isCircleMap_cappedDual).IsTorusSum
              (.ofClosure C hv hκ) := by
  obtain ⟨F, _, _, _, oF, N, J, hJ⟩ := exists_isHandledTorus g
  obtain ⟨P, Q, η, τ, ⟨hQ, hQ'⟩, ⟨hP, hP'⟩, ⟨hτ, hτ'⟩, ⟨hη, hη', hη''⟩, ⟨hg1, hg2, hg3⟩, hc⟩ :=
    hJ.exists_marked oF hδ hδ1
  have hηc : IsCircleMap η := by
    refine ⟨(hQ'.contMDiff_comp_iff hQ.surjective).1 ?_, fun y => ?_⟩
    · rw [show η ∘ Q = fun q => -(q.2 : ℂ) from funext fun q => hη q.1 q.2]
      exact (contDiff_neg.contMDiff.comp contMDiff_coe_sphere).comp contMDiff_snd
    · obtain ⟨⟨y, b⟩, rfl⟩ := hQ.surjective y
      rw [hη, norm_neg, Circle.norm_coe]
  -- the gluing
  have hu₁ := isLocalDiffeomorph_middleCollar T
  have hu₂ := hJ.isLocalDiffeomorph_handleCollar hQ'
  have : PathConnectedSpace (FlatTorus 2) :=
    Manifold.FlatTorus.proj_surjective.pathConnectedSpace Manifold.FlatTorus.continuous_proj
  obtain ⟨oS, hoS⟩ := exists_preserves_left (Manifold.FlatTorus.orientation 2) oY hu₁
  obtain ⟨oP, hoP⟩ := exists_preserves_right oS P.orientation hu₂
  obtain ⟨Z, _, _, _, oZ, v₁, v₂, Ψ, _, _, X⟩ := exists_isCrossGluing oS _ oP
    (hu₁.isLocalHomeomorph.isOpenEmbedding_of_injective (injective_middleCollar T))
    (hu₂.isLocalHomeomorph.isOpenEmbedding_of_injective (hJ.injective_handleCollar hQ.injective))
    hu₁ hu₂ hoS hoP
  obtain ⟨C, hC, hCd, hC1, hCM, hC2⟩ := exists_handledClosure hT hY hg hJ hQ hQ' X hηc hη
  -- the curve
  obtain ⟨a, ha, ha', ha0, ha1⟩ := exists_short
  have X' := X.stretch ha ha' ha0
  let r : FlatTorus 2 := FlatTorus.piCircle.symm ![Circle.exp π, 1]
  have hr : ∀ x : FlatTorus 2, x = r ↔
      FlatTorus.piCircle x 0 = Circle.exp π ∧ FlatTorus.piCircle x 1 = 1 := fun x => by
    have h1 : FlatTorus.piCircle r = ![Circle.exp π, 1] := FlatTorus.piCircle.apply_symm_apply _
    refine ⟨?_, fun h2 => FlatTorus.piCircle.injective (funext (Fin.forall_fin_two.2
      ⟨h2.1.trans (congrFun h1 0).symm, h2.2.trans (congrFun h1 1).symm⟩))⟩
    rintro rfl
    exact ⟨congrFun h1 0, congrFun h1 1⟩
  have hA : (fun p : FlatTorus 2 × ℝ => middleCollar T (p.1, a p.2)) ⁻¹' w = {r} ×ˢ univ := by
    ext ⟨x, t⟩
    rw [mem_preimage, mem_prod, and_iff_left (mem_univ _), mem_singleton_iff, hr]
    refine (hw' _ ?_).trans (and_congr ?_ ?_)
    · have h1 := abs_lt.1 (ha1 t)
      have h2 : arctan (a t) < π / 4 := arctan_one ▸ arctan_strictMono (by linarith)
      have h3 : -(π / 4) < arctan (a t) := by
        rw [← arctan_one, ← arctan_neg]
        exact arctan_strictMono (by linarith)
      rw [torusCoord_one, re_torusBand, neg_nonpos]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    · rw [torusCoord_zero]; rfl
    · rw [torusCoord_two]; rfl
  have hB : (fun p : FlatTorus 2 × ℝ => handleCollar J Q (p.1, a p.2)) ⁻¹' P.curve =
      {r} ×ˢ univ := by
    ext ⟨x, t⟩
    rw [mem_preimage, mem_prod, and_iff_left (mem_univ _), mem_singleton_iff, hr]
    exact hc _ (lt_re_torusBand _) _
  let v : Set Z := Ψ '' (Sum.inl '' w ∪ Sum.inr '' P.curve)
  have hη2 : ∀ p, η (handleCollar J Q p) = -(FlatTorus.piCircle p.1 1 : ℂ) := fun p => hη _ _
  have hd : {y | surfaceDual T y = 1} = (annulusClosure hT hY).surface :=
    Set.ext (annulusClosure hT hY).dual_eq_one
  have hw2 : Odd (w ∩ {y | surfaceDual T y = 1}).ncard := hw.2
  have hv : MeetsOddly C.fibreSurface v := by
    show IsTransverseCurve (𝓡 3) C.dual v ∧ Odd (v ∩ {z | C.dual z = 1}).ncard
    rw [hCd]
    refine ⟨X'.isTransverseCurve (fun p => .of_forall fun x =>
      (surfaceDual_middleCollar _).trans (hη2 _).symm) hw.1 hη' hA hB, ?_⟩
    refine (ncard_image_sum_inter Ψ (finite_of_ncard_ne_zero hw2.pos.ne')
      (finite_of_ncard_ne_zero (hη''.trans_ne two_ne_zero))).symm ▸ ?_
    rw [hη'']
    exact hw2.add_even even_two
  have : ConnectedSpace Z := connectedSpace_of_isBalanced C
    (PreferredClosure.isBalanced_of_isKnotExterior (isKnotExterior_meridianSutures hT) C)
  have hS : Surface.IsOfType (FlatTorus 2) 1 0 0 := Surface.isOfType_torus.of_homeomorph
    (FlatTorus.piCircle.toHomeomorph.trans Homeomorph.finTwoArrow).symm
  have hA' : IsOddSurface w (surfaceDual T) 1 :=
    ⟨⟨contMDiff_surfaceDual T, norm_surfaceDual T⟩, fun y hy =>
      mfderiv_ne_zero_of_angularForm_ne_zero (surfaceDual_regular T hy),
      hd ▸ isOfType_surface hT hY, hw.1, hw2⟩
  have hsum : ∀ {κ₁ : Closed T → ℂ} {κ₂ : P.Y → ℂ} {κ : Z → ℂ} (h₁ : IsCircleMap κ₁)
      (h₂ : IsNull P.curve κ₂) (h₃ : IsCircleMap κ), κ = Sum.elim κ₁ κ₂ ∘ Ψ.symm →
        (Marked.ofClosure (annulusClosure hT hY) hw h₁).IsTorusSum (.ofClosure C hv h₃) := by
    intro κ₁ κ₂ κ h₁ h₂ h₃ hκ
    let P' : Marked :=
      { P with
        orientation := oP
        grading := κ₂
        contMDiff_grading := h₂.contMDiff
        norm_grading := h₂.norm_eq_one }
    obtain ⟨E, hE1, hE2⟩ := IsCrossGluing.exists_excision
      (A := .ofClosure (annulusClosure hT hY) hw h₁) (P := P') (B := .ofClosure C hv h₃) hS X' hA hB
      rfl
    exact ⟨P', E, F, _, _, ‹_›, τ, η, 1, g, hE1, genus_annulusClosure hT hY,
      hC.trans (add_comm _ _), hA', hP, hP', hτ, hηc, hτ', hE2 hCd, hE2 hκ, h₂⟩
  refine ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oZ, C, v, hv, hC, hC1, fun x => ?_, hsum _ (κ₂ := fun _ => -1)
      ⟨isCircleMap_neg_one, .inl fun _ => by norm_num⟩ _ (funext fun z => ?_), fun h => ?_⟩
  · rw [hCM, Ψ.injective.mem_set_image]
    simp
  · change (-1 : ℂ) = Sum.elim (fun _ => -1) (fun _ => -1) (Ψ.symm z)
    rcases Ψ.symm z with y | y <;> rfl
  · have := hC2 h hg1.toIsCircleMap (fun y hy => hg1.ne_one_or.elim (fun h1 => absurd hy (h1 y))
      fun h1 => hg1.angularForm_ne_zero (h1.mfderiv_ne_zero y hy)) hg2 hg3
    obtain ⟨_, _, -, -, -, ⟨h1, h2, -⟩, -⟩ := id this
    exact ⟨_, ⟨h1, h2⟩, this, hsum _ hg1 _ rfl⟩

end FurtherProofs.InstantonKnot
