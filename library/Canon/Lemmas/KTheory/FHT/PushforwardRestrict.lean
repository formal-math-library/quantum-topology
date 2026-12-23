/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PointLineProduct
import Canon.Lemmas.KTheory.FHT.PushforwardUnique
import Canon.Lemmas.KTheory.Sections.MapsAlong
import Canon.Lemmas.KTheory.Spinors.ThomPullback

/-!
# Push-forwards from a point under a change of group

Let a group `K` map to `G` and act on a space `W` that maps properly to the representation `V`.
The push-forward to `Z` of the product of a class at a point with the Thom class of `V`, pulled
back to a space over `Z` in which `W` is the preimage of `V`, is the extension by zero of a class
on `W`.  When an eigenvector of the splitting of the point is given, that class is a line times
functions, and the functions are the exterior product of the symbol of the spinors along `W`
with the representation divided by the character of the eigenvector.

## Main definitions

* `KTheory.CompactOperatorBundle.IsBundleMapAlong.pullClass`: pull-back of classes along a map of
  twistings and a homomorphism.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMapAlong.pullClass_push`: base change for extension by
  zero.
* `KTheory.CompactOperatorBundle.exists_pullClass_push_eq_line`: the pulled back push-forward.
-/

open Topology InnerProductSpace
open scoped OnePoint

noncomputable section

namespace KTheory.CompactOperatorBundle

namespace IsBundleMapAlong

section Pull

variable {G K X X' H P P' : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle K X' H P'} {ψ : K →* G}
  {f : X' → X} {F : P' → P} (hb : IsBundleMapAlong ψ τ' τ f F) (hf : IsProperMap f)
  (hψ : Continuous ψ)

/-- The composition of sections with the map of the frames. -/
def pullSections : τ.sectionAlgebra →ₙₐ[ℂ] τ'.sectionAlgebra :=
  τ.sectionsComp τ' hf F hb.continuous_map hb.proj_map hb.map_act

/-- It commutes with the translations along the homomorphism. -/
theorem pullSections_translate (k : K) (a : τ.sectionAlgebra) :
    hb.pullSections hf (τ.translate (ψ k) a) = τ'.translate k (hb.pullSections hf a) :=
  sectionsComp_translate _ _ _ _ _ _ _ hb.map_smul k a

/-- **The pull-back of classes** along a map of twistings and a homomorphism. -/
def pullClass : equivariantK0 τ.action →+ equivariantK0 τ'.action :=
  restrictMap (sectionUnitMap_action_along _ (hb.pullSections_translate hf)) hψ

/-- The pull-back of a class of rank zero has rank zero. -/
theorem augmentation_pullClass {z : equivariantK0 τ.action} (hz : τ.augmentation z = 0) :
    τ'.augmentation (hb.pullClass hf hψ z) = 0 :=
  augmentation_restrictMap hψ _ (hb.pullSections_translate hf) hz

end Pull

section BaseChange

variable {G K X X' X₀ X₀' H P P' P₀ P₀' : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [T2Space X'] [MulAction K X'] [ContinuousSMul K X']
  [TopologicalSpace X₀] [MulAction G X₀] [ContinuousSMul G X₀]
  [TopologicalSpace X₀'] [MulAction K X₀'] [ContinuousSMul K X₀']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']
  [TopologicalSpace P₀] [MulAction G P₀] [TopologicalSpace P₀'] [MulAction K P₀']
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle K X' H P'}
  {τ₀ : CompactOperatorBundle G X₀ H P₀} {τ₀' : CompactOperatorBundle K X₀' H P₀'} {ψ : K →* G}
  {f : X' → X} {F : P' → P} {f₀ : X₀' → X₀} {F₀ : P₀' → P₀}
  {j : X₀ → X} {E : P₀ → P} {j' : X₀' → X'} {E' : P₀' → P'}

omit [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [CompactSpace K] in
/-- **Restriction commutes with extension by zero** along a map over the preimage. -/
theorem pullSections_extendSection (hb : IsBundleMapAlong ψ τ' τ f F) (hf : IsProperMap f)
    (hb₀ : IsBundleMapAlong ψ τ₀' τ₀ f₀ F₀) (hf₀ : IsProperMap f₀)
    (hE : IsBundleMap τ₀ τ j E) (hj : IsOpenEmbedding j) (hE' : IsBundleMap τ₀' τ' j' E')
    (hj' : IsOpenEmbedding j') (hEE : ∀ x, F (E' x) = E (F₀ x))
    (hrange : ∀ x, f x ∈ Set.range j → x ∈ Set.range j') (a : τ₀.sectionAlgebra) :
    hb.pullSections hf (hE.extendSection hj a) =
      hE'.extendSection hj' (hb₀.pullSections hf₀ a) := by
  refine Subtype.ext (funext fun p => ?_)
  show Function.extend E a.1 0 (F p) = Function.extend E' (fun x => a.1 (F₀ x)) 0 p
  by_cases h : p ∈ Set.range E'
  · obtain ⟨x, rfl⟩ := h
    rw [hEE, (hE.injective hj.injective).extend_apply, (hE'.injective hj'.injective).extend_apply]
  · have h' : F p ∉ Set.range E := fun hp => h <| by
      rw [hE.range_eq, Set.mem_preimage, hb.proj_map] at hp
      rw [hE'.range_eq]
      exact hrange _ hp
    rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h']
    rfl

/-- **Base change for push-forwards.** -/
theorem pullClass_push (hb : IsBundleMapAlong ψ τ' τ f F) (hf : IsProperMap f) (hψ : Continuous ψ)
    (hb₀ : IsBundleMapAlong ψ τ₀' τ₀ f₀ F₀) (hf₀ : IsProperMap f₀)
    (hE : IsBundleMap τ₀ τ j E) (hj : IsOpenEmbedding j) (hE' : IsBundleMap τ₀' τ' j' E')
    (hj' : IsOpenEmbedding j') (hEE : ∀ x, F (E' x) = E (F₀ x))
    (hrange : ∀ x, f x ∈ Set.range j → x ∈ Set.range j') (z : equivariantK0 τ₀.action) :
    hb.pullClass hf hψ (hE.push hj z) = hE'.push hj' (hb₀.pullClass hf₀ hψ z) := by
  have h : ∀ k r, (sectionUnitMap (hb.pullSections hf)).comp
      (sectionUnitMap (hE.extendSection hj)) (τ₀.action (ψ k) r) = τ'.action k
        ((sectionUnitMap (hb.pullSections hf)).comp (sectionUnitMap (hE.extendSection hj)) r) :=
    fun k r => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply,
        sectionUnitMap_action _ (hE.extendSection_translate hj),
        sectionUnitMap_action_along _ (hb.pullSections_translate hf)]
  have h' : ∀ k r, (sectionUnitMap (hE'.extendSection hj')).comp
      (sectionUnitMap (hb₀.pullSections hf₀)) (τ₀.action (ψ k) r) = τ'.action k
        ((sectionUnitMap (hE'.extendSection hj')).comp
          (sectionUnitMap (hb₀.pullSections hf₀)) r) :=
    fun k r => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply,
        sectionUnitMap_action_along _ (hb₀.pullSections_translate hf₀),
        sectionUnitMap_action _ (hE'.extendSection_translate hj')]
  rw [pullClass, pullClass, IsBundleMap.push, IsBundleMap.push,
    restrictMap_map hψ _ _ _ h, map_restrictMap hψ _ _ _ h']
  refine restrictMap_congr hψ (AlgHom.ext fun r => Unitization.ext ?_ ?_) h h' z
  · simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
  · simpa [sectionUnitMap, Unitization.algebraMap_eq_inl] using
      hb.pullSections_extendSection hf hb₀ hf₀ hE hj hE' hj' hEE hrange r.snd

end BaseChange

end IsBundleMapAlong

section Point

variable {G K Y Y' H Q Q' : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [TopologicalSpace Y] [Unique Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Y'] [Unique Y'] [MulAction K Y'] [ContinuousSMul K Y']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q'] [MulAction K Q']
  {σ : CompactOperatorBundle G Y H Q} {σ' : CompactOperatorBundle K Y' H Q'} {ψ : K →* G}
  {fy : Y' → Y} {Fσ : Q' → Q}

omit [Unique Y] in
/-- A map to a point is proper. -/
theorem isProperMap_of_unique [Subsingleton Y] (fy : Y' → Y) : IsProperMap fy := by
  have : DiscreteTopology Y := Subsingleton.discreteTopology
  exact continuous_of_discreteTopology.isProperMap

/-- **The splitting of a point along a homomorphism.** -/
theorem IsBundleMapAlong.exists_frame_lift (hb : IsBundleMapAlong ψ σ' σ fy Fσ) {p : Q}
    {π : G →* unitary (H →L[ℂ] H)} (hπ : ∀ g, g • p = σ.act p (π g)) :
    ∃ p', Fσ p' = p ∧ ∀ k, k • p' = σ'.act p' (π (ψ k)) := by
  obtain ⟨q₀, -⟩ := σ'.surjective_proj default
  obtain ⟨u, hu⟩ := σ.exists_act_eq (Fσ q₀) p (Subsingleton.elim _ _)
  refine ⟨σ'.act q₀ u, (hb.map_act q₀ u).trans hu, fun k => ?_⟩
  obtain ⟨w, hw⟩ := σ'.exists_act_eq (σ'.act q₀ u) (k • σ'.act q₀ u) (Subsingleton.elim _ _)
  rw [← hw]
  have h := congrArg Fσ hw
  rw [hb.map_act, hb.map_smul, hb.map_act, hu, hπ] at h
  exact (σ'.act_eq_act_iff _ _ _).2 ((σ.act_eq_act_iff _ _ _).1 h)

end Point

section Line

variable {G K Y Y' Z Z' V W H Q Q' P P' : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace Y] [Unique Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Y'] [Unique Y'] [MulAction K Y'] [ContinuousSMul K Y']
  [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [TopologicalSpace Z'] [T2Space Z'] [MulAction K Z'] [ContinuousSMul K Z']
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
  [ContinuousSMul G V] [TopologicalSpace W] [T2Space W] [MulAction K W] [ContinuousSMul K W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q'] [MulAction K Q']
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']
  {σ : CompactOperatorBundle G Y H Q} {σ' : CompactOperatorBundle K Y' H Q'}
  {τ : CompactOperatorBundle G Z H P} {τ' : CompactOperatorBundle K Z' H P'} {ψ : K →* G}
  {q : V → ℝ}

omit [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [CompactSpace K]
  [Module ℝ V] [AddCommGroup V] [T2Space V] [T2Space W] [Unique Y] [Unique Y'] in
/-- The map of the twistings on the products. -/
theorem IsBundleMapAlong.prodSpace {fy : Y' → Y} {Fσ : Q' → Q}
    (hσ : IsBundleMapAlong ψ σ' σ fy Fσ) {v : W → V} (hv : Continuous v)
    (hvg : ∀ k w, v (k • w) = ψ k • v w) :
    IsBundleMapAlong ψ (σ'.prodSpace W) (σ.prodSpace V) (Prod.map fy v) (Prod.map Fσ v) :=
  ⟨hσ.continuous_map.prodMap hv, fun x => Prod.ext (hσ.proj_map x.1) rfl,
    fun x u => Prod.ext (hσ.map_act x.1 u) rfl,
    fun k x => Prod.ext (hσ.map_smul k x.1) (hvg k x.2)⟩

omit [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [CompactSpace K] [T2Space V]
  [T2Space W] in
/-- The pulled back Thom class has rank zero. -/
theorem augmentation_restrictMap_thomClass (hψ : Continuous ψ) (S : SpinorModule G V q)
    {v : W → V} (hv : IsProperMap v) (hvg : ∀ k w, v (k • w) = ψ k • v w) :
    (trivialTwisting K W ℂ).augmentation
      (restrictMap (sectionUnitMap_action_along _ (scalarsComp_translate hv hvg)) hψ
        S.thomClass) = 0 := by
  have hb₂ : IsBundleMapAlong ψ (trivialTwisting K W ℂ) (trivialTwisting G V ℂ) v
      (fun r => (v r.1, r.2)) :=
    ⟨(hv.continuous.comp continuous_fst).prodMk continuous_snd, fun _ => rfl, fun _ _ => rfl,
      fun k r => ((congrArg (fun r : W × Frame ℂ => (v r.1, r.2))
        (smul_trivialTwisting k r)).trans
          ((Prod.ext (hvg k r.1) rfl : (v (k • r.1), r.2) = (ψ k • v r.1, r.2)).trans
            (smul_trivialTwisting (ψ k) (v r.1, r.2)).symm))⟩
  exact hb₂.augmentation_pullClass hv hψ S.augmentation_thomClass_eq_zero

omit [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [CompactSpace K]
  [AddCommGroup V] [Module ℝ V] [Unique Y] [Unique Y'] [T2Space V] [T2Space W] in
/-- **The restricted product** of a class at a point and the Thom class. -/
theorem isProduct_pullClass [T2Space Y] [T2Space Y'] (hψ : Continuous ψ) {fy : Y' → Y}
    {Fσ : Q' → Q} (hσ : IsBundleMapAlong ψ σ' σ fy Fσ) (hfy : IsProperMap fy) {v : W → V}
    (hv : IsProperMap v) (hvg : ∀ k w, v (k • w) = ψ k • v w)
    {c : equivariantK0 σ.action} {u : equivariantK0 (trivialTwisting G V ℂ).action}
    {w₀ : equivariantK0 (σ.prodSpace V).action} (hw₀ : (σ.prodPairing V).IsProduct c u w₀) :
    (σ'.prodPairing W).IsProduct (hσ.pullClass hfy hψ c)
      (restrictMap (sectionUnitMap_action_along _ (scalarsComp_translate hv hvg)) hψ u)
      ((hσ.prodSpace hv.continuous hvg).pullClass (hfy.prodMap hv) hψ w₀) := by
  have hm : Pairing.IsPairingMap (σ.prodPairing V) (σ'.prodPairing W) (hσ.pullSections hfy)
      (scalarsComp hv) ((hσ.prodSpace hv.continuous hvg).pullSections (hfy.prodMap hv)) :=
    Pairing.isPairingMap_of_comp rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      fun _ => rfl
  exact Pairing.IsProduct.restrict hψ hm IsHomeomorph.id (hσ.pullSections_translate hfy)
    (scalarsComp_translate hv hvg)
    ((hσ.prodSpace hv.continuous hvg).pullSections_translate (hfy.prodMap hv)) hw₀

omit [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [CompactSpace K]
  [AddCommGroup V] [Module ℝ V] [T2Space V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace V] [T2Space W] [Unique Y] [Unique Y'] in
/-- **The restricted class realises the restricted representation.** -/
theorem exists_restricted_realisation (hψ : Continuous ψ) {fy : Y' → Y} {Fσ : Q' → Q}
    (hσ : IsBundleMapAlong ψ σ' σ fy Fσ) (hfy : IsProperMap fy) {p : Q} {p' : Q'}
    (hp' : Fσ p' = p) {π : G →* unitary (H →L[ℂ] H)} {m : ℕ}
    {R : G →* Matrix (Fin m) (Fin m) ℂ}
    {e : EquivariantIdempotent σ.action} (he : ∀ i j, (e.matrix i j).fst = 0)
    {T : (Fin m → ℂ) →ₗ[ℂ] (Fin e.rank → H)} (hT : Function.Injective T)
    (hr : Set.range T = Set.range (matrixOperator p e.matrix))
    (hR : ∀ g w, T ((R g).mulVec w) = tensorAction e.rep π g (T w)) :
    ∃ (e' : EquivariantIdempotent σ'.action) (T' : (Fin m → ℂ) →ₗ[ℂ] (Fin e'.rank → H)),
      hσ.pullClass hfy hψ (equivariantK0.of e) = equivariantK0.of e' ∧
      (∀ i j, (e'.matrix i j).fst = 0) ∧ Function.Injective T' ∧
      Set.range T' = Set.range (matrixOperator p' e'.matrix) ∧
      ∀ k w, T' (((R.comp ψ) k).mulVec w) = tensorAction e'.rep (π.comp ψ) k (T' w) := by
  let e' := mapIdempotent (sectionUnitMap_action_along _ (hσ.pullSections_translate hfy)) hψ e
  have he' : ∀ i j, (e'.matrix i j).fst = 0 := fun i j => by
    show (sectionUnitMap _ (e.matrix i j)).fst = 0
    simp [sectionUnitMap, Unitization.algebraMap_eq_inl, he i j]
  refine ⟨e', T, restrictMap_of _ _ _, he', hT,
    hr.trans (congrArg Set.range (funext fun y => funext fun i => ?_)), fun k y => hR (ψ k) y⟩
  refine (matrixOperator_apply p e.matrix y i).trans (Eq.trans ?_
    (matrixOperator_apply p' e'.matrix y i).symm)
  refine Finset.sum_congr rfl fun l _ => congrArg (fun A : H →L[ℂ] H => A (y l)) ?_
  show _ = σ'.operatorAt p' (sectionUnitMap _ (e.matrix i l))
  simp [operatorAt_apply, sectionUnitMap, Unitization.algebraMap_eq_inl,
    IsBundleMapAlong.pullSections, sectionsComp, hp']

/-- **A pulled back push-forward from a point is a line times functions.** -/
theorem exists_pullClass_push_eq_line (hψ : Continuous ψ) {fy : Y' → Y} {Fσ : Q' → Q}
    (hσ : IsBundleMapAlong ψ σ' σ fy Fσ) (S : SpinorModule G V q) {v : W → V}
    (hv : IsProperMap v) (hvg : ∀ k w, v (k • w) = ψ k • v w)
    (hs : IsProperSymbol (S.evenRep.comp ψ) (S.oddRep.comp ψ) (fun w => S.halfClifford (v w))
      fun w => q (v w))
    {f : Z' → Z} {F : P' → P} (hb : IsBundleMapAlong ψ τ' τ f F) (hf : IsProperMap f)
    {j : Y × V → Z} {E : Q × V → P} (hE : IsBundleMap (σ.prodSpace V) τ j E)
    (hj : IsOpenEmbedding j) {j' : Y' × W → Z'} {E' : Q' × W → P'}
    (hE' : IsBundleMap (σ'.prodSpace W) τ' j' E') (hj' : IsOpenEmbedding j')
    (hEE : ∀ x, F (E' x) = E (Fσ x.1, v x.2))
    (hrange : ∀ z, f z ∈ Set.range j → z ∈ Set.range j')
    {p : Q} {π : G →* unitary (H →L[ℂ] H)} (hπ : ∀ g, g • p = σ.act p (π g))
    {x : H} (hx : ‖x‖ = 1) {ν : K →* ℂ} (hνc : Continuous ν)
    (heig : ∀ k, (π (ψ k) : H →L[ℂ] H) x = ν k • x) {m : ℕ}
    {R : G →* Matrix (Fin m) (Fin m) ℂ} (hRc : Continuous R)
    {e : EquivariantIdempotent σ.action} (he : ∀ i j, (e.matrix i j).fst = 0)
    {T : (Fin m → ℂ) →ₗ[ℂ] (Fin e.rank → H)} (hT : Function.Injective T)
    (hr : Set.range T = Set.range (matrixOperator p e.matrix))
    (hR : ∀ g w, T ((R g).mulVec w) = tensorAction e.rep π g (T w))
    {w₀ : equivariantK0 (σ.prodSpace V).action}
    (hw₀ : (σ.prodPairing V).IsProduct (equivariantK0.of e) S.thomClass w₀) :
    ∃ (p' : Q') (E₁ : σ'.sectionAlgebra)
      (φ : (trivialTwisting K W ℂ).sectionAlgebra →ₙₐ[ℂ] τ'.sectionAlgebra)
      (hφ : ∀ k b, φ ((trivialTwisting K W ℂ).translate k b) = τ'.translate k (φ b))
      (w : equivariantK0 (trivialTwisting K W ℂ).action),
      Fσ p' = p ∧ E₁.1 p' = rankOne ℂ x x ∧
      (∀ b r, (φ b).1 (E' r) = scalarOf (b.1 (unitFrame K r.2)) • E₁.1 r.1) ∧
      (∀ b z, τ'.proj z ∉ Set.range j' → (φ b).1 z = 0) ∧
      equivariantK0.map (scalarValues K W) scalarValues_action w =
        exteriorMul W (1 : K →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id)
          (hs.symbolClass (S.continuous_evenRep.comp hψ) (S.continuous_oddRep.comp hψ))
          (repClass (invTwistRep (R.comp ψ) ν) (continuous_invTwistRep (hRc.comp hψ) hνc)) ∧
      hb.pullClass hf hψ (hE.push hj w₀) =
        equivariantK0.map (sectionUnitMap φ) (sectionUnitMap_action φ hφ) w := by
  have hfy : IsProperMap fy := isProperMap_of_unique fy
  have : T2Space Y := (Subsingleton.discreteTopology : DiscreteTopology Y).toT2Space
  have : T2Space Y' := (Subsingleton.discreteTopology : DiscreteTopology Y').toT2Space
  have hid' : IsHomeomorph (id : Y' × W → Y' × W) := IsHomeomorph.id
  obtain ⟨p', hp', hπ'⟩ := hσ.exists_frame_lift hπ
  -- the restricted product
  have hb₀ := hσ.prodSpace hv.continuous hvg
  obtain ⟨e', T', hee, he', hT', hr', hR'⟩ :=
    exists_restricted_realisation hψ hσ hfy hp' he hT hr hR
  have hprod := isProduct_pullClass hψ hσ hfy hv hvg hw₀
  rw [hee] at hprod
  have hu := augmentation_restrictMap_thomClass hψ S hv hvg
  obtain ⟨E₁, φ₁, hφ₁, w, hE₁, hφv, hw, hprod'⟩ := exists_lineProduct (σ'.prodPairing W) hid'
    (π := π.comp ψ) hπ' hx hνc heig (hRc.comp hψ) he' hT' hr' hR' hu
  have heq := hprod.unique hprod'
  let φ := (hE'.extendSection hj').comp φ₁
  have hφ : ∀ k b, φ ((trivialTwisting K W ℂ).translate k b) = τ'.translate k (φ b) :=
    fun k b => by
      show hE'.extendSection hj' (φ₁ _) = _
      rw [hφ₁, hE'.extendSection_translate hj']
      rfl
  refine ⟨p', E₁, φ, hφ, w, hp', hE₁, fun b r => ?_, fun b z hz => ?_, ?_, ?_⟩
  · have h := hφv b r.1 (unitFrame K r.2)
    show Function.extend E' (φ₁ b).1 0 (E' r) = _
    rw [(hE'.injective hj'.injective).extend_apply]
    refine h.trans ?_
    show E₁.1 r.1 * algebraMap ℂ (H →L[ℂ] H) _ = _
    rw [← Algebra.commutes, ← Algebra.smul_def]
    rfl
  · show Function.extend E' (φ₁ b).1 0 z = 0
    refine Function.extend_apply' _ _ _ fun ⟨r, hr⟩ => hz ?_
    rw [← hr, hE'.proj_map]
    exact ⟨_, rfl⟩
  · rw [hw, S.map_scalarValues_restrictMap_thomClass hψ hv hvg hs]
  · rw [hb.pullClass_push hf hψ hb₀ (hfy.prodMap hv) hE hj hE' hj' hEE hrange w₀]
    refine (congrArg (hE'.push hj') heq).trans ?_
    exact k0_map_map_eq _ _ _ _ _ _ (fun c => Unitization.ext
      (by simp [φ, sectionUnitMap, Unitization.algebraMap_eq_inl])
      (by simp [φ, sectionUnitMap, Unitization.algebraMap_eq_inl])) w

end Line

end KTheory.CompactOperatorBundle

end
