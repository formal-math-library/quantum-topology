/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.FixedPoints
import Canon.Lemmas.FurtherProofs.PushForward.OpenEmbedding
import Canon.Lemmas.FurtherProofs.PushForward.PointFramesPull
import Canon.Lemmas.FurtherProofs.PushForward.ThomForm

/-!
# The restriction of a push-forward from a point to a subgroup

A class is pushed forward along frames that come from a twisting of a point.  Over a subgroup that
fixes a line of the representation at the point, its pull-back is the image of functions on the
preimage under the map of that line.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMapAlong.exists_isBundleMap`: maps to a pull-back.
* `KTheory.CompactOperatorBundle.map_pointSlice_eq_repAct`: the product with a class at a point
  without twisting.
* `KTheory.CompactOperatorBundle.PointFrames.exists_isSplitting`: the representation at the point.
* `KTheory.CompactOperatorBundle.PointFrames.IsSplitting.exists_isLineMap`: the restriction of a
  push-forward.
-/

noncomputable section

open Topology InnerProductSpace

namespace KTheory.CompactOperatorBundle

section lift

variable {G K X X' Y H P P' Q : Type*} [Group G] [TopologicalSpace G] [Group K]
  [TopologicalSpace K] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X']
  [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']
  [TopologicalSpace Q] [MulAction K Q] {τ : CompactOperatorBundle G X H P}
  {τ' : CompactOperatorBundle K X' H P'} {σ : CompactOperatorBundle K Y H Q} {ψ : K →ₜ* G}
  {f : X' → X} {E : P' → P} {g : Y → X} {B : Q → P} {j : Y → X'}

/-- Frames over one point with one image are equal. -/
theorem IsBundleMapAlong.eq_of_proj_eq (hb : IsBundleMapAlong ψ.toMonoidHom τ' τ f E) {p p' : P'}
    (h : τ'.proj p = τ'.proj p') (hE : E p = E p') : p = p' := by
  obtain ⟨u, rfl⟩ := τ'.exists_act_eq p p' h
  rw [hb.map_act] at hE
  exact ((τ'.act_eq_self_iff p u).2 ((τ.act_eq_self_iff (E p) u).1 hE.symm)).symm

/-- **A map of twistings along a homomorphism factors through a pull-back** if the map of the bases
does. -/
theorem IsBundleMapAlong.exists_isBundleMap (hb : IsBundleMapAlong ψ.toMonoidHom τ' τ f E)
    (hf : Continuous f) (hB : IsBundleMapAlong ψ.toMonoidHom σ τ g B) (hj : Continuous j)
    (hjk : ∀ (k : K) y, j (k • y) = k • j y) (hfj : ∀ y, f (j y) = g y) :
    ∃ D : Q → P', IsBundleMap σ τ' j D ∧ ∀ q, E (D q) = B q := by
  have hfk : ∀ (k : K) x, f (k • x) = ψ k • f x := fun k x => by
    obtain ⟨p, rfl⟩ := τ'.surjective_proj x
    rw [← τ'.proj_smul, ← hb.proj_map, hb.map_smul, τ.proj_smul, hb.proj_map]
    rfl
  let f' : EquivariantMap K X' (Along ψ X) := ⟨⟨f, hf⟩, hfk⟩
  have hA : IsBundleMap τ' ((τ.along ψ).pullback f') id
      fun p => ⟨(τ'.proj p, Along.mk ψ (E p)), (hb.proj_map p).symm⟩ :=
    { continuous_map := (τ'.continuous_proj.prodMk hb.continuous_map).subtype_mk _
      proj_map := fun _ => rfl
      map_act := fun p u => Subtype.ext (Prod.ext (τ'.proj_act p u) (hb.map_act p u))
      map_smul := fun k p => Subtype.ext (Prod.ext (τ'.proj_smul k p) (hb.map_smul k p)) }
  have hE : ∀ q, ∃ p, τ'.proj p = j (σ.proj q) ∧ E p = B q := fun q => by
    obtain ⟨p, hp⟩ := τ'.surjective_proj (j (σ.proj q))
    obtain ⟨u, hu⟩ := τ.exists_act_eq (E p) (B q) (by
      rw [hb.proj_map, hB.proj_map, hp, hfj])
    exact ⟨τ'.act p u, (τ'.proj_act p u).trans hp, (hb.map_act p u).trans hu⟩
  choose D hD hDE using hE
  refine ⟨D, ⟨(hA.isOpenEmbedding .id).isInducing.continuous_iff.2 ?_, hD,
    fun q u => hb.eq_of_proj_eq (by rw [hD, τ'.proj_act, hD, σ.proj_act])
      (by rw [hDE, hb.map_act, hDE, hB.map_act]),
    fun k q => hb.eq_of_proj_eq (by rw [hD, τ'.proj_smul, hD, σ.proj_smul, hjk])
      (by rw [hDE, hb.map_smul, hDE, hB.map_smul])⟩, hDE⟩
  exact (((hj.comp σ.continuous_proj).prodMk hB.continuous_map).subtype_mk fun q =>
    (hfj _).trans (hB.proj_map q).symm).congr fun q =>
      Subtype.ext (Prod.ext (hD q).symm (hDE q).symm)

end lift

section slice

variable {G Y X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace Y] [Unique Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]

/-- **The product with a class of representations at a point** is its action. -/
theorem map_pointSlice_eq_repAct {k : ℕ} {R : G →* Matrix (Fin k) (Fin k) ℂ} (hR : Continuous R)
    {u : ScalarK G X}
    {w : equivariantK0 ((trivialTwisting G Y ℂ).pullback (compFst (V := X) (pointId G Y))).action}
    (hw : (pointPairing G Y X).IsProduct (equivariantK0.of (pointIdempotent Y R hR)) u w) :
    equivariantK0.map (sectionUnitMap (pointSlice G Y X))
      (sectionUnitMap_action _ pointSlice_translate) w = repAct (repClass R hR) u := by
  refine injective_map_scalarValues
    ((map_scalarValues_pointProduct hR (map_valueAt_pointIdempotent R hR) hw).trans ?_)
  rw [map_repAct]
  have h : IsCommutingPair (1 : G →* (ℂ →ₐ[ℂ] ℂ))
      (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
      (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
      (constAlgHom (X := X)) (scalarFun ℂ X) :=
    ⟨fun a b => ((isCommutingPair_scalarFun X (1 : G →* (ℂ →ₐ[ℂ] ℂ))
      fun _ => continuous_id).commute b a).symm,
      (isCommutingPair_scalarFun X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id).equivariant_right,
      (isCommutingPair_scalarFun X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id).equivariant_left⟩
  exact (k0Product_comm h _ _ _).trans
    (k0Product_congr (Subsingleton.elim _ _) (AlgHom.ext fun F => rfl) h _ _ _)

end slice

namespace PointFrames

variable {G W Z H P : Type} [Group G] [TopologicalSpace G] [TopologicalSpace W] [MulAction G W]
  [ContinuousSMul G W] [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G Z H P}
  {J : EquivariantMap G W Z} (D : τ.PointFrames J)

/-- **A representation moves the frames of the point** as the group does. -/
theorem exists_isSplitting : ∃ q π, D.IsSplitting q π := by
  obtain ⟨q, π, e, T, hπ, hq, he, hD, hT, hr, hR⟩ := D.isSplitRepresentationClass
  refine ⟨q, π, hπ, hq, e, T, he, hD, hT, ?_, fun g w => ?_⟩
  · rwa [matrixOperator_idempotent e q he] at hr
  · refine (congrArg T (Matrix.one_mulVec w).symm).trans (funext fun i => (hR g w i).trans ?_)
    rw [tensorAction_apply]

variable {D} [IsTopologicalGroup G] [CompactSpace G] [T2Space Z]

/-- **The restriction of a push-forward from a point to a subgroup** that fixes a line of the
representation at the point. -/
theorem IsSplitting.exists_isLineMap {q : D.Frames} {π : G →* unitary (H →L[ℂ] H)}
    (hq : D.IsSplitting q π) {K W' Z' P' : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [TopologicalSpace W'] [T2Space W'] [MulAction K W']
    [ContinuousSMul K W'] [TopologicalSpace Z'] [T2Space Z'] [MulAction K Z'] [ContinuousSMul K Z']
    [TopologicalSpace P'] [MulAction K P'] {τ' : CompactOperatorBundle K Z' H P'} {ψ : K →ₜ* G}
    {f : Z' → Z} {E : P' → P} (hb : IsBundleMapAlong ψ.toMonoidHom τ' τ f E) (hf : IsProperMap f)
    (hJ : IsOpenEmbedding J.1) {J' : EquivariantMap K W' Z'} (hJ' : IsOpenEmbedding J'.1)
    {w : W' → W} (hw : IsProperMap w) (hwk : ∀ k x, w (k • x) = ψ.toMonoidHom k • w x)
    (hfJ : ∀ x, f (J'.1 x) = J.1 (w x)) (hrange : ∀ z, f z ∈ Set.range J.1 → z ∈ Set.range J'.1)
    {F : W' → P'} (hF : ∀ x, τ'.proj (F x) = J'.1 x) (hFE : ∀ x, E (F x) = D.frame (q, w x))
    {v₀ : H} (hv₀ : ‖v₀‖ = 1) {ν : K →* ℂ} (hν : Continuous ν)
    (heig : ∀ k, (π (ψ k) : H →L[ℂ] H) v₀ = ν k • v₀) :
    ∃ (φ : (trivialTwisting K W' ℂ).sectionAlgebra →ₙₐ[ℂ] τ'.sectionAlgebra)
      (hφ : τ'.IsLineMap J'.1 F v₀ φ),
      ∀ (u : ScalarK G W) (z : equivariantK0 τ.action), u ∈ (trivialTwisting G W ℂ).twistedK →
        D.IsPush hJ u z → hb.pullClass hf (map_continuous ψ) z =
          hφ.push (repAct (repClass (invTwistRep (1 : K →* Matrix (Fin 1) (Fin 1) ℂ) ν)
            (continuous_invTwistRep continuous_const hν))
              (scalarPull (ψ := ψ.toMonoidHom) (map_continuous ψ) hw hwk u)) := by
  -- the twisting of the point for the subgroup
  let κ : CompactOperatorBundle K (WithTrivialAction K PUnit.{1}) H (Along ψ D.Frames) :=
    D.twisting.along ψ
  have hκ : IsBundleMapAlong ψ.toMonoidHom κ D.twisting
      (id : PUnit → PUnit) (fun p : Along ψ D.Frames => p.out) :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hid : IsProperMap (id : PUnit.{1} → PUnit) := isProperMap_id
  have hκ' : ∀ k : K, k • Along.mk ψ q = κ.act (Along.mk ψ q) (π (ψ k)) := fun k =>
    hq.smul_frame (ψ k)
  have hb₀ := hκ.prodSpace hw.continuous hwk
  -- its frames over the open embedding
  obtain ⟨E', hE', hEE⟩ := hb.exists_isBundleMap hf.continuous (σ := κ.prodSpace W')
    (g := fun x => J.1 (w x.2)) (B := fun p => D.frame (p.1.out, w p.2)) (j := fun x => J'.1 x.2)
    ⟨D.isBundleMap.continuous_map.comp hb₀.continuous_map,
      fun p => D.isBundleMap.proj_map _, fun p u => D.isBundleMap.map_act (p.1.out, w p.2) u,
      fun k p => (congrArg D.frame (hb₀.map_smul k p)).trans (D.isBundleMap.map_smul _ _)⟩
    (J'.1.continuous.comp continuous_snd) (fun k x => J'.2 k x.2) fun x => hfJ x.2
  have hj' : IsOpenEmbedding fun x : WithTrivialAction K PUnit.{1} × W' => J'.1 x.2 :=
    hJ'.comp (Homeomorph.uniqueProd _ W').isOpenEmbedding
  have hE'F : ∀ x, E' (Along.mk ψ q, x) = F x := fun x => hb.eq_of_proj_eq
    ((hE'.proj_map _).trans (hF x).symm) ((hEE _).trans (hFE x).symm)
  -- the map of the line
  have hid' : IsHomeomorph (id : WithTrivialAction K PUnit.{1} × W' → _) := IsHomeomorph.id
  obtain ⟨E₁, hE₁, hE₁E, hE₁k⟩ := exists_invariantLine (π := π.comp ψ.toMonoidHom) hκ' hv₀ heig
  obtain ⟨φ₁, hφ₁, hφv⟩ := exists_leftMulHom (κ.prodPairing W') hid' hE₁E hE₁k
  let φ := (hE'.extendSection hj').comp φ₁
  have hφ : τ'.IsLineMap J'.1 F v₀ φ :=
    { map_translate := fun k b => by
        show hE'.extendSection hj' (φ₁ _) = _
        rw [hφ₁, hE'.extendSection_translate hj']
        rfl
      apply_act := fun b x u => by
        have h : (φ₁ b).1 (Along.mk ψ q, x) = scalarOf (b.1 (unitFrame K x)) • rankOne ℂ v₀ v₀ := by
          refine (hφv b (Along.mk ψ q) (unitFrame K x)).trans ?_
          show E₁.1 _ * algebraMap ℂ (H →L[ℂ] H) _ = _
          rw [← Algebra.commutes, ← Algebra.smul_def, hE₁]
          rfl
        rw [(φ b).2.2.2.1, ← hE'F]
        show star (u : H →L[ℂ] H) * Function.extend E' (φ₁ b).1 0 (E' _) * u = _
        rw [(hE'.injective hj'.injective).extend_apply, h, mul_smul_comm, smul_mul_assoc]
      apply_eq_zero := fun b p hp => by
        show Function.extend E' (φ₁ b).1 0 p = 0
        refine Function.extend_apply' _ _ _ fun ⟨r, hr⟩ => hp ?_
        rw [← hr, hE'.proj_map]
        exact ⟨_, rfl⟩ }
  refine ⟨φ, hφ, fun u z hu hz => ?_⟩
  obtain ⟨w₀, hw₀, rfl⟩ := hz
  obtain ⟨e, T, he, hD, hT, hr, hR⟩ := hq.exists_idempotent
  obtain ⟨e', T', hee, he', hT', hr', hR'⟩ := exists_restricted_realisation (m := 1)
    (R := (1 : G →* Matrix (Fin 1) (Fin 1) ℂ)) (map_continuous ψ) hκ hid (p' := Along.mk ψ q) rfl
    he hT hr fun g w => (congrArg T (Matrix.one_mulVec w)).trans (hR g w)
  -- the product with the line
  have hu' := scalarPull_mem_twistedK (map_continuous ψ) hw hwk hu
  have hprod := isProduct_pullClass (map_continuous ψ) hκ hid hw hwk hw₀
  rw [hD, hee] at hprod
  obtain ⟨w₁, hw₁, -⟩ := (pointPairing K (WithTrivialAction K PUnit.{1}) W').existsUnique_isProduct
    IsHomeomorph.id (augmentation_pointIdempotent
      (invTwistRep (1 : K →* Matrix (Fin 1) (Fin 1) ℂ) ν)
      (continuous_invTwistRep continuous_const hν)) hu'
  have hprod' := isProduct_lineMap (κ.prodPairing W') hprod.isHomeomorph hE₁E hE₁k hφ₁ hφv hw₁
  rw [map_lineMap_pointIdempotent (V := 1) hκ' hv₀ hν heig continuous_const he' hT' hr' hR' hE₁ hE₁E
    hE₁k, map_pointSlice_eq_repAct _ hw₁] at hprod'
  have heq := hprod.unique hprod'
  refine (hb.pullClass_push hf (map_continuous ψ) hb₀ (hid.prodMap hw) D.isBundleMap _ hE' hj' hEE
    ?_ w₀).trans ((congrArg (hE'.push hj') heq).trans (k0_map_map_eq _ _ _ _ _ _ (fun c =>
      Unitization.ext (by simp [φ, sectionUnitMap, Unitization.algebraMap_eq_inl])
        (by simp [φ, sectionUnitMap, Unitization.algebraMap_eq_inl])) _))
  rintro z ⟨x, hx⟩
  obtain ⟨x', rfl⟩ := hrange z ⟨x.2, hx⟩
  exact ⟨(default, x'), rfl⟩

end PointFrames

end KTheory.CompactOperatorBundle
