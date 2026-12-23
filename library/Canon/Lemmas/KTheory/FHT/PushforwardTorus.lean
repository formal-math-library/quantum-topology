/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.GroupRestriction
import Canon.Lemmas.KTheory.FHT.PushforwardExists
import Canon.Lemmas.KTheory.FHT.SuspendedValues
import Canon.Lemmas.KTheory.FHT.TorusVector

/-!
# The push-forward from the identity, restricted to the torus

The restriction to the maximal torus of a push-forward from the identity is the extension by zero,
along the chart of the torus at the identity in any linear coordinates, of a class of lines: the line of an eigenvector `x`
of weight `ν` of the splitting, carried by the section of frames, times the class of the cell
whose functions on the compactification are the exterior product of the symbol of the spinors on
the fixed space with the representation divided by `ν`.

## Main results

* `KTheory.CompactOperatorBundle.exists_invariantProjection_of_embedding`: the field of lines.
* `KTheory.ConjugationTwisting.HasTorusValue`: the shape of the restriction.
* `KTheory.ConjugationTwisting.IsFrameSection.exists_pullK_torus_eq_pushK`: the restriction.
-/

open Topology InnerProductSpace
open scoped OnePoint Matrix.Norms.L2Operator

noncomputable section

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

namespace CompactOperatorBundle

section Product

variable {G X Y V H Q P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [T2Space Y]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [T2Space V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle G Y H Q}

omit [Module ℝ V] [AddCommGroup V] in
/-- The products of a pairing with the same operators are the images of those in the product. -/
theorem eq_push_of_isProduct {a : EquivariantMap G (Y × V) X}
    {μ : Pairing σ (trivialTwisting G V ℂ) (τ.pullback a)
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V))}
    {F : Q × V → τ.PullbackFrames a} (hF : IsBundleMap (σ.prodSpace V) (τ.pullback a) id F)
    (hfr : ∀ p r, μ.frame p r = F (p, r.1)) (hl : ∀ A, μ.left A = A)
    (hr : ∀ A, μ.right A = (σ.prodPairing V).right A) {c : equivariantK0 σ.action}
    {u : equivariantK0 (trivialTwisting G V ℂ).action}
    {w : equivariantK0 (σ.prodSpace V).action} (hw : (σ.prodPairing V).IsProduct c u w)
    {z : equivariantK0 (τ.pullback a).action} (hz : μ.IsProduct c u z) :
    z = hF.push IsOpenEmbedding.id w := by
  have hm := isPairingMap_of_conj τ σ (W := 1) (μ := μ) hF (fun p r => by
    rw [star_one, (τ.pullback a).act_one]
    exact hfr p r) (fun A => by
    rw [OneMemClass.coe_one, star_one, one_mul, mul_one]
    exact hl A) hr
  have h := Pairing.IsProduct.map hm hz.isHomeomorph (fun _ _ => rfl) (fun _ _ => rfl)
    (hF.extendSection_translate _) hw
  rw [map_sectionUnitMap_id, map_sectionUnitMap_id] at h
  exact hz.unique h

variable {Z R P' : Type*} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]
  [TopologicalSpace R] [MulAction G R] [TopologicalSpace P'] [MulAction G P']
  {τ' : CompactOperatorBundle G (Y × V) H R} {τ'' : CompactOperatorBundle G Z H P'}

omit [Module ℝ V] [AddCommGroup V] in
/-- A push-forward of an image over the identity is the push-forward along the composite. -/
theorem push_comp_of_push_id {j : Y × V → Z} {F : R → P'} (hF : IsBundleMap τ' τ'' j F)
    (hj : IsOpenEmbedding j) {B : Q × V → R} (hB : IsBundleMap (σ.prodSpace V) τ' id B)
    (hFB : IsBundleMap (σ.prodSpace V) τ'' j (F ∘ B)) (w : equivariantK0 (σ.prodSpace V).action) :
    hFB.push hj w = hF.push hj (hB.push IsOpenEmbedding.id w) :=
  (hF.push_push hj hB IsOpenEmbedding.id w).symm

end Product

section Field

variable {K Y' Y W Z' H Q' Q P' : Type*} [Group K] [TopologicalSpace K]
  [TopologicalSpace Y'] [Unique Y'] [MulAction K Y'] [ContinuousSMul K Y']
  [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y]
  [TopologicalSpace W] [MulAction K W] [ContinuousSMul K W]
  [TopologicalSpace Z'] [MulAction K Z'] [ContinuousSMul K Z']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q'] [MulAction K Q'] [TopologicalSpace Q] [MulAction K Q]
  [TopologicalSpace P'] [MulAction K P']
  {σ' : CompactOperatorBundle K Y' H Q'} {τY : CompactOperatorBundle K Y H Q}
  {τ' : CompactOperatorBundle K Z' H P'}

/-- **The field of lines of a point carried by a trivialisation.**  A section that at a frame is
the projection on an eigenvector of the splitting gives an invariant field of projections on the
frames that a map sends into the image of the trivialisation. -/
theorem exists_invariantProjection_of_embedding {j' : Y' × W → Z'} {E' : Q' × W → P'}
    (hE' : IsBundleMap (σ'.prodSpace W) τ' j' E') (hj' : IsOpenEmbedding j') {c : Y → Z'}
    {F : Q → P'} (hF : IsBundleMap τY τ' c F) (hrange : ∀ y, c y ∈ Set.range j') {p' : Q'}
    {π : K →* unitary (H →L[ℂ] H)} (hπ : ∀ k, k • p' = σ'.act p' (π k)) {x : H} (hx : ‖x‖ = 1)
    {ν : K →* ℂ} (heig : ∀ k, (π k : H →L[ℂ] H) x = ν k • x) (E₁ : σ'.sectionAlgebra)
    (hE₁ : E₁.1 p' = rankOne ℂ x x) :
    ∃ E : Q → H →L[ℂ] H, τY.IsInvariantProjection E ∧ ∀ q r, E' r = F q → E q = E₁.1 r.1 := by
  have hEe : IsOpenEmbedding E' := hE'.isOpenEmbedding hj'
  have hmem : ∀ q, F q ∈ Set.range E' := fun q => by
    rw [hE'.range_eq, Set.mem_preimage, hF.proj_map]
    exact hrange _
  let inv : Q → Q' × W := fun q => hEe.toIsEmbedding.toHomeomorph.symm ⟨F q, hmem q⟩
  have hinv : ∀ q, E' (inv q) = F q := fun q =>
    congrArg Subtype.val (hEe.toIsEmbedding.toHomeomorph.apply_symm_apply ⟨F q, hmem q⟩)
  have hinvc : Continuous inv :=
    hEe.toIsEmbedding.toHomeomorph.symm.continuous.comp (hF.continuous_map.subtype_mk _)
  have hact : ∀ q u, inv (τY.act q u) = (σ'.prodSpace W).act (inv q) u := fun q u =>
    hEe.injective (by rw [hinv, hE'.map_act, hinv, hF.map_act])
  have hsmul : ∀ (k : K) q, inv (k • q) = k • inv q := fun k q =>
    hEe.injective (by rw [hinv, hE'.map_smul, hinv, hF.map_smul])
  have hu : ∀ q : Q', ∃ u, σ'.act p' u = q := fun q =>
    σ'.exists_act_eq p' q (Subsingleton.elim _ _)
  have hfix : ∀ k, star (π k : H →L[ℂ] H) * rankOne ℂ x x * (π k : H →L[ℂ] H) = rankOne ℂ x x := by
    intro k
    have hs : star (π k : H →L[ℂ] H) x = ν k⁻¹ • x := by
      rw [← heig k⁻¹, map_inv]
      rfl
    have hn : starRingEnd ℂ (ν k⁻¹) * ν k⁻¹ = 1 := by
      have h : ‖(π k⁻¹ : H →L[ℂ] H) x‖ = ‖x‖ := Unitary.norm_map (π k⁻¹) x
      rw [heig, norm_smul, hx, mul_one] at h
      rw [Complex.conj_mul', h]
      norm_num
    refine ContinuousLinearMap.ext fun y => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, rankOne_apply, rankOne_apply, map_smul, hs,
      smul_smul, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hs, inner_smul_left]
    congr 1
    rw [mul_right_comm, hn, one_mul]
  have hE₁g : ∀ (k : K) q, E₁.1 (k • q) = E₁.1 q := fun k q => by
    obtain ⟨u, rfl⟩ := hu q
    rw [σ'.smul_act, hπ, σ'.act_mul, E₁.2.2.2.1, E₁.2.2.2.1, hE₁, Submonoid.coe_mul, star_mul]
    calc star (u : H →L[ℂ] H) * star (π k : H →L[ℂ] H) * rankOne ℂ x x *
          ((π k : H →L[ℂ] H) * u)
        = star (u : H →L[ℂ] H) *
          (star (π k : H →L[ℂ] H) * rankOne ℂ x x * (π k : H →L[ℂ] H)) * u := by
          simp only [mul_assoc]
      _ = _ := by rw [hfix]
  have hP : ∀ q, IsStarProjection (E₁.1 q) := fun q => by
    obtain ⟨u, rfl⟩ := hu q
    have h := isStarProjection_rankOne_self (𝕜 := ℂ) hx
    rw [E₁.2.2.2.1, hE₁]
    refine ⟨?_, ?_⟩
    · show _ * _ = _
      calc star (u : H →L[ℂ] H) * rankOne ℂ x x * u * (star (u : H →L[ℂ] H) * rankOne ℂ x x * u)
          = star (u : H →L[ℂ] H) *
            (rankOne ℂ x x * ((u : H →L[ℂ] H) * star (u : H →L[ℂ] H)) * rankOne ℂ x x) * u := by
            simp only [mul_assoc]
        _ = _ := by rw [Unitary.mul_star_self_of_mem u.2, mul_one, h.isIdempotentElem.eq]
    · show star _ = _
      rw [star_mul, star_mul, star_star, h.isSelfAdjoint.star_eq, mul_assoc]
  refine ⟨fun q => E₁.1 (inv q).1,
    ⟨E₁.2.1.comp (continuous_fst.comp hinvc), fun q => E₁.2.2.1 _, fun q u => ?_,
      fun k q => ?_, fun q => hP _⟩, fun q r h => ?_⟩
  · rw [hact]
    exact E₁.2.2.2.1 _ u
  · rw [hsmul]
    exact hE₁g k _
  · show E₁.1 (inv q).1 = _
    rw [hEe.injective ((hinv q).trans h.symm)]

end Field

section Cell

variable {G K X X' Y Y' V Yc H Q Q' P P' : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [T2Space X'] [MulAction K X'] [ContinuousSMul K X']
  [TopologicalSpace Y] [Unique Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Y'] [Unique Y'] [MulAction K Y'] [ContinuousSMul K Y']
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
  [ContinuousSMul G V] [TopologicalSpace Yc] [T2Space Yc]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q'] [MulAction K Q']
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']
  {σ : CompactOperatorBundle G Y H Q} {σ' : CompactOperatorBundle K Y' H Q'}
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle K X' H P'} {ψ : K →* G}
  {q : V → ℝ} {d : ℕ}

-- The groups of the sections and of the algebras of sections agree only by unfolding.
set_option maxHeartbeats 800000 in
/-- **A push-forward from a point, pulled back to a cell.**  When the frames of the trivialisation
over the preimage of the representation come from a trivialisation of a cell `c`, the pulled back
class in degree `-d` is the extension by zero along `c` of a class of lines. -/
theorem exists_pullK_push_eq_pushK (hψ : Continuous ψ) {fy : Y' → Y} {Fσ : Q' → Q}
    (hσ : IsBundleMapAlong ψ σ' σ fy Fσ) (S : SpinorModule G V q)
    {v : WithTrivialAction K (Yc × EuclideanSpace ℝ (Fin d)) → V} (hv : IsProperMap v)
    (hvg : ∀ k w, v (k • w) = ψ k • v w)
    (hs : IsProperSymbol (S.evenRep.comp ψ) (S.oddRep.comp ψ) (fun w => S.halfClifford (v w))
      fun w => q (v w))
    {f : X' → X} {F : P' → P} (hb : IsBundleMapAlong ψ τ' τ f F) (hf : IsClosedEmbedding f)
    (c : EquivariantMap K (WithTrivialAction K Yc) X') (hcE : IsOpenEmbedding c.1)
    {Ec : Q' × WithTrivialAction K Yc → P'}
    (hEc : IsBundleMap (σ'.prodSpace (WithTrivialAction K Yc)) τ' (fun z => c.1 z.2) Ec)
    {j : Y × V → Suspended G X d}
    {E : Q × V → τ.PullbackFrames (EquivariantMap.fst : EquivariantMap G (Suspended G X d) X)}
    (hE : IsBundleMap (σ.prodSpace V) (τ.suspension d) j E) (hj : IsOpenEmbedding j)
    (hjv : ∀ y w, (j (y, v w)).2 = WithTrivialAction.mk w.out.2)
    (hEEc : ∀ r w, (E (Fσ r, v w)).1.2 = F (Ec (r, WithTrivialAction.mk w.out.1)))
    (hrange : ∀ z t, (f z, WithTrivialAction.mk t) ∈ Set.range j → z ∈ Set.range c.1)
    {p : Q} {π : G →* unitary (H →L[ℂ] H)} (hπ : ∀ g, g • p = σ.act p (π g))
    {x₀ : H} (hx₀ : ‖x₀‖ = 1) {ν : K →* ℂ} (hνc : Continuous ν)
    (heig : ∀ k, (π (ψ k) : H →L[ℂ] H) x₀ = ν k • x₀) {m : ℕ}
    {R : G →* Matrix (Fin m) (Fin m) ℂ} (hRc : Continuous R)
    {e : EquivariantIdempotent σ.action} (he : ∀ i j, (e.matrix i j).fst = 0)
    {T : (Fin m → ℂ) →ₗ[ℂ] (Fin e.rank → H)} (hT : Function.Injective T)
    (hr : Set.range T = Set.range (matrixOperator p e.matrix))
    (hR : ∀ g w, T ((R g).mulVec w) = tensorAction e.rep π g (T w))
    {w₀ : equivariantK0 (σ.prodSpace V).action}
    (hw₀ : (σ.prodPairing V).IsProduct (equivariantK0.of e) S.thomClass w₀)
    {x : τ.TwistedKDegree d} (hx : hE.push hj w₀ = x.val)
    {SG : SubMulAction G X} (hSG : (SG : Set X) = Set.univ)
    {ST : SubMulAction K X'} (hST : ∀ z, z ∈ ST) (h : Set.MapsTo f ST SG)
    (hp : IsProperMap (h.restrict f ST SG))
    {SY : SubMulAction K (WithTrivialAction K Yc)} (hSY : ∀ y, y ∈ SY)
    (hc : Set.MapsTo c.1 SY ST) (hco : IsOpenEmbedding (hc.restrict c.1 SY ST)) :
    ∃ (p' : Q') (EL : τ'.PullbackFrames c → H →L[ℂ] H)
      (hEL : (τ'.pullback c).IsInvariantProjection EL)
      (w : (trivialTwisting K (WithTrivialAction K Yc) ℂ).PartK SY d),
      Fσ p' = p ∧
      (∀ r u, r.1.2 = Ec (σ'.act p' u, r.1.1) →
        EL r = star (u : H →L[ℂ] H) * rankOne ℂ x₀ x₀ * u) ∧
      cellK K _ SY hSY d w = exteriorMul (WithTrivialAction K (Yc × EuclideanSpace ℝ (Fin d)))
        (1 : K →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id)
        (hs.symbolClass (S.continuous_evenRep.comp hψ) (S.continuous_oddRep.comp hψ))
        (repClass (invTwistRep (R.comp ψ) ν) (continuous_invTwistRep (hRc.comp hψ) hνc)) ∧
      hb.pullK hψ h hp d (τ.suspendedK0EquivRestrict hSG _ (τ.twistedKDegreeEquiv d x)) =
        (τ'.isBundleMap_pullback c).pushK hc hco d
          (hEL.lineK (trivialTwisting K (WithTrivialAction K Yc) ℂ) SY d w) := by
  let W := WithTrivialAction K (Yc × EuclideanSpace ℝ (Fin d))
  let D := WithTrivialAction K (EuclideanSpace ℝ (Fin d))
  let Fd : P' × D → τ.PullbackFrames (EquivariantMap.fst :
      EquivariantMap G (Suspended G X d) X) := fun z =>
    ⟨((f (τ'.proj z.1), WithTrivialAction.mk z.2.out), F z.1), (hb.proj_map z.1).symm⟩
  have hd : IsBundleMapAlong ψ (τ'.prodSpace D) (τ.suspension d)
      (fun z => (f z.1, WithTrivialAction.mk z.2.out)) Fd :=
    ⟨(((hf.continuous.comp (τ'.continuous_proj.comp continuous_fst)).prodMk
      continuous_snd).prodMk (hb.continuous_map.comp continuous_fst)).subtype_mk _,
      fun _ => rfl, fun z u => Subtype.ext (Prod.ext (Prod.ext (congrArg f (τ'.proj_act z.1 u))
        rfl) (hb.map_act z.1 u)),
      fun k z => Subtype.ext (Prod.ext (Prod.ext
        ((hb.proj_map _).symm.trans ((congrArg τ.proj (hb.map_smul k z.1)).trans
          ((τ.proj_smul _ _).trans (congrArg (ψ k • ·) (hb.proj_map z.1))))) rfl)
        (hb.map_smul k z.1))⟩
  have hfd : IsProperMap fun z : X' × D =>
      (f z.1, (WithTrivialAction.mk z.2.out : WithTrivialAction G (EuclideanSpace ℝ (Fin d)))) :=
    (hf.prodMap (IsClosedEmbedding.id (X := EuclideanSpace ℝ (Fin d)))).isProperMap
  let E' : Q' × W → P' × D := fun z =>
    (Ec (z.1, WithTrivialAction.mk z.2.out.1), WithTrivialAction.mk z.2.out.2)
  let j' : Y' × W → X' × D := fun z =>
    (c.1 (WithTrivialAction.mk z.2.out.1), WithTrivialAction.mk z.2.out.2)
  have hE' : IsBundleMap (σ'.prodSpace W) (τ'.prodSpace D) j' E' :=
    ⟨(hEc.continuous_map.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd),
      fun z => Prod.ext (hEc.proj_map _) rfl,
      fun z u => Prod.ext (hEc.map_act (z.1, WithTrivialAction.mk z.2.out.1) u) rfl,
      fun k z => Prod.ext (hEc.map_smul k (z.1, WithTrivialAction.mk z.2.out.1)) rfl⟩
  have hj' : IsOpenEmbedding j' := by
    let i : Y' × W ≃ₜ WithTrivialAction K Yc × D :=
      { toFun := fun z => (WithTrivialAction.mk z.2.out.1, WithTrivialAction.mk z.2.out.2)
        invFun := fun z => (default, WithTrivialAction.mk (z.1.out, z.2.out))
        left_inv := fun _ => Prod.ext (Subsingleton.elim _ _) rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp continuous_snd)
        continuous_invFun := continuous_const.prodMk (continuous_fst.prodMk continuous_snd) }
    exact (hcE.prodMap IsOpenEmbedding.id).comp i.isOpenEmbedding
  have hEE : ∀ z, Fd (E' z) = E (Fσ z.1, v z.2) := fun z =>
    Subtype.ext (Prod.ext (Prod.ext
      ((hb.proj_map _).symm.trans ((congrArg τ.proj (hEEc z.1 z.2)).symm.trans
        (E (Fσ z.1, v z.2)).2.symm))
      (((congrArg Prod.snd (hE.proj_map (Fσ z.1, v z.2))).trans (hjv _ _)).symm))
      (hEEc z.1 z.2).symm)
  have hrange' : ∀ z : X' × D, (f z.1, WithTrivialAction.mk z.2.out) ∈ Set.range j →
      z ∈ Set.range j' := fun z hz => by
    obtain ⟨a, ha⟩ := hrange z.1 z.2.out hz
    exact ⟨(default, WithTrivialAction.mk (a.out, z.2.out)), Prod.ext ha rfl⟩
  obtain ⟨p', E₁, φ, hφ, w', hp', hE₁, hφv, hφ0, hw', hpull⟩ :=
    exists_pullClass_push_eq_line hψ hσ S hv hvg hs hd hfd hE hj hE' hj' hEE hrange' hπ hx₀ hνc
      heig hRc he hT hr hR hw₀
  rw [hx] at hpull
  have hπ' : ∀ k, k • p' = σ'.act p' ((π.comp ψ) k) := fun k => by
    obtain ⟨u, hu⟩ := σ'.exists_act_eq p' (k • p') (Subsingleton.elim _ _)
    have h1 := congrArg Fσ hu
    rw [hσ.map_act, hσ.map_smul, hp', hπ] at h1
    rw [← hu]
    exact (σ'.act_eq_act_iff _ _ _).2 ((σ.act_eq_act_iff _ _ _).1 h1)
  have hcY : IsOpenEmbedding fun z : Y' × WithTrivialAction K Yc => c.1 z.2 :=
    hcE.comp (Homeomorph.uniqueProd Y' (WithTrivialAction K Yc)).isOpenEmbedding
  obtain ⟨EL, hEL, hELv⟩ := exists_invariantProjection_of_embedding hEc hcY
    (τ'.isBundleMap_pullback c) (fun y => ⟨(default, y), rfl⟩) hπ' hx₀ heig E₁ hE₁
  have hw₀' : (trivialTwisting K W ℂ).augmentation w' = 0 := by
    have h1 := hd.augmentation_pullClass hfd hψ (z := x.val) x.2
    rw [hpull] at h1
    refine Eq.trans ?_ h1
    exact ((k0_map_map_eq _ _ _ _ (Unitization.fstHom ℂ _) (trivialTwisting K W ℂ).fstHom_action
      (fun a => fst_sectionUnitMap φ a) w')).symm
  obtain ⟨w, hwc, hwp⟩ := exists_cellK_eq_suspendedK_eq_pushK hEL
    (τ'.isBundleMap_pullback c) hST hSY hc hco φ hφ
    (fun b r t => by
      obtain ⟨⟨r₁, a⟩, hr₁⟩ := hEc.exists_map_eq (q := r.1.2)
        ⟨(default, r.1.1), r.2⟩
      have ha : a = r.1.1 := hcE.injective (((hEc.proj_map (r₁, a)).symm.trans
        (congrArg τ'.proj hr₁)).trans r.2.symm)
      subst ha
      rw [hELv r _ hr₁]
      have h' := hφv b (r₁, WithTrivialAction.mk (r.1.1.out, t))
      rw [show E' (r₁, WithTrivialAction.mk (r.1.1.out, t)) = (r.1.2, WithTrivialAction.mk t) from
        Prod.ext hr₁ rfl] at h'
      exact h')
    (fun b r t hr' => hφ0 b (r, WithTrivialAction.mk t) fun ⟨z, hz⟩ =>
      hr' ⟨_, congrArg Prod.fst hz⟩) hw₀'
  refine ⟨p', EL, hEL, w, hp', fun r u hru => ?_, hwc.trans hw', Subtype.ext (Eq.trans ?_ hwp)⟩
  · rw [hELv r (σ'.act p' u, r.1.1) hru.symm]
    exact (E₁.2.2.2.1 p' u).trans (by rw [hE₁])
  · rw [← hpull]
    exact hb.pullK_twistedKDegreeEquiv hψ hSG hST h hp hd (fun _ => rfl) hfd x

end Cell

end CompactOperatorBundle

namespace ConjugationTwisting

open CompactOperatorBundle Spinors LieStrata

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {d : ℕ} {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {r : ℝ} {p : P}
  {π : G →* unitary (H →L[ℂ] H)} {s : lieSubmodule G → P}

-- The frames of the pull-backs carry their actions through several layers of products.
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
/-- **The push-forward from the identity over the product.**  It is the image, under the map of
twistings of the section of frames, of the product of the class of the representation, realised
at the base frame, with the Thom class. -/
theorem IsFrameSection.exists_push_prodSpace (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v)
    (hinj : Set.InjOn (expGroup : lieSubmodule G → G) (Metric.ball 0 r)) {ε : ℝ} (hε : 0 < ε)
    (hεr : ε ≤ r) (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1) (S : SpinOrientation G d)
    {k : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ} (hV : Continuous V) {x : τ.TwistedKDegree d}
    (hx : IsPushforwardOfSplitClass τ S V x) :
    ∃ (j : EquivariantMap G (FixedPoint G × ThomSpace G d) (Suspended G (Conjugation G) d))
      (hj : IsOpenEmbedding j.1)
      (E : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G)) × ThomSpace G d →
        τ.PullbackFrames (EquivariantMap.fst :
          EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G)))
      (hE : IsBundleMap ((fibreTwisting τ).prodSpace (ThomSpace G d)) (τ.suspension d) j.1 E)
      (p₀ : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G)))
      (e : EquivariantIdempotent (fibreTwisting τ).action)
      (T : (Fin k → ℂ) →ₗ[ℂ] (Fin e.rank → H))
      (w₀ : equivariantK0 ((fibreTwisting τ).prodSpace (ThomSpace G d)).action),
      (∀ y, j.1 y = (Conjugation.mk (expGroup (squeeze ε (liePoint y.2.1))), y.2.2)) ∧
      p₀.1.2 = p ∧ (∀ g, g • p₀ = (fibreTwisting τ).act p₀ (π g)) ∧
      (∀ q v u, q.1.2 = τ.act p u →
        (E (q, v)).1 = (j.1 (q.1.1, v), τ.act (s (squeeze ε (liePoint v.1))) u)) ∧
      (∀ a b, (e.matrix a b).fst = 0) ∧ Function.Injective T ∧
      Set.range T = Set.range (matrixOperator p₀ e.matrix) ∧
      (∀ g w, T ((V g).mulVec w) = tensorAction e.rep π g (T w)) ∧
      ((fibreTwisting τ).prodPairing (ThomSpace G d)).IsProduct (equivariantK0.of e)
        S.lie.thomClass w₀ ∧
      hE.push hj w₀ = x.val := by
  refine (hs.exists_isPushforwardOfSplitClass hr hchar hπc hinj hε hεr S V hV).elim fun c h₁ => ?_
  refine h₁.elim fun j h₂ => h₂.elim fun hj h₃ => ?_
  refine h₃.elim fun F h₄ => h₄.elim fun hF h₅ => ?_
  refine h₅.elim fun zc h₆ => h₆.elim fun x' h₇ => ?_
  obtain ⟨hc, hjeq, hFv, hzc, hx'z, hx'⟩ := h₇
  rw [hx.unique hchar hx']
  let p₀ : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G)) :=
    ⟨(WithTrivialAction.mk PUnit.unit, p), (hs.proj_base hr).symm⟩
  have hπ₀ : ∀ g, g • p₀ = (fibreTwisting τ).act p₀ (π g) := fun g =>
    Subtype.ext (Prod.ext rfl (hs.smul_base g))
  refine (hc.exists_realisation hchar (p := p₀) hπc hπ₀).elim fun e h₈ => h₈.elim fun T h₉ => ?_
  let B : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G)) × ThomSpace G d →
      τ.PullbackFrames (Conjugation.oneMap (FixedPoint G × ThomSpace G d)) := fun z =>
    ⟨((z.1.1.1, z.2), z.1.1.2), z.1.2⟩
  have hB : IsBundleMap ((fibreTwisting τ).prodSpace (ThomSpace G d))
      (τ.pullback (Conjugation.oneMap (FixedPoint G × ThomSpace G d))) id B :=
    ⟨((((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk
      continuous_snd).prodMk ((continuous_snd.comp continuous_subtype_val).comp
        continuous_fst)).subtype_mk _, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hid : IsHomeomorph (id : FixedPoint G × ThomSpace G d → FixedPoint G × ThomSpace G d) :=
    IsHomeomorph.id
  refine Exists.elim (((fibreTwisting τ).prodPairing (ThomSpace G d)).existsUnique_isProduct hid
    hc.augmentation_eq_zero S.lie.augmentation_thomClass_eq_zero).exists fun w₀ hw₀ => ?_
  have hzw : zc = hB.push IsOpenEmbedding.id w₀ := eq_push_of_isProduct hB (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl) hw₀ hzc
  refine ⟨j, hj, F ∘ B, hF.comp hB, p₀, e, T, w₀, hjeq, rfl, hπ₀, fun q v u hq => ?_, h₉.1,
    h₉.2.2.1, h₉.2.2.2.1, h₉.2.2.2.2, by rw [← h₉.2.1]; exact hw₀, ?_⟩
  · show (F ⟨((q.1.1, v), q.1.2), q.2⟩).1 = _
    exact hFv ⟨((q.1.1, v), q.1.2), q.2⟩ u hq
  · exact (push_comp_of_push_id hF hj hB _ w₀).trans
      ((congrArg (hF.push hj) hzw).symm.trans hx'z.symm)

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H' : LieSubalgebra ℂ L}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H'} {θ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)

-- The frames of the pull-backs carry their actions through several layers of products.
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
/-- The value on the torus of a class of degree `d`: the extension by zero along the chart at the
identity of the lines `u⁻¹ x₀` at the frames `(s X) u` times the class of the cell with the
functions of the symbol of the spinors and of `ν⁻¹ V`.  As a definition, the statements using it
keep small types. -/
def HasTorusValue (s : lieSubmodule G → P) (x₀ : H) {ν : hF.torusGroup →* ℂ} (hνc : Continuous ν)
    (S : SpinOrientation G d) {k : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ} (hV : Continuous V)
    (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) {ε : ℝ} (hε : 0 < ε)
    {SG : SubMulAction G (Conjugation G)} (hSG : (SG : Set (Conjugation G)) = Set.univ)
    {ST : SubMulAction hF.torusGroup hF.torusPart}
    (h : Set.MapsTo (Subtype.val : hF.torusPart → Conjugation G) ST SG)
    (hp : IsProperMap (h.restrict (Subtype.val : hF.torusPart → Conjugation G) ST SG))
    {SY : SubMulAction hF.torusGroup (WithTrivialAction hF.torusGroup (ι → ℝ))}
    (hSY : ∀ y, y ∈ SY) (hc : Set.MapsTo (hF.coordChart A hε).1 SY ST)
    (hco : IsOpenEmbedding (hc.restrict (hF.coordChart A hε).1 SY ST))
    (x : τ.TwistedKDegree d) : Prop :=
    ∃ (E : (hF.torusTwisting τ).PullbackFrames (hF.coordChart A hε) → H →L[ℂ] H)
      (hE : ((hF.torusTwisting τ).pullback (hF.coordChart A hε)).IsInvariantProjection E)
      (w : (trivialTwisting hF.torusGroup (WithTrivialAction hF.torusGroup (ι → ℝ)) ℂ).PartK
        SY d),
      (∀ q u, q.1.2.1 = τ.act (s (squeeze ε (hF.torusLie (A q.1.1.out)))) u →
        E q = star (u : H →L[ℂ] H) * rankOne ℂ x₀ x₀ * u) ∧
      cellK hF.torusGroup _ SY hSY d w = exteriorMul
        (WithTrivialAction hF.torusGroup ((ι → ℝ) × EuclideanSpace ℝ (Fin d)))
        (1 : hF.torusGroup →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id)
        ((hF.isProperSymbol_torusVector A S.lie).symbolClass
            (S.lie.continuous_evenRep.comp continuous_subtype_val)
            (S.lie.continuous_oddRep.comp continuous_subtype_val))
        (repClass (invTwistRep (V.comp hF.torusGroup.subtype) ν)
          (continuous_invTwistRep (hV.comp continuous_subtype_val) hνc)) ∧
      (hF.isBundleMapAlong_torus τ).pullK continuous_subtype_val h hp d
          (τ.suspendedK0EquivRestrict hSG _ (τ.twistedKDegreeEquiv d x)) =
        ((hF.torusTwisting τ).isBundleMap_pullback (hF.coordChart A hε)).pushK hc hco d
          (hE.lineK (trivialTwisting hF.torusGroup (WithTrivialAction hF.torusGroup (ι → ℝ)) ℂ)
            SY d w)

-- The frames of the pull-backs carry their actions through several layers of products.
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
/-- **The push-forward from the identity on the torus.**  For an eigenvector `x₀` of weight `ν`
of the splitting at the unit it is the extension by zero along the chart at the identity in
linear coordinates `A` of a class of the lines `u⁻¹ x₀` at the frames `(s X) u`, and the functions of this class are the
exterior product of the symbol of the spinors on the fixed space with `ν⁻¹ V`. -/
theorem IsFrameSection.exists_pullK_torus_eq_pushK (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v)
    (hinj : Set.InjOn (expGroup : lieSubmodule G → G) (Metric.ball 0 r)) {ε : ℝ} (hε : 0 < ε)
    (hεr : ε ≤ r) (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1) {x₀ : H} (hx₀ : ‖x₀‖ = 1)
    {ν : hF.torusGroup →* ℂ} (hνc : Continuous ν)
    (heig : ∀ g : hF.torusGroup, (π g : H →L[ℂ] H) x₀ = ν g • x₀)
    (S : SpinOrientation G d) {k : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ} (hV : Continuous V)
    (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) {x : τ.TwistedKDegree d} (hx : IsPushforwardOfSplitClass τ S V x)
    {SG : SubMulAction G (Conjugation G)} (hSG : (SG : Set (Conjugation G)) = Set.univ)
    {ST : SubMulAction hF.torusGroup hF.torusPart} (hST : ∀ z, z ∈ ST)
    (h : Set.MapsTo (Subtype.val : hF.torusPart → Conjugation G) ST SG)
    (hp : IsProperMap (h.restrict (Subtype.val : hF.torusPart → Conjugation G) ST SG))
    {SY : SubMulAction hF.torusGroup (WithTrivialAction hF.torusGroup (ι → ℝ))}
    (hSY : ∀ y, y ∈ SY) (hc : Set.MapsTo (hF.coordChart A hε).1 SY ST)
    (hco : IsOpenEmbedding (hc.restrict (hF.coordChart A hε).1 SY ST)) :
    HasTorusValue hF s x₀ hνc S hV A hε hSG h hp hSY hc hco x := by
  refine (hs.exists_push_prodSpace hr hπc hinj hε hεr hchar S hV hx).elim fun j h₁ => ?_
  refine h₁.elim fun hj h₂ => h₂.elim fun E h₃ => h₃.elim fun hE h₄ => ?_
  refine h₄.elim fun p₀ h₅ => h₅.elim fun e h₆ => h₆.elim fun T h₇ => h₇.elim fun w₀ h₈ => ?_
  refine h₈.elim fun hjeq h₉ => h₉.elim fun hp₀ h₁₀ => h₁₀.elim fun hπ₀ h₁₁ => ?_
  refine h₁₁.elim fun hEv h₁₂ => h₁₂.elim fun he h₁₃ => h₁₃.elim fun hT h₁₄ => ?_
  refine h₁₄.elim fun hrT h₁₅ => h₁₅.elim fun hVT h₁₆ => h₁₆.elim fun hw₀ hxw => ?_
  have hεinj := hinj.mono (Metric.ball_subset_ball hεr)
  -- the frames over the cell of the trivialisation
  let v₀ : WithTrivialAction hF.torusGroup (ι → ℝ) → ThomSpace G d := fun a =>
    hF.torusVector A d (WithTrivialAction.mk (a.out, 0))
  have hv₀ : Continuous v₀ := (hF.isProperMap_torusVector A).continuous.comp
    (continuous_id.prodMk continuous_const)
  have hvw : ∀ (q : FixedPoint G)
      (w : WithTrivialAction hF.torusGroup ((ι → ℝ) × EuclideanSpace ℝ (Fin d))),
      (j.1 (q, hF.torusVector A d w)).1 =
        ((hF.coordChart A hε).1 (WithTrivialAction.mk w.out.1)).1 := fun q w => by
    rw [hjeq, hF.coe_coordChart]
    rfl
  have hproj : ∀ z, τ.proj (E z).1.2 = (j.1 ((fibreTwisting τ).proj z.1, z.2)).1 := fun z =>
    (E z).2.symm.trans (congrArg Prod.fst (hE.proj_map z))
  let Ec : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G)) ×
      WithTrivialAction hF.torusGroup (ι → ℝ) → (τ.onSubgroup hF.torusGroup).frames hF.torusPart :=
    fun z => ⟨(E (z.1, v₀ z.2)).1.2, by
      show τ.proj _ ∈ hF.torusPart
      rw [hproj, hvw]
      exact ((hF.coordChart A hε).1 _).2⟩
  have hEc : IsBundleMap (((fibreTwisting τ).onSubgroup hF.torusGroup).prodSpace
      (WithTrivialAction hF.torusGroup (ι → ℝ))) (hF.torusTwisting τ)
      (fun z => (hF.coordChart A hε).1 z.2) Ec :=
    ⟨((continuous_snd.comp continuous_subtype_val).comp (hE.continuous_map.comp
      (continuous_fst.prodMk (hv₀.comp continuous_snd)))).subtype_mk _,
      fun z => Subtype.ext ((hproj (z.1, v₀ z.2)).trans (hvw _ _)),
      fun z u => Subtype.ext (congrArg (fun q => q.1.2) (hE.map_act (z.1, v₀ z.2) u)),
      fun g z => Subtype.ext ((congrArg (fun a => (E ((g : G) • z.1, a)).1.2)
        (hF.smul_torusVector A d g (WithTrivialAction.mk (z.2.out, 0))).symm).trans
          (congrArg (fun q => q.1.2) (hE.map_smul (g : G) (z.1, v₀ z.2))))⟩
  have hindep : ∀ q (w : WithTrivialAction hF.torusGroup ((ι → ℝ) × EuclideanSpace ℝ (Fin d))),
      (E (q, hF.torusVector A d w)).1.2 =
        (E (q, v₀ (WithTrivialAction.mk w.out.1))).1.2 :=
    fun q w => by
      obtain ⟨u, hu⟩ := τ.exists_act_eq p q.1.2 ((hs.proj_base hr).trans q.2)
      exact (congrArg Prod.snd (hEv q (hF.torusVector A d w) u hu.symm)).trans
        (congrArg Prod.snd (hEv q (v₀ (WithTrivialAction.mk w.out.1)) u hu.symm)).symm
  have hrange : ∀ (z : hF.torusPart) (t : EuclideanSpace ℝ (Fin d)),
      ((z.1, WithTrivialAction.mk t) : Suspended G (Conjugation G) d) ∈ Set.range j.1 →
        z ∈ Set.range (hF.coordChart A hε).1 := by
    rintro z t ⟨⟨q, v⟩, hA⟩
    have hfix : ∀ y, hF.torusElement y • v.1 = v.1 := fun y => by
      have h1 : hF.torusElement y • ((z.1, WithTrivialAction.mk t) :
          Suspended G (Conjugation G) d) = (z.1, WithTrivialAction.mk t) := Prod.ext
        (congrArg Subtype.val (hF.torusPart_smul ⟨_, hF.torusElement_mem y⟩ z)) rfl
      rw [← hA, ← j.2] at h1
      exact congrArg (fun a : FixedPoint G × ThomSpace G d => a.2.1) (hj.injective h1)
    obtain ⟨a, ha⟩ := hF.exists_torusLie_eq_of_fixed v.1 hfix
    rw [hjeq] at hA
    refine ⟨WithTrivialAction.mk (A.symm a), Subtype.ext ?_⟩
    refine (hF.coe_coordChart A hε _).trans (Eq.trans ?_ (congrArg Prod.fst hA))
    show Conjugation.mk (expGroup (squeeze ε (hF.torusLie (A (A.symm a))))) =
      Conjugation.mk (expGroup (squeeze ε (liePoint v.1)))
    rw [A.apply_symm_apply, ha]
  refine Exists.elim (exists_pullK_push_eq_pushK (σ := fibreTwisting τ)
    (σ' := (fibreTwisting τ).onSubgroup hF.torusGroup) (ψ := hF.torusGroup.subtype)
    (fy := id) (Fσ := id) continuous_subtype_val
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ S.lie
    (hF.isProperMap_torusVector A) (fun g w => (hF.smul_torusVector A d g w).symm)
    (hF.isProperSymbol_torusVector A S.lie)
    (hF.isBundleMapAlong_torus τ) hF.isClosed_torusPart.isClosedEmbedding_subtypeVal
    (hF.coordChart A hε) (hF.isOpenEmbedding_coordChart A hε hεinj) hEc hE hj
    (fun q w => congrArg Prod.snd (hjeq _)) hindep hrange hπ₀ hx₀ hνc heig
    hV he hT hrT hVT hw₀ hxw hSG hST h hp hSY hc hco) fun p' g₁ => ?_
  refine g₁.elim fun EL g₂ => g₂.elim fun hEL g₃ => g₃.elim fun w g₄ => ?_
  refine g₄.elim fun hp' g₅ => g₅.elim fun hELv g₆ => ?_
  delta HasTorusValue
  refine ⟨EL, hEL, w, fun q u hq => hELv q u (Subtype.ext ?_), g₆⟩
  have hp'' : ((fibreTwisting τ).act p' u).1.2 = τ.act p u :=
    congrArg (fun z => τ.act z u)
      ((congrArg (fun z : τ.PullbackFrames (Conjugation.oneMap (FixedPoint G)) => z.1.2)
        (show p' = p₀ from hp')).trans hp₀)
  exact hq.trans (congrArg Prod.snd (hEv _ (v₀ q.1.1) u hp'')).symm

end ConjugationTwisting

end KTheory

end
