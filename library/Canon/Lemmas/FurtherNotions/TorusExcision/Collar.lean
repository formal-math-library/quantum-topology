/-
Collars of tori which a 1-manifold crosses transversally.
-/
import Canon.Lemmas.TopologicalTheories.Excision.TorusExample
import Canon.Lemmas.InstantonFloer.SmoothSurface
import Canon.Lemmas.Links2.OpenHandle.Squeeze
import Canon.Lemmas.Manifold.Orientation.NegativeJacobian
import Canon.Lemmas.FurtherNotions.TorusExcision.LevelField
import Canon.Lemmas.FurtherNotions.TorusExcision.Reglue

/-!
# Collars of tori

A torus in a closed oriented three-manifold with a link and a 1-manifold `ω` misses the link, and
`ω` crosses it transversally.  Then the torus has a positive collar in which `ω` consists of lines.
So two such tori with the same crossings are the tori of an excision.

## Main definition

* `FarTopology.Excision.TorusCrosses`: a transversal crossing of a torus and `ω`.

## Main results

* `FarTopology.Excision.exists_collar`: the collar.
* `FarTopology.Excision.exists_torusExcision`: the excision.
-/

open scoped Manifold ContDiff
open Set Topology Function Manifold Module

noncomputable section

namespace FarTopology.Excision

/-- The 1-manifold `ω` contains a curve that crosses the torus `τ` transversally at `τ p`. -/
def TorusCrosses (X : TwistedLink) (τ : Circle × Circle → X.Y) (p : Circle × Circle) : Prop :=
  ∃ γ : ℝ → X.Y, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0 ∧ γ 0 = τ p ∧
    (∀ᶠ t in 𝓝 0, γ t ∈ X.curve) ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ) ∉ range (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 3) τ p)

variable {X : TwistedLink} {τ : Circle × Circle → X.Y} {F : Finset (Circle × Circle)}

/-- A torus in a closed oriented three-manifold has an equation. -/
theorem exists_torusEquation (hτ : IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) (𝓡 3) ∞ τ) :
    ∃ u : X.Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
      ∀ p, u (τ p) = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (τ p) ≠ 0 := by
  have h0 := Published3.isEmbeddedSubmanifold_of_isSmoothEmbedding hτ
  obtain ⟨u, hu, h⟩ := InstantonFloer.exists_surfaceEquation X.orientation
    (X := ⟨FlatTorus 2, FlatTorus.orientation 2⟩) (f := τ ∘ torusAngles)
    ⟨h0.isEmbedding.comp torusAngles.toHomeomorph.isEmbedding,
      h0.contMDiff.comp torusAngles.contMDiff, fun x => by
        rw [mfderiv_comp x (h0.contMDiff.mdifferentiableAt (by simp))
          (torusAngles.contMDiff.mdifferentiableAt (by simp))]
        exact (h0.injective_mfderiv _).comp
          ((torusAngles.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective⟩
  refine ⟨u, hu, fun p => ?_⟩
  have h1 := h (torusAngles.symm p)
  rwa [comp_apply, torusAngles.apply_symm_apply] at h1

/-- **The equation of `ω` at a crossing.**  Where `ω` crosses a torus it has a local equation which
is regular together with that of the torus. -/
theorem exists_crossingEquation (hτ : IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) (𝓡 3) ∞ τ) {u : X.Y → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hu0 : ∀ p, u (τ p) = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (τ p) ≠ 0) {p : Circle × Circle}
    (hp : τ p ∈ X.curve \ X.link) (h : TorusCrosses X τ p) :
    ∃ (V : Set X.Y) (f : X.Y → ℂ), IsOpen V ∧ τ p ∈ V ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ f V ∧
      (∀ y ∈ V, f y = 0 ↔ y ∈ X.curve) ∧ ∀ (r : ℝ) (c : ℂ), ∃ v : TangentSpace (𝓡 3) (τ p),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (τ p) v = r ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (τ p) v = c := by
  obtain ⟨γ, hγ, hγ0, hγω, ht⟩ := h
  obtain ⟨φ, hφ, hpφ, hφω⟩ := X.isLinkLocus.2.1 (τ p) hp
  obtain ⟨f, hf, hf0, hfs, hfγ⟩ := InstantonFloer.IsAxisChart.exists_equation ⟨hφ, hφω⟩
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (τ p)
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (τ p)
  let T : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 3) τ p
  let v₀ : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ)
  have hDv : D v₀ = 0 := by
    have h1 : (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (γ 0) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) = D := by
      rw [hγ0]
    exact h1 ▸ hfγ γ 0 (hγ0 ▸ hpφ) hγ hγω
  have hAv : A v₀ ≠ 0 := fun h => by
    have h1 := Published3.isEmbeddedSubmanifold_of_isSmoothEmbedding hτ
    have h2 := mfderiv_comp p (hu.mdifferentiableAt (by simp) (x := τ p))
      (h1.contMDiff.mdifferentiableAt (by simp))
    rw [show u ∘ τ = fun _ => (0 : ℝ) from funext fun p => (hu0 p).1, mfderiv_const] at h2
    have h3 : LinearMap.range T.toLinearMap = LinearMap.ker A.toLinearMap := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨v, rfl⟩
        exact (DFunLike.congr_fun h2 v).symm
      · have h4 := Module.Dual.finrank_ker_add_one_of_ne_zero (f := A.toLinearMap)
          fun h4 => (hu0 p).2 (ContinuousLinearMap.ext fun v => DFunLike.congr_fun h4 v)
        rw [LinearMap.finrank_range_of_inj (f := T.toLinearMap) (h1.injective_mfderiv p)]
        simp at h4 ⊢
        omega
    exact ht (h3.ge h)
  refine ⟨φ.source, f, φ.open_source, hpφ, hf, hf0, fun r c => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, D w = c := hfs _ hpφ c
  refine ⟨w + ((r - A w) / A v₀) • v₀, ?_, ?_⟩
  · show A _ = r
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hAv, add_sub_cancel]
  · show D _ = c
    rw [map_add, map_smul, hDv, smul_zero, add_zero, hw]

/-- The reflection of the line reverses the orientation of space. -/
theorem exists_reflection : ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
    (∀ q, torusCoord (D q) = ((torusCoord q).1, -(torusCoord q).2)) ∧
      ∀ q, TorusModel.spaceOrientation.PreservesAt (-TorusModel.spaceOrientation) D q := by
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    .id ℝ _ - (2 : ℝ) • (EuclideanSpace.proj (2 : Fin 3)).smulRight
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  refine ⟨D, fun q => ?_, fun q => Orientation.preservesAt_ofModel_neg_of_det_neg _ ?_⟩
  · simp [torusCoord, D]
    ring
  · rw [D.fderiv, ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, D]

/-- **Collars of tori.**  A torus misses the link, and `ω` crosses it transversally.  Then it has a
positive collar in which `ω` consists of lines, in each neighbourhood. -/
theorem exists_collar (hτ : IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) (𝓡 3) ∞ τ)
    (hF : τ ⁻¹' X.curve = F) (ht : ∀ p ∈ F, TorusCrosses X τ p) {O : Set X.Y} (hO : IsOpen O)
    (hτO : range τ ⊆ O) (hK : Disjoint O X.link) :
    ∃ c : TorusLine → X.Y, IsOpenEmbedding c ∧
      ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c ∧ IsPositiveCollar X c ∧
        range c ⊆ O ∧ c ⁻¹' X.curve = (F : Set (Circle × Circle)) ×ˢ univ ∧
          ∀ p, c (p, 0) = τ p := by
  obtain ⟨u, hu, hu0⟩ := exists_torusEquation hτ
  have h0 := Published3.isEmbeddedSubmanifold_of_isSmoothEmbedding hτ
  have h1 := fun p (hp : p ∈ F) => exists_crossingEquation hτ hu hu0
    ⟨hF.ge hp, disjoint_left.1 hK (hτO ⟨p, rfl⟩)⟩ (ht p hp)
  choose! V f hV hpV hf hfω hs using h1
  obtain ⟨c₀, hc0, hci, hc⟩ := exists_straightCollar h0.contMDiff h0.isEmbedding.injective
    h0.injective_mfderiv (by simp) hu (fun p => (hu0 p).1) (fun p => (hu0 p).2) X.isLinkLocus.1
    (P := F) (fun x hx => hF.le hx) hV hpV hf hfω hs hO fun x => hτO ⟨x, rfl⟩
  -- the collar on the whole line
  let q (p : TorusLine) : ℝ × (Circle × Circle) := (OpenPartialHomeomorph.univUnitBall p.2, p.1)
  have hq1 (p) : (q p).1 ∈ Ioo (-1 : ℝ) 1 := by
    have h := OpenPartialHomeomorph.univUnitBall.map_source (x := p.2) (mem_univ _)
    rwa [OpenPartialHomeomorph.univUnitBall_target, Real.ball_eq_Ioo, zero_sub, zero_add] at h
  have hq : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ∞ q := fun p =>
    ((Diffeomorph.prodComm ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) (Circle × Circle) ℝ ∞).isLocalDiffeomorph
      p).comp _ _ (Published2.OpenHandle.isLocalDiffeomorph_univUnitBall.prodMap
        (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞).isLocalDiffeomorph _)
  let c : TorusLine → X.Y := c₀ ∘ q
  have hcl : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c := fun p =>
    (hq p).comp _ _ (hc _ (hq1 p)).2.1
  have hce : IsOpenEmbedding c := hcl.isLocalHomeomorph.isOpenEmbedding_of_injective
    fun a b hab => by
      have h := hci ⟨hq1 a, mem_univ _⟩ ⟨hq1 b, mem_univ _⟩ hab
      exact Prod.ext (congrArg Prod.snd h)
        (OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _) (congrArg Prod.fst h))
  suffices h : ∃ r : TorusLine ≃ₘ^∞⟮((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ),
      ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)⟯ TorusLine, (∀ p, (r p).1 = p.1) ∧
        (∀ p, r (p, 0) = (p, 0)) ∧ IsPositiveCollar X (c ∘ r) by
    obtain ⟨r, hr, hr0, hrp⟩ := h
    refine ⟨c ∘ r, hce.comp r.toHomeomorph.isOpenEmbedding, hcl.contMDiff.comp r.contMDiff, hrp,
      ?_, ?_, fun p => ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact (hc _ (hq1 _)).1
    · ext p
      rw [mem_preimage, comp_apply, mem_prod, ← hF, mem_preimage, ← hr p]
      exact ((hc _ (hq1 (r p))).2.2).trans (and_iff_left (mem_univ _)).symm
    · rw [comp_apply, hr0]
      simp [c, q, hc0]
  -- the sign of the collar
  have hct (q) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (c ∘ torusCoord) q :=
    (isLocalDiffeomorph_torusCoord q).comp _ _ (hcl _)
  rcases TorusModel.spaceOrientation.forall_preservesAt_or_forall_neg X.orientation (n := ∞)
    (by simp) isPreconnected_univ fun q _ => hct q with h | h
  · exact ⟨Diffeomorph.refl _ _ ∞, fun _ => rfl, fun _ => rfl,
      TorusModel.isPositiveCollar_collar (fun _ => rfl) fun q => h q trivial⟩
  · obtain ⟨D, hD, hDo⟩ := exists_reflection
    exact ⟨(Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞).prodCongr
      (ContinuousLinearEquiv.neg ℝ).toDiffeomorph, fun _ => rfl, fun _ => Prod.ext rfl neg_zero,
      TorusModel.isPositiveCollar_collar (f := (c ∘ torusCoord) ∘ D)
        (fun q => congrArg c (hD q).symm) fun q =>
          (Orientation.preservesAt_neg_left_iff.2 (h (D q) trivial)).comp (hDo q)
            ((hct _).mdifferentiableAt (by simp)) D.differentiableAt.mdifferentiableAt⟩

/-- **Excision along tori exists.**  Two disjoint tori in a closed oriented three-manifold miss the
link, and `ω` crosses them transversally, over the same odd number of points of the standard torus.
Then the manifold may be cut along the tori and glued again crosswise. -/
theorem exists_torusExcision {τ : Fin 2 → Circle × Circle → X.Y}
    (hτ : ∀ i, IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) (𝓡 3) ∞ (τ i))
    (hd : Disjoint (range (τ 0)) (range (τ 1))) (hK : ∀ i, Disjoint (range (τ i)) X.link)
    (hF : ∀ i, τ i ⁻¹' X.curve = F) (hodd : Odd F.card)
    (ht : ∀ i, ∀ p ∈ F, TorusCrosses X (τ i) p) :
    ∃ (X' : TwistedLink) (D : TorusExcision X X'), D.feet = F ∧
      ∀ i p, D.collar i (p, 0) = τ i p := by
  have hc (i) : IsCompact (range (τ i)) := isCompact_range (hτ i).isEmbedding.continuous
  have hKc : IsClosed X.link := by
    obtain ⟨n, e, he, -, hU⟩ := X.isSmoothLink
    exact hU ▸ isClosed_iUnion_of_finite fun i => (isCompact_range
      (he i).isEmbedding.continuous).isClosed
  obtain ⟨V, W, hV, hW, hV0, hW1, hVW⟩ := SeparatedNhds.of_isCompact_isCompact (hc 0) (hc 1) hd
  have h1 (i : Fin 2) : ∃ O, IsOpen O ∧ range (τ i) ⊆ O ∧ O ⊆ ![V, W] i := by
    fin_cases i
    exacts [⟨V, hV, hV0, subset_rfl⟩, ⟨W, hW, hW1, subset_rfl⟩]
  choose O hO hτO hOV using h1
  choose c hce hcs hcp hcO hcω hcτ using fun i => exists_collar (hτ i) (hF i) (ht i)
    ((hO i).inter hKc.isOpen_compl) (subset_inter (hτO i) (disjoint_left.1 (hK i)))
    (disjoint_left.2 fun _ hy => hy.2)
  have hcp : IsCollarPair X F c := ⟨fun i => ⟨hce i, hcs i, hcp i,
    disjoint_left.2 fun _ hy => (hcO i hy).2, hcω i⟩, hVW.mono
      (fun _ hy => hOV 0 (hcO 0 hy).1) fun _ hy => hOV 1 (hcO 1 hy).1⟩
  obtain ⟨X', D, hD, rfl⟩ := hcp.exists_torusExcision hodd
  exact ⟨X', D, hD, hcτ⟩

end FarTopology.Excision
