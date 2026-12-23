/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.TorusLine.Exists
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.PullPush
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.ThetaExpansion
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.ThomPush

/-!
# The push-forward from a product of tori

The push-forward along frames over a product of two tori times a representation `W` of a class that
is pulled back from `W` is a multiple of that of its product with the Thom class of the squares
around the unit.  The factor is the determinant of the type of the theta functions.

## Main results

* `KTheory.exists_push_torus_eq`: the comparison, with one sign for all data.
-/

noncomputable section

open Topology InnerProductSpace
open scoped OnePoint

namespace KTheory

open CompactOperatorBundle

variable {K κ : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [Fintype κ] [DecidableEq κ]

/-- The classes of the sections are a group of twisted classes. -/
theorem coe_zsmul_k0 {G X H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P) (n : ℤ)
    (w : τ.sectionsAction.k0) :
    ((n • w).1 : equivariantK0 τ.action) = n • (w.1 : equivariantK0 τ.action) :=
  map_zsmul (τ.twistedK.subtype.comp τ.twistedKEquiv.toAddMonoidHom) n w

omit [IsTopologicalGroup K] [CompactSpace K] [DecidableEq κ] in
/-- The product of multiples of a class. -/
theorem prod_pull_zsmul (m : ℤ) (b : SpaceK K (Circle × Circle)) :
    ∏ i : κ, SpaceK.pull (torusPlaneMap K i) (m • b) =
      m ^ Fintype.card κ • ∏ i : κ, SpaceK.pull (torusPlaneMap K i) b := by
  rw [Finset.prod_congr rfl fun i _ => (map_zsmul (SpaceK.pull (torusPlaneMap K i)) m b).trans
      (zsmul_eq_mul _ _), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    zsmul_eq_mul, Int.cast_pow]

/-- Multiples of the values of a homomorphism. -/
theorem zsmul_map_zsmul {A M : Type*} [AddCommGroup A] [AddCommGroup M] (N : A →+ M) (a m : ℤ)
    (u : A) : a • N (m • u) = (m * a) • N u := by
  rw [map_zsmul, smul_smul, mul_comm]

/-- The push-forward from a torus, for given classes of the tori. -/
theorem CompactOperatorBundle.TorusFrames.push_scalarPull_eq_zsmul [IsMulCommutative K]
    [ConnectedSpace K] {W V B H P : Type} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [ContinuousSMul ℝ W] [T2Space W] [LocallyCompactSpace W]
    [DistribMulAction K W] [SMulCommClass K ℝ W] [ContinuousSMul K W] [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] [DistribMulAction K V] [SMulCommClass K ℝ V] [ContinuousSMul K V]
    [TopologicalSpace B] [T2Space B] [MulAction K B] [ContinuousSMul K B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction K P] {τ : CompactOperatorBundle K B H P}
    (D : τ.TorusFrames κ W V) {v₀ : H} {ν : K → ℂ} (hv₀ : ‖v₀‖ = 1)
    (hν : ∀ k, (D.π k : H →L[ℂ] H) v₀ = ν k • v₀)
    {φ : (trivialTwisting K (TorusPair K κ × W) ℂ).sectionAlgebra →ₙₐ[ℂ]
      (τ.prodSpace V).sectionAlgebra}
    (hφ : (τ.prodSpace V).IsLineMap D.J.1 (fun q => (D.F q, (D.J.1 q).2)) v₀ φ)
    {r : ℝ → ℝ} (hr : Continuous r) (hmono : StrictMono r) (hπ : ∀ t, |r t| < Real.pi)
    {C : C(TorusPair K κ, OnePoint (TorusPlane K κ))} (h₁ : ∀ u, C ((torusChart K κ hr).1 u) = u)
    (h₂ : ∀ x ∉ Set.range (torusChart K κ hr).1, C x = ∞)
    (x : (trivialTwisting K W ℂ).sectionsAction.k0)
    (β : (trivialTwisting K (TorusPlane K κ) ℂ).sectionsAction.k0)
    (z : (trivialTwisting K (TorusPlane K κ × W) ℂ).sectionsAction.k0)
    (hz : (trivialPairing K (TorusPlane K κ) W).IsProduct β.1 x.1 z.1)
    {ℓ b : SpaceK K (Circle × Circle)} (hℓ : SpaceK.IsTorusLine ℓ) (hb : ℓ = 1 + b) {m : ℤ}
    (hm : ∏ i, SpaceK.pull (torusPlaneMap K i) b = m • SpaceK.pullCollapse C
      (equivariantK0.map (scalarValues K (TorusPlane K κ)) scalarValues_action β.1)) :
    hφ.push (scalarPull (ψ := MonoidHom.id K) continuous_id (v := Prod.snd)
        isProperMap_snd_of_compactSpace (fun _ _ => rfl) x.1) =
      (m * D.M.det : ℤ) • hφ.push (scalarPush (chartMap hr hmono hπ W)
        (isOpenEmbedding_torusChart hr hmono hπ W) z.1) := by
  have hx : equivariantK0.map (evalHom (∞ : OnePoint W))
      (evalInfty_onePointAction (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        (equivariantK0.map (scalarValues K W) scalarValues_action x.1) = 0 := by
    rw [map_scalarValues_eq]
    exact AlgAction.map_infty_scalarPointClass _
  refine (D.push_scalarPull_eq hv₀ hν hφ (fun k c w => smul_comm k c w) hℓ
    (Fintype.equivFin κ).symm x hx rfl).trans ?_
  refine Eq.trans ?_ (congrArg (fun u => (m * D.M.det : ℤ) • u)
    (D.push_scalarPush_of_isProduct hv₀ hν hr hmono hπ hφ C h₁ h₂ hx β z hz)).symm
  refine Eq.trans (congrArg Subtype.val ?_) (coe_zsmul_k0 (τ.prodSpace V) _ _)
  refine (SpaceK.map_pull_thetaClass _ (D.linePush_eq_zero hv₀ hν hx) hℓ _ _ hb).trans ?_
  rw [hm]
  exact zsmul_map_zsmul _ _ _ _

/-- **The push-forward from a torus.** -/
theorem exists_push_torus_eq [IsMulCommutative K] [ConnectedSpace K] {q₀ : TorusPlane K κ → ℝ}
    (S₀ : SpinorModule K (TorusPlane K κ) q₀) (hS₀ : ∀ k, S₀.rep k = 1) : ∃ ε : ℤˣ,
    ∀ (W V B H P : Type) [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
      [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
      [DistribMulAction K W] [SMulCommClass K ℝ W] [ContinuousSMul K W] [AddCommGroup V]
      [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
      [FiniteDimensional ℝ V] [DistribMulAction K V] [SMulCommClass K ℝ V] [ContinuousSMul K V]
      [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B] [MulAction K B] [ContinuousSMul K B]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
      [TopologicalSpace P] [MulAction K P] (τ : CompactOperatorBundle K B H P)
      (D : τ.TorusFrames κ W V) (v₀ : H) (ν : K → ℂ)
      (φ : (trivialTwisting K (TorusPair K κ × W) ℂ).sectionAlgebra →ₙₐ[ℂ]
        (τ.prodSpace V).sectionAlgebra)
      (hφ : (τ.prodSpace V).IsLineMap D.J.1 (fun q => (D.F q, (D.J.1 q).2)) v₀ φ)
      (x : ScalarK K W) (y : ScalarK K (TorusPlane K κ × W)) {r : ℝ → ℝ} (hr : Continuous r)
      (hmono : StrictMono r) (hπ : ∀ t, |r t| < Real.pi),
      (∀ (k : K) (b : B), k • b = b) → ‖v₀‖ = 1 → (∀ k, (D.π k : H →L[ℂ] H) v₀ = ν k • v₀) →
      x ∈ (trivialTwisting K W ℂ).twistedK →
      (trivialPairing K (TorusPlane K κ) W).IsProduct S₀.thomClass x y →
      hφ.push (scalarPull (ψ := MonoidHom.id K) continuous_id (v := Prod.snd)
          isProperMap_snd_of_compactSpace (fun _ _ => rfl) x) =
        (ε * D.M.det : ℤ) • hφ.push (scalarPush ⟨⟨Prod.map (torusChart K κ hr).1 (id : W → W),
          (isOpenEmbedding_torusChart hr hmono hπ W).continuous⟩, fun _ _ => rfl⟩
            (isOpenEmbedding_torusChart hr hmono hπ W) y) := by
  obtain ⟨ℓ, hℓ⟩ := SpaceK.exists_isTorusLine K
  obtain ⟨σ, hσ⟩ := hℓ.exists_eq_add_bott
  obtain ⟨ε, hε⟩ := exists_pullCollapse_scalarThomClass S₀ hS₀
  refine ⟨σ ^ Fintype.card κ * ε, ?_⟩
  intro W V B H P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ D v₀ ν φ hφ x y r
    hr hmono hπ _ hv₀ hν hx hxy
  have : LocallyCompactSpace W :=
    (Module.finBasis ℝ W).equivFunL.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  obtain ⟨C, h₁, h₂⟩ := exists_collapse
    (isOpenEmbedding_torusChart_self (K := K) (κ := κ) hr hmono hπ)
  have hc : IsOpenEmbedding fun v : WithTrivialAction K (Fin 2 → ℝ) =>
      (Circle.exp (r (v.out 0)), Circle.exp (r (v.out 1))) :=
    ((isOpenEmbedding_exp_comp hr hmono hπ).prodMap (isOpenEmbedding_exp_comp hr hmono hπ)).comp
      (Homeomorph.finTwoArrow (X := ℝ)).isOpenEmbedding
  obtain ⟨c, hc₁, hc₂⟩ := exists_collapse hc
  have hc₂' : ∀ z, (∀ v : Fin 2 → ℝ, z ≠ (Circle.exp (r (v 0)), Circle.exp (r (v 1)))) → c z = ∞ :=
    fun z hz => hc₂ z fun ⟨v, hv⟩ => hz v.out hv.symm
  obtain ⟨x, rfl⟩ := exists_sectionsAction_k0_eq hx
  obtain ⟨z, rfl⟩ := exists_sectionsAction_k0_eq (hxy.augmentation_product :
    y ∈ (trivialTwisting K (TorusPlane K κ × W) ℂ).twistedK)
  obtain ⟨β, hβ⟩ := exists_sectionsAction_k0_eq (S₀.augmentation_thomClass_eq_zero :
    S₀.thomClass ∈ (trivialTwisting K (TorusPlane K κ) ℂ).twistedK)
  refine D.push_scalarPull_eq_zsmul hv₀ hν hφ hr hmono hπ h₁ h₂ x β z (hβ ▸ hxy) hℓ
    (hσ r hr hmono hπ c (fun v => hc₁ (WithTrivialAction.mk v)) hc₂') ?_
  rw [hβ, S₀.map_thomClass, prod_pull_zsmul, Units.val_mul, mul_smul, Units.val_pow_eq_pow_val]
  refine congrArg (fun u => ((σ : ℤ) ^ Fintype.card κ) • u) ?_
  refine Eq.trans ?_ (congrArg (fun u => (ε : ℤ) • u)
    (hε r hr C c h₁ h₂ (fun v => hc₁ (WithTrivialAction.mk v)) hc₂')).symm
  rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

end KTheory

end
