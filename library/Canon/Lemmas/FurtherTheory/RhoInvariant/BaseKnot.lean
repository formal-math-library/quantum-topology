/-
The rho invariant of the zero surgery on a genus one knot over the infinite cyclic group.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Family.Base
import Canon.Lemmas.FurtherTheory.RhoInvariant.BaseFilling
import Canon.Lemmas.FurtherTheory.RhoInvariant.BoundaryOrientation
import Canon.Lemmas.FurtherTheory.RhoInvariant.GramSignature
import Canon.Lemmas.Manifold3.DehnSurgeryUnique
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.TopManifold.ProjectivePlaneCyclicSignature

/-!
# A value of the rho invariant that is not zero

For `m ≥ 1` a genus one knot with the Seifert matrix of diagonal `-2`, `-m` has a zero surgery
bounding a four-manifold with ordinary signature zero, on which the abelianisation extends and
has the twisted form `baseForm m t`.  So the rho invariant over the integers exists and is the
mean of the signatures of this form on the circle, `2θ/π - 2` with `cos θ = 1 - 1/(4m)`.

## Main results

* `FurtherTheory.Rho.exists_isRhoInvariant_baseKnot`: this value, and no other.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set Function Topology SingularSimplex
open GroupRing TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank TopologicalFour.LTwo FarTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Rho

/-- **The rho invariant of the zero surgery on a genus one knot.**  It exists over the infinite
cyclic group for a surjective system and equals the twisted signature `2θ/π - 2` of a bounding
manifold with ordinary signature zero, and nothing else. -/
theorem exists_isRhoInvariant_baseKnot {m : ℕ} (hm : 1 ≤ m) :
    ∃ (K : Knot.Link (𝓡 3) Knot.CappedTube.Sphere₃ 1) (T : Knot.Tube K) (M : Type)
      (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M) (x : M)
      (φ : FundamentalGroup M x →* Multiplicative ℤ) (W : Type) (_ : TopologicalSpace W)
      (i : C(M, W)) (zM : singularChain M 3) (z b : singularChain W 4)
      (a : singularCochain W (Multiplicative ℤ) 1),
      T.IsZeroFramed ∧ Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M ∧ Surjective φ ∧
      (IsTopologicalManifold 4 W ∧ CompactSpace W) ∧ IsEmbedding i ∧ range i = boundary 4 W ∧
      Manifold.IsFundamentalCycle o zM ∧ IsRelativeFundamentalCycle z ∧
      b ∈ singularChainsIn W (boundary 4 W) 4 ∧
      singularChainBoundary W 4 z =
        Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom i)).app (op ⦋3⦌)) zM +
          singularChainBoundary W 4 b ∧
      IsGroupCocycle a ∧
      InducesHom (fun σ => a ((TopCat.toSSet.map (TopCat.ofHom i)).app (op ⦋1⦌) σ)) x φ ∧
      IsEquivariantL2Signature a z (2 * Real.arccos (1 - 1 / (4 * (m : ℝ))) / Real.pi - 2) ∧
      IsEquivariantL2Signature (fun _ => (1 : Unit)) z 0 ∧
      IsRhoInvariant o φ (2 * Real.arccos (1 - 1 / (4 * (m : ℝ))) / Real.pi - 2) ∧
      ∀ ρ, IsRhoInvariant o φ ρ → ρ = 2 * Real.arccos (1 - 1 / (4 * (m : ℝ))) / Real.pi - 2 := by
  classical
  obtain ⟨K, T, W, _, i, z, hT, hb⟩ := exists_baseFilling hm
  obtain ⟨hsol, hz, hrank, μ, ψ, a, hμ, hμψ, ha, hψ, C, hC, hG⟩ := hb
  have hL := Supplements.hasDualClasses_of_isSolution hsol
  obtain ⟨⟨⟨hWm, hWc, -⟩, hWconn, hi, hrange, -⟩, -⟩ := hsol
  obtain ⟨o', M, _, _, _, o₀, -, ⟨g⟩⟩ :=
    T.isDehnSurgery_zeroSurgerySpace.exists_isOrientedDehnSurgery_knot
      (Manifold.sphereOrientation 3)
  have hMS := T.isDehnSurgery_zeroSurgerySpace.of_homeomorph g
  have hMp := hMS.pathConnectedSpace_of_sphere
  set h : C(M, T.ZeroSurgerySpace) := (g.symm : C(M, T.ZeroSurgerySpace))
  set iM : C(M, W) := i.comp h with hiM
  have hiM' : IsEmbedding iM := hi.comp g.symm.isEmbedding
  have hrangeM : range iM = boundary 4 W := by
    rw [hiM, ContinuousMap.coe_comp, range_comp]
    simp [h, g.symm.surjective.range_eq, hrange]
  obtain ⟨o, zM, b, hzM, hbb, hd'⟩ := exists_boundary_eq_isFundamentalCycle o₀ hWm hiM' hrangeM hz
  -- the system on the filling
  set x : M := g (μ 1)
  set φ : FundamentalGroup M x →* Multiplicative ℤ :=
    Rank.Linking.cocycleHom (Rho.isGroupCocycle_pullCochain ha iM) x
  have hφ : Surjective φ := by
    have key : ∀ y, y = μ 1 → ∃ c : FundamentalGroup T.ZeroSurgerySpace y,
        Rank.Linking.cocycleHom ha (i y) (FundamentalGroup.map i y c) = Multiplicative.ofAdd 1 := by
      rintro _ rfl
      refine ⟨Rank.loopClass μ, Eq.trans ?_ hμψ⟩
      induction FundamentalGroup.map i (μ 1) (Rank.loopClass μ) using Quotient.inductionOn with
      | _ γ =>
        have := hψ γ
        rw [Rho.pathSimplex_eq_ofPath] at this
        exact (congrArg Inv.inv this).trans (inv_inv _)
    obtain ⟨c, hc⟩ := key (h x) (g.symm_apply_apply _)
    obtain ⟨c', rfl⟩ := (FundamentalGroup.map_homeomorph_bijective g.symm x).2 c
    have hc' : φ c' = Multiplicative.ofAdd 1 := by
      refine (Rank.loopValue_pullCochain ha iM x c').trans (Eq.trans ?_ hc)
      rw [hiM, FundamentalGroup.map_comp_apply]
      rfl
    intro n
    exact ⟨c' ^ Multiplicative.toAdd n, by
      rw [map_zpow, hc', ← ofAdd_zsmul]; simp⟩
  -- the two signatures
  have := hWm.t2Space
  have := hWm.1
  let _ := TopologicalSpace.metrizableSpaceMetric W
  have hrk : Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) ≤ (2 : ℕ) :=
    ((Cardinal.cast_toNat_of_lt_aleph0 hL.rank_lt_aleph0).symm.trans (congrArg _ hrank)).le
  have hZ := Kirby.ProjectivePlane.isPolyTorsionFreeAbelian_cyclic
  have hU : Group.IsPolyTorsionFreeAbelian Unit :=
    ⟨0, fun _ => ⊤, rfl, Subsingleton.elim _ _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  set s := 2 * Real.arccos (1 - 1 / (4 * (m : ℝ))) / Real.pi - 2
  have hs : IsEquivariantL2Signature a z s := by
    refine isEquivariantL2Signature_of_gram hWm hZ ha hz.1 hrk hC hG
      (fun d hd => Rank.vecMul_baseForm_eq_zero hZ hm _ hd)
      (isL2Signature_baseForm hm fun p q hpq => ?_)
    simpa [zpowersHom_apply, ← ofAdd_zsmul] using hpq
  have hs₀ : IsEquivariantL2Signature (fun _ => (1 : Unit)) z 0 := by
    have hmem : ∀ k, Rank.mapCochain (1 : Multiplicative ℤ →* Unit) (C k) ∈
        equivariantCocycles (fun _ => (1 : Unit)) (boundary 4 W) := fun k => by
      refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => by
        rw [Rank.mapCochain, mem_relativeCochains_iff_forall.1 (hC k).1 σ hσ, map_zero], ?_⟩
      have := Rank.equivariantCoboundary_mapCochain (aH := a) (1 : Multiplicative ℤ →* Unit) (C k)
      rw [(hC k).2] at this
      refine this.trans (funext fun σ => ?_)
      exact map_zero _
    have hgram : Matrix.of (fun k l => equivariantPairing (fun _ => (1 : Unit)) z
        (Rank.mapCochain 1 (C k)) (Rank.mapCochain 1 (C l))) = baseForm m (1 : Unit) := by
      refine Matrix.ext fun k l => ?_
      rw [baseForm_eq_map m (1 : Unit), ← hG,
          show zpowersHom Unit 1 = 1 from MonoidHom.ext fun _ => rfl]
      show equivariantPairing (fun σ => (1 : Multiplicative ℤ →* Unit) (a σ)) z _ _ = _
      rw [equivariantPairing_eq_cupValue, Rank.cupValue_mapCochain,
        ← equivariantPairing_eq_cupValue]
      rfl
    exact isEquivariantL2Signature_of_gram hWm hU (fun _ => rfl) hz.1 hrk hmem hgram
      (fun d hd => Rank.vecMul_baseForm_eq_zero hU hm _ hd) (Rank.isL2Signature_baseForm_one m)
  have hρ : IsRhoInvariant o φ s :=
    ⟨hMp.connectedSpace, W, inferInstance, iM, zM, z, b, a, hWm,
      inferInstance, hiM', hrangeM, hzM, hz, hbb, hd', ha,
      Rank.Linking.inducesHom_cocycleHom (Rho.isGroupCocycle_pullCochain ha iM) x,
      s, 0, hs, hs₀, (sub_zero s).symm⟩
  exact ⟨K, T, M, inferInstance, inferInstance, inferInstance, o, x, φ, W, inferInstance, iM, zM,
    z, b, a, hT, hMS, hφ, ⟨hWm, inferInstance⟩, hiM', hrangeM, hzM, hz, hbb, hd', ha,
    Rank.Linking.inducesHom_cocycleHom (Rho.isGroupCocycle_pullCochain ha iM) x, hs, hs₀, hρ,
    fun ρ hρ' => isRhoInvariant_unique hρ' hρ⟩

end FurtherTheory.Rho

end
