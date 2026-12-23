/-
Intersection numbers of a class of a covering with its translate under an involution.
-/
import Canon.Lemmas.Knot.Solvable.InteriorCovering
import Canon.Lemmas.Knot.Solvable.InvolutionCup
import Canon.Lemmas.MixedLemmas.Duality.Number
import Canon.Lemmas.MixedLemmas.HalfSolvable.SolutionCycles
import Canon.Lemmas.MixedLemmas.HalfSolvable.TubeClasses

/-!
# Translates under an involution

Let `E → W` be a regular covering of oriented 4-manifolds and `τ` a covering transformation of
order 2.  The intersection number `x · τ(x)` of a class of degree 2 of `E` with its translate is
even: the points in which a surface meets its translate come in pairs.

## Main results

* `Supplements.singularChainPush_liftChain`: the lift of a chain is invariant.
* `Supplements.even_isIntersectionNumber_involution`
-/

open AlgebraicTopology CassonGordon CategoryTheory Set Simplicial Topology TopManifold MixedLemmas
  MixedLemmas.HalfSolvable FurtherNotions.Wall

noncomputable section

namespace Supplements

/-- The lift of a chain to a compact set that a transformation of the covering preserves is
invariant under this transformation. -/
theorem singularChainPush_liftChain {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    [T2Space X] {G : Type*} [AddGroup G] [AddAction G E] {U : Set X} {p : E → ↥U}
    (hp : IsAddQuotientCoveringMap p G) {n : ℕ} {K : Set E} (hK : IsCompact K) {g : G}
    (hg : ∀ e, g +ᵥ e ∈ K ↔ e ∈ K) (c : singularChain X n) :
    singularChainPush n (translate hp g) (liftChain hp K c) = liftChain hp K c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single σ r =>
    have hF := finite_liftsMeeting hp hK σ
    have hmem {j : G} (hj : ∀ e, j +ᵥ e ∈ K ↔ e ∈ K) {σ' : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌}
        (h : σ' ∈ liftsMeeting hp K σ) :
        singularSimplexMap n (translate hp j) σ' ∈ liftsMeeting hp K σ := by
      obtain ⟨h, t, ht⟩ := h
      refine ⟨h ▸ SingularSimplex.ext_toMap fun t => coverProj_vadd hp j _, t, (hj _).2 ht⟩
    rw [← Finsupp.smul_single_one σ r, map_smul, map_smul, liftChain,
      Finsupp.linearCombination_single, one_smul, finsum_mem_eq_finite_toFinset_sum _ hF, map_sum]
    congr 1
    refine Finset.sum_nbij' (singularSimplexMap n (translate hp g))
      (singularSimplexMap n (translate hp (-g)))
      (fun σ' h => hF.mem_toFinset.2 (hmem hg (hF.mem_toFinset.1 h)))
      (fun σ' h => hF.mem_toFinset.2 (hmem (fun e => ?_) (hF.mem_toFinset.1 h)))
      (fun σ' _ => SingularSimplex.ext_toMap fun t => neg_vadd_vadd g _)
      (fun σ' _ => SingularSimplex.ext_toMap fun t => vadd_neg_vadd g _)
      fun σ' _ => singularChainPush_single n _ σ' 1
    rw [← hg, vadd_neg_vadd]

/-- **Translates under an involution.**  The intersection number of a class of degree 2 of a regular
covering of an oriented 4-manifold with its translate under a covering transformation of order 2 is
even. -/
theorem even_isIntersectionNumber_involution {E W : Type} [TopologicalSpace E] [TopologicalSpace W]
    [PathConnectedSpace E] (hE : IsTopologicalManifold (2 + 2) E)
    (hW : IsTopologicalManifold (2 + 2) W) {p : C(E, W)} (hp : IsNormalCovering p)
    (hs : Function.Surjective p) {o : Orientation (2 + 2) E} {o' : Orientation (2 + 2) W}
    (ho : ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U) {τ : deckTransformations p} (hτ : τ ≠ 1)
    (hτ2 : τ * τ = 1) {x : H₂ E} {m : ℤ}
    (h : MixedLemmas.IsIntersectionNumber o x (push₂ (τ.1 : C(E, E)) x) m) : Even m := by
  have := hE.2.1
  have := hW.2.1
  have : NeZero (2 + 2) := ⟨by norm_num⟩
  obtain ⟨O, π, hO, -, hπp, hOE, hOo⟩ :=
    exists_pullbackOrientation two_pos hE hW hp.isCoveringMap.isLocalHomeomorph ho
  obtain ⟨_, hq, hact⟩ := exists_isAddQuotientCoveringMap hp hs
    (manifoldInterior_eq_preimage (n := 2 + 2) hp.isCoveringMap.isLocalHomeomorph)
  have hq' := hq.homeomorph_comp (Homeomorph.Set.univ ↥(manifoldInterior (2 + 2) W)).symm
  obtain rfl : coverProj hq' = π := ContinuousMap.ext fun e => Subtype.ext (hπp e).symm
  -- the involution of the interior
  let t := translate hq' (Additive.ofMul τ)
  have ht (e) : ((t e : ↥(manifoldInterior (2 + 2) E)) : E) = τ.1 e := hact τ e
  have htt (e) : t (t e) = e := Subtype.ext (by
    rw [ht, ht]
    exact DFunLike.congr_fun (congrArg Subtype.val hτ2) (e : E))
  have hte (e) : t e ≠ e := fun h => hτ (Subtype.ext (Homeomorph.ext (congrFun
    (hp.isCoveringMap.eq_of_comp_eq τ.1.continuous continuous_id τ.2 e.1
      ((ht e).symm.trans (congrArg Subtype.val h))))))
  -- the dual cocycle
  obtain ⟨x', y', K, μ, α, hx, hy, hK, hμ, hμo, hcap, hm⟩ := h
  obtain rfl : y' = push₂ t x' := (bijective_homologyMap_manifoldInterior hE 2).1 (hy.trans (by
    rw [← hx]
    refine (push_comp_apply _ _ _).symm.trans (Eq.trans ?_ (push_comp_apply _ _ _))
    exact congrArg (fun f => push₂ f x') (ContinuousMap.ext fun e => (ht e).symm)))
  obtain ⟨c, rfl, hc⟩ := hcap
  have hβ : singularCochainMap ℤ ℤ 2 t α.1 ∈ singularCocyclesB ℤ _ ℤ 2 :=
    (singularCocycleMap ℤ ℤ 2 t ⟨α.1, α.2.2⟩).2
  have hm' : m = Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2
      (singularCochainMap ℤ ℤ 2 t α.1) α.1) μ :=
    hm.symm.trans ((singularCocycleEval_push t ⟨α.1, α.2.2⟩ ⟨_, hβ⟩ rfl _).trans
      ((singularCocycleEval_homologyπ _ _ _).trans (hc _)))
  -- an invariant fundamental chain
  let K' : Set ↥(manifoldInterior (2 + 2) E) := K ∪ t '' K
  have hK' : IsCompact K' := hK.union (hK.image t.continuous)
  have htK (e) : t e ∈ K' ↔ e ∈ K' := by
    have h (e) (he : e ∈ K') : t e ∈ K' := by
      rcases he with he | ⟨e, he, rfl⟩
      · exact Or.inr ⟨e, he, rfl⟩
      · exact Or.inl (by rwa [htt])
    exact ⟨fun he => by simpa only [htt] using h _ he, h e⟩
  obtain ⟨z, hzU, hz⟩ := exists_isOrientedFundamentalChain_mem hO
    (hK'.image (coverProj hq').continuous) isOpen_univ (subset_univ _)
  have hν := isOrientedFundamentalChain_liftChain hq' hO isOpen_univ hK' hzU hz
  have hμν : HomologousRel Kᶜ μ (liftChain hq' K' z) := by
    refine IsOrientedFundamentalChain.homologousRel hOE hK ⟨hμ, fun e he => (hOo μ e).2
      ⟨singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 he)) _ hμ, hμo e he⟩⟩
      (hν.mono subset_union_left)
  have hcup := cochainCup_mem_relativeCochains_right (LinearMap.mul ℤ ℤ) 2
    (singularCochainMap ℤ ℤ 2 t α.1) α.2.1
  rw [hm', hμν.linearCombination_eq (R := ℤ) (mem_relativeCochains_iff_isVanishingOn.1 hcup)
    (mem_singularCocycles_iff.1 (cochainCup_mem_singularCocycles _ hβ α.2.2)),
    ← ZMod.intCast_eq_zero_iff_even]
  -- reduction modulo 2
  let γ : singularCochain ↥(manifoldInterior (2 + 2) E) (ZMod 2) 2 := fun σ => (α.1 σ : ZMod 2)
  have hγ : singularCoboundary (ZMod 2) _ (ZMod 2) 2 γ = 0 := by
    funext σ
    have h := congrFun (mem_singularCocycles_iff.1 α.2.2) σ
    simp only [singularCoboundary_apply_eq_sum, zsmul_eq_mul, Pi.zero_apply] at h ⊢
    simpa [γ] using congrArg (Int.cast : ℤ → ZMod 2) h
  let β : singularCochain ↥(manifoldInterior (2 + 2) E) (ZMod 2) 2 :=
    singularCochainMap (ZMod 2) (ZMod 2) 2 t γ
  have hβ' : singularCoboundary (ZMod 2) _ (ZMod 2) 2 β = 0 := by
    rw [← singularCochainMap_singularCoboundary, hγ, map_zero]
  have hβK : IsVanishingOn β K'ᶜ := fun σ hσ => by
    have h := mem_relativeCochains_iff_isVanishingOn.1 α.2.1 (singularSimplexMap 2 t σ)
      fun s hs => hσ s ((htK _).1 (Or.inl hs))
    exact (congrArg Int.cast h).trans Int.cast_zero
  have hβγ : singularCochainMap (ZMod 2) (ZMod 2) 2 t β = γ :=
    funext fun σ => congrArg γ (SingularSimplex.ext_toMap fun s => htt _)
  have key := linearCombination_cup_involution htt hte hβ' hβK
    (singularChainPush_liftChain hq' hK' htK z) hν.1
  rw [hβγ] at key
  rw [← key, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_eq_mul, zsmul_eq_mul, Int.cast_mul]
  exact congrArg _ (Int.cast_mul _ _)

end Supplements
