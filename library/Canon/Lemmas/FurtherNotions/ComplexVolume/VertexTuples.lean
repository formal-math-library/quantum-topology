/-
The values of developed chains and of the tuples of values at their vertices.
-/
import Canon.Lemmas.FurtherNotions.ComplexVolume.RelativeComparison
import Canon.Lemmas.Gauge.CheegerChernSimons.DevelopedChain
import Canon.Lemmas.Ptolemy.CosetChains
import Canon.Lemmas.Ptolemy.CuspCover

/-!
# Developed chains and tuples of vertices

Tuples of elements of `SL(n, ℂ)` are filled equivariantly by chains relative to the left cosets of
`N`. Let `F` be an equivariant continuous map of the universal cover of a three-manifold to
`SL(n, ℂ)` and `f` an equivariant map, maybe not continuous, with the same cosets over a part `B`
of the manifold, on whose simplices these are constant. For a chain of the cover whose boundary
lies over `B` up to the group, the fillings of the tuples of values of `f` at the vertices have the
value of the image of the chain under `F`.

## Main definitions and results

* `Ptolemy.CosetChains.IsTupleMap`: equivariant fillings of tuples.
* `Ptolemy.CosetChains.value_tuples_eq_chainCocycle`: the comparison.
-/

open Finsupp SingularSubdivision Set
open scoped Manifold Real

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Ptolemy.CosetChains

open Matrix EquivariantChain

variable {n : ℕ}

/-- Equivariant fillings of tuples of elements of `SL(n, ℂ)` by chains relative to cosets: a point
goes to its coset, the boundary of a tuple is filled by the alternating sum of its faces and a tuple
in one coset by zero. -/
structure IsTupleMap (Φ : ∀ k, (Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ) → CosetChains n k) :
    Prop where
  /-- The fillings are equivariant. -/
  smul : ∀ k (g : SpecialLinearGroup (Fin n) ℂ) x, Φ k (fun i => g * x i) = g • Φ k x
  /-- The boundary of a filling. -/
  boundary : ∀ k x, boundary n k (Φ (k + 1) x) =
    ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Φ k (x ∘ i.succAbove)
  /-- Points go to cosets. -/
  zero : ∀ x, Φ 0 x = point n (x 0)
  /-- Tuples in one coset go to zero. -/
  coset : ∀ k x, (∀ i, (x i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = x 0) →
    Φ (k + 1) x = 0

variable {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {x₀ : M}

/-- Two simplices of the universal cover over the same simplex differ by a loop. -/
theorem exists_smul_eq_of_proj_eq {k : ℕ} (σ τ : C(Splx k, UniversalCover M x₀))
    (h : ∀ t, (σ t).proj = (τ t).proj) : ∃ p : FundamentalGroup M x₀, p • σ = τ := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have : PreconnectedSpace (Splx k) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (k + 1))).isPreconnected
  obtain ⟨g, hg⟩ := UniversalCover.exists_loopTrans_eq
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M)
    (stdSimplex.vertex 0) σ τ h
  refine ⟨g.unop⁻¹, ContinuousMap.ext fun t => ?_⟩
  rw [hg]
  show UniversalCover.loopTrans (MulOpposite.op g.unop⁻¹⁻¹) _ = _
  rw [inv_inv]
  rfl

/-- **Comparison of developments.** Let `F` be an equivariant continuous map of the universal cover
to `SL(n, ℂ)` and `f` an equivariant map with the same cosets over `B`, where simplices have
constant cosets. On a chain with boundary over `B`, up to the group, the fillings of the tuples of
values of `f` at the vertices have the value of the image of the chain under `F`. -/
theorem value_tuples_eq_chainCocycle (ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin n) ℂ)
    (F : C(UniversalCover M x₀, SpecialLinearGroup (Fin n) ℂ))
    (hF : ∀ (p : FundamentalGroup M x₀) z, F (p • z) = ρ p * F z)
    (f : UniversalCover M x₀ → SpecialLinearGroup (Fin n) ℂ)
    (hf : ∀ (p : FundamentalGroup M x₀) z, f (p • z) = ρ p * f z) (B : Set M)
    (hfF : ∀ z : UniversalCover M x₀, z.proj ∈ B →
      (F z : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = f z)
    (hB : ∀ (k : ℕ) (σ : C(Splx k, UniversalCover M x₀)), (∀ t, (σ t).proj ∈ B) → ∀ s t,
      (F (σ s) : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = F (σ t))
    {Φ : ∀ k, (Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ) → CosetChains n k} (hΦ : IsTupleMap Φ)
    (c : SChain (UniversalCover M x₀) 3)
    (hc : ∀ τ ∈ (push ⟨UniversalCover.proj, (isCoveringMap_coverProj x₀).continuous⟩ 2
      (sbdry _ 2 c)).support, range τ ⊆ B) :
    value n (linearCombination ℤ (fun σ : C(Splx 3, UniversalCover M x₀) =>
      Φ 3 fun i => f (σ (vertices 3 i))) c) = Gauge.chainCocycle n (push F 3 c) := by
  classical
  let pr : C(UniversalCover M x₀, M) :=
    ⟨UniversalCover.proj, (isCoveringMap_coverProj x₀).continuous⟩
  let _ : ∀ k, DistribMulAction (FundamentalGroup M x₀) (CosetChains n k) := fun k =>
    DistribMulAction.compHom (CosetChains n k) ρ
  have hsm : ∀ k (p : FundamentalGroup M x₀) (t : CosetChains n k), p • t = ρ p • t :=
    fun _ _ _ => rfl
  let d : ∀ k, C(Splx (k + 1), UniversalCover M x₀) → C(Splx k, UniversalCover M x₀) →₀ ℤ :=
    fun k σ => sbdry _ k (single σ 1)
  have hlin : ∀ k (z : SChain (UniversalCover M x₀) (k + 1)),
      linearCombination ℤ (d k) z = sbdry _ k z := fun k z => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single x m => rw [linearCombination_single, ← map_smul, smul_single_one]
  have hd : ∀ k (p : FundamentalGroup M x₀) (σ : C(Splx (k + 1), UniversalCover M x₀)),
      d k (p • σ) = mapDomain (p • ·) (d k σ) := fun k p σ => by
    simp only [d, sbdry_single, mapDomain_finsetSum, mapDomain_smul, mapDomain_single]
    rfl
  have hfree : ∀ k (p : FundamentalGroup M x₀) (σ : C(Splx k, UniversalCover M x₀)),
      p • σ = σ → p = 1 := fun k p σ h =>
    eq_one_of_coverSMul_eq p (σ (stdSimplex.vertex 0)) (DFunLike.congr_fun h _)
  let f₁ : ∀ k, C(Splx k, UniversalCover M x₀) → CosetChains n k := fun k σ =>
    Φ k fun i => f (σ (vertices k i))
  let f₂ : ∀ k, C(Splx k, UniversalCover M x₀) → CosetChains n k := fun k σ =>
    ofChain n k (single (F.comp σ) 1)
  have h₁ : IsChainMap (G := FundamentalGroup M x₀) d (boundary n) f₁ := by
    refine ⟨fun k p σ => ?_, fun k σ => ?_⟩
    · rw [hsm, ← hΦ.smul]
      exact congrArg (Φ k) (funext fun i => hf p _)
    · simp only [f₁, d, hΦ.boundary, sbdry_single, map_sum, map_smul, linearCombination_single,
        one_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      funext j
      simp only [Function.comp_apply, ContinuousMap.comp_apply, face_eq_affine]
      rw [show vertices k j = stdSimplex.vertex j from rfl, affine_vertex]
      rfl
  have h₂ : IsChainMap (G := FundamentalGroup M x₀) d (boundary n) f₂ := by
    refine ⟨fun k p σ => ?_, fun k σ => ?_⟩
    · rw [hsm, ← ofChain_smul]
      exact congrArg (fun τ => ofChain n k (single τ 1)) (ContinuousMap.ext fun t => hF p _)
    · simp only [f₂, d, boundary_ofChain, sbdry_single, map_sum, map_smul,
        linearCombination_single, one_smul, map_zsmul]
      rfl
  let S : ∀ k, Set C(Splx k, UniversalCover M x₀) := fun k => {σ | ∀ t, (σ t).proj ∈ B}
  have hSF : ∀ k, ∀ σ ∈ S k, ∀ s t,
      (F (σ s) : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = F (σ t) :=
    fun k σ hσ => hB k σ hσ
  have hagree : ∀ k, ∀ σ ∈ S k, f₂ k σ = f₁ k σ := by
    rintro (_ | k) σ hσ
    · show ofChain n 0 (single (F.comp σ) 1) = Φ 0 _
      rw [hΦ.zero, ofChain_zero_single]
      exact congrArg (point n) (hfF _ (hσ _))
    · show ofChain n (k + 1) (single (F.comp σ) 1) = Φ (k + 1) _
      rw [hΦ.coset k _ fun i => by
        rw [← hfF _ (hσ _), ← hfF _ (hσ _)]
        exact hSF _ σ hσ _ _]
      exact ofChain_succ_single_eq_zero n k _ fun s t => hSF _ σ hσ s t
  have hε : ∀ σ, augmentation n (f₂ 0 σ) = augmentation n (f₁ 0 σ) := fun σ => by
    show augmentation n (ofChain n 0 (single (F.comp σ) 1)) = augmentation n (Φ 0 _)
    rw [hΦ.zero, ofChain_zero_single, augmentation_point, augmentation_point]
  have key := value_eq_of_eqOn (G := FundamentalGroup M x₀) (d := d) (δ := boundary n)
    (ε := augmentation n) hd (fun k σ => by
      rw [hlin]
      exact sbdry_sbdry _) hfree (fun k p t => boundary_smul n k (ρ p) t)
    (exists_boundary_eq n) (exists_boundary_eq_of_augmentation n) h₁ h₂ hε S
    (fun k p σ hσ t => hσ t)
    (fun k σ hσ τ hτ t => by
      have hτ' : τ ∈ (∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          single (σ.comp (face k i)) (1 : ℤ)).support := by
        rwa [← sbdry_single]
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ')
      have hi' := Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hi))
      rw [hi']
      exact hσ _)
    hagree (value n) (fun p t => value_smul n (ρ p) t) (value_boundary n) (n := 2) (c := c)
    (fun q hq => by
      obtain ⟨σ, rfl⟩ := Quotient.exists_rep q
      refine ⟨σ, ?_, rfl⟩
      let j : MulAction.orbitRel.Quotient (FundamentalGroup M x₀) C(Splx 2, UniversalCover M x₀) →
          C(Splx 2, M) := Quotient.lift (fun τ => pr.comp τ) fun a b hab => by
        obtain ⟨p, rfl⟩ := MulAction.orbitRel_apply.mp hab
        rfl
      have hj : Function.Injective j := by
        intro a b hab
        induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
        obtain ⟨p, hp⟩ := exists_smul_eq_of_proj_eq b a fun t => (DFunLike.congr_fun hab t).symm
        exact Quotient.sound' (MulAction.orbitRel_apply.2 ⟨p, hp⟩)
      have hmem : j (Quotient.mk'' σ) ∈ (push pr 2 (sbdry _ 2 c)).support := by
        have e : push pr 2 (sbdry _ 2 c) = mapDomain j (mapDomain (Quotient.mk'' : _ →
            MulAction.orbitRel.Quotient (FundamentalGroup M x₀) C(Splx 2, UniversalCover M x₀))
              (linearCombination ℤ (d 2) c)) := by
          rw [hlin, ← mapDomain_comp]
          rfl
        rw [e, mapDomain_support_of_injective hj]
        exact Finset.mem_image_of_mem j hq
      exact fun t => hc _ hmem ⟨t, rfl⟩)
  refine key.symm.trans ?_
  clear key hc
  rw [← value_ofChain]
  congr 1
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single σ m => rw [linearCombination_single, push_single, ← smul_single_one, map_zsmul]

end Ptolemy.CosetChains

end
