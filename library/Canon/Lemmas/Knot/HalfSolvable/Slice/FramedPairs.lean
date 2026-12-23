/-
Framed surfaces with duals make a spin manifold.
-/
import Canon.Lemmas.Knot.Solvable.SurfaceInterior
import Canon.Lemmas.LinearAlgebra.ValueMatrixBasis
import Canon.Lemmas.RelativeCohomology.CupComm
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.RelativeCohomology.IntegralDetection
import Canon.Lemmas.SingularHomology.StandardSurfaceClass
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.FramingCocycle
import Canon.TopManifold.FramedSurface
import Canon.TopManifold.Spin

/-!
# Framed surfaces with duals

Let `W` be a compact connected orientable 4-manifold with boundary `M` such that `H₁(M) → H₁(W)`
is bijective onto a free group and `H₂(W)` is free of rank `n`, and let `n` framed surfaces have an
invertible matrix of intersection numbers.  Then their classes are a basis.  Modulo two the cocycles
near the surfaces exhaust the classes relative to the boundary, and each has square zero, as a
parallel copy carries the same class.  So `W` is spin.

The matrix is invertible if half of the surfaces are disjoint and the others are duals of them,
which may meet one another.

## Main results

* `TopManifold.isSpinFourManifold_of_isUnit_degree`: the manifold is spin.
* `TopManifold.exists_basis_isSurfaceClass_of_dualSurfaces`: surfaces with duals.
-/

open CategoryTheory AlgebraicTopology Set Topology
open scoped Matrix

noncomputable section

namespace TopManifold

variable {W : Type} [TopologicalSpace W]

/-- A framed surface has a framing by the plane of coordinate pairs, it is a compact connected
surface that carries a class, and it misses the boundary of a 4-manifold together with the image
of its framing. -/
theorem IsFramedSurface.exists_framing {N : ∀ x : W, Subgroup (FundamentalGroup W x)} {S : Set W}
    (h : IsFramedSurface N S) :
    CompactSpace S ∧ ConnectedSpace S ∧ (∃ α, IsSurfaceClass S α) ∧
      ∃ ν : C(S × Framing.Plane, W), IsOpenEmbedding ν ∧ (∀ s : S, ν (s, 0) = s) ∧
        ∀ q, ν q ∉ boundary 4 W := by
  obtain ⟨⟨g, hg⟩, ⟨ν₀, hν₀, hν₀0⟩, -⟩ := h
  obtain ⟨α, hα⟩ := exists_isSurfaceClass_of_isOfType hg
  have := hg.connectedSpace
  refine ⟨isCompact_iff_compactSpace.1 hα.isCompact, inferInstance, ⟨α, hα⟩, ?_⟩
  let L : Framing.Plane ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm
  refine ⟨⟨fun q => ν₀ (q.1, L q.2), hν₀.continuous.comp (by fun_prop)⟩,
    hν₀.comp (IsOpenEmbedding.id.prodMap L.isOpenEmbedding),
    fun s => (congrArg (fun y => ν₀ (s, y)) (PiLp.ext fun i => rfl : L 0 = 0)).trans (hν₀0 s),
    fun q hq => ?_⟩
  have h1 := (mem_boundary_iff_of_isOpenEmbedding hν₀ (q.1, L q.2)).1 hq
  have h2 : boundary (2 + 2) (S × EuclideanSpace ℝ (Fin 2)) = ∅ :=
    boundary_eq_empty_of_forall_exists_chart fun p => exists_chart_prod (hα.2.1 p.1)
      ⟨(Homeomorph.refl _).toOpenPartialHomeomorph, mem_univ p.2⟩
  exact (h2.subset h1 : (q.1, L q.2) ∈ (∅ : Set (S × EuclideanSpace ℝ (Fin 2))))

variable [T2Space W] {ι : Type*} {S : ι → Set W}

/-- **The intersection numbers of framed surfaces**: a unit for surfaces that meet transversely in
one point, and zero for disjoint surfaces and for a surface with itself. -/
theorem exists_degree_eq {N : ι → ∀ x : W, Subgroup (FundamentalGroup W x)}
    (hS : ∀ s, IsFramedSurface (N s) (S s)) :
    ∃ (α : ι → (singularChainComplexB ℤ W).homology 2)
      (ν : ∀ s, C(↥(S s) × Framing.Plane, W)) (hν : ∀ s, IsOpenEmbedding (ν s))
      (_ : ∀ s, CompactSpace (S s)),
      (∀ s, IsSurfaceClass (S s) (α s)) ∧ (∀ s q, ν s q ∉ boundary 4 W) ∧
        (∀ t s, MeetOnceTransversely (S s) (S t) → IsUnit (Framing.degree (ν t) (hν t) (α s))) ∧
          ∀ t s, s = t ∨ Disjoint (S t) (S s) → Framing.degree (ν t) (hν t) (α s) = 0 := by
  choose hc _ hcls ν hν hν0 hνb using fun s => (hS s).exists_framing
  choose α hα using hcls
  refine ⟨α, ν, hν, hc, hα, hνb, fun t s hm => ?_, fun t s h => ?_⟩
  · have hrange : range (fun x => ν t (x, 0)) = S t := by
      simp only [hν0 t, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
    obtain ⟨p, hp, Φ, hps, hT, hΦS⟩ := hm
    exact Framing.isUnit_degree_of_transverse (ν t) (hν t) (hα s) (hrange.symm ▸ hp) Φ hps hT
      (hrange.symm ▸ hΦS)
  · obtain ⟨γ, hγ, -⟩ := (hα s).exists_class
    rw [← hγ]
    rcases h with rfl | h
    · refine Framing.degree_eq_zero_of_forall_ne (ν s) (hν s) _ (fun _ => 1) (fun x y he => ?_) γ
      have h1 : ν s (x, 0) = ν s (y, fun _ => 1) := (hν0 s x).trans he
      exact zero_ne_one (congrFun (congrArg Prod.snd ((hν s).injective h1)) 0)
    · refine Framing.degree_eq_zero_of_forall_ne (ν t) (hν t) _ 0 (fun x y he => ?_) γ
      exact disjoint_left.1 h y.2 ((hν0 t y).symm.trans he.symm ▸ x.2 : (y : W) ∈ S s)

/-- **Surfaces with an invertible intersection matrix make a manifold spin.** -/
theorem isSpinFourManifold_of_isUnit_degree [Fintype ι] [DecidableEq ι] {M : Type}
    [TopologicalSpace M] (i : C(M, W)) (hman : IsTopologicalManifold 4 W) [CompactSpace W]
    (hor : Nonempty (Orientation 4 W)) (hi : IsEmbedding i) (hrange : range i = boundary 4 W)
    (hH1 : Function.Bijective (HomologicalComplex.homologyMap (singularChainMap ℤ i) 1).hom)
    [Module.Free ℤ ((singularChainComplexB ℤ W).homology 1)] [∀ s, CompactSpace (S s)]
    (b : Module.Basis ι ℤ ((singularChainComplexB ℤ W).homology 2))
    {ν : ∀ s, C(↥(S s) × Framing.Plane, W)} (hν : ∀ s, IsOpenEmbedding (ν s))
    (hνb : ∀ s q, ν s q ∉ boundary 4 W)
    (hD : IsUnit (Matrix.of fun t s => Framing.degree (ν t) (hν t) (b s))) :
    IsSpinFourManifold W := by
  refine ⟨hman, inferInstance, hor, fun φ hφ => ?_⟩
  let m := LinearMap.mul (ZMod 2) (ZMod 2)
  let B := boundary 4 W
  have hdet : ∀ ψ ∈ relativeCocycles (ZMod 2) W (ZMod 2) B 2,
      (∀ z, singularChainBoundary W 2 z = 0 → Finsupp.linearCombination ℤ ψ z = 0) →
        ψ ∈ relativeCoboundaries (ZMod 2) W (ZMod 2) B 2 := fun ψ hψ h => by
    rw [show B = range i from hrange.symm] at hψ ⊢
    exact mem_relativeCoboundaries_of_forall_intCycle i hi hH1 hψ h
  -- the cocycle of a copy at height `v`
  have hcop : ∀ (t : ι) (v : Framing.Plane),
      ∃ τ ∈ relativeCocycles (ZMod 2) W (ZMod 2) (range fun x => ν t (x, v))ᶜ 2,
        τ ∈ relativeCocycles (ZMod 2) W (ZMod 2) B 2 ∧ ∀ z : singularChain W 2,
          singularChainBoundary W 2 z = 0 → Finsupp.linearCombination ℤ τ z =
            ((Framing.degree (ν t) (hν t) (cycleClass ℤ (singularChainComplexB ℤ W) 2
              ((singularChainLinearEquivFinsupp ℤ W 2).symm z)) : ℤ) : ZMod 2) := fun t v => by
    obtain ⟨τ, hτ, hτe⟩ := Framing.exists_cocycle_degree (ν t) (hν t) (ZMod 2) v subset_rfl
    refine ⟨τ, hτ, ⟨relativeCochains_le_of_subset ?_ 2 hτ.1, hτ.2⟩, hτe⟩
    rintro _ hx ⟨y, rfl⟩
    exact hνb t _ hx
  -- the cocycles with vanishing square are closed under sums
  have hsq_add : ∀ a c, a ∈ relativeCocycles (ZMod 2) W (ZMod 2) B 2 →
      c ∈ relativeCocycles (ZMod 2) W (ZMod 2) B 2 →
      cochainCup m 2 2 a a ∈ relativeCoboundaries (ZMod 2) W (ZMod 2) B 4 →
      cochainCup m 2 2 c c ∈ relativeCoboundaries (ZMod 2) W (ZMod 2) B 4 →
      cochainCup m 2 2 (a + c) (a + c) ∈ relativeCoboundaries (ZMod 2) W (ZMod 2) B 4 := by
    intro a c ha hc' haa hcc
    have hcomm := cochainCup_sub_mem_relativeCoboundaries m ha hc'
    rw [show m.flip = m from LinearMap.ext₂ fun x y => mul_comm y x,
      show ((-1 : ℤ) ^ (2 * 2)) = 1 by norm_num, one_smul] at hcomm
    convert Submodule.add_mem _ (Submodule.add_mem _ haa hcc) hcomm using 1
    have hneg : -(cochainCup m 2 2 c a) = cochainCup m 2 2 c a :=
      funext fun σ => ZMod.neg_eq_self_mod_two _
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, sub_eq_add_neg, hneg]
    abel
  -- each cocycle of a copy has square zero
  choose τ hτA hτB hτe using fun t => hcop t 0
  have hsq : ∀ t, cochainCup m 2 2 (τ t) (τ t) ∈
      relativeCoboundaries (ZMod 2) W (ZMod 2) B 4 := by
    intro t
    obtain ⟨τ', hτ'A, hτ'B, hτ'e⟩ := hcop t fun _ => 1
    have hd : τ t - τ' ∈ relativeCoboundaries (ZMod 2) W (ZMod 2) B 2 := by
      refine hdet _ (Submodule.sub_mem _ (hτB t) hτ'B) fun z hz => ?_
      rw [sub_eq_add_neg, linearCombination_add_cochain,
        show -τ' = (-1 : ZMod 2) • τ' from (neg_one_smul _ _).symm,
        linearCombination_smul_cochain, hτe t z hz, hτ'e z hz, neg_one_smul, add_neg_cancel]
    have h1 := cochainCupAux_mem_relativeCoboundaries_right m (hτB t) hd 4 rfl
    have hopen : ∀ v : Framing.Plane, IsOpen (range fun x => ν t (x, v))ᶜ := fun v =>
      (isCompact_range (by fun_prop)).isClosed.isOpen_compl
    have hcov : (range fun x => ν t (x, (0 : Framing.Plane)))ᶜ ∪
        (range fun x => ν t (x, (fun _ => 1 : Framing.Plane)))ᶜ = univ :=
      eq_univ_of_forall fun x => by
        by_contra hx
        rw [mem_union, not_or, mem_compl_iff, mem_compl_iff, not_not, not_not] at hx
        obtain ⟨⟨p, rfl⟩, q, hq⟩ := hx
        exact zero_ne_one (congrFun (congrArg Prod.snd ((hν t).injective hq)) 0).symm
    obtain ⟨χ, hχ, θ, hθ, hθd⟩ := exists_relativeCocycles_union_sub_eq_coboundaryTo
      ((hopen 0).preimage continuous_subtype_val)
      ((hopen fun _ => 1).preimage continuous_subtype_val)
      (cochainCup_mem_relativeCochains_inf m (hτA t).1 hτ'A.1)
      (cochainCup_mem_singularCocycles m (hτA t).2 hτ'A.2)
    have hχ0 : χ = 0 := funext fun σ =>
      mem_relativeCochains_iff_forall.1 hχ.1 σ fun x => hcov ▸ mem_univ _
    have h2 : cochainCup m 2 2 (τ t) τ' ∈ relativeCoboundaries (ZMod 2) W (ZMod 2) B 4 := by
      refine mem_relativeCoboundaries_iff.2 ⟨-θ, Submodule.neg_mem _
        (relativeCochains_le_of_subset ?_ _ hθ.1), ?_⟩
      · rintro _ hx ⟨y, rfl⟩
        exact hνb t _ hx
      · rw [hχ0, zero_sub] at hθd
        rw [map_neg]
        exact neg_eq_iff_eq_neg.2 hθd
    rw [← cochainCup_eq_cochainCupAux, map_sub] at h1
    have h3 := Submodule.add_mem _ h1 h2
    rwa [sub_add_cancel] at h3
  -- the cocycles of the copies span
  choose z hz using fun s => intCycleClass_surjective (X := W) (k := 2) (b s)
  let A : Matrix ι ι (ZMod 2) := Matrix.of fun t s =>
    ((Framing.degree (ν t) (hν t) (b s) : ℤ) : ZMod 2)
  have hA : IsUnit A := hD.map (Int.castRingHom (ZMod 2)).mapMatrix
  obtain ⟨c, hcA⟩ : ∃ c, c ᵥ* A = fun s =>
      Finsupp.linearCombination ℤ φ (z s : singularChain W 2) :=
    ⟨_ ᵥ* A⁻¹, by rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det A).1 hA), Matrix.vecMul_one]⟩
  let ψ := φ - ∑ t, c t • τ t
  have hψ : ψ ∈ relativeCocycles (ZMod 2) W (ZMod 2) B 2 :=
    Submodule.sub_mem _ hφ (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hτB t))
  have hψz : ∀ s, Finsupp.linearCombination ℤ ψ (z s : singularChain W 2) = 0 := by
    intro s
    have hzd := singularChainBoundary_eq_zero_of_mem_relativeCycles_empty (z s)
    have hval : ∀ t, Finsupp.linearCombination ℤ (τ t) (z s : singularChain W 2) = A t s :=
      fun t => by
        rw [hτe t _ hzd, ← intCycleClass_apply, hz]
        rfl
    show cochainEval (ZMod 2) (ZMod 2) (z s : singularChain W 2) (φ - ∑ t, c t • τ t) = 0
    simp only [map_sub, map_sum, map_smul, cochainEval_apply, hval, smul_eq_mul]
    exact sub_eq_zero.2 (congrFun hcA s).symm
  have hψ0 : ψ ∈ relativeCoboundaries (ZMod 2) W (ZMod 2) B 2 := by
    refine hdet _ hψ fun x hx => ?_
    let x' : relativeCycles W (∅ : Set W) 2 := ⟨x, mem_relativeCycles_empty hx⟩
    obtain ⟨w, hw⟩ := (intCycleClass_eq_zero_iff
      (x' - ∑ s, b.repr (intCycleClass W 2 x') s • z s)).1 (by
        simp only [map_sub, map_sum, LinearMap.map_smul, hz, b.sum_repr, sub_self])
    have hw' : x = singularChainBoundary W 3 w +
        ∑ s, b.repr (intCycleClass W 2 x') s • (z s : singularChain W 2) := by
      rw [hw]
      simp [x']
    have hb0 : singularCoboundary (ZMod 2) W (ZMod 2) 2 ψ = 0 := hψ.2
    rw [hw', map_add, ← linearCombination_singularCoboundary_eq (R := ZMod 2), hb0]
    simp [hψz]
  -- conclusion
  have hψsq : cochainCup m 2 2 ψ ψ ∈ relativeCoboundaries (ZMod 2) W (ZMod 2) B 4 := by
    have := cochainCupAux_mem_relativeCoboundaries_left m hψ0 hψ 4 rfl
    rwa [← cochainCup_eq_cochainCupAux] at this
  have hsum : ∀ I : Finset ι, cochainCup m 2 2 (∑ t ∈ I, c t • τ t)
      (∑ t ∈ I, c t • τ t) ∈ relativeCoboundaries (ZMod 2) W (ZMod 2) B 4 := by
    intro I
    induction I using Finset.induction with
    | empty => simp
    | insert t I ht ih =>
      rw [Finset.sum_insert ht]
      refine hsq_add _ _ (Submodule.smul_mem _ _ (hτB t))
        (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hτB t)) ?_ ih
      rw [map_smul, map_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hsq t))
  have := hsq_add _ _ hψ (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hτB t)) hψsq
    (hsum Finset.univ)
  rwa [sub_add_cancel] at this

/-- **The classes of surfaces with duals form a basis** of a second homology group that is free of
their number, and their intersection matrix is invertible. -/
theorem exists_basis_isSurfaceClass_of_dualSurfaces {k : ℕ} {S : Fin k ⊕ Fin k → Set W}
    {N : Fin k ⊕ Fin k → ∀ x : W, Subgroup (FundamentalGroup W x)}
    (hS : ∀ s, IsFramedSurface (N s) (S s))
    (hmeet : (∀ i, MeetOnceTransversely (S (.inl i)) (S (.inr i))) ∧
      ∀ i t, t ≠ .inl i → t ≠ .inr i → Disjoint (S (.inl i)) (S t))
    (hH2 : Nonempty ((singularChainComplexB ℤ W).homology 2 ≃ₗ[ℤ] (Fin k ⊕ Fin k → ℤ))) :
    ∃ (b : Module.Basis (Fin k ⊕ Fin k) ℤ ((singularChainComplexB ℤ W).homology 2))
      (ν : ∀ s, C(↥(S s) × Framing.Plane, W)) (hν : ∀ s, IsOpenEmbedding (ν s))
      (_ : ∀ s, CompactSpace (S s)),
      (∀ s, IsSurfaceClass (S s) (b s)) ∧ (∀ s q, ν s q ∉ boundary 4 W) ∧
        IsUnit (Matrix.of fun t s => Framing.degree (ν t) (hν t) (b s)) := by
  obtain ⟨e⟩ := hH2
  obtain ⟨α, ν, hν, hc, hα, hνb, hunit, hzero⟩ := exists_degree_eq hS
  have hD : IsUnit (Matrix.of fun t s => Framing.degree (ν t) (hν t) (α s)) := by
    refine Matrix.isUnit_of_toBlocks₁₁_eq_zero (fun i j => ?_) (fun i j hij => ⟨?_, ?_⟩)
      fun i => ⟨hunit _ _ (hmeet.1 i).symm, hunit _ _ (hmeet.1 i)⟩
    · rcases eq_or_ne j i with rfl | hij
      · exact hzero _ _ (.inl rfl)
      · exact hzero _ _ (.inr (hmeet.2 i _ (by simpa using hij) Sum.inl_ne_inr))
    · exact hzero _ _ (.inr (hmeet.2 i _ Sum.inr_ne_inl (by simpa using hij.symm)))
    · exact hzero _ _ (.inr (hmeet.2 j _ Sum.inr_ne_inl (by simpa using hij)).symm)
  obtain ⟨b, rfl⟩ := (Module.Basis.ofEquivFun e).exists_coe_eq_of_isUnit
    (fun t => Framing.degree (ν t) (hν t)) α hD
  exact ⟨b, ν, hν, hc, hα, hνb, hD⟩

end TopManifold
