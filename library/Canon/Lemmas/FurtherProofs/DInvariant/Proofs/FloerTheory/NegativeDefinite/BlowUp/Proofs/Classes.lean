import Canon.Lemmas.Manifold.SmallFundamentalCycle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.BlowUp.Proofs.Degree
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.BordismSquare

/-!
# The intersection form of a blow-up

The classes of a blow-up are the pulled back classes of the bordism and the multiples of the
class `e` pulled back from the class dual to the line, and the square of a class `y + k e` is
the square of `y` less `k²`.  So a blow-up of a negative definite bordism between rational
homology spheres is negative definite, of second Betti number one higher.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsLineClass`: the class dual to the
  line.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsCollapsePair.isCupSquare_add_smul`:
  the squares.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsCollapsePair.isNegativeDefinite`:
  definiteness.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsCollapsePair.finrank_eq`: the
  Betti number. -/

open scoped Manifold ContDiff Topology

open Set Function Metric Topology Module AlgebraicTopology
  FurtherProofs.DInvariant.AlgebraicTopology BordismB FurtherProofs.DInvariant.BordismB
  FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis Kirby Kirby.ProjectivePlane

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

open FurtherProofs.DInvariant

/-- Four-space. -/
@[reducible] private def R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The two-sphere. -/
@[reducible] private def S2 : Type := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The rational class `α` is dual to the line for the fundamental cycle `μ` of the sphere: it
is the class of an integral cocycle `a`, zero on the affine chart about `[0 : 0 : 1]`, with value
one on the line. -/
def IsLineClass (μ : singularChain S2 2) (a : singularCochain ProjectivePlane ℤ 2)
    (α : singularCohomologyB ℚ ProjectivePlane ℚ 2) : Prop :=
  singularCoboundary ℤ ProjectivePlane ℤ 2 a = 0 ∧ IsVanishingOn a (affine 2) ∧
    Finsupp.linearCombination ℤ a (singularChainPush 2 infLine μ) = 1 ∧
      ∃ h, α = Submodule.Quotient.mk
        (⟨fun σ => (a σ : ℚ), h⟩ : singularCocyclesB ℚ ProjectivePlane ℚ 2)

/-- There is a class dual to the line. -/
theorem exists_isLineClass : ∃ (o : Manifold.Orientation (𝓡 2) S2) (μ : singularChain S2 2)
    (a : singularCochain ProjectivePlane ℤ 2) (α : singularCohomologyB ℚ ProjectivePlane ℚ 2),
    (∀ c, (Manifold.Orientation.euclidean 2).PreservesAt o planeParam c) ∧
      Manifold.IsFundamentalCycle o μ ∧ IsLineClass μ a α := by
  obtain ⟨o, ho⟩ := exists_preservesAt_planeParam
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o (n := 2)
    finrank_euclideanSpace_fin
  obtain ⟨a, ha, hav, haμ⟩ := exists_lineCocycle hμ 2
  have ha' : (fun σ => (a σ : ℚ)) ∈ singularCocyclesB ℚ ProjectivePlane ℚ 2 := by
    refine mem_singularCocycles_iff.2 (funext fun σ => ?_)
    have e := congrFun ha σ
    simp only [singularCoboundary_apply_eq_sum, zsmul_eq_mul, Pi.zero_apply] at e ⊢
    simpa using congrArg (Int.cast : ℤ → ℚ) e
  exact ⟨o, μ, a, _, ho, hμ, ha, hav, haμ, ha', rfl⟩

/-- The value of a cochain read in the rationals. -/
theorem linearCombination_intCast {X : Type} [TopologicalSpace X] {k : ℕ}
    (φ : singularCochain X ℤ k) (c : singularChain X k) :
    Finsupp.linearCombination ℤ (fun σ => (φ σ : ℚ)) c =
      ((Finsupp.linearCombination ℤ φ c : ℤ) : ℚ) := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum, Int.cast_sum, zsmul_eq_mul]

/-- The restriction of a class dual to the line generates the classes of the sphere, freely. -/
theorem IsLineClass.exists_eq_smul {o : Manifold.Orientation (𝓡 2) S2} {μ : singularChain S2 2}
    (hμ : Manifold.IsFundamentalCycle o μ) {a : singularCochain ProjectivePlane ℤ 2}
    {α : singularCohomologyB ℚ ProjectivePlane ℚ 2} (hα : IsLineClass μ a α) :
    (∀ b : singularCohomologyB ℚ S2 ℚ 2,
      ∃ k : ℚ, b = k • singularCohomologyB.map ℚ ℚ 2 infLine α) ∧
    ∀ k : ℚ, k • singularCohomologyB.map ℚ ℚ 2 infLine α = 0 → k = 0 := by
  obtain ⟨-, -, haμ, h, rfl⟩ := hα
  have hval : Finsupp.linearCombination ℤ
      (singularCochainMap ℚ ℚ 2 infLine fun σ => (a σ : ℚ)) μ = 1 := by
    rw [show singularCochainMap ℚ ℚ 2 infLine (fun σ => (a σ : ℚ)) =
        (fun σ => (a σ : ℚ)) ∘ singularSimplexMap 2 infLine from rfl,
      ← linearCombination_singularChainPush, linearCombination_intCast, haμ, Int.cast_one]
  have : ConnectedSpace S2 := Subtype.connectedSpace
    (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  constructor
  · intro b
    obtain ⟨⟨β, hβ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    refine ⟨Finsupp.linearCombination ℤ β μ, ?_⟩
    rw [singularCohomologyB.map_mk, ← singularCohomologyB.mk_smul]
    refine singularCohomologyB.mk_eq_mk_iff.2 (mem_singularCoboundaries_succ_iff.2 ?_)
    set φ : singularCochain S2 ℚ 2 := β -
      Finsupp.linearCombination ℤ β μ • singularCochainMap ℚ ℚ 2 infLine fun σ => (a σ : ℚ)
    have hφ : singularCoboundary ℚ S2 ℚ 2 φ = 0 := by
      rw [map_sub, map_smul, ← singularCochainMap_singularCoboundary,
        mem_singularCocycles_iff.1 h, map_zero, smul_zero, mem_singularCocycles_iff.1 hβ, sub_zero]
    obtain ⟨η, -, hη⟩ := exists_isVanishingOn_coboundary_eq (R := ℚ) (S := (∅ : Set S2))
      (Module.Baer.of_divisible ℚ) (φ := φ) (by
      intro c hc
      have hc0 : singularChainBoundary S2 2 c = 0 :=
        eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set _))) hc hc
      obtain ⟨m, w, hw⟩ := hμ.exists_boundary_eq_sub_zsmul hc0
      have h1 : Finsupp.linearCombination ℤ φ (singularChainBoundary S2 3 w) = 0 := by
        rw [← linearCombination_singularCoboundary_eq (R := ℚ), hφ,
          Finsupp.linearCombination_zero, LinearMap.zero_apply]
      have h2 : Finsupp.linearCombination ℤ φ μ = 0 := by
        rw [linearCombination_sub_cochain, linearCombination_smul_cochain, hval]
        simp
      rw [show singularChainBoundary S2 3 w = c - m • μ from hw, map_sub, map_zsmul, h2,
        smul_zero, sub_zero] at h1
      exact h1)
    exact ⟨η, hη⟩
  · intro k hk
    rw [singularCohomologyB.map_mk, ← singularCohomologyB.mk_smul,
      singularCohomologyB.mk_eq_zero_iff, mem_singularCoboundaries_succ_iff] at hk
    obtain ⟨η, hη⟩ := hk
    have e : Finsupp.linearCombination ℤ (singularCoboundary ℚ S2 ℚ 1 η) μ = k := by
      rw [hη]
      show Finsupp.linearCombination ℤ
        (k • singularCochainMap ℚ ℚ 2 infLine fun σ => (a σ : ℚ)) μ = k
      rw [linearCombination_smul_cochain, hval, smul_eq_mul, mul_one]
    rw [linearCombination_singularCoboundary_eq (R := ℚ), hμ.boundary_eq_zero, map_zero] at e
    exact e.symm

/-- The cup of two cochains vanishes on a chain each of whose simplices lies in a set where
one of them vanishes. -/
theorem linearCombination_cochainCup_eq_zero_of_small {X : Type} [TopologicalSpace X]
    {f g : singularCochain X ℚ 2} {U V : Set X} (hf : IsVanishingOn f U) (hg : IsVanishingOn g V)
    {c : singularChain X (2 + 2)} (hc : ∀ τ ∈ c.support, ∃ Y ∈ ({U, V} : Set (Set X)),
      ∀ t, SingularSimplex.toMap τ t ∈ Y) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 f g) c = 0 ∧
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 g f) c = 0 := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, cochainCup_eq_cochainCupAux,
    cochainCupAux_apply]
  constructor <;> refine Finset.sum_eq_zero fun τ hτ => ?_
  · obtain ⟨Y, rfl | rfl, hY⟩ := hc τ hτ
    · rw [hf _ fun t => hY (stdSimplex.map _ t), map_zero, LinearMap.zero_apply, smul_zero]
    · rw [hg _ fun t => hY (stdSimplex.map _ t), map_zero, smul_zero]
  · obtain ⟨Y, rfl | rfl, hY⟩ := hc τ hτ
    · rw [hf _ fun t => hY (stdSimplex.map _ t), map_zero, smul_zero]
    · rw [hg _ fun t => hY (stdSimplex.map _ t), map_zero, LinearMap.zero_apply, smul_zero]

variable {A B : BordismB.ClosedOrientedManifold 3} {W W' : BordismB A B} {i : R4 → W.carrier}
  {j₁ : W.carrier → W'.carrier} {j₂ : reversedPlane.carrier → W'.carrier}

/-- A class relative to the boundary has a cocycle which vanishes on a ball. -/
theorem exists_sub_coboundary_vanishingOn_ball (hi : W.IsBall i)
    (φ : relativeCocycles ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2) :
    ∃ ψ : relativeCocycles ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2,
      IsVanishingOn ψ.1 (range i) ∧
        (Submodule.Quotient.mk ψ : relativeCohomology ℚ W.carrier ℚ _ 2) =
          Submodule.Quotient.mk φ := by
  let ι : C(range i, W.carrier) := subsetInclusion (range i)
  have : ContractibleSpace (range i) :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hi.1.contMDiff.continuous hi.2.1
      hi.1.isOpenMap).isEmbedding.toHomeomorph.symm.contractibleSpace
  have := subsingleton_singularCohomology_of_contractibleSpace ℚ (range i) ℚ (n := 2) two_ne_zero
  have hres : singularCochainMap ℚ ℚ 2 ι φ.1 ∈ singularCocyclesB ℚ (range i) ℚ 2 :=
    mem_singularCocycles_iff.2 (by
      rw [← singularCochainMap_singularCoboundary, φ.2.2, map_zero])
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1
    ((singularCohomologyB.mk_eq_zero_iff (φ := ⟨_, hres⟩)).1 (Subsingleton.elim _ _))
  have hE : singularCochainExtend ℚ ℚ 1 ι η ∈
      relativeCochains ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 1 :=
    singularCochainExtend_mem_relativeCochains (S := (∅ : Set (range i))) 1 ι
      Subtype.val_injective (fun p hp => by
        obtain ⟨v, hv⟩ := p.2
        exact absurd hp (show (ι p : W.carrier) ∉ _ from hv ▸ hi.notMem_boundary v))
      (mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim)
  refine ⟨⟨φ.1 - singularCoboundary ℚ W.carrier ℚ 1 (singularCochainExtend ℚ ℚ 1 ι η),
      Submodule.sub_mem _ φ.2.1 (singularCoboundary_mem_relativeCochains_of_mem hE), ?_⟩,
    (mem_relativeCochains_iff_isVanishingOn (R := ℚ)).1 ?_, ?_⟩
  · show singularCoboundary ℚ W.carrier ℚ 2 _ = 0
    rw [map_sub, φ.2.2, singularCoboundary_sq_apply, sub_zero]
  · rw [mem_relativeCochains_iff_restrict_eq_zero, map_sub, singularCochainMap_singularCoboundary,
      singularCochainMap_singularCochainExtend 1 ι Subtype.val_injective, hη]
    exact sub_self _
  · rw [Submodule.Quotient.eq]
    refine mem_relativeCoboundaries_succ_iff.2 ⟨-singularCochainExtend ℚ ℚ 1 ι η,
      Submodule.neg_mem _ hE, ?_⟩
    rw [map_neg]
    simp

namespace IsCollapsePair

variable {h : IsBlowUp W W' i j₁ j₂} {c₁ : C(W'.carrier, W.carrier)}
  {c₂ : C(W'.carrier, ProjectivePlane)}
  {o : Manifold.Orientation (𝓡 2) S2} {μ : singularChain S2 2}
  {a : singularCochain ProjectivePlane ℤ 2} {α : singularCohomologyB ℚ ProjectivePlane ℚ 2}

/-- **Squares in a blow-up**: that of `y + k e` is that of `y` less `k²`. -/
theorem isCupSquare_add_smul (hc : IsCollapsePair h c₁ c₂)
    (hμ : Manifold.IsFundamentalCycle o μ)
    (ho : ∀ c, (Manifold.Orientation.euclidean 2).PreservesAt o planeParam c)
    (hα : IsLineClass μ a α) {c : relativeCohomology ℚ W.carrier ℚ (∅ : Set W.carrier) 2}
    {q : ℚ} (hq : IsCupSquare W.orientation c q) {k : ℚ}
    {c' : relativeCohomology ℚ W'.carrier ℚ (∅ : Set W'.carrier) 2}
    (hc' : relativeCohomology.forget ℚ W'.carrier ℚ ∅ 2 c' =
      singularCohomologyB.map ℚ ℚ 2 c₁ (relativeCohomology.forget ℚ W.carrier ℚ ∅ 2 c) +
        k • singularCohomologyB.map ℚ ℚ 2 c₂ α) :
    IsCupSquare W'.orientation c' (q - k ^ 2) := by
  classical
  obtain ⟨ha, hav, haμ, hcoc, rfl⟩ := hα
  obtain ⟨z, φ, hz, rfl, rfl⟩ := hq
  obtain ⟨ψ, hψv, hψ⟩ := exists_sub_coboundary_vanishingOn_ball h.isBall φ
  obtain ⟨z₀, hz₀⟩ := Manifold.exists_isFundamentalCycle_halfSpace W'.orientation
  have hn := HandleCalculus.Wall.isNeck_of_sumData h
  obtain ⟨z', hz', hsmall, -⟩ := Manifold.IsFundamentalCycle.exists_small (p := 2) (q := 1)
    (μ := z₀) hz₀ (𝒰 := {c₁ ⁻¹' range i, c₂ ⁻¹' affine 2}) (by
      refine eq_univ_of_forall fun w => ?_
      rw [biUnion_pair, (hn.left.isOpen_range.preimage c₁.continuous).interior_eq,
        ((isOpen_affine 2).preimage c₂.continuous).interior_eq]
      by_cases hw : c₁ w ∈ range i
      · exact Or.inl hw
      · refine Or.inr ?_
        rw [mem_preimage, hc.unique w fun h' => hw (image_subset_range _ _ h')]
        exact hc.mapsTo_affine _ fun e => hw ⟨0, e.symm⟩)
  set e₀ : singularCochain ProjectivePlane ℚ 2 := fun σ => (a σ : ℚ)
  set P : singularCochain W'.carrier ℚ 2 := singularCochainMap ℚ ℚ 2 c₁ ψ.1
  set E : singularCochain W'.carrier ℚ 2 := singularCochainMap ℚ ℚ 2 c₂ e₀
  have hP : P ∈ relativeCocycles ℚ W'.carrier ℚ ((𝓡∂ 4).boundary W'.carrier) 2 :=
    (relativeCocycleMap ℚ ℚ 2 c₁ hc.mapsTo_boundary ψ).2
  have he₀ : e₀ ∈ relativeCocycles ℚ ProjectivePlane ℚ (affine 2) 2 :=
    ⟨mem_relativeCochains_iff_isVanishingOn.2 fun σ hσ => by simp [e₀, hav σ hσ],
      mem_singularCocycles_iff.1 hcoc⟩
  have hE : E ∈ relativeCocycles ℚ W'.carrier ℚ ((𝓡∂ 4).boundary W'.carrier) 2 :=
    (relativeCocycleMap ℚ ℚ 2 c₂ hc.mapsTo_boundary_affine ⟨e₀, he₀⟩).2
  refine ⟨z', ⟨P + k • E, Submodule.add_mem _ hP (Submodule.smul_mem _ _ hE)⟩, hz', ?_, ?_⟩
  · refine relativeCohomology.forget_injective_of_eq_empty ℚ ℚ rfl 2 ?_
    rw [hc', forget_map_id_empty, forget_map_id_empty, ← hψ]
    rfl
  · obtain ⟨hPE, hEP⟩ := linearCombination_cochainCup_eq_zero_of_small (f := P) (g := E)
      (U := c₁ ⁻¹' range i) (V := c₂ ⁻¹' affine 2) (fun σ hσ => hψv _ fun t => hσ t)
      (fun σ hσ => (mem_relativeCochains_iff_isVanishingOn (R := ℚ)).1 he₀.1 _ fun t => hσ t)
      hsmall
    have hPP : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 P P) z' =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 φ.1) z := by
      rw [← singularCochainMap_cochainCup]
      refine (linearCombination_singularChainPush (2 + 2) c₁
        (cochainCup (LinearMap.mul ℚ ℚ) 2 2 ψ.1 ψ.1) z').symm.trans ?_
      exact cupValue_eq_of_mk_eq (hc.isFundamentalCycle_push hz') hz hψ
    have hEE : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 E E) z' = -1 := by
      rw [← singularCochainMap_cochainCup]
      refine (linearCombination_singularChainPush (2 + 2) c₂
        (cochainCup (LinearMap.mul ℚ ℚ) 2 2 e₀ e₀) z').symm.trans ?_
      rw [show cochainCup (LinearMap.mul ℚ ℚ) 2 2 e₀ e₀ =
          fun σ => ((cochainCup (LinearMap.mul ℤ ℤ) 2 2 a a σ : ℤ) : ℚ) from
        funext fun σ => (Int.cast_mul _ _).symm, linearCombination_intCast,
        hc.cup_self_push_eq_neg_one hμ ho ha hav haμ hz']
      norm_num
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      linearCombination_add_cochain, linearCombination_smul_cochain, hPP, hEE, hPE, hEP,
      smul_eq_mul]
    ring

/-- **A blow-up of a negative definite bordism is negative definite.** -/
theorem isNegativeDefinite (hc : IsCollapsePair h c₁ c₂)
    (hA : Manifold3.IsRationalHomologySphere (𝓡 3) A.carrier)
    (hB : Manifold3.IsRationalHomologySphere (𝓡 3) B.carrier)
    (hW : IsNegativeDefinite W.orientation) : IsNegativeDefinite W'.orientation := by
  obtain ⟨o, μ, a, α, ho, hμ, hα⟩ := exists_isLineClass
  refine ⟨Manifold.exists_isFundamentalCycle_halfSpace W'.orientation, fun x hx r hr => ?_⟩
  obtain ⟨hgen, -⟩ := hα.exists_eq_smul hμ
  obtain ⟨y, k, hyk⟩ := hc.exists_eq_add_smul h.isBall hgen
    (relativeCohomology.forget ℚ W'.carrier ℚ _ 2 x)
  obtain ⟨c, rfl⟩ := (relativeCohomology.forget_empty_bijective ℚ ℚ rfl 2).2 y
  obtain ⟨z, hz⟩ := hW.1
  obtain ⟨q, hq, -⟩ :=
    existsUnique_isCupSquare (isRelativeRestrictionBijective_bordism W hA hB) hz c
  have hq' := hc.isCupSquare_add_smul hμ ho hα hq
    (c' := relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id W'.carrier) (mapsTo_empty _ _) x)
    (k := k) (by rw [forget_map_id_empty, hyk])
  rw [IsCupSquare.unique (isRelativeRestrictionBijective_bordism W' hA hB) hr hq']
  rcases (IsCupSquare.nonpos hW hq).lt_or_eq with hlt | heq
  · nlinarith [sq_nonneg k]
  by_cases hk : k = 0
  · refine absurd ((isRelativeRestrictionBijective_bordism W' hA hB).1 ?_) hx
    rw [hyk, hk, zero_smul, add_zero, IsCupSquare.class_eq_zero hW hq heq, map_zero, map_zero,
      map_zero]
  · rw [heq, zero_sub, neg_lt_zero]
    positivity

/-- **The second Betti number** of a blow-up is one higher. -/
theorem finrank_eq (hc : IsCollapsePair h c₁ c₂)
    (hA : Manifold3.IsRationalHomologySphere (𝓡 3) A.carrier)
    (hB : Manifold3.IsRationalHomologySphere (𝓡 3) B.carrier) :
    finrank ℤ (singularCohomologyB ℤ W'.carrier ℤ 2) =
      finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) + 1 := by
  obtain ⟨o, μ, a, α, -, hμ, hα⟩ := exists_isLineClass
  obtain ⟨hgen, hfree⟩ := hα.exists_eq_smul hμ
  let Φ : singularCohomologyB ℚ W.carrier ℚ 2 × ℚ →ₗ[ℚ] singularCohomologyB ℚ W'.carrier ℚ 2 :=
    (singularCohomologyB.map ℚ ℚ 2 c₁).coprod
      (LinearMap.toSpanSingleton ℚ _ (singularCohomologyB.map ℚ ℚ 2 c₂ α))
  have hΦ : ∀ y k, Φ (y, k) =
      singularCohomologyB.map ℚ ℚ 2 c₁ y + k • singularCohomologyB.map ℚ ℚ 2 c₂ α :=
    fun y k => rfl
  have hbij : Bijective Φ := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun p hp => ?_, fun x => ?_⟩
    · obtain ⟨hy, hk⟩ := hc.eq_zero_of_add_smul_eq_zero (hΦ p.1 p.2 ▸ hp)
      exact Prod.ext hy (hfree _ hk)
    · obtain ⟨y, k, rfl⟩ := hc.exists_eq_add_smul h.isBall hgen x
      exact ⟨(y, k), rfl⟩
  have hW := isRelativeRestrictionBijective_bordism W hA hB
  have := finite_relativeCohomology_boundary hW
  have : Module.Finite ℚ (singularCohomologyB ℚ W.carrier ℚ 2) :=
    Module.Finite.equiv (LinearEquiv.ofBijective _ hW)
  rw [finrank_singularCohomologyB_int_of_compactSpace (𝓡∂ 4) W'.carrier 1,
    finrank_singularCohomologyB_int_of_compactSpace (𝓡∂ 4) W.carrier 1,
    ← (LinearEquiv.ofBijective Φ hbij).finrank_eq, Module.finrank_prod, Module.finrank_self]

end IsCollapsePair

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

end
