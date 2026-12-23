import Canon.Lemmas.AlgebraicTopology.CupLocal
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.BordismPresentation.Signature.Wall.Duality
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Components.FundamentalCycle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Homology.Tubes

/-!
# The sphere about a loop

Let a loop in the interior of a compact oriented four-manifold `X` be seen by a class `a` of
degree one, and let the boundary have no rational cohomology of degree one.  Then a class of
degree two of the complement of the loop is zero on the sphere about the loop.  Indeed `a` has a
representative relative to the boundary, and by duality some cocycle `χ` of degree three supported
in the tube has a product with `a` other than zero on the fundamental class.  If a class of the
complement were not zero on the sphere, it would bound the class of `χ` by Mayer-Vietoris, and
the product would be zero by Stokes.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.IsLoopTube.exists_support`: the cocycle `χ`.
* `FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery.IsLoopTube.map_farInclusion_eq_zero`: the
  classes on the sphere. -/

open Set Function Metric Topology AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology
  TopologicalSpace

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {T : LoopModel → X}

omit [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] in
/-- A class of degree one is represented by a cocycle vanishing on a subset without cohomology
of degree one. -/
theorem exists_isVanishingOn_mk_eq {S : Set X} [Subsingleton (singularCohomologyB ℚ ↥S ℚ 1)]
    (a : singularCohomologyB ℚ X ℚ 1) :
    ∃ φ : singularCocyclesB ℚ X ℚ 1, Submodule.Quotient.mk φ = a ∧ IsVanishingOn φ.1 S := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  have h0 : singularCohomologyB.map ℚ ℚ 1 (subsetInclusion S)
      (Submodule.Quotient.mk φ : singularCohomologyB ℚ X ℚ 1) = 0 := Subsingleton.elim _ _
  rw [singularCohomologyB.map_mk] at h0
  obtain ⟨f, hf⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 h0)
  refine ⟨⟨φ.1 - singularCoboundary ℚ X ℚ 0 (extendByZero S f), ?_⟩, ?_, ?_⟩
  · rw [mem_singularCocycles_iff, map_sub, mem_singularCocycles_iff.1 φ.2,
      singularCoboundary_sq_apply, sub_zero]
  · refine singularCohomologyB.mk_eq_mk_iff.2 ?_
    rw [sub_sub_cancel_left]
    exact neg_mem (mem_singularCoboundaries_succ_iff.2 ⟨_, rfl⟩)
  · rw [isVanishingOn_iff_restriction_eq_zero (R := ℚ), map_sub,
      singularCochainMap_singularCoboundary, singularCochainMap_subsetInclusion_extendByZero, hf]
    exact sub_self _

omit [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] in
/-- The value of a rational cochain, read in the real numbers. -/
theorem cast_linearCombination {n : ℕ} (φ : singularCochain X ℚ n) (z : singularChain X n) :
    ((Finsupp.linearCombination ℤ φ z : ℚ) : ℝ) =
      Finsupp.linearCombination ℤ (AlgebraicTopology.realCochain φ) z := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]
  push_cast
  simp [AlgebraicTopology.realCochain]

omit [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] in
/-- Values of products of rational cochains, read in the real numbers. -/
theorem cast_linearCombination_cup {p q n : ℕ} (φ : singularCochain X ℚ p)
    (ψ : singularCochain X ℚ q) (z : singularChain X n) :
    ((Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) p q n φ ψ) z : ℚ) : ℝ) =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) p q n
        (AlgebraicTopology.realCochain φ) (AlgebraicTopology.realCochain ψ)) z := by
  rw [cast_linearCombination]
  congr 2
  funext σ
  simp [AlgebraicTopology.realCochain, cochainCupAux_apply]

variable [T2Space X]

/-- **A supported dual of a class seen by the loop.**  For a cocycle of degree one whose class
is not zero on the loop, some cocycle of degree three supported in the tube has a product with it
other than zero on a fundamental cycle. -/
theorem IsLoopTube.exists_support (hT : IsLoopTube oX T) {z : singularChain X 4}
    (hz : Manifold.IsFundamentalCycle oX z) (φ : singularCocyclesB ℚ X ℚ 1)
    (hφ : singularCohomologyB.map ℚ ℚ 1 hT.coreMap
      (Submodule.Quotient.mk φ : singularCohomologyB ℚ X ℚ 1) ≠ 0) :
    ∃ χ ∈ compactSupportCocycles (range T) 3,
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) 1 3 4 φ.1 χ) z ≠ 0 := by
  by_contra hno
  simp only [not_exists, not_and, ne_eq, not_not] at hno
  have hzero : ∀ c ∈ singularChainsIn X (range T) 1, singularChainBoundary X 1 c = 0 →
      Finsupp.linearCombination ℤ φ.1 c = 0 := fun c hc hdc => by
    have h := BordismPresentation.SignatureLayer.linearCombination_eq_zero_of_forall_cup_eq_zero
      hz (j := 1) (q := 2) (by norm_num) rfl
      (⟨range T, hT.isOpenEmbedding.isOpen_range⟩ : Opens X)
      (fun x hx => by obtain ⟨p, rfl⟩ := hx; exact hT.isInteriorPoint p)
      (φ := AlgebraicTopology.realCochain φ.1)
      (by
        rw [AlgebraicTopology.realCochain, singularCoboundary_comp_addMonoidHom_ringChange ℚ ℝ,
          mem_singularCocycles_iff.1 φ.2]
        funext τ
        simp)
      (fun χ hχ => by rw [← cast_linearCombination_cup, hno χ hχ, Rat.cast_zero]) hc hdc
    rw [← cast_linearCombination] at h
    exact_mod_cast h
  obtain ⟨η, hη⟩ := exists_isVanishingOn_sub_coboundary_of_baer (Module.Baer.of_divisible ℚ) ℚ hzero
  refine hφ ?_
  rw [singularCohomologyB.map_mk]
  refine singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2
    ⟨singularCochainMap ℚ ℚ 0 hT.coreMap η, ?_⟩)
  rw [coe_singularCocycleMap, ← singularCochainMap_singularCoboundary, eq_comm, ← sub_eq_zero,
    ← map_sub]
  funext σ
  exact hη _ fun t => by rw [toMap_singularSimplexMap]; exact ⟨_, rfl⟩

/-- **The classes of the complement of the loop on the sphere about it.**  When a class of degree
one is not zero on the loop and the boundary has no classes of degree one, every class of degree
two of the complement is zero on the sphere about the loop. -/
theorem IsLoopTube.map_farInclusion_eq_zero [CompactSpace X] (hT : IsLoopTube oX T)
    [Subsingleton (singularCohomologyB ℚ ↥((𝓡∂ 4).boundary X) ℚ 1)]
    {a : singularCohomologyB ℚ X ℚ 1} (ha : singularCohomologyB.map ℚ ℚ 1 hT.coreMap a ≠ 0)
    (c : singularCohomologyB ℚ ↥(loopCore T)ᶜ ℚ 2) :
    singularCohomologyB.map ℚ ℚ 2 (hT.farInclusion (compl_loopCore_eq T)) c = 0 := by
  obtain ⟨γ₀, hγ₀⟩ := (bijective_map_farDirection le_rfl).2
    (singularCohomologyB.map ℚ ℚ 2 (hT.farInclusion (compl_loopCore_eq T)) c)
  by_contra hne
  have hγ₀0 : γ₀ ≠ 0 := fun h0 => hne (by rw [← hγ₀, h0, map_zero])
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_halfSpace oX
  obtain ⟨φ, rfl, hφb⟩ := exists_isVanishingOn_mk_eq (S := (𝓡∂ 4).boundary X) a
  obtain ⟨χ, hχ, hne'⟩ := hT.exists_support hz φ ha
  obtain ⟨K, hK, hKT, hχK⟩ := hχ.1
  -- a closed tube containing the support
  obtain ⟨R, hR, hKR⟩ : ∃ R, 0 ≤ R ∧ K ⊆ T '' {p | ‖p.1‖ ≤ R} := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1
      (((hT.isOpenEmbedding.isInducing.isCompact_preimage' hK hKT).image continuous_fst).isBounded)
    refine ⟨max R 0, le_max_right _ _, fun x hx => ?_⟩
    obtain ⟨p, rfl⟩ := hKT hx
    exact ⟨p, (hR _ ⟨p, hx, rfl⟩).trans (le_max_left _ _), rfl⟩
  set UR := (T '' {p | ‖p.1‖ ≤ R})ᶜ with hUR
  have hsub : UR ⊆ (loopCore T)ᶜ := compl_subset_compl.2 (image_mono fun p (hp : p.1 = 0) => by
    show ‖p.1‖ ≤ R
    rw [hp, norm_zero]
    exact hR)
  have hUo : IsOpen UR := by
    refine IsClosed.isOpen_compl (self := ?_)
    rw [show {p : LoopModel | ‖p.1‖ ≤ R} = closedBall 0 R ×ˢ univ by ext p; simp]
    exact (((isCompact_closedBall _ _).prod isCompact_univ).image
      hT.isOpenEmbedding.continuous).isClosed
  have hcov : UR ∪ range T = univ := eq_univ_of_univ_subset fun x _ =>
    (em (x ∈ T '' {p | ‖p.1‖ ≤ R})).elim (fun hx => .inr (image_subset_range _ _ hx)) .inl
  have hχd : χ ∈ singularCocyclesB ℚ X ℚ 3 := hχ.2
  let Γ : singularCohomologyB ℚ X ℚ 3 := Submodule.Quotient.mk ⟨χ, hχd⟩
  have hΓU : singularCohomologyB.map ℚ ℚ 3 (subsetInclusion UR) Γ = 0 := by
    rw [singularCohomologyB.map_mk]
    refine singularCohomologyB.mk_eq_zero_iff.2 ?_
    rw [coe_singularCocycleMap, (isVanishingOn_iff_restriction_eq_zero (R := ℚ) χ).1
      (hχK.mono (compl_subset_compl.2 hKR))]
    exact zero_mem _
  have := hT.subsingleton_cohomology_range (k := 3) (by norm_num)
  obtain ⟨g, hg⟩ := IsMayerVietorisLift.exists_right (U := UR) (V := range T) Γ hΓU
    (Subsingleton.elim _ _)
  obtain ⟨γ, hγ⟩ := (bijective_map_farDirection hR).2
    (singularCohomologyB.map ℚ ℚ 2 (hT.farTube hUR) g)
  obtain ⟨r, rfl⟩ := exists_smul_eq_sphere hγ₀0 γ
  have hgr : g = singularCohomologyB.map ℚ ℚ 2 (inclusionMap inter_subset_left)
      (singularCohomologyB.map ℚ ℚ 2 (inclusionMap hsub) (r • c)) := by
    refine (hT.bijective_map_farTube hUR 2).1 ?_
    rw [← hγ, singularCohomologyB.map_map, singularCohomologyB.map_map, map_smul, map_smul]
    let j : C(farModel R, farModel 0) :=
      ⟨fun p => ⟨p.1, lt_of_le_of_lt hR p.2⟩, continuous_subtype_val.subtype_mk _⟩
    rw [show (inclusionMap hsub).comp ((inclusionMap inter_subset_left).comp (hT.farTube hUR)) =
        (hT.farInclusion (compl_loopCore_eq T)).comp j from rfl,
      ← singularCohomologyB.map_map _ (hT.farInclusion (compl_loopCore_eq T)) j, ← hγ₀,
      singularCohomologyB.map_map]
    rfl
  have hzero : Γ = 0 := IsMayerVietorisLift.eq_zero hUo hT.isOpenEmbedding.isOpen_range hcov
    (singularCohomologyB.map ℚ ℚ 2 (inclusionMap hsub) (r • c)) 0
    (by rw [map_zero, add_zero, ← hgr]; exact hg)
  -- the value of the product is zero by Stokes
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 hzero)
  refine hne' ?_
  have hL := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
    (p := 1) (q := 2) (N := 4) rfl φ.1 η z
  rw [mem_singularCocycles_iff.1 φ.2, map_zero, LinearMap.zero_apply,
    linearCombination_zero_cochain, zero_add, hη,
    (hφb.cochainCupAux_left (LinearMap.mul ℚ ℚ) 2 (4 - 1) η).linearCombination_eq_zero hz.2.1,
    pow_one, neg_one_smul, eq_comm, neg_eq_zero] at hL
  exact hL

end FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery
