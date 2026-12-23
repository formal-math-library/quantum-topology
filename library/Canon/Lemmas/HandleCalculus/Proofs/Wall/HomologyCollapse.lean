/-
The collapse of a manifold onto the fibre of a sphere tube.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyTubes
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SumForm

/-!
# The dual class of a sphere tube

A closed four-manifold collapses onto the compactified fibre of a sphere tube.  The pulled back
class of the two-sphere is dual to a class of square zero whose orthogonal consists of the classes
off the core; its functional is onto when the complement of the core has no first homology.

## Main results

* `HandleCalculus.Wall.IsSphereTube.exists_collapseFibre`: the collapse.
* `HandleCalculus.Wall.IsSphereTube.exists_dualCocycle`: the dual class with its cocycle.
* `HandleCalculus.Wall.IsSphereTube.exists_dualClass`: the dual class.
-/

open Set Function Topology Metric CategoryTheory AlgebraicTopology SingularHomology Manifold
open scoped Manifold OnePoint

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The coefficient module. -/
private abbrev Zc : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

variable {M : ClosedFour} {F : SphereModel → M.carrier}

/-- The collapse onto the compactified fibre of a sphere tube. -/
theorem IsSphereTube.exists_collapseFibre (hF : IsSphereTube M F) :
    ∃ c : C(M.carrier, OnePoint R2), (∀ q, c (F q) = (q.2 : OnePoint R2)) ∧
      ∀ y ∉ range F, c y = ∞ := by
  classical
  let f : M.carrier → OnePoint R2 := Function.extend F (fun q => (q.2 : OnePoint R2)) fun _ => ∞
  have h₁ : ∀ q, f (F q) = (q.2 : OnePoint R2) := fun q => hF.injective.extend_apply _ _ q
  have h₂ : ∀ y ∉ range F, f y = ∞ := fun y hy => Function.extend_apply' _ _ _ hy
  refine ⟨⟨f, continuous_def.2 fun s hs => ?_⟩, h₁, h₂⟩
  obtain ⟨hs₁, hs₂⟩ := OnePoint.isOpen_def.1 hs
  by_cases hinf : (∞ : OnePoint R2) ∈ s
  · have e : f ⁻¹' s = (F '' (univ ×ˢ ((↑) ⁻¹' s : Set R2)ᶜ))ᶜ := by
      ext y
      by_cases hy : y ∈ range F
      · obtain ⟨q, rfl⟩ := hy
        simp [h₁, hF.injective.mem_set_image]
      · simp only [mem_preimage, h₂ y hy, hinf, mem_compl_iff, true_iff]
        exact fun h => hy (image_subset_range _ _ h)
    rw [e]
    exact ((isCompact_univ.prod (hs₁ hinf)).image
      hF.isOpenEmbedding.continuous).isClosed.isOpen_compl
  · have e : f ⁻¹' s = F '' (Prod.snd ⁻¹' ((↑) ⁻¹' s : Set R2)) := by
      ext y
      by_cases hy : y ∈ range F
      · obtain ⟨q, rfl⟩ := hy
        simp [h₁, hF.injective.mem_set_image]
      · simp only [mem_preimage, h₂ y hy, hinf, false_iff]
        exact fun h => hy (image_subset_range _ _ h)
    rw [e]
    exact hF.isOpenEmbedding.isOpenMap _ (hs₂.preimage continuous_snd)

/-- The compactified plane has the homology of the two-sphere. -/
theorem exists_onePointHomology :
    Nonempty (H₂ (OnePoint R2) ≃ₗ[ℤ] ℤ) ∧
      ∀ p, ContractibleSpace ↥({p}ᶜ : Set (OnePoint R2)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  let e : OnePoint R2 ≃ₜ S2 := onePointEquivSphereOfFinrankEq (by simp)
  obtain ⟨f⟩ := nonempty_singularHomology_sphere_linearEquiv (M := Zc) (d := 2) two_ne_zero
  refine ⟨⟨((singularHomologyLinearEquivOfHomeomorph Zc 2 e).trans f).trans ULift.moduleEquiv⟩,
    fun p => ?_⟩
  have := contractibleSpace_sphere_compl_singleton (e p)
  exact (e.subtype (p := (· ∈ ({p}ᶜ : Set (OnePoint R2)))) (q := (· ∈ ({e p}ᶜ : Set S2)))
    fun x => by simp).contractibleSpace

/-- The collapse kills exactly the classes off the core, and is onto when the complement of the
core has no first homology. -/
theorem IsSphereTube.push₂_collapseFibre (hF : IsSphereTube M F) {c : C(M.carrier, OnePoint R2)}
    (hc : ∀ q, c (F q) = (q.2 : OnePoint R2)) (hc' : ∀ y ∉ range F, c y = ∞) :
    (∀ x, x ∈ classesOff (sphereCore F) ↔ push₂ c x = 0) ∧
      (Subsingleton (integralH1 ↥(sphereCore F)ᶜ) → Surjective (push₂ c)) := by
  let A : Set (OnePoint R2) := {((0 : R2) : OnePoint R2)}ᶜ
  let B : Set (OnePoint R2) := range ((↑) : R2 → OnePoint R2)
  have hsq : IsCoverSquare (A ∩ B) A B univ :=
    ⟨isOpen_compl_singleton, OnePoint.isOpenEmbedding_coe.isOpen_range, rfl, eq_univ_of_forall
      fun z => (em (z = ((0 : R2) : OnePoint R2))).symm.imp id fun h => ⟨0, h.symm⟩⟩
  have : ContractibleSpace A := exists_onePointHomology.2 _
  have : ContractibleSpace B :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.symm.contractibleSpace
  have := subsingleton_singularHomology_of_contractibleSpace Zc (show (2 : ℕ) ≠ 0 by norm_num) A
  have := subsingleton_singularHomology_of_contractibleSpace Zc (show (2 : ℕ) ≠ 0 by norm_num) B
  have := subsingleton_singularHomology_of_contractibleSpace Zc (show (1 : ℕ) ≠ 0 by norm_num) A
  have := subsingleton_singularHomology_of_contractibleSpace Zc (show (1 : ℕ) ≠ 0 by norm_num) B
  have hA : MapsTo c (sphereCore F)ᶜ A := fun y hy h => by
    by_cases hy' : y ∈ range F
    · obtain ⟨q, rfl⟩ := hy'
      exact hy (hF.mem_core_iff.2 (OnePoint.coe_injective ((hc q).symm.trans h)))
    · exact OnePoint.infty_ne_coe _ ((hc' y hy').symm.trans h)
  have hB : MapsTo c (range F) B := by
    rintro _ ⟨q, rfl⟩
    exact ⟨q.2, (hc q).symm⟩
  -- on the meet it is the projection to the punctured plane
  obtain ⟨eQ, heQ⟩ := hF.exists_meetHomeomorph
  have hr : range (fun v : ↥({0}ᶜ : Set R2) => ((v : R2) : OnePoint R2)) = A ∩ B := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨fun h => v.2 (OnePoint.coe_injective h), _, rfl⟩
    · rintro ⟨hz, v, rfl⟩
      exact ⟨⟨v, fun h => hz (congrArg _ h)⟩, rfl⟩
  let j : ↥({0}ᶜ : Set R2) ≃ₜ ↥(A ∩ B) :=
    ((OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph).trans
      (Homeomorph.setCongr hr)
  let m := subspaceHomologyMap Zc c (hF.isCoverSquare.mapsTo_inter hsq hA hB) 1
  have hm : Bijective m := by
    have : PathConnectedSpace ↥({0}ᶜ : Set R2) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_singleton_of_one_lt_rank
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0)
    let k : C(↥((sphereCore F)ᶜ ∩ range F), ↥(A ∩ B)) :=
      restrictPair c (hF.isCoverSquare.mapsTo_inter hsq hA hB)
    have e : k.comp (eQ : C(S2 × ↥({0}ᶜ : Set R2), ↥((sphereCore F)ᶜ ∩ range F))) =
        (j : C(↥({0}ᶜ : Set R2), ↥(A ∩ B))).comp ⟨Prod.snd, continuous_snd⟩ :=
      ContinuousMap.ext fun q => Subtype.ext ((congrArg c (heQ q)).trans (hc _))
    have h := ((singularHomologyLinearEquivOfHomeomorph Zc 1 j).bijective).comp
      (bijective_map_snd (P := ↥({0}ᶜ : Set R2)))
    refine ((singularHomologyLinearEquivOfHomeomorph Zc 1 eQ).bijective).of_comp_iff _ |>.1 ?_
    convert h using 1
    funext x
    exact (integralH1.map_comp_apply k _ x).symm.trans ((LinearMap.congr_fun
      (congrArg integralH1.map e) x).trans (integralH1.map_comp_apply _ _ x))
  have hbd := hsq.bd_injective Zc 1
  have nat : ∀ z, hsq.bd Zc 1 ((univHomologyEquiv Zc 2).symm (push₂ c (univHomologyEquiv Zc 2 z))) =
      m (hF.isCoverSquare.bd Zc 1 z) := fun z => by
    refine Eq.trans (congrArg _ ((LinearEquiv.symm_apply_eq _).2 ?_))
      (hF.isCoverSquare.bd_map Zc hsq c hA hB 1 z)
    exact (univHomologyEquiv_map Zc c 2 z).symm
  refine ⟨fun x => ?_, fun hH n => ?_⟩
  · obtain ⟨z, rfl⟩ := (univHomologyEquiv Zc 2).surjective x
    rw [← hF.bd_eq_zero_iff, ← map_eq_zero_iff m hm.1, ← nat, map_eq_zero_iff _ hbd,
      LinearEquiv.map_eq_zero_iff]
  · have : Subsingleton (subspaceHomology Zc (range F) 1) := by
      have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
      have : SimplyConnectedSpace R2 := SimplyConnectedSpace.ofContractible _
      have : SimplyConnectedSpace SphereModel := SimplyConnectedSpace.prod
      have : SimplyConnectedSpace ↥(range F) :=
        hF.isOpenEmbedding.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
      exact Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv
    obtain ⟨q, hq⟩ := hm.2 (hsq.bd Zc 1 ((univHomologyEquiv Zc 2).symm n))
    obtain ⟨z, rfl⟩ := (hF.isCoverSquare.exists_bd_eq_iff Zc 1 q).2
      ⟨hH.elim _ _, Subsingleton.elim _ _⟩
    exact ⟨_, (univHomologyEquiv Zc 2).symm.injective (hbd ((nat z).trans hq))⟩

/-- The parametrised core of a sphere tube. -/
def IsSphereTube.coreMap (hF : IsSphereTube M F) : C(S2, M.carrier) :=
  ⟨fun s => F (s, 0), hF.isOpenEmbedding.continuous.comp (Continuous.prodMk_left 0)⟩

/-- The second classes of a tube are those of its core. -/
theorem IsSphereTube.push₂_range_mem_range_coreMap (hF : IsSphereTube M F) (x : H₂ ↥(range F)) :
    push₂ (inclOf (range F)) x ∈ LinearMap.range (push₂ hF.coreMap) := by
  let e : SphereModel ≃ₜ ↥(range F) := hF.isOpenEmbedding.isEmbedding.toHomeomorph
  obtain ⟨w, rfl⟩ := (singularHomologyLinearEquivOfHomeomorph Zc 2 e).surjective x
  refine ⟨push₂ ⟨Prod.fst, continuous_fst⟩ w, ?_⟩
  rw [show singularHomologyLinearEquivOfHomeomorph Zc 2 e w =
    push₂ (e : C(SphereModel, ↥(range F))) w from rfl, push₂_comp, push₂_comp]
  refine LinearMap.congr_fun (push₂_congr ⟨⟨⟨fun q : unitInterval × SphereModel =>
    F (q.2.1, (q.1 : ℝ) • q.2.2), hF.isOpenEmbedding.continuous.comp (by fun_prop)⟩,
    fun q => ?_, fun q => ?_⟩⟩) w
  · simp [IsSphereTube.coreMap]
  · simp only [Set.Icc.coe_one, one_smul]
    rfl

/-- Every second cocycle is cohomologous to one which vanishes on a given contractible set. -/
private theorem exists_isVanishingOn_eval {X : Type} [TopologicalSpace X]
    (θ : singularCocyclesB ℤ X ℤ 2) (D : Set X) [ContractibleSpace D] :
    ∃ θ' : singularCocyclesB ℤ X ℤ 2,
      IsVanishingOn θ'.1 D ∧ singularCocycleEval ℤ 2 θ' = singularCocycleEval ℤ 2 θ := by
  let i : C(D, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoc : singularCochainMap ℤ ℤ 2 i θ.1 ∈ singularCocyclesB ℤ D ℤ 2 := by
    refine mem_singularCocycles_iff.2 ?_
    rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 θ.2, map_zero]
  have := subsingleton_singularCohomology_of_contractibleSpace (R := ℤ) (A := ℤ) (X := D)
    (show (2 : ℕ) ≠ 0 by norm_num)
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1
    ((Submodule.Quotient.mk_eq_zero _).1 (this.elim
      (Submodule.Quotient.mk (⟨_, hcoc⟩ : singularCocyclesB ℤ D ℤ 2) :
        singularCohomologyB ℤ D ℤ 2) 0))
  set ψ := singularCochainExtend ℤ ℤ 1 i η
  have hβ : θ.1 - singularCoboundary ℤ X ℤ 1 ψ ∈ singularCocyclesB ℤ X ℤ 2 := by
    rw [mem_singularCocycles_iff, map_sub, mem_singularCocycles_iff.1 θ.2,
      singularCoboundary_singularCoboundary, sub_zero]
  have hres : singularCochainMap ℤ ℤ 2 i (θ.1 - singularCoboundary ℤ X ℤ 1 ψ) = 0 := by
    rw [map_sub, singularCochainMap_singularCoboundary,
      singularCochainMap_singularCochainExtend (R := ℤ) (A := ℤ) 1 i Subtype.val_injective,
      sub_eq_zero]
    exact hη.symm
  refine ⟨⟨_, hβ⟩, fun σ hσ => ?_, LinearMap.ext fun z => ?_⟩
  · have h := congrFun hres (SingularSimplex.ofMap
      ⟨fun t => ⟨SingularSimplex.toMap σ t, hσ t⟩, by fun_prop⟩)
    refine Eq.trans (congrArg _ (SingularSimplex.ext_toMap fun t => ?_)) h
    rfl
  · exact LinearMap.congr_fun (congrArg (singularCohomologyB.kronecker ℤ X ℤ 2)
      ((Submodule.Quotient.eq _).2 (mem_singularCoboundaries_succ_iff.2
        ⟨-ψ, by rw [map_neg]; exact (sub_sub_cancel_left θ.1 _).symm⟩))) z

/-- **The dual class of a sphere tube** comes from a cocycle which vanishes off the core; it is
carried by the core and has square zero, its orthogonal is the classes off the core, and its
functional is onto when the complement of the core has no first homology. -/
theorem IsSphereTube.exists_dualCocycle (hF : IsSphereTube M F)
    {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)}
    (hQ : IsHomologyIntersectionForm M.orientation Q) :
    ∃ (μ : singularChain M.carrier (2 + 2)) (α : singularCocyclesB ℤ M.carrier ℤ 2)
      (a : H₂ M.carrier), IsFundamentalCycle M.orientation μ ∧
      IsVanishingOn α.1 (sphereCore F)ᶜ ∧ IsHomologyIntersectionForm.IsCapClass μ α.1 a ∧
      a ∈ LinearMap.range (push₂ hF.coreMap) ∧ Q a a = 0 ∧
      (∀ x, x ∈ classesOff (sphereCore F) ↔ Q a x = 0) ∧
      (Subsingleton (integralH1 ↥(sphereCore F)ᶜ) → Surjective (Q a)) := by
  classical
  obtain ⟨c, hc, hc'⟩ := hF.exists_collapseFibre
  obtain ⟨hker, hsurj⟩ := hF.push₂_collapseFibre hc hc'
  obtain ⟨⟨ε⟩, hA⟩ := exists_onePointHomology
  let A : Set (OnePoint R2) := {((0 : R2) : OnePoint R2)}ᶜ
  have : ContractibleSpace A := hA _
  obtain ⟨θ₀, hθ₀⟩ := exists_singularCocycleEval_eq (k := 2) ε.toLinearMap
  obtain ⟨θ, hθA, hθ⟩ := exists_isVanishingOn_eval θ₀ A
  rw [hθ₀] at hθ
  obtain ⟨μ₀, hμ₀⟩ := exists_fundamentalCycle M.orientation
  have hcov : ⋃ V ∈ ({(sphereCore F)ᶜ, range F} : Set (Set M.carrier)), interior V = univ := by
    rw [biUnion_pair, hF.isClosed_core.isOpen_compl.interior_eq,
      hF.isOpenEmbedding.isOpen_range.interior_eq]
    exact hF.isCoverSquare.union_eq
  obtain ⟨μ, hμ, hsmall, -⟩ :=
    IsFundamentalCycle.exists_small (p := 2) (q := 1) (μ := μ₀) hμ₀ hcov
  have hpull : singularCochainMap ℤ ℤ 2 c θ.1 ∈ singularCocyclesB ℤ M.carrier ℤ 2 := by
    refine mem_singularCocycles_iff.2 ?_
    rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 θ.2, map_zero]
  obtain ⟨a, ha⟩ := IsHomologyIntersectionForm.exists_isCapClass (p := 2)
    (mem_relativeCocycles_of_mem hpull) hμ.2.1
  have key : ∀ x, Q a x = ε (push₂ c x) := fun x => by
    rw [form_apply hQ hμ (α := ⟨_, hpull⟩) ha x, singularCocycleEval_map c θ hpull x, hθ]
    rfl
  -- the cap chain lies in the tube
  have hvan : IsVanishingOn (singularCochainMap ℤ ℤ 2 c θ.1) (sphereCore F)ᶜ :=
    (hθA.singularCochainMap ℤ c).mono fun y hy h => by
      by_cases hy' : y ∈ range F
      · obtain ⟨q, rfl⟩ := hy'
        exact hy (hF.mem_core_iff.2 (OnePoint.coe_injective ((hc q).symm.trans h)))
      · exact OnePoint.infty_ne_coe _ ((hc' y hy').symm.trans h)
  have hin : capChain 2 2 (2 + 2) (singularCochainMap ℤ ℤ 2 c θ.1) μ ∈
      singularChainsIn M.carrier (range F) 2 := by
    rw [capChain, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun σ hσ => Submodule.smul_mem _ _ ?_
    obtain ⟨V, hV, hσV⟩ := hsmall σ hσ
    rcases hV with rfl | rfl
    · rw [hvan _ fun t => ?_, Finsupp.single_zero]
      · exact Submodule.zero_mem _
      · rw [SingularSimplex.toMap_map_op_apply]
        exact hσV _
    · refine (mem_singularChainsIn_iff _).2 fun τ hτ t => ?_
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hτ),
        SingularSimplex.toMap_map_op_apply]
      exact hσV _
  obtain ⟨v, hv⟩ := hin
  have hv0 : singularChainBoundary ↥(range F) 2 v = 0 := by
    refine singularChainPush_injective 1 (f := inclOf (range F)) Subtype.val_injective ?_
    rw [map_zero]
    exact (singularChainBoundary_singularChainPush 2 (inclOf (range F)) v).symm.trans <|
      (congrArg _ hv).trans (singularChainBoundary_capChain_eq_zero 2 2 (2 + 2) rfl _
      (mem_singularCocycles_iff.1 hpull) μ (boundary_fundamentalCycle hμ))
  have hrange : a ∈ LinearMap.range (push₂ hF.coreMap) := by
    rw [show a = push₂ (inclOf (range F)) (cycleClass ℤ (singularChainComplexB ℤ ↥(range F)) 2
      ((singularChainLinearEquivFinsupp ℤ ↥(range F) 2).symm v)) from ha.eq_cycleClass.trans
        ((congrArg (fun w => cycleClass ℤ (singularChainComplexB ℤ M.carrier) 2
          ((singularChainLinearEquivFinsupp ℤ M.carrier 2).symm w)) hv.symm).trans
          (homologyMap_cycleClass_symm (inclOf (range F)) v hv0).symm)]
    exact hF.push₂_range_mem_range_coreMap _
  have hzero : push₂ c a = 0 := by
    obtain ⟨γ, hγ⟩ := hrange
    rw [← hγ, push₂_comp, show c.comp hF.coreMap =
      ContinuousMap.const S2 ((0 : R2) : OnePoint R2) from ContinuousMap.ext fun s => hc (s, 0)]
    have : ContractibleSpace ↥({((0 : R2) : OnePoint R2)} : Set (OnePoint R2)) :=
      (Homeomorph.homeomorphOfUnique PUnit.{1}
        ↥({((0 : R2) : OnePoint R2)} : Set (OnePoint R2))).symm.contractibleSpace
    exact LinearMap.congr_fun
      (push₂_eq_zero (D := ({((0 : R2) : OnePoint R2)} : Set (OnePoint R2))) fun _ => rfl) γ
  refine ⟨μ, ⟨_, hpull⟩, a, hμ, hvan, ha, hrange, by rw [key, hzero, map_zero], fun x => ?_,
    fun hH n => ?_⟩
  · rw [key, hker, LinearEquiv.map_eq_zero_iff]
  · obtain ⟨x, hx⟩ := hsurj hH (ε.symm n)
    exact ⟨x, by rw [key, hx, ε.apply_symm_apply]⟩

/-- **The dual class of a sphere tube** is carried by the core and has square zero; its orthogonal
is the classes off the core, and its functional is onto when the complement of the core has no
first homology. -/
theorem IsSphereTube.exists_dualClass (hF : IsSphereTube M F)
    {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)}
    (hQ : IsHomologyIntersectionForm M.orientation Q) :
    ∃ a, a ∈ LinearMap.range (push₂ hF.coreMap) ∧ Q a a = 0 ∧
      (∀ x, x ∈ classesOff (sphereCore F) ↔ Q a x = 0) ∧
      (Subsingleton (integralH1 ↥(sphereCore F)ᶜ) → Surjective (Q a)) :=
  let ⟨_, _, a, _, _, _, h⟩ := hF.exists_dualCocycle hQ
  ⟨a, h⟩

end HandleCalculus.Wall
