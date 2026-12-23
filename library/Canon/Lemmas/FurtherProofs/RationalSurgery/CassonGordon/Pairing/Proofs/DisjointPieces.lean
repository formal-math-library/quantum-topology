/-
The invariant signature of a manifold made of disjoint invariant pieces.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Pairing.Proofs.CornerPair
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Signature.CutFixedPart

/-!
# Disjoint invariant pieces

If a closed manifold with a group action is the disjoint union of invariant open pieces, its
signature and its signature on the invariant classes are the sums of those of the pieces; and a
closed manifold openly and equivariantly embedded contributes its own.

## Main results

* `CassonGordon.signatureOn_piece`: an embedded closed manifold.
* `CassonGordon.signatureOn_eq_sum_pieces`: the sums.
-/

open Set Function Topology Manifold AlgebraicTopology
  FurtherProofs.RationalSurgery.AlgebraicTopology Pointwise LinearMap.BilinForm
  FurtherProofs.RationalSurgery.LinearMap.BilinForm
open MonoidAlgebra FurtherProofs.RationalSurgery.MonoidAlgebra
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.CassonGordon

variable {G : Type} [CommGroup G] [Fintype G]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) 1 X]
  [MulAction G X] [ContinuousConstSMul G X]

omit [Fintype G] [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) 1 X] [ContinuousConstSMul G X] in
/-- A set carried into itself by all elements is kept by them. -/
theorem smul_set_eq_of_forall {U : Set X} (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) (g : G) :
    g • U = U := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem]
  exact ⟨fun h => by simpa using hU g _ h, fun h => hU g⁻¹ _ h⟩

/-- **An embedded closed manifold** contributes its signature and its invariant signature. -/
theorem signatureOn_piece {P : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P] [IsManifold (𝓡 4) 1 P]
    [MulAction G P] [ContinuousConstSMul G P] [Fintype (⊤ : Subgroup G)]
    {oP : Manifold.Orientation (𝓡 4) P} {oX : Manifold.Orientation (𝓡 4) X}
    (hP : IsOrientation fun (z : singularChain P 4) x => IsLocalCycleAt oP z x)
    (hX : IsOrientation fun (z : singularChain X 4) x => IsLocalCycleAt oX z x)
    (hgP : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) 1 (g • · : P → P) ∧ oP.Preserves oP (g • · : P → P))
    (hgX : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) 1 (g • · : X → X) ∧ oX.Preserves oX (g • · : X → X))
    {f : P → X} (hf : IsOpenEmbedding f) (hfd : ContMDiff (𝓡 4) (𝓡 4) 1 f)
    (hfo : oP.Preserves oX f) (hfs : ∀ (g : G) (x : P), f (g • x) = g • f x) :
    (Oriented.selfPairing hX (k := 2) rfl).signatureOn (classesIn (range f) 2) =
        (Oriented.selfPairing hP (k := 2) rfl).signatureOn ⊤ ∧
      (Oriented.selfPairing hX (k := 2) rfl).signatureOn
          (classesIn (range f) 2 ⊓ fixedPart ⊤ (cohomologyRep G X 2)) =
        (Oriented.selfPairing hP (k := 2) rfl).signatureOn
          (fixedPart ⊤ (cohomologyRep G P 2)) := by
  have hval : IsOpenEmbedding (Subtype.val : (⊤ : TopologicalSpace.Opens P) → P) :=
    (⊤ : TopologicalSpace.Opens P).isOpen.isOpenEmbedding_subtypeVal
  have hd : ContMDiff (𝓡 4) (𝓡 4) 1 (Subtype.val : (⊤ : TopologicalSpace.Opens P) → P) :=
    contMDiff_subtype_val
  have hr : range (f ∘ (Subtype.val : (⊤ : TopologicalSpace.Opens P) → P)) = range f := by
    ext x
    exact ⟨fun ⟨y, h⟩ => ⟨y.1, h⟩, fun ⟨y, h⟩ => ⟨⟨y, trivial⟩, h⟩⟩
  have e : ∀ w : MonoidAlgebra ℚ G,
      ((Oriented.selfPairing hX (k := 2) rfl).weighted (cohomologyRep G X 2) w).signatureOn
          (classesIn (range f) 2) =
        ((Oriented.selfPairing hP (k := 2) rfl).weighted (cohomologyRep G P 2) w).signatureOn
          ⊤ := by
    intro w
    have h := signatureOn_classesIn_eq_of_opens hP hX ⊤ (fun _ _ _ => trivial)
      (f := f ∘ Subtype.val) (hf.comp hval) (hfd.comp hd)
      (fun x => Orientation.PreservesAt.comp (g := f)
        (f := (Subtype.val : (⊤ : TopologicalSpace.Opens P) → P)) (hfo _)
        (oP.restrictOpens_preserves ⊤ x) (hfd.mdifferentiableAt one_ne_zero)
        (hd.mdifferentiableAt one_ne_zero))
      (fun g x => hfs g x.1) w
    rw [hr] at h
    rw [h]
    congr 1
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq z
    exact mk_mem_classesIn (mem_compactSupportCocycles_univ hφ)
  have h1 := e 1
  simp only [weighted_one] at h1
  refine ⟨h1, ?_⟩
  have hinv : ∀ g : G, ∀ x ∈ classesIn (range f) 2, cohomologyRep G X 2 g x ∈
      classesIn (range f) 2 := fun g x hx =>
    Oriented.cohomologyRep_mem_classesIn_self
      (fun g => smul_range_of_forall g fun h y => ⟨h • y, hfs h y⟩) g hx
  have hgX' := fun g : G => mapsOrientation_smul_of_preserves g (hgX g).1 (hgX g).2
  have hgP' := fun g : G => mapsOrientation_smul_of_preserves g (hgP g).1 (hgP g).2
  have := Oriented.finiteDimensional_middle hX (k := 2) (by norm_num) rfl
  have := Oriented.finiteDimensional_middle hP (k := 2) (by norm_num) rfl
  have hB := Oriented.selfPairing_isSymm hX (k := 2) rfl even_two
  have hρ := Oriented.selfPairing_cohomologyRep hX hgX' (k := 2) rfl
  have h2 := e (subgroupReflection ⊤)
  rw [signatureOn_weighted_reflection_of_invariant _ hB hρ hinv,
    signatureOn_weighted_reflection _ (Oriented.selfPairing_isSymm hP rfl even_two)
      (Oriented.selfPairing_cohomologyRep hP hgP' rfl)] at h2
  have h3 := signatureOn_inf_fixed_add_inf_moving (⊤ : Subgroup G) hB hρ hinv
  omega

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) 1 X] in
/-- **The sums over the pieces.** -/
theorem signatureOn_eq_sum_pieces [Fintype (⊤ : Subgroup G)] {n : ℕ}
    {O : singularChain X n → X → Prop} (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O) (hn : n ≠ 0)
    {k : ℕ} (hk : k + k = n) (he : Even k) {κ : Type} [Fintype κ] {U : κ → Set X}
    (hU : ∀ i, IsOpen (U i)) (hdisj : Pairwise (onFun Disjoint U))
    (hinv : ∀ i (g : G), ∀ x ∈ U i, g • x ∈ U i) (hcov : ⋃ i, U i = univ) :
    (Oriented.selfPairing hO hk).signatureOn ⊤ =
        ∑ i, (Oriented.selfPairing hO hk).signatureOn (classesIn (U i) k) ∧
      (Oriented.selfPairing hO hk).signatureOn (fixedPart ⊤ (cohomologyRep G X k)) =
        ∑ i, (Oriented.selfPairing hO hk).signatureOn
          (classesIn (U i) k ⊓ fixedPart ⊤ (cohomologyRep G X k)) := by
  have := Oriented.finiteDimensional_middle hO hn hk
  have hB := Oriented.selfPairing_isSymm hO hk he
  have hρ := Oriented.selfPairing_cohomologyRep hO hg hk
  have hA : ∀ i g, ∀ x ∈ classesIn (U i) k, cohomologyRep G X k g x ∈ classesIn (U i) k :=
    fun i g x hx =>
      Oriented.cohomologyRep_mem_classesIn_self (smul_set_eq_of_forall (hinv i)) g hx
  have htop : (⊤ : Submodule ℚ (singularCohomologyB ℚ X ℚ k)) = ⨆ i, classesIn (U i) k := by
    rw [← classesIn_iUnion_of_pairwise_disjoint hU hdisj, hcov]
    refine (eq_top_iff.2 fun z _ => ?_).symm
    obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq z
    exact mk_mem_classesIn (mem_compactSupportCocycles_univ hφ)
  have horth : ∀ i j, i ≠ j → ∀ x ∈ classesIn (U i) k, ∀ y ∈ classesIn (U j) k,
      Oriented.selfPairing hO hk x y = 0 := fun i j hij x hx y hy =>
    Oriented.selfPairing_eq_zero_of_disjoint hO hk (hU j) (hdisj hij) hx hy
  obtain ⟨h1, h2⟩ := signatureOn_iSup_inf (⊤ : Subgroup G) hB hA horth
  rw [← htop, top_inf_eq] at h1 h2
  refine ⟨?_, h1⟩
  rw [← signatureOn_fixed_add_moving (⊤ : Subgroup G) hB hρ, h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    signatureOn_inf_fixed_add_inf_moving (⊤ : Subgroup G) hB hρ (hA i)

end FurtherProofs.RationalSurgery.CassonGordon
