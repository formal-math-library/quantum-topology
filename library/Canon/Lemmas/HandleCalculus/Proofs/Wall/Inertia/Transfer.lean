/-
Intersection numbers carried by an open set common to two manifolds.
-/
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SumForm
import Canon.Lemmas.Manifold.InteriorEuclidean
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.SingularCohomology.SmallCocycle

/-!
# Intersection numbers in a common open set

Let an open set of a closed four-manifold be carried by a positive open embedding into another
one.  A class with a dual cocycle supported in a compact part of the open set comes from a class
of the open set, and its intersection numbers with the classes of the open set are the same in
both manifolds: the fundamental cycles agree near the compact part, being detected at its points.

## Main results

* `HandleCalculus.Wall.exists_transfer`: the class and its intersection numbers.
-/

open CategoryTheory AlgebraicTopology Manifold Set Function
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {U Z : Type} [TopologicalSpace U] [TopologicalSpace Z]

/-- The cap class of a cocycle vanishing off the image of `K` is that of its pull-back, when the
cycle is homologous to an image off `K`. -/
private theorem cycleClass_cap_eq_push (g : C(U, Z)) (hg : Injective g) {K : Set U}
    {α : singularCochain Z ℤ 2} (hα : singularCoboundary ℤ Z ℤ 2 α = 0)
    (hαK : IsVanishingOn α (g '' K)ᶜ) {μ : singularChain Z (2 + 2)}
    (hμ : singularChainBoundary Z (2 + 2) μ = 0) {ν : singularChain U (2 + 2)}
    (hν : singularChainBoundary U (2 + 2) ν ∈ singularChainsIn U Kᶜ (2 + 2 - 1))
    (h : HomologousRel (g '' K)ᶜ μ (singularChainPush (2 + 2) g ν)) :
    singularChainBoundary U 2 (capChain 2 2 (2 + 2) (singularCochainMap ℤ ℤ 2 g α) ν) = 0 ∧
      cycleClass ℤ (singularChainComplexB ℤ Z) 2 ((singularChainLinearEquivFinsupp ℤ Z 2).symm
          (capChain 2 2 (2 + 2) α μ)) =
        push₂ g (cycleClass ℤ (singularChainComplexB ℤ U) 2
          ((singularChainLinearEquivFinsupp ℤ U 2).symm
            (capChain 2 2 (2 + 2) (singularCochainMap ℤ ℤ 2 g α) ν))) := by
  set β := singularCochainMap ℤ ℤ 2 g α
  have hβ : singularCoboundary ℤ U ℤ 2 β = 0 := by
    rw [← singularCochainMap_singularCoboundary, hα, map_zero]
  have zero : ∀ {X : Type} [TopologicalSpace X] {φ : singularCochain X ℤ 2} {S : Set X} {n : ℕ}
      {c : singularChain X n}, IsVanishingOn φ S → c ∈ singularChainsIn X S n → ∀ p,
      capChain p 2 n φ c = 0 := fun {X _ φ S n c} hφ hc p =>
    capChain_eq_zero_of_mem_singularChainsIn p 2 n φ
      (funext fun σ => hφ _ fun t => (SingularSimplex.toMap σ t).2) hc
  have hKc : IsVanishingOn β Kᶜ := (hαK.singularCochainMap ℤ g).mono fun y hy ⟨y', hy', e⟩ =>
    hy (hg e ▸ hy')
  have hb : singularChainBoundary U 2 (capChain 2 2 (2 + 2) β ν) = 0 := by
    rw [singularChainBoundary_capChain 1 2 (2 + 2) rfl β ν, hβ, capChain_zero_left, smul_zero,
      add_zero]
    exact zero hKc hν 1
  refine ⟨hb, ?_⟩
  obtain ⟨w, v, hv, hw⟩ := h
  refine Eq.trans ?_ (homologyMap_cycleClass_symm g _ hb).symm
  refine (cycleClass_symm_eq_iff _ _ (singularChainBoundary_capChain_eq_zero 2 2 (2 + 2) rfl α hα
    μ hμ) ((singularChainBoundary_singularChainPush 2 g _).trans
      (by rw [hb, map_zero]))).2 ⟨-capChain (2 + 1) 2 (2 + 2 + 1) α w, ?_⟩
  have e := capChain_singularChainBoundary 2 2 (2 + 2 + 1) rfl α hα w
  rw [hw, map_sub, map_sub, zero hαK hv 2, sub_zero, capChain_singularChainPush] at e
  rw [map_neg, ← e, neg_sub]

/-- A chain of an open set which is near a point homologous to a fundamental cycle represents
the orientation there. -/
private theorem homologousRel_of_fundamental {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X]
    [BoundarylessManifold (𝓡∂ 4) X] [T1Space X] {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) 1 W]
    [BoundarylessManifold (𝓡∂ 4) W] {o : Orientation (𝓡∂ 4) X} {oW : Orientation (𝓡∂ 4) W}
    {g : C(W, X)} (hg : Topology.IsOpenEmbedding g) {p : W}
    (hd : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) g p) (ho : oW.PreservesAt o g p) {K : Set W}
    (hp : p ∈ K) {μ : singularChain X (2 + 2)} (hμ : IsFundamentalCycle o μ)
    {ν : singularChain W (2 + 2)} (h : HomologousRel (g '' K)ᶜ μ (singularChainPush (2 + 2) g ν))
    {z : singularChain W (2 + 2)} (hz : IsLocalCycleAt oW z p) :
    HomologousRel {p}ᶜ (z - ν) 0 := by
  obtain ⟨hn, -, hloc⟩ := isFundamentalCycle_iff.1 hμ
  have h1 : IsLocalCycleAt o (singularChainPush (2 + 2) g ν) (g p) :=
    (hloc _ BoundarylessManifold.isInteriorPoint).of_homologousRel
      (h.mono (compl_subset_compl.2 (singleton_subset_iff.2 (mem_image_of_mem _ hp))))
  have h2 := IsLocalCycleAt.push hn g BoundarylessManifold.isInteriorPoint
    BoundarylessManifold.isInteriorPoint hd ho (fun y hy => hg.injective hy) hz
  obtain ⟨w, v, hv, hw⟩ := h1.homologousRel hn BoundarylessManifold.isInteriorPoint h2
  refine homologousRel_compl_of_singularChainPush hg (by simp) ⟨-w, -v, ?_, ?_⟩
  · rw [image_singleton]
    exact Submodule.neg_mem _ hv
  · rw [map_neg, hw, map_sub]
    abel

/-- A cocycle of an open set vanishing off a compact part extends to the manifold, vanishing
off that part. -/
private theorem exists_extension {g : C(U, Z)} (hg : Topology.IsOpenEmbedding g) {K : Set U}
    (hK : IsClosed (g '' K)) {β : singularCochain U ℤ 2}
    (hβ : singularCoboundary ℤ U ℤ 2 β = 0) (hβK : IsVanishingOn β Kᶜ) :
    ∃ φ : singularCochain Z ℤ 2, singularCoboundary ℤ Z ℤ 2 φ = 0 ∧
      IsVanishingOn φ (g '' K)ᶜ ∧ singularCochainMap ℤ ℤ 2 g φ = β := by
  set ψ := singularCochainExtend ℤ ℤ 2 g β
  have hpull : singularCochainMap ℤ ℤ 2 g ψ = β := funext fun σ =>
    singularCochainExtend_apply_map (R := ℤ) (A := ℤ) 2 g hg.injective β σ
  have hvan : IsVanishingOn ψ (g '' K)ᶜ := fun σ hσ => by
    by_cases he : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom g)).app
        (Opposite.op (SimplexCategory.mk 2)) τ = σ
    · obtain ⟨τ, rfl⟩ := he
      exact (congrFun hpull τ).trans (hβK τ fun t ht => hσ t ⟨_, ht, rfl⟩)
    · exact dif_neg he
  have hcov : ⋃ V ∈ ({range g, (g '' K)ᶜ} : Set (Set Z)), interior V = univ := by
    rw [biUnion_pair, hg.isOpen_range.interior_eq, hK.isOpen_compl.interior_eq]
    exact eq_univ_of_forall fun y => (em (y ∈ g '' K)).imp (image_subset_range _ _ ·) id
  have hsmall : IsVanishingOnSmall ({range g, (g '' K)ᶜ} : Set (Set Z))
      (singularCoboundary ℤ Z ℤ 2 ψ) := by
    rintro σ ⟨V, hV, hσ'⟩
    have hσ : ∀ t, SingularSimplex.toMap σ t ∈ V := fun t => hσ' (mem_range_self t)
    rcases hV with rfl | rfl
    · obtain ⟨τ, rfl⟩ : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom g)).app
          (Opposite.op (SimplexCategory.mk (2 + 1))) τ = σ := by
        refine ⟨SingularSimplex.ofMap ⟨fun t => hg.isEmbedding.toHomeomorph.symm
          ⟨SingularSimplex.toMap σ t, hσ t⟩, by fun_prop⟩, SingularSimplex.ext_toMap fun t => ?_⟩
        exact congrArg Subtype.val (hg.isEmbedding.toHomeomorph.apply_symm_apply _)
      have := congrFun ((singularCochainMap_singularCoboundary (R := ℤ) (A := ℤ) 2 g ψ).trans
        (by rw [hpull, hβ])) τ
      exact this
    · exact (hvan.singularCoboundary ℤ) σ hσ
  obtain ⟨φ, hφ, heq, hzero⟩ := exists_cocycle_eq_on_small hcov hsmall
  refine ⟨φ, hφ, fun σ hσ => hzero _ (fun ρ hρ _ => hvan ρ hρ) σ hσ, ?_⟩
  rw [← hpull]
  exact funext fun σ => heq _ ⟨range g, mem_insert _ _, fun t => mem_range_self _⟩

/-- **Intersection numbers in a common open set.**  A class with a dual cocycle vanishing off a
compact part of an open set is the image of a class of the open set, whose intersection numbers
with the classes of the open set are the same in a manifold containing a positive copy of it. -/
theorem exists_transfer {X Y : ClosedFour} {V : TopologicalSpace.Opens X.carrier}
    {f : C(V, Y.carrier)} (hf : Topology.IsOpenEmbedding f)
    (hd : ∀ p, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) f p)
    (ho : ∀ p, (X.orientation.restrictOpens V).PreservesAt Y.orientation f p)
    {K : Set V} (hK : IsCompact K)
    {Q : LinearMap.BilinForm ℤ (H₂ X.carrier)} {P : LinearMap.BilinForm ℤ (H₂ Y.carrier)}
    (hQ : IsHomologyIntersectionForm X.orientation Q)
    (hP : IsHomologyIntersectionForm Y.orientation P) {μ : singularChain X.carrier (2 + 2)}
    (hμ : IsFundamentalCycle X.orientation μ) {α : singularCocyclesB ℤ X.carrier ℤ 2}
    (hα : IsVanishingOn α.1 ((Subtype.val : V → X.carrier) '' K)ᶜ) {x : H₂ X.carrier}
    (hx : IsHomologyIntersectionForm.IsCapClass μ α.1 x) :
    ∃ u : H₂ V, push₂ (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X.carrier)) u = x ∧
      ∀ w, P (push₂ f u) (push₂ f w) =
        Q x (push₂ (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X.carrier)) w) := by
  let ι : C(V, X.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : Topology.IsOpenEmbedding ι := V.2.isOpenEmbedding_subtypeVal
  obtain ⟨μ', hμ'⟩ := exists_fundamentalCycle Y.orientation
  have hKι : IsClosed (ι '' K) := (hK.image ι.continuous).isClosed
  have hKf : IsClosed (f '' K) := (hK.image f.continuous).isClosed
  have hb := boundary_fundamentalCycle hμ
  have hb' := boundary_fundamentalCycle hμ'
  obtain ⟨ν, hν, hμν⟩ := exists_homologousRel_singularChainPush hι hKι μ
    (by rw [hb]; exact Submodule.zero_mem _)
  obtain ⟨ν', hν', hμν'⟩ := exists_homologousRel_singularChainPush hf hKf μ'
    (by rw [hb']; exact Submodule.zero_mem _)
  have hn := (isFundamentalCycle_iff.1 hμ).1
  -- the two cycles agree near the compact part
  have hνν : HomologousRel Kᶜ (ν' - ν) 0 := by
    refine (isLocallyDetected_of_isInteriorPoint (I := 𝓡∂ 4) hn hK fun p _ =>
      BoundarylessManifold.isInteriorPoint).2 _ (by rw [map_sub]; exact Submodule.sub_mem _ hν' hν)
      fun p hp => ?_
    obtain ⟨N, hN, -, -, ⟨z, -, hz⟩, -⟩ := exists_nhds_isLocalCycleAt
      (X.orientation.restrictOpens V) hn (x := p) BoundarylessManifold.isInteriorPoint
      Filter.univ_mem
    have hzp := hz p (mem_of_mem_nhds hN)
    obtain ⟨w, v, hv, hw⟩ := homologousRel_of_fundamental hι
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (X.orientation.restrictOpens_preserves V p) hp hμ hμν hzp
    obtain ⟨w', v', hv', hw'⟩ := homologousRel_of_fundamental hf (hd p) (ho p) hp hμ' hμν' hzp
    exact ⟨w - w', v - v', Submodule.sub_mem _ hv hv', by rw [map_sub, hw, hw']; abel⟩
  set β := singularCochainMap ℤ ℤ 2 ι α.1
  have hβ : singularCoboundary ℤ V ℤ 2 β = 0 := by
    rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 α.2, map_zero]
  have hβK : IsVanishingOn β Kᶜ := (hα.singularCochainMap ℤ ι).mono fun y hy ⟨y', hy', e⟩ =>
    hy (Subtype.ext e ▸ hy')
  obtain ⟨φ, hφ, hφK, hφβ⟩ := exists_extension hf hKf hβ hβK
  obtain ⟨hc, hcx⟩ := cycleClass_cap_eq_push ι hι.injective (mem_singularCocycles_iff.1 α.2) hα
    hb hν hμν
  obtain ⟨hc', hcy⟩ := cycleClass_cap_eq_push f hf.injective hφ hφK hb' hν' hμν'
  rw [hφβ] at hc' hcy
  set u := cycleClass ℤ (singularChainComplexB ℤ V) 2
    ((singularChainLinearEquivFinsupp ℤ V 2).symm (capChain 2 2 (2 + 2) β ν))
  have hu' : cycleClass ℤ (singularChainComplexB ℤ V) 2 ((singularChainLinearEquivFinsupp ℤ V
      2).symm (capChain 2 2 (2 + 2) β ν')) = u := by
    obtain ⟨w, v, hv, hw⟩ := hνν
    refine (cycleClass_symm_eq_iff _ _ hc' hc).2 ⟨-capChain (2 + 1) 2 (2 + 2 + 1) β w, ?_⟩
    have e := capChain_singularChainBoundary 2 2 (2 + 2 + 1) rfl β hβ w
    rw [hw, zero_sub, map_sub, map_neg, map_sub,
      capChain_eq_zero_of_mem_singularChainsIn 2 2 _ β
        (funext fun σ => hβK _ fun t => (SingularSimplex.toMap σ t).2) hv, sub_zero] at e
    rw [map_neg, ← e, neg_neg]
  have hxu : push₂ ι u = x := hcx.symm.trans hx.eq_cycleClass.symm
  have hφcap : IsHomologyIntersectionForm.IsCapClass μ' φ (push₂ f u) :=
    (IsHomologyIntersectionForm.isCapClass_iff
      (mem_relativeCocycles_of_mem (mem_singularCocycles_iff.2 hφ)) hμ'.2.1).2
      ((congrArg (push₂ f) hu'.symm).trans hcy.symm)
  refine ⟨u, hxu, fun w => ?_⟩
  have hφp : singularCochainMap ℤ ℤ 2 f φ ∈ singularCocyclesB ℤ V ℤ 2 := by
    rw [hφβ]; exact mem_singularCocycles_iff.2 hβ
  rw [form_apply hQ hμ (α := α) hx, form_apply hP hμ' (α := ⟨φ, mem_singularCocycles_iff.2 hφ⟩)
    hφcap, ← singularCocycleEval_map f ⟨φ, _⟩ hφp,
    ← singularCocycleEval_map ι α (mem_singularCocycles_iff.2 hβ)]
  exact congrArg (fun γ => singularCocycleEval ℤ 2 γ w) (Subtype.ext hφβ)

end HandleCalculus.Wall
