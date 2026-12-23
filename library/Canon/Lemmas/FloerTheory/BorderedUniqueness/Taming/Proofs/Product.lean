/-
A weak compression body without circles is the product of the torus and an interval.
-/
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Bridge.Proofs.Topology.TorusMeridianExtension
import Canon.BorderedFloer.ImmersedCurve.Proofs.Isotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Basic
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Weak
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.TorusAxes
import Canon.Lemmas.LowDimensionalTopology.FreeSplitting.Vertices
import Canon.Lemmas.GroupTheory.TreeAction.Hyperbolic
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.SphereBalls
import Canon.Manifold3.TopologicalHaken.Proofs.Orientable
import Canon.ThreeDIndex.Invariance.Proofs.CoreUniqueness.ProductEnd

/-!
# Weak compression bodies without circles

The surface of such a body is a torus with the loops as axes.  Circle maps of the surface extend,
so it retracts onto the torus, and as the loops of the body come from the surface both ends carry
its fundamental group; the annuli show that the retraction is homotopic to the identity on the
other end.  The body is irreducible, as the group of the torus fixes a vertex in trees, hence a
product, and Baer's theorem turns the far end of the product to the loops.

Route: recognition of products by the groups of their ends; Baer's theorem for the torus.

## Main results

* `FloerTheory.BorderedUniqueness.IsWeakCompressionBody.exists_product`: the product.
-/

open Set Function Metric Topology BorderedFloer
open scoped Manifold ContDiff unitInterval Real Matrix

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- A self map of the torus homotopic to the identity on both axes is homotopic to it. -/
private theorem homotopic_id_of_axes {f : C(Circle × Circle, Circle × Circle)}
    (h0 : (f.comp Torus.loopSnd).Homotopic Torus.loopSnd)
    (h1 : (f.comp Torus.loopFst).Homotopic Torus.loopFst) :
    f.Homotopic (ContinuousMap.id _) := by
  obtain ⟨A, hA, -⟩ := Torus.exists_homotopic_monomialMap f
  have e0 := (Torus.loopClass_comp_of_homotopic hA Torus.loopSnd).symm.trans
    (Torus.loopClass_eq_of_homotopic h0)
  have e1 := (Torus.loopClass_comp_of_homotopic hA Torus.loopFst).symm.trans
    (Torus.loopClass_eq_of_homotopic h1)
  rw [Torus.loopClass_loopSnd] at e0
  rw [Torus.loopClass_loopFst] at e1
  have : A = 1 := by
    ext i j
    fin_cases j
    · have := congrFun e1 i
      fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    · have := congrFun e0 i
      fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  rwa [this, Torus.monomialMap_one] at hA

/-- The curves of a crossing chart cross once. -/
private theorem crossOnce_of_isCrossingChart {M : Type*} [TopologicalSpace M] {S A B : Set M}
    {p : M} (hp : A ∩ B = {p}) {c : OpenPartialHomeomorph S ℂ}
    (hc : Manifold3.IsCrossingChart S A B p c) :
    Surface.CrossOnce (Subtype.val ⁻¹' A : Set S) (Subtype.val ⁻¹' B) := by
  obtain ⟨ht, hc0, haxes⟩ := hc
  let f : ℝ × ℝ → ℂ := fun x =>
    OpenPartialHomeomorph.univUnitBall (Complex.equivRealProdCLM.symm x)
  have hf : IsOpenEmbedding f :=
    (OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl).comp
      Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding
  have hfb : ∀ x, f x ∈ ball (0 : ℂ) 1 := fun x =>
    OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _)
  let f' : ℝ × ℝ → c.symm.source := fun x => ⟨f x, by
    show f x ∈ c.target
    rw [ht]
    exact hfb x⟩
  have hf' : IsOpenEmbedding f' :=
    IsOpenEmbedding.of_comp f' c.open_target.isOpenEmbedding_subtypeVal hf
  have hφe : IsOpenEmbedding fun x : ℝ × ℝ => c.symm (f x) :=
    c.symm.isOpenEmbedding_restrict.comp hf'
  have hf0 : f (0, 0) = 0 := by
    show OpenPartialHomeomorph.univUnitBall (Complex.equivRealProdCLM.symm (0 : ℝ × ℝ)) = 0
    rw [map_zero, OpenPartialHomeomorph.univUnitBall_apply, smul_zero]
  have him : ∀ x, ((f x).im = 0 ↔ x.2 = 0) ∧ ((f x).re = 0 ↔ x.1 = 0) := fun x => by
    have hpos : (√(1 + ‖Complex.equivRealProdCLM.symm x‖ ^ 2))⁻¹ ≠ 0 := by positivity
    simp only [f, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul, Complex.mul_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero,
      mul_eq_zero, hpos, false_or]
    simp
  refine ⟨fun x => c.symm (f x), hφe, ?_, ?_, ?_⟩
  · rw [← preimage_inter, hp]
    ext z
    simp only [hf0]
    exact ⟨fun h => Subtype.ext (h.trans hc0.symm), fun h => (congrArg Subtype.val h).trans hc0⟩
  · ext x
    exact (haxes _ (hfb x)).1.trans (him x).1
  · ext x
    exact (haxes _ (hfb x)).2.trans (him x).2

/-- When a composite is bijective on groups, so is the composite of the maps of groups. -/
private theorem bijective_comp_map {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (x : X)
    (h : Bijective (FundamentalGroup.map (g.comp f) x)) :
    Bijective (FundamentalGroup.map g (f x) ∘ FundamentalGroup.map f x) := by
  refine ⟨fun p q hpq => h.1 ?_, fun p => (h.2 p).imp fun r hr =>
    (FundamentalGroup.map_comp_apply g f x r).symm.trans hr⟩
  rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply]
  exact hpq

/-- Commuting elements of the two factors of a free product are trivial. -/
private theorem eq_one_or_eq_one_of_commute {A B : Type*} [Group A] [Group B] {a : A} {b : B}
    (h : Commute (Monoid.Coprod.inl a : Monoid.Coprod A B) (Monoid.Coprod.inr b)) :
    a = 1 ∨ b = 1 := by
  classical
  by_contra! hne
  let f : A →* Equiv.Perm (A × B) :=
    { toFun := fun x => (Equiv.mulLeft x).prodCongr (Equiv.refl B)
      map_one' := Equiv.ext fun p => by simp
      map_mul' := fun x y => Equiv.ext fun p => Prod.ext (mul_assoc x y p.1) rfl }
  let g : B →* Equiv.Perm (A × B) :=
    { toFun := fun x =>
        { toFun := fun p => (p.1, if p.1 = 1 then x * p.2 else p.2)
          invFun := fun p => (p.1, if p.1 = 1 then x⁻¹ * p.2 else p.2)
          left_inv := fun p => Prod.ext rfl (by by_cases hp : p.1 = 1 <;> simp [hp])
          right_inv := fun p => Prod.ext rfl (by by_cases hp : p.1 = 1 <;> simp [hp]) }
      map_one' := Equiv.ext fun p => Prod.ext rfl (by simp)
      map_mul' := fun x y => Equiv.ext fun p =>
        Prod.ext rfl (by by_cases hp : p.1 = 1 <;> simp [hp, mul_assoc]) }
  have he := DFunLike.congr_fun (h.map (Monoid.Coprod.lift f g)).eq (1, 1)
  exact hne.2 (by simpa [f, g, hne.1] using he)

/-- A commutative group that is not cyclic fixes a vertex in trees. -/
private theorem fixesVertexInTrees_of_commGroup {G : Type} [CommGroup G] (hG : ¬IsCyclic G) :
    LowDimensionalTopology.FixesVertexInTrees G := fun Y _ T hT => by
  refine hT.exists_forall_smul_eq_of_indecomposable hG fun A B hbij => ?_
  by_contra! h
  obtain ⟨a, ha, ha1⟩ := A.bot_or_exists_ne_one.resolve_left h.1
  obtain ⟨b, hb, hb1⟩ := B.bot_or_exists_ne_one.resolve_left h.2
  rcases eq_one_or_eq_one_of_commute (a := (⟨a, ha⟩ : A)) (b := (⟨b, hb⟩ : B))
    (hbij.1 (by simp only [map_mul, Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inr,
      mul_comm])) with e | e
  exacts [ha1 (congrArg Subtype.val e), hb1 (congrArg Subtype.val e)]

/-- A space onto whose group the torus maps isomorphically has a group fixing a vertex in
trees. -/
private theorem fixesVertexInTrees_of_torus {X : Type} [TopologicalSpace X]
    (i : C(Circle × Circle, X)) (hi : Bijective (FundamentalGroup.map i 1)) :
    LowDimensionalTopology.FixesVertexInTrees (FundamentalGroup X (i 1)) :=
  (fixesVertexInTrees_of_commGroup
    (not_isCyclic_prod_of_infinite_nontrivial (Multiplicative ℤ) (Multiplicative ℤ))).of_mulEquiv
    ((FundamentalGroup.torusEquiv 1 1).symm.trans
      (MulEquiv.ofBijective (FundamentalGroup.map i 1) hi))

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {φ : ℝ × ℝ → M} {W S : Set M}

omit [T2Space M] in
/-- A three-dimensional part of an oriented manifold is orientable. -/
private theorem isOrientableManifold_part
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (hWm : TopManifold.IsTopologicalManifold 3 W) : Canon.IsOrientableManifold 3 W := by
  obtain ⟨o⟩ := hφ.orientable
  have hM := NormalSurfaces.Haken.isOrientableManifold_of_orientation hφ.isTopologicalManifold o
  let U : Set W := Canon.manifoldInterior 3 W
  rcases isEmpty_or_nonempty U with hU' | hU'
  · exact ⟨hWm.toOther, ∅, fun x hx => (hU'.false ⟨x, hx⟩).elim, by simp⟩
  have : Nonempty M := hU'.map fun u => (u.1 : M)
  have hopen : IsOpenEmbedding fun u : U => (u.1 : M) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨e, he⟩ := hx
    refine ⟨(fun v => (e.symm v : M)) '' e.target, ?_,
      (Canon.isOpen_image_and_subset_manifoldInterior hφ.isTopologicalManifold.toOther
        e.open_target (continuous_subtype_val.comp_continuousOn e.continuousOn_symm)
        (Subtype.val_injective.comp_injOn e.symm.injOn)).1, e x, e.map_source he, by
        show (e.symm (e x) : M) = x
        rw [e.left_inv he]⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨⟨e.symm v, e, e.map_target hv⟩, rfl⟩
  exact Canon.isOrientableManifold_of_partialHomeomorph hWm.toOther hM
    ((hopen.toOpenPartialHomeomorph _).lift_openEmbedding
      Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal)
    fun x hx => ⟨⟨x, hx⟩, mem_univ _, rfl⟩

/-- **A body without circles is a product.** -/
theorem IsWeakCompressionBody.exists_product {l : Fin 2 → Circle → M} {a : Fin 0 → Circle → M}
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (h : IsWeakCompressionBody ((𝓡∂ 3).boundary M) φ 0 W S a l) :
    ∃ P, IsTameCompressionBody ((𝓡∂ 3).boundary M) φ W S a l
      (fun i : Fin 0 => i.elim0) P := by
  have : CompactSpace W := isCompact_iff_compactSpace.1 h.isCompact
  have : ConnectedSpace W := isConnected_iff_connectedSpace.1 h.isConnected
  have hWm := h.isTopologicalManifold
  have : SecondCountableTopology W := hWm.secondCountableTopology
  have : PathConnectedSpace W := hWm.pathConnectedSpace
  have hq := isOpenQuotientMap_torusPoint.isQuotientMap
  -- the far end
  have hmem : ∀ x, φ x ∈ W := fun x => by
    obtain ⟨y, -, hy⟩ := h.boundary_eq.ge (Or.inr (hφ.range_eq ▸ mem_range_self x))
    exact hy ▸ y.2
  let b : C(ℝ × ℝ, W) := ⟨_, hφ.continuous.subtype_mk hmem⟩
  have hb : FactorsThrough b torusPoint := fun x y hxy => by
    obtain ⟨q, hq'⟩ := (torusPoint_eq_iff x y).1 hxy
    exact Subtype.ext ((hφ.apply_eq_iff x y).2 ⟨q.1, q.2, hq'⟩)
  let i₀ : C(Circle × Circle, W) := hq.lift b hb
  have hi₀ : ∀ x, (i₀ (torusPoint x) : M) = φ x := fun x =>
    congrArg Subtype.val (DFunLike.congr_fun (hq.lift_comp b hb) x)
  have hfib : ∀ x y, φ x = φ y ↔ torusPoint x = torusPoint y := fun x y => by
    rw [hφ.apply_eq_iff, torusPoint_eq_iff]
    exact ⟨fun ⟨i, j, e⟩ => ⟨(i, j), e⟩, fun ⟨q, e⟩ => ⟨q.1, q.2, e⟩⟩
  have hi₀e : IsEmbedding i₀ := by
    refine (i₀.continuous.isClosedEmbedding fun z w hzw => ?_).isEmbedding
    obtain ⟨x, rfl⟩ := hq.surjective z
    obtain ⟨y, rfl⟩ := hq.surjective w
    exact (hfib x y).1 (by rw [← hi₀, ← hi₀, hzw])
  -- the near end, with the loops as axes
  have := h.isOfType.compactSpace
  obtain ⟨e⟩ := Surface.nonempty_homeomorph_of_isOfType h.isOfType Surface.isOfType_torus
  let γ : Fin 2 → C(Circle, S) := fun s => ⟨fun u => ⟨l s u, (h.curve_isEmbedding.2 s).2 ⟨u, rfl⟩⟩,
    (h.curve_isEmbedding.2 s).1.continuous.subtype_mk _⟩
  have hγr : ∀ s, range (γ s) = Subtype.val ⁻¹' range (l s) := fun s =>
    Subset.antisymm (by rintro _ ⟨u, rfl⟩; exact ⟨u, rfl⟩)
      fun x ⟨u, hu⟩ => ⟨u, Subtype.ext hu⟩
  obtain ⟨-, -, hl, hl1⟩ := h.curve_disjoint
  obtain ⟨c, hc⟩ := h.crossing
  obtain ⟨A, hA0, hA1⟩ := exists_homeomorph_axes e (γ := γ 0) (δ := γ 1)
    (fun u v huv => (h.curve_isEmbedding.2 0).1.injective (congrArg Subtype.val huv))
    (fun u v huv => (h.curve_isEmbedding.2 1).1.injective (congrArg Subtype.val huv))
    (by rw [hγr, hγr]; exact (crossOnce_of_isCrossingChart hl hc).symm) (Subtype.ext hl1.symm)
  let ι : C(S, W) := ⟨inclusion h.subset, continuous_inclusion h.subset⟩
  let i₁ : C(Circle × Circle, W) := ι.comp (A : C(Circle × Circle, S))
  have hi₁e : IsEmbedding i₁ := (IsEmbedding.inclusion h.subset).comp A.isEmbedding
  have hi₁S : ∀ z, (i₁ z : M) ∈ S := fun z => (A z).2
  -- the retraction
  obtain ⟨F₁, hF₁⟩ := h.exists_extension
    ((ContinuousMap.fst).comp (A.symm : C(S, Circle × Circle))) isEmptyElim
  obtain ⟨F₂, hF₂⟩ := h.exists_extension
    ((ContinuousMap.snd).comp (A.symm : C(S, Circle × Circle))) isEmptyElim
  let F : C(W, Circle × Circle) := F₁.prodMk F₂
  have hFi : F.comp i₁ = ContinuousMap.id _ := by
    ext z : 1
    exact Prod.ext ((hF₁ (A z)).trans (congrArg Prod.fst (A.symm_apply_apply z)))
      ((hF₂ (A z)).trans (congrArg Prod.snd (A.symm_apply_apply z)))
  -- on the far end it is homotopic to the identity
  obtain ⟨G, hG, -⟩ := h.exists_annuli
  have hGF : ∀ (s : Fin 2) (L : C(Circle, Circle × Circle)),
      (∀ u, (i₁ (L u) : M) = l s u) →
      (∀ t : ℝ, L (Circle.exp (2 * π * t)) = torusPoint (axisPoint s t)) →
      ((F.comp i₀).comp L).Homotopic L := fun s L hL₁ hL₀ => by
    let G' : C(Circle × Icc (0 : ℝ) 1, W) :=
      ⟨fun p => ⟨G s p, (hG s).1 (mem_range_self _)⟩, (G s).continuous.subtype_mk _⟩
    refine ContinuousMap.Homotopic.symm ⟨{
      toFun := fun p => F (G' (p.2, p.1))
      continuous_toFun := by fun_prop
      map_zero_left := fun u => ?_
      map_one_left := fun u => ?_ }⟩
    · rw [show G' (u, 0) = i₁ (L u) from Subtype.ext (((hG s).2.1 u).trans (hL₁ u).symm)]
      exact DFunLike.congr_fun hFi (L u)
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      obtain ⟨r, rfl⟩ : ∃ r, t = 2 * π * r := ⟨t / (2 * π), by field_simp⟩
      rw [show G' (Circle.exp (2 * π * r), 1) = i₀ (L (Circle.exp (2 * π * r))) from
        Subtype.ext (((hG s).2.2 r).trans (by rw [hL₀, hi₀]))]
      rfl
  have hg₀ : (F.comp i₀).Homotopic (ContinuousMap.id _) := homotopic_id_of_axes
    (hGF 0 Torus.loopSnd (fun u => congrArg Subtype.val (hA0 u))
      fun t => Prod.ext (by simp [torusPoint, axisPoint, Torus.loopSnd])
        (by simp [torusPoint, axisPoint, Torus.loopSnd]))
    (hGF 1 Torus.loopFst (fun u => congrArg Subtype.val (hA1 u))
      fun t => Prod.ext (by simp [torusPoint, axisPoint, Torus.loopFst])
        (by simp [torusPoint, axisPoint, Torus.loopFst]))
  -- both ends carry the group
  have hπ₁ : ∀ z, Bijective (FundamentalGroup.map i₁ z) := fun z => by
    refine ⟨FundamentalGroup.map_injective_of_comp_eq_id _ F hFi z, fun p => ?_⟩
    obtain ⟨q, rfl⟩ := h.surjective (A z) p
    obtain ⟨r, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective A z).2 q
    exact ⟨r, FundamentalGroup.map_comp_apply _ _ _ _⟩
  have hFb : ∀ y, Bijective (FundamentalGroup.map F y) := fun y => by
    have h1 : Bijective (FundamentalGroup.map F (i₁ 1)) := by
      have hid : ∀ k : C(Circle × Circle, Circle × Circle), k = ContinuousMap.id _ →
          Bijective (FundamentalGroup.map k 1) := by
        rintro k rfl
        exact FundamentalGroup.map_homeomorph_bijective (Homeomorph.refl _) 1
      exact (Bijective.of_comp_iff _ (hπ₁ 1)).1 (bijective_comp_map F i₁ 1 (hid _ hFi))
    obtain ⟨p⟩ := PathConnectedSpace.joined (i₁ 1) y
    refine (Bijective.of_comp_iff _
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p).bijective).1 ?_
    convert (FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map F.continuous)).bijective.comp h1
      using 1
    exact funext fun r => FundamentalGroup.map_fundamentalGroupMulEquivOfPath F p r
  have hπ₀ : ∀ z, Bijective (FundamentalGroup.map i₀ z) := fun z => by
    let he : ContinuousMap.HomotopyEquiv (Circle × Circle) (Circle × Circle) :=
      { toFun := F.comp i₀, invFun := ContinuousMap.id _, left_inv := hg₀, right_inv := hg₀ }
    exact (Bijective.of_comp_iff' (hFb (i₀ z)) _).1
      (bijective_comp_map F i₀ z (FundamentalGroup.map_bijective_of_homotopyEquiv he z))
  -- the boundary
  have hbd : Canon.manifoldBoundary 3 W = range i₀ ∪ range i₁ := by
    rw [← hWm.boundary_eq_other]
    ext w
    rw [← Subtype.val_injective.mem_set_image, h.boundary_eq]
    constructor
    · rintro (hw | hw)
      · exact Or.inr ⟨A.symm ⟨w, hw⟩, Subtype.ext (by
          show ((A (A.symm ⟨w, hw⟩)) : M) = w
          rw [A.apply_symm_apply])⟩
      · obtain ⟨x, hx⟩ := hφ.range_eq.ge hw
        exact Or.inl ⟨torusPoint x, Subtype.ext ((hi₀ x).trans hx)⟩
    · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
      · obtain ⟨x, rfl⟩ := hq.surjective z
        exact Or.inr (by rw [hi₀]; exact hφ.range_eq ▸ mem_range_self x)
      · exact Or.inl (hi₁S z)
  have hdisj : Disjoint (range i₀) (range i₁) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    obtain ⟨x, rfl⟩ := hq.surjective z
    exact disjoint_left.1 h.disjoint_boundary (hi₁S w)
      (by rw [hw, hi₀]; exact hφ.range_eq ▸ mem_range_self x)
  -- orientation and irreducibility
  have hWo := isOrientableManifold_part hφ hWm
  have hWi : Canon.IsIrreducible W := by
    obtain ⟨cs, hsm⟩ := Manifold3.exists_smoothStructure_halfSpace hWm
    let := cs
    have : IsManifold (𝓡∂ 3) 1 W := IsManifold.of_le (n := ∞) (by simp)
    obtain ⟨o⟩ := Bridge.isOrientableB_halfSpace_of_isOrientableManifold hWo
    refine (LowDimensionalTopology.isIrreducible_of_fixesVertexInTrees o (k := 2)
      ⟨![i₀, i₁], Fin.forall_fin_two.2 ⟨hi₀e, hi₁e⟩, ?_, ?_⟩
      (fixesVertexInTrees_of_torus i₁ (hπ₁ 1))).toOther hWm
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | exact hdisj
        | exact hdisj.symm
    · rw [← Canon.manifoldBoundary_eq_boundary, hbd]
      ext w
      simp [Fin.exists_fin_two]
  -- recognition
  obtain ⟨P, Φ, hP⟩ := SpineCalculus.exists_markedSurface_torus
  have : ConnectedSpace (Circle × Circle) :=
    (Circle.exp_surjective.prodMap Circle.exp_surjective).connectedSpace
      (Circle.exp.continuous.prodMap Circle.exp.continuous)
  have : ConnectedSpace P.carrier := Φ.symm.surjective.connectedSpace Φ.symm.continuous
  have hPe : IsEmpty P.boundary := by rw [hP]; infer_instance
  let side : C(P.boundary × I, W) :=
    ⟨fun x => isEmptyElim x.1, continuous_of_const fun x => isEmptyElim x.1⟩
  have hπ : ∀ i : C(Circle × Circle, W), (∀ z, Bijective (FundamentalGroup.map i z)) →
      ∀ x, Bijective (FundamentalGroup.map (i.comp (Φ : C(P.carrier, Circle × Circle))) x) := by
    intro i hi x
    have e : ⇑(FundamentalGroup.map (i.comp (Φ : C(P.carrier, Circle × Circle))) x) =
        FundamentalGroup.map i (Φ x) ∘
          FundamentalGroup.map (Φ : C(P.carrier, Circle × Circle)) x :=
      funext fun r => FundamentalGroup.map_comp_apply i _ x r
    rw [e]
    exact (hi _).comp (FundamentalGroup.map_homeomorph_bijective Φ x)
  obtain ⟨g, H, hH0, hH1, -, -⟩ := Canon.exists_homeomorph_prod_of_ends hWi hWo
    (fun x =>
      have : Nontrivial (FundamentalGroup (Circle × Circle) (Φ x)) :=
        SpineCalculus.nontrivial_fundamentalGroup_torus _
      (FundamentalGroup.map_homeomorph_bijective Φ x).2.nontrivial)
    (i₀.comp (Φ : C(P.carrier, Circle × Circle)))
    (i₁.comp (Φ : C(P.carrier, Circle × Circle))) (Homeomorph.refl _) side
    (hi₀e.comp Φ.isEmbedding) (hi₁e.comp Φ.isEmbedding)
    ⟨⟨Subsingleton.elim _ _⟩, fun x => isEmptyElim x.1⟩ isEmptyElim isEmptyElim
    (hdisj.mono (range_comp_subset_range Φ i₀) (range_comp_subset_range Φ i₁))
    (fun w ⟨⟨x, hx⟩, _⟩ => isEmptyElim x.1) (fun w ⟨⟨x, hx⟩, _⟩ => isEmptyElim x.1)
    (by
      rw [hbd, range_eq_empty side, union_empty]
      congr 1 <;> exact (Φ.surjective.range_comp _).symm)
    (hπ i₀ hπ₀) (hπ i₁ hπ₁)
  let g' : Circle × Circle ≃ₜ Circle × Circle := (Φ.symm.trans g).trans Φ
  have hK0 : ∀ z, H (Φ.symm z, 0) = i₀ z := fun z =>
    (hH0 _).trans (congrArg i₀ (Φ.apply_symm_apply z))
  have hK1 : ∀ z, H (Φ.symm z, 1) = i₁ (g' z) := fun z => hH1 _
  have hg' : (g' : C(Circle × Circle, Circle × Circle)).Homotopic (ContinuousMap.id _) := by
    refine ContinuousMap.Homotopic.trans (ContinuousMap.Homotopic.symm ⟨{
      toFun := fun p => F (H (Φ.symm p.2, p.1))
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by rw [hK0]; rfl
      map_one_left := fun z => by
        rw [hK1]
        exact DFunLike.congr_fun hFi _ }⟩) hg₀
  obtain ⟨p, hp⟩ := Canon.exists_mulEquiv_of_homotopic hg' (x := (1, 1)) rfl rfl
  have hiso : Homeomorph.IsotopicThrough ⊤ g' 1 := by
    refine Surface.isOfType_torus.isotopicThrough_one_of_conj le_rfl g' p 1 fun r => ?_
    have hm : ∀ k : C(Circle × Circle, Circle × Circle),
        FundamentalGroup.mapOfEq k (rfl : k (1, 1) = k (1, 1)) r =
          FundamentalGroup.map k (1, 1) r := fun k =>
      (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
    have h' := hp r
    rw [hm, hm] at h'
    simp only [map_one, MulAut.one_apply]
    exact h'.trans (Canon.fundamentalGroup_map_id r)
  obtain ⟨Θ, hΘ0, hΘ1, hΘ⟩ := Homeomorph.isotopicThrough_iff.1 hiso
  -- the product
  let N : C((Circle × Circle) × I, W) :=
    ⟨fun q => H (Φ.symm (g'.symm (Θ (q.2, q.1))), q.2), by fun_prop⟩
  have hN : Bijective N := by
    refine H.bijective.comp ⟨fun q q' hqq => ?_, fun q => ?_⟩
    · obtain ⟨hz, hr⟩ := Prod.ext_iff.1 hqq
      have hr' : q.2 = q'.2 := hr
      obtain ⟨k, -, hk⟩ := hΘ q.2
      have hz' := g'.symm.injective (Φ.symm.injective hz)
      rw [← hr', ← hk, ← hk] at hz'
      exact Prod.ext (k.injective hz') hr'
    · obtain ⟨k, -, hk⟩ := hΘ q.2
      exact ⟨(k.symm (g' (Φ q.1)), q.2), Prod.ext (by simp [← hk]) rfl⟩
  have hN0 : ∀ z, N (z, 0) = i₀ z := fun z =>
    (congrArg (fun w => H (Φ.symm (g'.symm w), 0)) (hΘ0 z)).trans
      (by rw [g'.symm_apply_apply, hK0])
  have hN1 : ∀ z, N (z, 1) = i₁ z := fun z =>
    (congrArg (fun w => H (Φ.symm (g'.symm w), 1)) (hΘ1 z)).trans
      (by rw [hK1, g'.apply_symm_apply]; rfl)
  refine ⟨fun q => N (torusPoint q.1, projIcc 0 1 zero_le_one q.2), ?_⟩
  refine
    { slab_isEmbedding := isEmptyElim
      slab_mem_iff := isEmptyElim
      slab_disjoint := fun i => i.elim0
      slab_rim := isEmptyElim
      slab_loop := isEmptyElim
      continuousOn := (continuous_subtype_val.comp (N.continuous.comp
        ((torusPoint.continuous.comp continuous_fst).prodMk
          (continuous_projIcc.comp continuous_snd)))).continuousOn
      apply_eq_iff := fun x y r hr r' hr' => ?_
      apply_zero := fun x => ?_
      image_eq := ?_
      top_iff := fun x r hr => ?_
      apply_axis := fun s t => ?_ }
  · rw [Subtype.coe_inj, hN.1.eq_iff, Prod.ext_iff, projIcc_of_mem _ hr, projIcc_of_mem _ hr',
      Subtype.mk.injEq, hfib]
    exact and_comm
  · show (N (torusPoint x, projIcc 0 1 zero_le_one 0) : M) = φ x
    rw [projIcc_left, show (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 0 from rfl, hN0, hi₀]
  · rw [iUnion_of_empty, sdiff_empty]
    refine Subset.antisymm (by rintro _ ⟨q, -, rfl⟩; exact Subtype.prop _) fun w hw => ?_
    obtain ⟨⟨z, r⟩, hzr⟩ := hN.2 ⟨w, hw⟩
    obtain ⟨x, rfl⟩ := hq.surjective z
    exact ⟨(x, r), ⟨mem_univ _, r.2⟩, by
      show (N (torusPoint x, projIcc 0 1 zero_le_one r) : M) = w
      rw [projIcc_val, hzr]⟩
  · simp only [IsEmpty.exists_iff, or_false]
    rw [projIcc_of_mem _ hr]
    refine ⟨fun hS => ?_, fun hr1 => ?_⟩
    · have hz : N (torusPoint x, ⟨r, hr⟩) = N (A.symm ⟨_, hS⟩, 1) := by
        rw [hN1]
        exact Subtype.ext (congrArg Subtype.val (A.apply_symm_apply ⟨_, hS⟩)).symm
      exact congrArg (fun q => (q.2 : ℝ)) (hN.1 hz)
    · subst hr1
      rw [show (⟨1, hr⟩ : I) = 1 from rfl, hN1]
      exact hi₁S _
  · show (N (torusPoint (axisPoint s t), projIcc 0 1 zero_le_one 1) : M) = _
    rw [projIcc_right, show (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = 1 from rfl, hN1]
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    · rw [show torusPoint (axisPoint 0 t) = ((1 : Circle), Circle.exp (2 * π * t)) from
        Prod.ext (by simp [torusPoint, axisPoint]) (by simp [torusPoint, axisPoint])]
      exact congrArg Subtype.val (hA0 _)
    · rw [show torusPoint (axisPoint 1 t) = (Circle.exp (2 * π * t), (1 : Circle)) from
        Prod.ext (by simp [torusPoint, axisPoint]) (by simp [torusPoint, axisPoint])]
      exact congrArg Subtype.val (hA1 _)

end FloerTheory.BorderedUniqueness

end
