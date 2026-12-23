/-
The second homology of the four-manifold of a pointed triple is the group of its domains.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.JumpVectors
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.RelativeCocycle
import Canon.Lemmas.HeegaardFloer.TwoHandleTriple.Proofs.IntersectionPairing

/-!
# The second homology of the four-manifold of a pointed triple

A triply periodic domain `P` of a pointed Heegaard triple gives a class `H(P)` in the second
homology of the four-manifold of the triple: that of a chain of the surface with the boundary of
`P`, closed by chains of the three pieces in which the circles bound.  Every class is of this form,
for a domain that is unique off the circles, and the intersection number of two domains is that of
their classes.

## Main definitions

* `FloerAnalysis.TripleManifold.IsDomainClass h a b c z P x`: the class `x` is `H(P)`.
* `FloerAnalysis.domainGroup a b c z`: the group of the triply periodic domains.

## Main results

* `FloerAnalysis.exists_addEquiv_domainGroup`: the second homology is the group of the domains.
* `FloerAnalysis.hasIntersectionPairing_iff_intersectionForm`: the intersection form.
-/

open Set Topology Function AlgebraicTopology HeegaardFloer Bruschlinsky Module SingularCochain
open FloerTheory.AbsoluteGrading FloerTheory.CobordismDegree
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FloerAnalysis

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- The boundary of a triply periodic domain depends only on its values off the circles. -/
theorem HasPeriodicBoundary.eq_of_eqOn (hT : IsPointedTriple a b c z) {P P' : S → ℤ}
    {j j' : Fin 3 → Fin d → ℤ} (h : HasPeriodicBoundary a b c z P (j 0) (j 1) (j 2))
    (h' : HasPeriodicBoundary a b c z P' (j' 0) (j' 1) (j' 2))
    (he : EqOn P P' (offTriple a b c)) : j = j' := by
  have : Nonempty S := ⟨z⟩
  have hS := hasFreeSides_of_isPointedTriple hT
  funext i k
  fin_cases i
  · exact congrFun (h.first_eq hT h' he) k
  · exact (h.2.2.2.1 k).eq_of_eqOn (hS.1 k) (h'.2.2.2.1 k) he
  · exact (h.2.2.2.2 k).eq_of_eqOn (hS.2 k) (h'.2.2.2.2 k) he

namespace TripleManifold

variable {ι : Fin 3 → S → Manifold3.handlebody d} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] {h : Space ι ≃ₜ X}

/-- The second homology of the manifold. -/
abbrev H₂ (X : Type) [TopologicalSpace X] : Type :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of X)

/-- The homology class of a two-cycle. -/
abbrev twoClass (ζ : singularChain X 2) : H₂ X :=
  cycleClass ℤ (singularChainComplexB ℤ X) 2 ((singularChainLinearEquivFinsupp ℤ X 2).symm ζ)

/-- The class `x` of `H₂(X; ℤ)` is the class `H(P)` of the triply periodic domain `P`: that of a
two-cycle made of a chain of the surface with the boundary of `P` and of chains of the three pieces
in which the circles bound; the circles of each family lie over one point of the triangle. -/
def IsDomainClass (h : Space ι ≃ₜ X) (a b c : Fin d → Circle → S) (z : S) (P : S → ℤ) (x : H₂ X) :
    Prop :=
  ∃ (j : Fin 3 → Fin d → ℤ) (ζ : singularChain X 2),
    HasPeriodicBoundary a b c z P (j 0) (j 1) (j 2) ∧ IsDomainCycle h a b c (j 0) (j 1) (j 2) ζ ∧
      x = twoClass ζ

/-- **The intersection form of the four-manifold of a triple** is given by the boundaries of the
cycles in the circles of the second and of the third family. -/
theorem homologyIntersectionForm_eq [IsManifold (𝓡∂ 4) ∞ X] {hT : IsPointedTriple a b c z}
    {o : Manifold.Orientation (𝓡∂ 4) X} (hX : IsTripleManifold a b c o h)
    {Q : LinearMap.BilinForm ℤ (H₂ X)} (hQ : Manifold.IsHomologyIntersectionForm o Q)
    {ζ ζ' : singularChain X 2} {j j' : Fin 3 → Fin d → ℤ}
    (hζ : HasCircleBoundary h (circles hT) ζ j) (hζ' : HasCircleBoundary h (circles hT) ζ' j') :
    Q (twoClass ζ) (twoClass ζ') =
      ∑ i, ∑ k, j 1 i * j' 2 k * algebraicIntersection (b i) (c k) := by
  have : CompactSpace S := hT.1.compactSpace
  obtain ⟨F, hF, halt, hn, hfin, hdim⟩ := exists_intersectionForm_of_system ℚ hT.1 hT.2.1
  obtain ⟨⟨μ, hμ, hcap⟩, hval⟩ := hQ
  obtain ⟨α, hα⟩ := hcap (twoClass ζ)
  obtain ⟨β, hβ⟩ := hcap (twoClass ζ')
  rw [hval μ α β _ _ hμ hα hβ, hβ.eq_singularCocycleEval ⟨α.1, α.2.2⟩,
    show singularCocycleEval ℤ 2 ⟨α.1, α.2.2⟩ _ = _ from
      kronecker_mk_cycleClass_symm ⟨α.1, α.2.2⟩ ζ' hζ'.boundary_eq_zero]
  obtain ⟨w, hwα⟩ : ∃ w : relativeCocycles ℚ X ℚ ((𝓡∂ 4).boundary X) 2, w.1 = ratCochain α.1 :=
    ⟨⟨_, IsCobordismMap.ratCochain_mem_relativeCocycles α.2⟩, rfl⟩
  obtain ⟨A, B, hw, -⟩ := exists_hasRelation (hT := hT) hX hF halt hn hdim w
  obtain ⟨hp, hp'⟩ := hζ.isRelationPair
  obtain ⟨hq, hq'⟩ := hζ'.isRelationPair
  obtain ⟨φ, hφ⟩ := hq.exists_hasRelation hX hF halt
  have h1 := hw.2 ζ' j' hζ'
  have h2 := hφ.2 ζ j hζ
  have h3 := hφ.linearCombination_cochainCup hX hF halt hn hdim hw hμ
  rw [hwα, ← IsCobordismMap.linearCombination_eq_cochainCup_ratCochain hζ.boundary_eq_zero hα
    (mem_singularCocycles_iff.1 φ.2.2)] at h3
  rw [hwα, linearCombination_ratCochain] at h1
  have h4 : ∀ {A B A' B' : H1 S →ₗ[ℤ] ℚ}, IsRelationPair hT A B → IsRelationPair hT A' B' →
      F B (A' - B') = F B' A := fun h h' => by
    rw [map_sub, hF.systemSpan_isotropic hT.2.2.1 _ h.2.1 _ h'.2.1, sub_zero,
      h.apply_comm hF halt h']
  have h5 : F (familySum hT 1 (j 1)) (familySum hT 2 (j' 2)) =
      ((∑ i, ∑ k, j 1 i * j' 2 k * algebraicIntersection (b i) (c k) : ℤ) : ℚ) :=
    hF.sum_apply hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.2.2.1 _ _
  rw [← hq', h4 hw.1 hq, ← h3, h2, ← hp', h4 hq hp, hp.apply_comm hF halt hq, ← h4 hp hq, hq', h5]
    at h1
  exact_mod_cast h1

variable {P P' : S → ℤ} {x x' : H₂ X}

omit [T2Space X] in
/-- Every triply periodic domain has a class. -/
theorem exists_isDomainClass (hT : IsPointedTriple a b c z)
    (hι : ∀ i, IsHandlebodyOf (![a, b, c] i) (ι i)) (hP : IsTriplyPeriodicDomain a b c z P) :
    ∃ x, IsDomainClass h a b c z P x := by
  obtain ⟨ja, jb, jc, hP⟩ := hP
  obtain ⟨p, u, -, v, -, w, -, -, hζ⟩ := exists_isDomainCycle (h := h) hT hι hP
  exact ⟨_, ![ja, jb, jc], _, hP, hζ, rfl⟩

omit [ChartedSpace (EuclideanHalfSpace 4) X] in
/-- Two-cycles with one boundary in the circles have one class. -/
theorem twoClass_eq_iff (hT : IsPointedTriple a b c z)
    (hι : ∀ i, IsHandlebodyOf (![a, b, c] i) (ι i)) {ζ ζ' : singularChain X 2}
    {j j' : Fin 3 → Fin d → ℤ} (hζ : HasCircleBoundary h (circles hT) ζ j)
    (hζ' : HasCircleBoundary h (circles hT) ζ' j') : twoClass ζ = twoClass ζ' ↔ j = j' := by
  have : CompactSpace S := hT.1.compactSpace
  have : Nonempty S := ⟨z⟩
  have h1 := hζ.combination 1 (-1) hζ'
  rw [one_smul, one_smul, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h1
  refine (cycleClass_symm_eq_iff ζ ζ' hζ.boundary_eq_zero hζ'.boundary_eq_zero).trans
    ⟨fun ⟨w, hw⟩ => ?_, fun hj => ?_⟩
  · have h2 : HasCircleBoundary h (circles hT) (ζ - ζ') 0 :=
      ⟨0, 0, w, by simp, by simp, by simp, by simp [hw]⟩
    exact sub_eq_zero.1 (h1.unique hT hι h2)
  · rw [hj, sub_self] at h1
    exact h1.exists_boundary_eq fun i => (hι i).isEmbedding

/-- **Two triply periodic domains have one class** if and only if they agree off the circles. -/
theorem IsDomainClass.eq_iff (hT : IsPointedTriple a b c z)
    (hι : ∀ i, IsHandlebodyOf (![a, b, c] i) (ι i)) (hx : IsDomainClass h a b c z P x)
    (hx' : IsDomainClass h a b c z P' x') : x = x' ↔ EqOn P P' (offTriple a b c) := by
  obtain ⟨j, ζ, hP, hζ, rfl⟩ := hx
  obtain ⟨j', ζ', hP', hζ', rfl⟩ := hx'
  rw [twoClass_eq_iff hT hι (hζ.hasCircleBoundary_circles hT hι)
    (hζ'.hasCircleBoundary_circles hT hι)]
  refine ⟨fun hj p hp => ?_, hP.eq_of_eqOn hT hP'⟩
  subst hj
  have h1 := hP.combination 1 (-1) hP'
  simp only [one_smul, neg_one_smul, add_neg_cancel] at h1
  exact add_neg_eq_zero.1 (hT.eq_zero_of_boundary_zero h1 p hp)

/-- **Every class is that of a triply periodic domain.** -/
theorem exists_isTriplyPeriodicDomain (hT : IsPointedTriple a b c z)
    (hι : ∀ i, IsHandlebodyOf (![a, b, c] i) (ι i)) (x : H₂ X) :
    ∃ P, IsTriplyPeriodicDomain a b c z P ∧ IsDomainClass h a b c z P x := by
  obtain ⟨ζ, rfl⟩ := intCycleClass_surjective (X := X) (k := 2) x
  obtain ⟨j, hj⟩ := exists_hasCircleBoundary (h := h) hT hι
    (singularChainBoundary_eq_zero_of_mem_relativeCycles_empty ζ)
  obtain ⟨P, hP⟩ := hj.exists_hasPeriodicBoundary hT
  obtain ⟨p, u, -, v, -, w, -, -, hζ⟩ := exists_isDomainCycle (h := h) hT hι hP
  exact ⟨P, ⟨_, _, _, hP⟩, j, _, hP, hζ, (twoClass_eq_iff hT hι hj
    (hζ.hasCircleBoundary_circles hT hι)).2 rfl⟩

omit [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X] in
/-- The class is additive in the two-cycle. -/
theorem twoClass_add {ζ ζ' : singularChain X 2} (hζ : singularChainBoundary X 2 ζ = 0)
    (hζ' : singularChainBoundary X 2 ζ' = 0) : twoClass (ζ + ζ') = twoClass ζ + twoClass ζ' := by
  have h1 := map_add (intCycleClass X 2) ⟨ζ, mem_relativeCycles_empty hζ⟩
    ⟨ζ', mem_relativeCycles_empty hζ'⟩
  rw [intCycleClass_apply, intCycleClass_apply, intCycleClass_apply] at h1
  exact h1

/-- The class is additive in the domain. -/
theorem IsDomainClass.add (hT : IsPointedTriple a b c z)
    (hι : ∀ i, IsHandlebodyOf (![a, b, c] i) (ι i)) (hx : IsDomainClass h a b c z P x)
    (hx' : IsDomainClass h a b c z P' x') : IsDomainClass h a b c z (P + P') (x + x') := by
  obtain ⟨j, ζ, hP, hζ, rfl⟩ := hx
  obtain ⟨j', ζ', hP', hζ', rfl⟩ := hx'
  have h1 := hP.combination 1 1 hP'
  simp only [one_smul] at h1
  obtain ⟨p, u, -, v, -, w, -, -, hζ''⟩ := exists_isDomainCycle (h := h) hT hι h1
  have h2 := hζ.hasCircleBoundary_circles hT hι
  have h3 := hζ'.hasCircleBoundary_circles hT hι
  have h4 := h2.combination 1 1 h3
  simp only [one_smul] at h4
  exact ⟨j + j', _, h1, hζ'', (twoClass_add h2.boundary_eq_zero h3.boundary_eq_zero).symm.trans
    ((twoClass_eq_iff hT hι h4 (IsDomainCycle.hasCircleBoundary_circles (j := j + j') hT hι
      hζ'')).2 rfl)⟩

end TripleManifold

open TripleManifold

/-- The triply periodic domains, as functions of the points off the circles. -/
def domainGroup (a b c : Fin d → Circle → S) (z : S) : AddSubgroup (offTriple a b c → ℤ) where
  carrier := {f | ∃ P, IsTriplyPeriodicDomain a b c z P ∧ ∀ p, f p = P p}
  add_mem' := by
    rintro f f' ⟨P, ⟨ja, jb, jc, hP⟩, hf⟩ ⟨P', ⟨ja', jb', jc', hP'⟩, hf'⟩
    exact ⟨_, ⟨_, _, _, hP.combination 1 1 hP'⟩, fun p => by simp [hf, hf']⟩
  zero_mem' := ⟨0, ⟨0, 0, 0, by simp, rfl, fun i s _ => by simp, fun i s _ => by simp,
    fun i s _ => by simp⟩, fun _ => rfl⟩
  neg_mem' := by
    rintro f ⟨P, ⟨ja, jb, jc, hP⟩, hf⟩
    exact ⟨_, ⟨_, _, _, hP.combination (-1) 0 hP⟩, fun p => by simp [hf]⟩

variable {ι : Fin 3 → S → Manifold3.handlebody d} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  {o : Manifold.Orientation (𝓡∂ 4) X} {h : Space ι ≃ₜ X}

/-- **The second homology of the four-manifold of a pointed triple is the group of its triply
periodic domains**, considered off the circles. -/
theorem exists_addEquiv_domainGroup (hT : IsPointedTriple a b c z)
    (hX : IsTripleManifold a b c o h) : ∃ e : H₂ X ≃+ domainGroup a b c z, ∀ P x,
      IsDomainClass h a b c z P x ↔ IsTriplyPeriodicDomain a b c z P ∧ ∀ p, (e x).1 p = P p := by
  have hι := hX.isHandlebodyOf
  choose P hP hPx using exists_isTriplyPeriodicDomain (h := h) hT hι
  let e : H₂ X →+ domainGroup a b c z := AddMonoidHom.mk' (fun x => ⟨fun p => P x p, P x, hP x,
    fun _ => rfl⟩) fun x x' => Subtype.ext (funext fun p =>
      ((hPx (x + x')).eq_iff hT hι ((hPx x).add hT hι (hPx x'))).1 rfl p.2)
  have hb : Bijective e := by
    refine ⟨fun x x' hx => ((hPx x).eq_iff hT hι (hPx x')).2 fun p hp => ?_,
      fun ⟨f, R, hR, hf⟩ => ?_⟩
    · exact congrFun (congrArg Subtype.val hx) ⟨p, hp⟩
    · obtain ⟨x, hx⟩ := exists_isDomainClass (h := h) hT hι hR
      exact ⟨x, Subtype.ext (funext fun p =>
        (((hPx x).eq_iff hT hι hx).1 rfl p.2).trans (hf p).symm)⟩
  refine ⟨AddEquiv.ofBijective e hb, fun R x => ⟨fun hx => ⟨?_, fun p => ?_⟩, fun ⟨hR, hx⟩ => ?_⟩⟩
  · obtain ⟨j, ζ, hR, -⟩ := hx
    exact ⟨_, _, _, hR⟩
  · exact ((hPx x).eq_iff hT hι hx).1 rfl p.2
  · obtain ⟨x', hx'⟩ := exists_isDomainClass (h := h) hT hι hR
    rwa [((hPx x).eq_iff hT hι hx').2 fun p hp => hx ⟨p, hp⟩]

/-- **The intersection numbers of triply periodic domains** are those of their classes in the
four-manifold of the triple. -/
theorem hasIntersectionPairing_iff_intersectionForm (hT : IsPointedTriple a b c z)
    (hX : IsTripleManifold a b c o h) {Q : LinearMap.BilinForm ℤ (H₂ X)}
    (hQ : Manifold.IsHomologyIntersectionForm o Q) {P P' : S → ℤ} {x x' : H₂ X}
    (hx : IsDomainClass h a b c z P x) (hx' : IsDomainClass h a b c z P' x') {q : ℤ} :
    HasIntersectionPairing a b c z P P' q ↔ q = Q x x' := by
  have : Nonempty S := ⟨z⟩
  obtain ⟨j, ζ, hP, hζ, rfl⟩ := hx
  obtain ⟨j', ζ', hP', hζ', rfl⟩ := hx'
  have h1 : HasIntersectionPairing a b c z P P' (Q (twoClass ζ) (twoClass ζ')) :=
    ⟨_, _, _, _, _, _, hP, hP', homologyIntersectionForm_eq hX hQ
      (hζ.hasCircleBoundary_circles hT hX.isHandlebodyOf)
      (hζ'.hasCircleBoundary_circles hT hX.isHandlebodyOf)⟩
  exact ⟨fun h => h.unique (hasFreeSides_of_isPointedTriple hT) h1, fun h => h ▸ h1⟩

end FloerAnalysis
