/-
The law of triangles when the periodic domains of the triple come from its pairs.
-/
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.MoveDegree
import Canon.Lemmas.FurtherProofs.GradingAgreement.Proofs.SystemChain

/-!
# Triples whose periodic domains come from pairs

Let every relation among the classes of the circles of a pointed triple be rationally a sum of
relations between the classes of two of the three systems.  Then the second homology of the
four-manifold of the triple comes from its boundary, so that the intersection form is zero and, at
vertices with torsion, so is the first Chern class.  The law of triangles for the absolute grading
then has no four-dimensional terms.  This is so for handleslides, where two systems have one span,
and for cobordisms of one- and two-handles between rational homology spheres.

## Main definitions

* `FurtherProofs.InvolutiveCobordism.HasPairRelations A B C`: the condition on three subspaces.

## Main results

* `FurtherProofs.InvolutiveCobordism.sum_intersection_eq_zero`: the intersection form.
* `FurtherProofs.InvolutiveCobordism.hasTriangleChernPairing_zero`: the first Chern class.
* `FurtherProofs.InvolutiveCobordism.modelDegree_triangle_of_pairRelations`: the law of
  triangles.
-/

open Set HeegaardFloer FloerAnalysis Bruschlinsky
open FloerTheory.AbsoluteGrading FloerTheory.NegativeDefinite
open FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
  FurtherProofs.DInvariant.FloerTheory.GradingAgreement FurtherProofs.GradingAgreement
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InvolutiveCobordism

section Algebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {A B C : Submodule K V}

/-- Every relation among elements of the three subspaces is a sum of relations between two. -/
def HasPairRelations (A B C : Submodule K V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x + y ∈ C → ∃ e ∈ A ⊓ B, x + e ∈ C

/-- It is enough that the middle subspace is the sum of its intersections with the others. -/
theorem HasPairRelations.of_middle (h : B ≤ A ⊓ B ⊔ B ⊓ C) : HasPairRelations A B C := by
  intro x hx y hy hxy
  obtain ⟨e, he, e', he', rfl⟩ := Submodule.mem_sup.1 (h hy)
  exact ⟨e, he, by simpa [← add_assoc] using C.sub_mem hxy he'.2⟩

/-- It is enough that the last subspace is the sum of its intersections with the others. -/
theorem HasPairRelations.of_last (h : C ≤ A ⊓ C ⊔ B ⊓ C) : HasPairRelations A B C := by
  intro x hx y hy hxy
  obtain ⟨d, hd, e, he, hde⟩ := Submodule.mem_sup.1 (h hxy)
  refine ⟨d - x, ⟨A.sub_mem hd.1 hx, ?_⟩, by simpa using hd.2⟩
  have : d - x = y - e := by rw [sub_eq_sub_iff_add_eq_add, hde, add_comm]
  exact this ▸ B.sub_mem hy he.1

end Algebra

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- The classes of an attaching system are independent. -/
theorem linearIndependent_circleClass [CompactSpace S] (hS : Surface.IsOfType S d 0 0)
    {g : Fin d → Circle → S} (hg : IsAttachingFamily g z) :
    LinearIndependent ℚ fun i => circleClass ℚ (circleMap (hg.1 i)) := by
  classical
  obtain ⟨δ, hδ, hd⟩ := exists_dual_system hS hg
  obtain ⟨v, hv, -⟩ := hd.exists_dual_classes hg hδ
  rw [Fintype.linearIndependent_iff]
  intro r hr i
  have := LinearMap.congr_fun hr (v i)
  simpa [LinearMap.sum_apply, hv, apply_ite (Int.cast : ℤ → ℚ)] using this

/-- The class of an integral combination of the circles of a system determines it. -/
theorem eq_of_sum_circleClass_eq [CompactSpace S] (hS : Surface.IsOfType S d 0 0)
    {g : Fin d → Circle → S} (hg : IsAttachingFamily g z) {j k : Fin d → ℤ}
    (h : ∑ i, (j i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) =
      ∑ i, (k i : ℚ) • circleClass ℚ (circleMap (hg.1 i))) : j = k := by
  refine funext fun i => ?_
  have := Fintype.linearIndependent_iff.1 (linearIndependent_circleClass hS hg)
    (fun i => (j i : ℚ) - k i) (by simp [sub_smul, Finset.sum_sub_distrib, h]) i
  exact_mod_cast sub_eq_zero.1 this

/-- Integral combinations of the circles of a system lie in its span. -/
theorem sum_mem_systemSpan {g : Fin d → Circle → S} (hg : IsAttachingFamily g z) (j : Fin d → ℤ) :
    ∑ i, (j i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) ∈ systemSpan ℚ hg :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **The intersection form is zero** when the relations come from pairs. -/
theorem sum_intersection_eq_zero (hT : IsPointedTriple a b c z)
    (hrel : HasPairRelations (systemSpan ℚ hT.2.1) (systemSpan ℚ hT.2.2.1)
      (systemSpan ℚ hT.2.2.2.1)) {P P' : S → ℤ} {ja jb jc ja' jb' jc' : Fin d → ℤ}
    (hP : HasPeriodicBoundary a b c z P ja jb jc)
    (hP' : HasPeriodicBoundary a b c z P' ja' jb' jc') :
    ∑ i, ∑ j, jb i * jc' j * algebraicIntersection (b i) (c j) = 0 := by
  have := hT.1.compactSpace
  obtain ⟨δ, hδ, hd⟩ := exists_dual_system hT.1 hT.2.1
  obtain ⟨Q, hQ, -⟩ := exists_intersectionForm ℚ hT.1 hd hT.2.1 hδ
  have h := sum_circleClass_periodicBoundary hT hP
  have h' := sum_circleClass_periodicBoundary hT hP'
  have key := hQ.sum_apply hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.2.2.1 jb jc'
  set A := ∑ i, (ja i : ℚ) • circleClass ℚ (circleMap (hT.2.1.1 i))
  set B := ∑ i, (jb i : ℚ) • circleClass ℚ (circleMap (hT.2.2.1.1 i))
  set C := ∑ i, (jc i : ℚ) • circleClass ℚ (circleMap (hT.2.2.2.1.1 i))
  set A' := ∑ i, (ja' i : ℚ) • circleClass ℚ (circleMap (hT.2.1.1 i))
  set B' := ∑ i, (jb' i : ℚ) • circleClass ℚ (circleMap (hT.2.2.1.1 i))
  set C' := ∑ i, (jc' i : ℚ) • circleClass ℚ (circleMap (hT.2.2.2.1.1 i))
  have hC : C ∈ systemSpan ℚ hT.2.2.2.1 := sum_mem_systemSpan _ _
  have hC' : C' ∈ systemSpan ℚ hT.2.2.2.1 := sum_mem_systemSpan _ _
  have hAB : A + B = -C := eq_neg_of_add_eq_zero_left h
  obtain ⟨e, he, hAe⟩ := hrel A (sum_mem_systemSpan _ _) B (sum_mem_systemSpan _ _)
    (hAB ▸ Submodule.neg_mem _ hC)
  have hBe : B - e ∈ systemSpan ℚ hT.2.2.2.1 := by
    have : B - e = -C - (A + e) := by rw [← hAB]; abel
    exact this ▸ Submodule.sub_mem _ (Submodule.neg_mem _ hC) hAe
  have e₁ : Q (B - e) C' = 0 := hQ.systemSpan_isotropic _ _ hBe _ hC'
  have e₂ : Q e A' = 0 := hQ.systemSpan_isotropic _ _ he.1 _ (sum_mem_systemSpan _ _)
  have e₃ : Q e B' = 0 := hQ.systemSpan_isotropic _ _ he.2 _ (sum_mem_systemSpan _ _)
  have e₄ : Q e (A' + B' + C') = 0 := by rw [h', map_zero]
  rw [map_add, map_add, e₂, e₃, zero_add, zero_add] at e₄
  rw [map_sub, LinearMap.sub_apply, e₄, sub_zero] at e₁
  exact_mod_cast key.symm.trans e₁

variable [Nonempty S] {x θ y : SymmetricProductSpace S d}

/-- **A periodic domain without boundary on the last family has Chern value zero** when the discs
at the first vertex have index twice their multiplicity at the basepoint. -/
theorem hasTriangleChernPairing_zero_of_no_last_jump (hT : IsPointedTriple a b c z)
    (hd : 0 < d) (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (h0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y)
    {P : S → ℤ} {ja jb : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb 0) :
    HasTriangleChernPairing z ψ P 0 := by
  have := hT.1.compactSpace
  have hA := hT.2.1.isCurveFamily
  have hB := hT.2.2.1.isCurveFamily
  have hC := hT.2.2.2.1.isCurveFamily
  have hzT : z ∈ offTriple a b c := fun h =>
    h.elim (fun h => h.elim hT.2.1.2.2.2 hT.2.2.1.2.2.2) hT.2.2.2.1.2.2.2
  obtain ⟨hza, hzb, hzc⟩ := notMem_of_mem_offTriple hzT
  obtain ⟨-, μ, n, hμ, hn, -⟩ := (hasQuadraticIndex_of_pos hd hT).exists_index ψ
  have key : ∀ {Q : S → ℤ} {ka kb : Fin d → ℤ}, HasPeriodicBoundary a b c z Q ka kb 0 →
      ∃ ψ', IsTranslatedBy ψ ψ' Q ∧ HasShiftedIndex z ψ' (μ - 2 * n) := by
    intro Q ka kb hQ
    obtain ⟨φ, f, k, hφ, hf⟩ := exists_isDomain_of_no_third_jump hT hd hx hQ
    have hm : ∀ p ∈ offTriple a b c, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a)
        (range ∘ b) p φ (Q p + k) := fun p hp => by
      have h := (hφ p (fun h => hp (Or.inl h)) _).2 rfl
      rwa [hf p hp] at h
    obtain ⟨ν, hν, -⟩ :=
      DiagramClasses.existsUnique_hasClassMaslovIndex hA hB hT.2.2.2.2.1.crosses φ
    have h2 := h0 φ ν _ hν (hm z hzT)
    refine ⟨spliceFirst φ ψ, ⟨k, fun p hp => ?_⟩, ν + μ, (Q z + k) + n,
      Polygon.isTriangleIndex_spliceFirst hA hB hC hT.2.2.2.2.1.crosses
        hT.2.2.2.2.2.2.1.crosses hT.2.2.2.2.2.1.crosses hν hμ,
      isTriangleMultiplicity_spliceFirst hza hzb hzc (hm z hzT) hn, by rw [h2]; ring⟩
    obtain ⟨hpa, hpb, hpc⟩ := notMem_of_mem_offTriple hp
    obtain ⟨l, hl⟩ := exists_isTriangleMultiplicity hpa hpb hpc ψ
    refine ⟨l, hl, ?_⟩
    have := isTriangleMultiplicity_spliceFirst hpa hpb hpc (hm p hp) hl
    rwa [show Q p + k + l = l + Q p + k by ring] at this
  obtain ⟨ψ₁, t₁, f₁⟩ := key hP
  obtain ⟨ψ₂, t₂, f₂⟩ := key (show HasPeriodicBoundary a b c z (-P) (-ja) (-jb) 0 by
    simpa using hP.combination (-1) 0 hP)
  exact ⟨ψ₁, ψ₂, _, _, t₁, t₂, f₁, f₂, by ring⟩

/-- **A periodic domain without boundary on the first family has Chern value zero** when the discs
at the second vertex have index twice their multiplicity at the basepoint. -/
theorem hasTriangleChernPairing_zero_of_no_first_jump (hT : IsPointedTriple a b c z)
    (hd : 0 < d) (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (h0 : ∀ (γ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ) (μ n : ℤ),
      IsMaslovIndex (range ∘ b) (range ∘ c) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ b) (range ∘ c) z γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y)
    {P : S → ℤ} {jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P 0 jb jc) :
    HasTriangleChernPairing z ψ P 0 := by
  have := hT.1.compactSpace
  have hA := hT.2.1.isCurveFamily
  have hB := hT.2.2.1.isCurveFamily
  have hC := hT.2.2.2.1.isCurveFamily
  have hzT : z ∈ offTriple a b c := fun h =>
    h.elim (fun h => h.elim hT.2.1.2.2.2 hT.2.2.1.2.2.2) hT.2.2.2.1.2.2.2
  obtain ⟨hza, hzb, hzc⟩ := notMem_of_mem_offTriple hzT
  have hT' : IsPointedTriple b c a z := by
    obtain ⟨hS, ha, hb, hc, hab, hac, hbc, ht⟩ := hT
    exact ⟨hS, hb, hc, ha, hbc, isTransversePair_comm hab, isTransversePair_comm hac,
      by rwa [inter_comm, ← inter_assoc]⟩
  have hoff : offTriple b c a = offTriple a b c := by
    simp only [offTriple, union_comm _ (Manifold3.circleSet a), union_assoc]
  obtain ⟨-, μ, n, hμ, hn, -⟩ := (hasQuadraticIndex_of_pos hd hT).exists_index ψ
  have key : ∀ {Q : S → ℤ} {kb kc : Fin d → ℤ}, HasPeriodicBoundary a b c z Q 0 kb kc →
      ∃ ψ', IsTranslatedBy ψ ψ' Q ∧ HasShiftedIndex z ψ' (μ - 2 * n) := by
    intro Q kb kc hQ
    obtain ⟨φ, f, k, hφ, hf⟩ := exists_isDomain_of_no_third_jump hT' hd hθ
      (hasPeriodicBoundary_comm₂₃ (hasPeriodicBoundary_comm₁₂ hQ))
    have hm : ∀ p ∈ offTriple a b c, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ b)
        (range ∘ c) p φ (Q p + k) := fun p hp => by
      have h := (hφ p (fun h => hp (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)) _).2 rfl
      rwa [hf p (hoff ▸ hp)] at h
    obtain ⟨ν, hν, -⟩ :=
      DiagramClasses.existsUnique_hasClassMaslovIndex hB hC hT.2.2.2.2.2.2.1.crosses φ
    have h2 := h0 φ ν _ hν (hm z hzT)
    refine ⟨spliceSecond φ ψ, ⟨k, fun p hp => ?_⟩, ν + μ, (Q z + k) + n,
      Polygon.isTriangleIndex_spliceSecond hA hB hC hT.2.2.2.2.1.crosses
        hT.2.2.2.2.2.2.1.crosses hT.2.2.2.2.2.1.crosses hν hμ,
      isTriangleMultiplicity_spliceSecond hza hzb hzc (hm z hzT) hn, by rw [h2]; ring⟩
    obtain ⟨hpa, hpb, hpc⟩ := notMem_of_mem_offTriple hp
    obtain ⟨l, hl⟩ := exists_isTriangleMultiplicity hpa hpb hpc ψ
    refine ⟨l, hl, ?_⟩
    have := isTriangleMultiplicity_spliceSecond hpa hpb hpc (hm p hp) hl
    rwa [show Q p + k + l = l + Q p + k by ring] at this
  obtain ⟨ψ₁, t₁, f₁⟩ := key hP
  obtain ⟨ψ₂, t₂, f₂⟩ := key (show HasPeriodicBoundary a b c z (-P) 0 (-jb) (-jc) by
    simpa using hP.combination (-1) 0 hP)
  exact ⟨ψ₁, ψ₂, _, _, t₁, t₂, f₁, f₂, by ring⟩

/-- **The first Chern class is zero** when the relations come from pairs and the discs at the
three vertices have index twice their multiplicity at the basepoint. -/
theorem hasTriangleChernPairing_zero (hT : IsPointedTriple a b c z) (hd : 0 < d)
    (hrel : HasPairRelations (systemSpan ℚ hT.2.1) (systemSpan ℚ hT.2.2.1)
      (systemSpan ℚ hT.2.2.2.1))
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (hx0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z γ n → μ = 2 * n)
    (hθ0 : ∀ (γ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ) (μ n : ℤ),
      IsMaslovIndex (range ∘ b) (range ∘ c) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ b) (range ∘ c) z γ n → μ = 2 * n)
    (hy0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) y y) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ c) z γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y)
    {P : S → ℤ} (hP : IsTriplyPeriodicDomain a b c z P) : HasTriangleChernPairing z ψ P 0 := by
  have := hT.1.compactSpace
  obtain ⟨ja, jb, jc, hb⟩ := id hP
  have hQ : HasQuadraticIndex a b c z x θ y := hasQuadraticIndex_of_pos hd hT
  obtain ⟨L, hadd, hcongr, hL⟩ := hQ.exists_pairing ψ
  refine (hL P hP 0).2 (Eq.symm ?_)
  let V : AddSubgroup (S → ℤ) :=
    { carrier := {T | IsTriplyPeriodicDomain a b c z T}
      add_mem' := fun h h' => h.add h'
      zero_mem' := by simpa using hP.combination 0 0 hP
      neg_mem' := fun h => h.neg }
  let Λ : V →+ ℤ := AddMonoidHom.mk' (fun T => L T) fun T T' => hadd _ _ T.2 T'.2
  have h := sum_circleClass_periodicBoundary hT hb
  set A := ∑ i, (ja i : ℚ) • circleClass ℚ (circleMap (hT.2.1.1 i)) with hAdef
  set B := ∑ i, (jb i : ℚ) • circleClass ℚ (circleMap (hT.2.2.1.1 i)) with hBdef
  set C := ∑ i, (jc i : ℚ) • circleClass ℚ (circleMap (hT.2.2.2.1.1 i)) with hCdef
  have hC : C ∈ systemSpan ℚ hT.2.2.2.1 := sum_mem_systemSpan _ _
  have hAB : A + B = -C := eq_neg_of_add_eq_zero_left h
  obtain ⟨e, he, hAe⟩ := hrel A (sum_mem_systemSpan _ _) B (sum_mem_systemSpan _ _)
    (hAB ▸ Submodule.neg_mem _ hC)
  have hBe : B - e ∈ systemSpan ℚ hT.2.2.2.1 := by
    have : B - e = -C - (A + e) := by rw [← hAB]; abel
    exact this ▸ Submodule.sub_mem _ (Submodule.neg_mem _ hC) hAe
  -- the three pairs
  obtain ⟨m₁, a₁, b₁, c₁, P₁, hm₁, ea₁, eb₁, ec₁, hP₁, -⟩ :=
    exists_periodicBoundary_of_sum_eq_zero hT hd ψ (A := A + e) (B := 0) (C := -(A + e))
      (Submodule.add_mem _ (sum_mem_systemSpan _ _) he.1) (zero_mem _) (Submodule.neg_mem _ hAe)
      (by abel)
  obtain ⟨m₂, a₂, b₂, c₂, P₂, hm₂, ea₂, eb₂, ec₂, hP₂, -⟩ :=
    exists_periodicBoundary_of_sum_eq_zero hT hd ψ (A := -e) (B := e) (C := 0)
      (Submodule.neg_mem _ he.1) he.2 (zero_mem _) (by abel)
  obtain ⟨m₃, a₃, b₃, c₃, P₃, hm₃, ea₃, eb₃, ec₃, hP₃, -⟩ :=
    exists_periodicBoundary_of_sum_eq_zero hT hd ψ (A := 0) (B := B - e) (C := -(B - e))
      (zero_mem _) (Submodule.sub_mem _ (sum_mem_systemSpan _ _) he.2) (Submodule.neg_mem _ hBe)
      (by abel)
  have hzero : ∀ {g : Fin d → Circle → S} (hg : IsAttachingFamily g z) {m : ℤ} {j : Fin d → ℤ},
      (m : ℚ) • (0 : H1 S →ₗ[ℤ] ℚ) = ∑ i, (j i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) →
        j = 0 := fun hg m j hj => eq_of_sum_circleClass_eq hT.1 hg (by simpa using hj.symm)
  obtain rfl := hzero hT.2.2.1 eb₁
  obtain rfl := hzero hT.2.2.2.1 ec₂
  obtain rfl := hzero hT.2.1 ea₃
  have l₁ : L P₁ = 0 := ((hL P₁ ⟨_, _, _, hP₁⟩ 0).1
    (hasTriangleChernPairing_zero_of_no_middle_jump hT hd hy hy0 ψ hP₁)).symm
  have l₂ : L P₂ = 0 := ((hL P₂ ⟨_, _, _, hP₂⟩ 0).1
    (hasTriangleChernPairing_zero_of_no_last_jump hT hd hx hx0 ψ hP₂)).symm
  have l₃ : L P₃ = 0 := ((hL P₃ ⟨_, _, _, hP₃⟩ 0).1
    (hasTriangleChernPairing_zero_of_no_first_jump hT hd hθ hθ0 ψ hP₃)).symm
  -- a multiple of the domain is their sum
  set M := m₁ * m₂ * m₃ with hM
  have hR := (hP₁.combination (m₂ * m₃) (m₁ * m₃) hP₂).combination 1 (m₁ * m₂) hP₃
  have hsmul : ∀ {g : Fin d → Circle → S} (hg : IsAttachingFamily g z) (m : ℤ) (j : Fin d → ℤ),
      ∑ i, ((m • j) i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) =
        (m : ℚ) • ∑ i, (j i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) := fun hg m j => by
    simp [Finset.smul_sum, smul_smul]
  have hadd' : ∀ {g : Fin d → Circle → S} (hg : IsAttachingFamily g z) (j k : Fin d → ℤ),
      ∑ i, ((j + k) i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) =
        ∑ i, (j i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) +
          ∑ i, (k i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) := fun hg j k => by
    simp [add_smul, Finset.sum_add_distrib]
  have hj : ∀ {g : Fin d → Circle → S} (hg : IsAttachingFamily g z) {j j₁ j₂ j₃ : Fin d → ℤ}
      {E E₁ E₂ E₃ : H1 S →ₗ[ℤ] ℚ}, ∑ i, (j i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) = E →
      (m₁ : ℚ) • E₁ = ∑ i, (j₁ i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) →
      (m₂ : ℚ) • E₂ = ∑ i, (j₂ i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) →
      (m₃ : ℚ) • E₃ = ∑ i, (j₃ i : ℚ) • circleClass ℚ (circleMap (hg.1 i)) → E = E₁ + E₂ + E₃ →
      M • j + (-1 : ℤ) • ((1 : ℤ) • ((m₂ * m₃) • j₁ + (m₁ * m₃) • j₂) + (m₁ * m₂) • j₃) = 0 := by
    intro g hg j j₁ j₂ j₃ E E₁ E₂ E₃ h h₁ h₂ h₃ hE
    refine eq_of_sum_circleClass_eq hT.1 hg ?_
    simp only [hadd' hg, hsmul hg, h, ← h₁, ← h₂, ← h₃, hE, hM, Pi.zero_apply, Int.cast_zero,
      zero_smul, Finset.sum_const_zero]
    push_cast
    module
  have hD := hb.combination M (-1) hR
  rw [hj hT.2.1 hAdef.symm ea₁ ea₂ ea₃ (by abel), hj hT.2.2.1 hBdef.symm eb₁ eb₂ eb₃ (by abel),
    hj hT.2.2.2.1 hCdef.symm ec₁ ec₂ ec₃ (by rw [← neg_eq_iff_eq_neg.2 hAB]; abel)] at hD
  have hoff := hT.eq_zero_of_boundary_zero hD
  set Q : V := ⟨P, hP⟩
  set Q₁ : V := ⟨P₁, _, _, _, hP₁⟩
  set Q₂ : V := ⟨P₂, _, _, _, hP₂⟩
  set Q₃ : V := ⟨P₃, _, _, _, hP₃⟩
  have hΛ : Λ (M • Q) = Λ ((m₂ * m₃) • Q₁ + (m₁ * m₃) • Q₂ + (m₁ * m₂) • Q₃) :=
    hcongr _ _ (M • Q).2 ((m₂ * m₃) • Q₁ + (m₁ * m₃) • Q₂ + (m₁ * m₂) • Q₃).2 fun p hp => by
      have := hoff p hp
      simp [Q, Q₁, Q₂, Q₃] at this ⊢
      linarith
  simp only [map_add, map_zsmul] at hΛ
  rw [show Λ Q₁ = 0 from l₁, show Λ Q₂ = 0 from l₂, show Λ Q₃ = 0 from l₃] at hΛ
  have h₀ : M * Λ Q = 0 := by simpa using hΛ
  exact (mul_eq_zero.1 h₀).resolve_left (mul_ne_zero (mul_ne_zero hm₁ hm₂) hm₃)

/-- **The numbers of a triple with relations from pairs**: the square of the first Chern class and
the signature are zero. -/
theorem chernSquare_and_signature_zero (hT : IsPointedTriple a b c z) (hd : 0 < d)
    (hrel : HasPairRelations (systemSpan ℚ hT.2.1) (systemSpan ℚ hT.2.2.1)
      (systemSpan ℚ hT.2.2.2.1))
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (hx0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z γ n → μ = 2 * n)
    (hθ0 : ∀ (γ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ) (μ n : ℤ),
      IsMaslovIndex (range ∘ b) (range ∘ c) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ b) (range ∘ c) z γ n → μ = 2 * n)
    (hy0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) y y) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ c) z γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y) :
    HasTriangleChernSquare z ψ 0 ∧ IsTripleSignature a b c z 0 := by
  have h0 := fun P P' ja jb jc ja' jb' jc' (hP : HasPeriodicBoundary a b c z P ja jb jc)
    (hP' : HasPeriodicBoundary a b c z P' ja' jb' jc') => sum_intersection_eq_zero hT hrel hP hP'
  have hzero : HasPeriodicBoundary a b c z 0 0 0 0 :=
    ⟨fun _ _ _ _ => rfl, rfl, fun _ _ _ => .of_forall fun _ => sub_self _,
      fun _ _ _ => .of_forall fun _ => sub_self _, fun _ _ _ => .of_forall fun _ => sub_self _⟩
  refine ⟨⟨0, 1, 0, one_pos, ⟨_, _, _, _, _, _, hzero, hzero, by simp⟩, fun P hP =>
    ⟨0, hasTriangleChernPairing_zero hT hd hrel hx hθ hy hx0 hθ0 hy0 ψ hP, ?_⟩, by simp⟩,
    isTripleSignature_zero_of_pairing hT h0⟩
  obtain ⟨ja, jb, jc, hP⟩ := hP
  exact ⟨_, _, _, _, _, _, hzero, hP, by simp⟩

variable {Ms : GradingModels}

/-- **The law of triangles without four-dimensional terms**: at vertices with torsion of a triple
whose relations come from pairs. -/
theorem modelDegree_triangle_of_pairRelations (h : IsGradingFamily Ms) (D : PointedDiagram)
    (hk : D.k = 1) {a b c : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
    (hb : IsDiagramFamily D b) (hc : IsDiagramFamily D c) (hab : CurveFamily.Crosses a b)
    (hbc : CurveFamily.Crosses b c) (hac : CurveFamily.Crosses a c) (m : Fin D.k)
    (hT : IsPointedTriple a b c (D.w m))
    (hrel : HasPairRelations (systemSpan ℚ hT.2.1) (systemSpan ℚ hT.2.2.1)
      (systemSpan ℚ hT.2.2.2.1)) {x : (withCircles ha hb hab).Generator}
    {θ : (withCircles hb hc hbc).Generator} {y : (withCircles ha hc hac).Generator}
    (hx : IsTorsionAt _ x) (hθ : IsTorsionAt _ θ) (hy : IsTorsionAt _ y)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 θ.1 y.1}
    {F : ℤ} (hF : HasShiftedIndex (D.w m) ψ F) :
    modelDegree Ms (withCircles ha hc hac) y - modelDegree Ms (withCircles ha hb hab) x =
      modelDegree Ms (withCircles hb hc hbc) θ - (D.d : ℚ) / 2 - F := by
  obtain ⟨hq, hσ⟩ := chernSquare_and_signature_zero hT D.d_pos hrel x.2 θ.2 y.2
    (eq_two_mul_of_isTorsionAt (E := withCircles ha hb hab) hk m hx)
    (eq_two_mul_of_isTorsionAt (E := withCircles hb hc hbc) hk m hθ)
    (eq_two_mul_of_isTorsionAt (E := withCircles ha hc hac) hk m hy) ψ
  have := modelDegree_triangle D (h D.d D.d_pos).2 (h D.d D.d_pos).1 ha hb hc hab hbc hac m x θ y
    ψ F 0 0 hk hT hx hθ hy hF hq hσ
  simpa using this

end FurtherProofs.InvolutiveCobordism
