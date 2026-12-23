/-
Schemes with a compact space of complex points.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.Poles
import Canon.Lemmas.StatementNotions.CompactSupport.SchemePoints
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Compact spaces of complex points

A scheme of finite type over the complex numbers whose complex points form a compact space is
universally closed, by the valuative criterion: if a point over the fraction field of a valuation
ring does not extend over the ring, some functions have poles, and complex points at which these are
large have no limit.

## Main results

* `BundleQuotient.universallyClosed_of_compactSpace`: compactness gives universally closed.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open StatementNotions.SchemePoints

namespace BundleQuotient

variable {X : Over (Spec (CommRingCat.of ℂ))}

/-- A point over the fraction field of a valuation ring extends over the ring if the functions on an
affine open set around it have values there. -/
theorem hasLift_of_forall_mem_range (S : ValuativeCommSq X.hom) {U : X.left.Opens}
    (hU : IsAffineOpen U) {φ : Γ(X.left, U) →+* S.K}
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec = S.i₁)
    (h : ∀ b, φ b ∈ (algebraMap S.R S.K).range) : S.commSq.HasLift := by
  let e : S.R ≃+* (algebraMap S.R S.K).range :=
    RingEquiv.ofBijective (algebraMap S.R S.K).rangeRestrict
      ⟨fun a b hab ↦ IsFractionRing.injective S.R S.K (congrArg Subtype.val hab),
        (algebraMap S.R S.K).rangeRestrict_surjective⟩
  let β : Γ(X.left, U) →+* S.R := (e.symm : _ →+* S.R).comp (φ.codRestrict _ h)
  have hβ : (algebraMap S.R S.K).comp β = φ := RingHom.ext fun b ↦
    congrArg Subtype.val (e.apply_symm_apply (φ.codRestrict _ h b))
  have hl : Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫
      Spec.map (CommRingCat.ofHom β) ≫ hU.fromSpec = S.i₁ := by
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hβ, hφ]
  refine ⟨⟨⟨Spec.map (CommRingCat.ofHom β) ≫ hU.fromSpec, hl, ?_⟩⟩⟩
  have h₁ := S.commSq.w
  rw [← hl, Category.assoc, Category.assoc, fromSpec_comp_hom hU] at h₁
  rw [Category.assoc, fromSpec_comp_hom hU]
  have : Mono (CommRingCat.ofHom (algebraMap S.R S.K)) :=
    ConcreteCategory.mono_of_injective _ (IsFractionRing.injective S.R S.K)
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective S.i₂
  rw [← hψ, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp] at h₁
  rw [← hψ, ← Spec.map_comp, (cancel_mono _).1 (Spec.map_injective h₁)]

/-- Functions on an open set around a point over a field, evaluated at it. -/
theorem exists_specMap_comp_fromSpec {K : Type} [Field K] (i : Spec (CommRingCat.of K) ⟶ X.left)
    {U : X.left.Opens} (hU : IsAffineOpen U) (h : i default ∈ U) :
    ∃ φ : Γ(X.left, U) →+* K, Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec = i := by
  have hr : Set.range i ⊆ Set.range hU.fromSpec := by
    rintro _ ⟨x, rfl⟩
    rwa [hU.range_fromSpec, Unique.eq_default x]
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift hU.fromSpec i hr)
  exact ⟨φ.hom, by rw [CommRingCat.ofHom_hom, hφ, IsOpenImmersion.lift_fac]⟩

/-- A point over a field is in the closure of another if it has at least its relations. -/
theorem specializes_specMap {R K L : Type} [CommRing R] [Field K] [Field L] {φ : R →+* K}
    {ψ : R →+* L} (h : RingHom.ker φ ≤ RingHom.ker ψ) (x : Spec (.of K)) (y : Spec (.of L)) :
    Spec.map (CommRingCat.ofHom φ) x ⤳ Spec.map (CommRingCat.ofHom ψ) y := by
  let p : PrimeSpectrum K := x
  let q : PrimeSpectrum L := y
  refine (PrimeSpectrum.le_iff_specializes (p.comap φ) (q.comap ψ)).1 ?_
  rw [← PrimeSpectrum.asIdeal_le_asIdeal, PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal,
    Ideal.eq_bot_of_prime p.asIdeal, Ideal.eq_bot_of_prime q.asIdeal]
  exact h

/-- **A scheme of finite type over the complex numbers with a compact space of points is universally
closed.** -/
theorem universallyClosed_of_compactSpace [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [CompactSpace (analyticPoints X)] : UniversallyClosed X.hom := by
  refine .of_valuativeCriterion _ fun S ↦ ?_
  by_contra hS
  obtain ⟨k, U, hU, hcov⟩ := exists_finite_affine_cover (X := X)
  let x : X.left := S.i₁ default
  -- an affine neighbourhood in all charts that contain `x`
  obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset (x := x)
    (U := ⟨⋂ i ∈ {i | x ∈ U i}, U i, (Set.toFinite _).isOpen_biInter fun i _ ↦ (U i).isOpen⟩)
    (Set.mem_iInter₂.2 fun i hi ↦ hi)
  replace hWU (i : Fin k) (hi : x ∈ U i) : W ≤ U i := fun y hy ↦ Set.mem_iInter₂.1 (hWU hy) i hi
  obtain ⟨φ, hφ⟩ := exists_specMap_comp_fromSpec S.i₁ hW hxW
  have hpole (i : Fin k) (hi : x ∈ U i) : ∃ b : Γ(X.left, U i),
      φ (X.left.presheaf.map (homOfLE (hWU i hi)).op b) ∉ Set.range (algebraMap S.R S.K) := by
    by_contra! h
    refine hS (hasLift_of_forall_mem_range S (hU i)
      (φ := φ.comp (X.left.presheaf.map (homOfLE (hWU i hi)).op).hom) ?_ h)
    rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc,
      (hU i).map_fromSpec hW, hφ]
  choose! b hb using hpole
  -- the functions on it as an algebra over the complex numbers
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective S.i₂
  let : Algebra ℂ Γ(X.left, W) := (constHom W).toAlgebra
  let : Algebra ℂ S.R := ψ.hom.toAlgebra
  let : Algebra ℂ S.K := ((algebraMap S.R S.K).comp ψ.hom).toAlgebra
  have : IsScalarTower ℂ S.R S.K := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType ℂ Γ(X.left, W) := by
    obtain ⟨n, π, hπ, hC⟩ := exists_presentation hW
    exact .of_surjective (A := MvPolynomial (Fin n) ℂ)
      { π with commutes' := fun c ↦ RingHom.congr_fun hC c } hπ
  let φ' : Γ(X.left, W) →ₐ[ℂ] S.K :=
    { φ with
      commutes' := fun c ↦ by
        have h := S.commSq.w
        rw [← hφ, ← hψ, Category.assoc, fromSpec_comp_hom hW, ← Spec.map_comp, ← Spec.map_comp] at h
        exact ConcreteCategory.congr_hom (Spec.map_injective h) c }
  -- complex points at which the functions `b i` tend to infinity
  obtain ⟨F, hker, hF⟩ := exists_ultrafilter_tendsto_atTop (R := S.R) φ'
    (Set.finite_range fun i : {i // x ∈ U i} ↦
      X.left.presheaf.map (homOfLE (hWU i i.2)).op (b i))
    (Set.forall_mem_range.2 fun i ↦ hb i i.2)
  let P (q : Γ(X.left, W) →ₐ[ℂ] ℂ) : analyticPoints X := pointOfHom hW q q.comp_algebraMap
  obtain ⟨m, -, hm⟩ := isCompact_univ.ultrafilter_le_nhds (F.map P) (by simp)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ((iUnion_pointsIn hcov).ge (Set.mem_univ m))
  have hPj : ∀ᶠ q in (F : Filter _), P q ∈ pointsIn (U j) := hm ((isOpen_pointsIn _).mem_nhds hj)
  have hxj : x ∈ U j := by
    obtain ⟨q, hq, hqk⟩ := (hPj.and hker).exists
    have h := ((specializes_specMap hqk default default).map hW.fromSpec.continuous).mem_open
      (U j).isOpen (mem_pointsIn_iff.1 hq)
    show S.i₁ default ∈ U j
    rw [← hφ]
    exact h
  -- the functions are bounded near the limit
  let O : Set ℂ := Metric.ball 0 (‖evalHom m hj (b j)‖ + 1)
  have hO : ∀ᶠ q in (F : Filter _), ∃ h : P q ∈ pointsIn (U j), evalHom (P q) h (b j) ∈ O :=
    hm ((isOpen_setOf_evalHom (b j) Metric.isOpen_ball).mem_nhds ⟨hj, by simp⟩)
  obtain ⟨q, ⟨h, hq⟩, hq'⟩ := (hO.and ((hF _ ⟨⟨j, hxj⟩, rfl⟩).eventually_ge_atTop
    (‖evalHom m hj (b j)‖ + 1))).exists
  rw [← evalHom_res (hWU j hxj) (P q) (pointOfHom_mem hW _ _), evalHom_pointOfHom,
    mem_ball_zero_iff] at hq
  exact hq'.not_gt hq

end BundleQuotient
