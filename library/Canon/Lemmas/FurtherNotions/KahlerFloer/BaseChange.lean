/-
Base change of the Floer cohomology of compact Lagrangian submanifolds.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.SignedComplex
import Mathlib.RingTheory.Flat.IsBaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact

/-!
# Base change of Floer cohomology

The cohomology of a complex of free modules commutes with flat base change, so the Floer cohomology
over a flat algebra `S` over `R` is that over `R` tensored with `S`.

## Main results

* `FurtherNotions.KahlerFloer.nonempty_gradedCohomology_baseChange`
* `FurtherNotions.KahlerFloer.nonempty_cohomologyOver_baseChange`
-/

open Set EmbeddedKahler HeegaardFloer
open scoped TensorProduct

namespace FurtherNotions.KahlerFloer

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Kernels commute with flat base change. -/
theorem exists_isBaseChange_ker [Module.Flat R S] {M M' N N' : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [Module S M'] [IsScalarTower R S M']
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] [Module S N']
    [IsScalarTower R S N'] {c : M →ₗ[R] M'} (hc : IsBaseChange S c) {b : N →ₗ[R] N'}
    (hb : IsBaseChange S b) {g : M →ₗ[R] N} {g' : M' →ₗ[S] N'} (h : ∀ v, g' (c v) = b (g v))
    {p : Submodule R M} (hp : p = LinearMap.ker g) {p' : Submodule S M'}
    (hp' : p' = LinearMap.ker g') :
    ∃ φ : ↥p →ₗ[R] ↥p', IsBaseChange S φ ∧ ∀ v, (φ v : M') = c v := by
  subst hp hp'
  let φ : ↥(LinearMap.ker g) →ₗ[R] ↥(LinearMap.ker g') :=
    { toFun := fun v => ⟨c v, by simp [h]⟩
      map_add' := fun v w => Subtype.ext (map_add c _ _)
      map_smul' := fun r v => Subtype.ext (map_smul c _ _) }
  exact ⟨φ, IsBaseChange.of_left_exact S φ c b (LinearMap.ext fun v => rfl)
    (LinearMap.ext fun v => (h v).symm) hc hb (LinearMap.exact_subtype_ker_map g)
    (Submodule.injective_subtype _) (LinearMap.exact_subtype_ker_map g')
    (Submodule.injective_subtype _), fun v => rfl⟩

/-- The boundaries among the cocycles are the images of the elements whose image is a cocycle. -/
theorem exists_exact_mkQ {V : Type*} [AddCommGroup V] [Module R V] {d : V →ₗ[R] V}
    {A C : Submodule R V} (h : A.map d ≤ C) :
    ∃ f : ↥(A ⊓ LinearMap.ker (d.comp d)) →ₗ[R] ↥(C ⊓ LinearMap.ker d), (∀ v, (f v : V) = d v) ∧
      Function.Exact f ((A.map d).comap (C ⊓ LinearMap.ker d).subtype).mkQ := by
  refine ⟨(d.comp (A ⊓ LinearMap.ker (d.comp d)).subtype).codRestrict _ fun v =>
    ⟨h (Submodule.mem_map_of_mem v.2.1), v.2.2⟩, fun v => rfl, fun z => ?_⟩
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨a, ha, hz⟩
    exact ⟨⟨a, ha, (congrArg d hz).trans z.2.2⟩, Subtype.ext hz⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2.1, rfl⟩

/-- **The cohomology of a graded endomorphism commutes with flat base change**, when its pieces are
the kernels of maps that do. -/
theorem nonempty_gradedCohomology_baseChange [Module.Flat R S] {V W : Type*} [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] [Module S W] [IsScalarTower R S W]
    {c : V →ₗ[R] W} (hc : IsBaseChange S c) {d : V →ₗ[R] V} {d' : W →ₗ[S] W}
    (hd : ∀ v, d' (c v) = c (d v)) {C : ℤ → Submodule R V} {C' : ℤ → Submodule S W}
    (hC : ∀ i, ∃ (p : V →ₗ[R] V) (p' : W →ₗ[S] W), (∀ v, p' (c v) = c (p v)) ∧
      LinearMap.ker p = C i ∧ LinearMap.ker p' = C' i) {k : ℤ}
    (h : (C (k - 1)).map d ≤ C k) (h' : (C' (k - 1)).map d' ≤ C' k) :
    Nonempty (S ⊗[R] gradedCohomology d C k ≃ₗ[S] gradedCohomology d' C' k) := by
  have key : ∀ i (g : V →ₗ[R] V) (g' : W →ₗ[S] W), (∀ v, g' (c v) = c (g v)) →
      ∃ φ : ↥(C i ⊓ LinearMap.ker g) →ₗ[R] ↥(C' i ⊓ LinearMap.ker g'),
        IsBaseChange S φ ∧ ∀ v, (φ v : W) = c v := by
    intro i g g' hg
    obtain ⟨p, p', hp, e, e'⟩ := hC i
    exact exists_isBaseChange_ker hc (hc.prodMap _ _ hc) (g := p.prod g) (g' := p'.prod g')
      (fun v => Prod.ext (hp v) (hg v)) (by rw [LinearMap.ker_prod, e])
      (by rw [LinearMap.ker_prod, e'])
  obtain ⟨φ, hφ, eφ⟩ := key k d d' hd
  obtain ⟨ψ, hψ, eψ⟩ := key (k - 1) (d.comp d) (d'.comp d') fun v => by
    rw [LinearMap.comp_apply, hd, hd, LinearMap.comp_apply]
  obtain ⟨f, ef, hf⟩ := exists_exact_mkQ h
  obtain ⟨f', ef', hf'⟩ := exists_exact_mkQ h'
  have hcomm : ∀ v, φ (f v) = f' (ψ v) := fun v =>
    Subtype.ext (by rw [eφ, ef, ef', eψ, hd])
  let B' := ((C' (k - 1)).map d').comap (C' k ⊓ LinearMap.ker d').subtype
  let q : ↥(C' k ⊓ LinearMap.ker d') →ₗ[R] ↥(C' k ⊓ LinearMap.ker d') ⧸ B' :=
    B'.mkQ.restrictScalars R
  have hle : ((C (k - 1)).map d).comap (C k ⊓ LinearMap.ker d).subtype ≤
      LinearMap.ker (q.comp φ) := by
    intro z hz
    obtain ⟨a, rfl⟩ := (hf z).1 ((Submodule.Quotient.mk_eq_zero _).2 hz)
    exact (congrArg _ (hcomm a)).trans ((hf' _).2 ⟨ψ a, rfl⟩)
  exact ⟨(IsBaseChange.of_right_exact S ψ φ _ (LinearMap.ext hcomm) (Submodule.liftQ_mkQ _ _ hle)
    hψ hφ hf (Submodule.mkQ_surjective _) hf' (Submodule.mkQ_surjective _)).equiv⟩

/-- The functions supported in a set are the kernel of the restriction to its complement, in any
ring of coefficients. -/
theorem exists_ker_eq_supported {ι : Type*} (s : Set ι) :
    ∃ (p : (ι →₀ R) →ₗ[R] ι →₀ R) (p' : (ι →₀ S) →ₗ[S] ι →₀ S),
      (∀ v, p' (Finsupp.mapRange.linearMap (Algebra.linearMap R S) v) =
        Finsupp.mapRange.linearMap (Algebra.linearMap R S) (p v)) ∧
      LinearMap.ker p = Finsupp.supported R R s ∧ LinearMap.ker p' = Finsupp.supported S S s := by
  classical
  refine ⟨(Finsupp.supported R R sᶜ).subtype.comp (Finsupp.restrictDom R R sᶜ),
    (Finsupp.supported S S sᶜ).subtype.comp (Finsupp.restrictDom S S sᶜ),
    fun v => Finsupp.ext fun x => ?_, ?_, ?_⟩
  · by_cases hx : x ∈ s <;> simp [hx]
  all_goals
    ext v
    simp [Finsupp.mem_supported', Finsupp.filter_eq_zero_iff]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {Y L₀ L₁ : Set E}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ₀ θ₁ : E → ℝ} {D : FloerData Y η L₀ θ₀ L₁ θ₁}

variable (o : CoherentOrientation {D.J} D.firstSet D.secondSet)

/-- The differentials over two rings commute with the change of coefficients. -/
theorem differentialOver_mapRange (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (v : D.Generator →₀ R) :
    D.differentialOver S o (Finsupp.mapRange.linearMap (Algebra.linearMap R S) v) =
      Finsupp.mapRange.linearMap (Algebra.linearMap R S) (D.differentialOver R o v) := by
  have := finite_generator D
  have := Fintype.ofFinite D.Generator
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]
  | single y r =>
    simp only [FloerData.differentialOver, finsum_eq_sum_of_fintype,
      Finsupp.linearCombination_single, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
    classical
    ext x
    simp [Finsupp.single_apply, Algebra.smul_def]

/-- **Flat base change of Floer cohomology.** -/
theorem nonempty_cohomologyOver_baseChange (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (k : ℤ) :
    Nonempty (S ⊗[R] D.cohomologyOver R o k ≃ₗ[S] D.cohomologyOver S o k) :=
  nonempty_gradedCohomology_baseChange
    (IsBaseChange.finsuppPow D.Generator (IsBaseChange.linearMap R S))
    (differentialOver_mapRange o R S) (fun i => exists_ker_eq_supported _)
    (by simpa using map_differentialOver_le o R (k - 1))
    (by simpa using map_differentialOver_le o S (k - 1))

end FurtherNotions.KahlerFloer
