import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.ModTwoReduction
import Canon.Lemmas.FurtherNotions.KahlerFloer.TwoSphere

/-!
# The Floer cohomology of the two-sphere

The sphere of Hermitian matrices in the fibre over two points has with itself the Floer cohomology
of a two-sphere: one dimension in each of the degrees zero and two.

## Main results

* `FurtherNotions.KahlerFloer.exists_floerData_cohomology`
-/

open Set EmbeddedKahler SymplecticKhovanov FurtherNotions.AbouzaidSmith.Sphere
open HeegaardFloer (CoherentOrientation)

namespace FurtherNotions.KahlerFloer

/-- Generators at the two poles, of the degrees zero and two, span the ring in these degrees. -/
theorem supported_degree_sphere {θ₀ : ℝ}
    {D : FloerData sphereFibre (fibreVolume 1) roundSphere (fun _ => θ₀) roundSphere fun _ => θ₀}
    (hb : BijOn D.ι (D.firstSet ∩ D.secondSet) {pole 1, pole (-1)})
    (hdeg : ∀ (x : D.Generator) (k : ℤ), D.HasDegree x k ↔ poleDegree (D.ι x) = k)
    (R : Type) [CommRing R] (k : ℤ) :
    (k = 0 ∨ k = 2 → Nonempty (↥(Finsupp.supported R R {x | D.HasDegree x k}) ≃ₗ[R] R)) ∧
      (k ≠ 0 → k ≠ 2 → Subsingleton ↥(Finsupp.supported R R {x | D.HasDegree x k})) := by
  have hp : ∀ q ∈ ({pole 1, pole (-1)} : Set (Slice 1)),
      q = pole 1 ∧ poleDegree q = 0 ∨ q = pole (-1) ∧ poleDegree q = 2 := fun q hq =>
    hq.imp (fun h => ⟨h, h ▸ poleDegree_one⟩) fun h => ⟨h, h ▸ poleDegree_neg_one⟩
  constructor
  · intro hk
    obtain ⟨q, hq, hqk⟩ : ∃ q ∈ ({pole 1, pole (-1)} : Set (Slice 1)), poleDegree q = k := by
      rcases hk with rfl | rfl
      exacts [⟨_, .inl rfl, poleDegree_one⟩, ⟨_, .inr rfl, poleDegree_neg_one⟩]
    obtain ⟨x, hx, rfl⟩ := hb.surjOn hq
    have h1 : {y | D.HasDegree y k} = {⟨x, hx⟩} := Set.ext fun y => (hdeg y k).trans
      ⟨fun h => Subtype.ext (hb.injOn y.2 hx (by
        rcases hp _ (hb.mapsTo y.2) with h2 | h2 <;> rcases hp _ hq with h3 | h3 <;>
          first | exact h2.1.trans h3.1.symm | omega)), fun h => h ▸ hqk⟩
    rw [h1]
    exact ⟨(Finsupp.supportedEquivFinsupp _).trans (Finsupp.uniqueLinearEquiv R R ⟨⟨x, hx⟩, rfl⟩)⟩
  · intro h0 h2
    rw [show {x | D.HasDegree x k} = ∅ from eq_empty_of_forall_notMem fun x hx => by
      have h3 := (hdeg x k).1 hx
      rcases hp _ (hb.mapsTo x.2) with h4 | h4 <;> omega, Finsupp.supported_empty]
    infer_instance

/-- Without rigid strips the differential with signs is zero. -/
theorem differentialOver_eq_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
    {Y : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}
    {D : FloerData Y η L₀ θ₀ L₁ θ₁}
    (h : ∀ x y : D.Generator, rigidStrips D.J D.firstSet D.secondSet x.1 y.1 = ∅) (R : Type)
    [CommRing R] (o : CoherentOrientation {D.J} D.firstSet D.secondSet) :
    D.differentialOver R o = 0 := by
  refine Finsupp.lhom_ext fun y c => ?_
  have h1 : ∀ x : D.Generator, o.signedCount D.J x y (fun _ => True) = 0 := fun x => by
    simp only [HeegaardFloer.CoherentOrientation.signedCount,
      KhovanovStudies.SymplecticKhovanov.diskSign_eq_zero o (h x y ▸ notMem_empty _), finsum_zero,
      ite_self]
  simp only [FloerData.differentialOver, Finsupp.linearCombination_single, h1, Int.cast_zero,
    Finsupp.single_zero, finsum_zero, smul_zero, LinearMap.zero_apply]

/-- **The Floer cohomology of the sphere with itself**, over the field with two elements and, for
all systems of orientations, over every commutative ring. -/
theorem exists_floerData_cohomology : ∃ (θ₀ : ℝ)
    (D : FloerData sphereFibre (fibreVolume 1) roundSphere (fun _ => θ₀) roundSphere fun _ => θ₀),
    (∀ k : ℤ, (k = 0 ∨ k = 2 → Nonempty (D.cohomology k ≃ₗ[ZMod 2] ZMod 2)) ∧
      (k ≠ 0 → k ≠ 2 → Subsingleton (D.cohomology k))) ∧
    ∀ (R : Type) [CommRing R] (o : CoherentOrientation {D.J} D.firstSet D.secondSet) (k : ℤ),
      (k = 0 ∨ k = 2 → Nonempty (D.cohomologyOver R o k ≃ₗ[R] R)) ∧
        (k ≠ 0 → k ≠ 2 → Subsingleton (D.cohomologyOver R o k)) := by
  obtain ⟨θ₀, D, -, -, hb, hdeg, hD⟩ := exists_floerData_roundSphere
  -- without a differential the cohomology is the complex
  have key : ∀ (R : Type) [CommRing R] (f : (D.Generator →₀ R) →ₗ[R] (D.Generator →₀ R)) (k : ℤ),
      f = 0 → (k = 0 ∨ k = 2 → Nonempty (gradedCohomology f
        (fun i => Finsupp.supported R R {x | D.HasDegree x i}) k ≃ₗ[R] R)) ∧
      (k ≠ 0 → k ≠ 2 → Subsingleton (gradedCohomology f
        (fun i => Finsupp.supported R R {x | D.HasDegree x i}) k)) := by
    rintro R _ _ k rfl
    obtain ⟨h1, h2⟩ := supported_degree_sphere hb hdeg R k
    have e : gradedCohomology (0 : (D.Generator →₀ R) →ₗ[R] (D.Generator →₀ R))
        (fun i => Finsupp.supported R R {x | D.HasDegree x i}) k ≃ₗ[R]
          ↥(Finsupp.supported R R {x | D.HasDegree x k}) :=
      (Submodule.quotEquivOfEqBot _ (by simp)).trans (LinearEquiv.ofEq _ _ (by simp))
    exact ⟨fun hk => (h1 hk).map e.trans, fun h0 h3 =>
      have := h2 h0 h3
      e.injective.subsingleton⟩
  refine ⟨θ₀, D, fun k => key (ZMod 2) _ k hD, fun R _ o k => key R _ k ?_⟩
  refine differentialOver_eq_zero (fun x y => ?_) R o
  refine not_nonempty_iff_eq_empty.1 fun h => ?_
  have h3 := (hdeg x _).1 (hasDegree_add_one ((hdeg y _).2 rfl) h)
  rw [poleDegree, poleDegree] at h3
  split_ifs at h3 <;> omega

end FurtherNotions.KahlerFloer
