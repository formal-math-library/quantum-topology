/-
Small changes of insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.FurtherPaths
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Insertion

/-!
# Adjustments of insertions

The conditions of insertions are changed a little by the transports along further paths and by
constants near the zeros of the places.  Such changes may be made again and again, and also for some
of the insertions only.

## Main definitions

* `FurtherProofs.PropertyP.Insertions.Holds`: some of the conditions hold.
* `FurtherProofs.PropertyP.Insertions.select`: some of the insertions.
* `FurtherProofs.PropertyP.Adjustment C ν`: further paths and cutoffs for the insertions `C`.
* `FurtherProofs.PropertyP.Adjustment.insertions`: the changed insertions.
* `FurtherProofs.PropertyP.Adjustment.again`: the same paths and cutoffs for changed insertions.

## Main results

* `FurtherProofs.PropertyP.Adjustment.isFamily`: the changed insertions are a family.
* `FurtherProofs.PropertyP.Adjustment.value_insertions`,
  `FurtherProofs.PropertyP.Adjustment.familyDeriv_insertions`: two changes are one.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {ι ι' κ ν Φ T : Type*}

namespace Insertions

/-- The conditions in the set `J` hold at the connection `A` and the points `x` in the domains. -/
def Holds [Fintype κ] [Zero Φ] (C : Insertions e G ι κ Φ) (q : G → ℍ[ℝ]) (A : Fin 4 → M → ℍ[ℝ])
    (J : Finset ι) (x : ι → M) : Prop :=
  ∀ i ∈ J, x i ∈ C.domain i ∧ C.value q A x i = 0

/-- The insertions `f j`. -/
def select (C : Insertions e G ι κ Φ) (f : ι' → ι) : Insertions e G ι' κ Φ where
  base j := C.base (f j)
  path j := C.path (f j)
  region j := C.region (f j)
  domain j := C.domain (f j)
  weight j := C.weight (f j)
  place j := C.place (f j)

theorem IsFamily.select [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup T]
    [NormedSpace ℝ T] {C : Insertions e G ι κ Φ} {n : ℕ} {F : ι → κ → Set M} {W : T → ι → κ → M → ℝ}
    {φ : T → ι → M → Φ} (hC : C.IsFamily n F W φ) (f : ι' → ι) : (C.select f).IsFamily n
      (fun j => F (f j)) (fun t j => W t (f j)) fun t j => φ t (f j) where
  isOpen_region j := hC.isOpen_region (f j)
  isWeightFamily j := hC.isWeightFamily (f j)
  contMDiff_place j := hC.contMDiff_place (f j)
  point_mem j := hC.point_mem (f j)

end Insertions

/-- Two terms for each of some indices are one. -/
private theorem sum_eq_of_add {V : Type*} [AddCommMonoid V] [Fintype κ] [Fintype ν]
    {v : (κ ⊕ ν) ⊕ ν → V} {v' : κ ⊕ ν → V} (h1 : ∀ k, v (.inl (.inl k)) = v' (.inl k))
    (h2 : ∀ k, v (.inl (.inr k)) + v (.inr k) = v' (.inr k)) : ∑ k, v k = ∑ k, v' k := by
  simp only [Fintype.sum_sum_type, h1, ← h2, Finset.sum_add_distrib, add_assoc]

variable [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- **Further paths** with weights for the insertions `C`, and cutoffs in their domains. -/
structure Adjustment (C : Insertions e G ι κ Φ) (ν : Type*) where
  /-- The further paths. -/
  path (i : ι) : ν → PathSystem e G (C.base i)
  /-- Their weights. -/
  weight : ι → ν → M → ℝ
  /-- The cutoffs. -/
  cutoff : ι → M → ℝ
  isTransportWeight (i : ι) : IsTransportWeight (path i) (weight i)
  runsIn (i : ι) (k : ν) : (path i k).RunsIn (C.region i)
  contMDiff_cutoff (i : ι) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (cutoff i)
  hasCompactSupport_cutoff (i : ι) : HasCompactSupport (cutoff i)
  tsupport_cutoff_subset (i : ι) : tsupport (cutoff i) ⊆ C.domain i

namespace Adjustment

variable {C : Insertions e G ι κ Φ} (L : Adjustment C ν) (W : T → ι → κ → M → ℝ) (φ : T → ι → M → Φ)
  (ρ : T → ℝ)

/-- **The changed insertions** with the coefficients `p.1` at the time `p.2`. -/
def insertions (p : ((ι → ν → ℝ) × (ι → Φ)) × T) : Insertions e G ι (κ ⊕ ν) Φ :=
  (C.addPaths L.path).vary (Insertions.addWeights W L.weight ρ p)
    (Insertions.addShifts φ L.cutoff ρ p)

variable {W φ ρ} in
/-- **The changed insertions are a family.** -/
theorem isFamily [Fintype ι] [Fintype ν] [NormedAddCommGroup T] [NormedSpace ℝ T] {n : ℕ}
    {F : ι → κ → Set M} (hC : C.IsFamily n F W φ) (hρ : ContDiff ℝ n ρ) :
    (C.addPaths L.path).IsFamily n (fun i => Sum.elim (F i) fun k => tsupport (L.weight i k))
      (Insertions.addWeights W L.weight ρ) (Insertions.addShifts φ L.cutoff ρ) :=
  hC.addPaths L.isTransportWeight L.runsIn
    (fun i => (L.contMDiff_cutoff i).of_le (mod_cast le_top)) hρ

/-- The changed insertions without parameters. -/
theorem insertions_of_const (p : (ι → ν → ℝ) × (ι → Φ)) (t : T) :
    L.insertions (fun _ => C.weight) (fun _ => C.place) (fun _ => 1) (p, t) =
      (C.addPaths L.path).vary (fun i => Sum.elim (C.weight i) fun k x => p.1 i k * L.weight i k x)
        fun i x => C.place i x + L.cutoff i x • p.2 i := by
  simp only [insertions, Insertions.vary, Insertions.addPaths, Insertions.mk.injEq, heq_eq_eq,
    true_and]
  exact ⟨funext fun i => by simp only [Insertions.addWeights, one_mul],
    funext₂ fun i x => by simp only [Insertions.addShifts, one_mul]⟩

/-- The same paths and cutoffs for the insertions `f j`, which are changed already. -/
def again (f : ι' → ι) : Adjustment ((C.addPaths L.path).select f) ν where
  path j := L.path (f j)
  weight j := L.weight (f j)
  cutoff j := L.cutoff (f j)
  isTransportWeight j := L.isTransportWeight (f j)
  runsIn j := L.runsIn (f j)
  contMDiff_cutoff j := L.contMDiff_cutoff (f j)
  hasCompactSupport_cutoff j := L.hasCompactSupport_cutoff (f j)
  tsupport_cutoff_subset j := L.tsupport_cutoff_subset (f j)

variable {W φ ρ}

/-- **A change of the conditions `f j`** of changed insertions is one change. -/
theorem value_insertions [Fintype κ] [Fintype ν] (f : ι' → ι) {p₀ p : (ι → ν → ℝ) × (ι → Φ)}
    {p' : (ι' → ν → ℝ) × (ι' → Φ)} (h1 : ∀ j, p.1 (f j) = p₀.1 (f j) + p'.1 j)
    (h2 : ∀ j, p.2 (f j) = p₀.2 (f j) + p'.2 j) (t : T) (A : Fin 4 → M → ℍ[ℝ]) (x : ι → M)
    (j : ι') : ((L.again f).insertions (fun t j => Insertions.addWeights W L.weight ρ (p₀, t) (f j))
      (fun t j => Insertions.addShifts φ L.cutoff ρ (p₀, t) (f j)) ρ (p', t)).value q A
        (fun j => x (f j)) j = (L.insertions W φ ρ (p, t)).value q A x (f j) := by
  refine Prod.ext (sum_eq_of_add (fun k => rfl) fun k => ?_) ?_
  · refine (add_smul _ _ _).symm.trans (congrArg (· • _) ?_)
    show ρ t * p₀.1 (f j) k * L.weight (f j) k (x (f j)) +
        ρ t * p'.1 j k * L.weight (f j) k (x (f j)) =
      ρ t * p.1 (f j) k * L.weight (f j) k (x (f j))
    rw [h1, Pi.add_apply, mul_add, add_mul]
  · simp only [Insertions.value, Insertions.vary, insertions, again, Insertions.addShifts, h2,
      smul_add, add_assoc]

/-- The derivatives of the conditions after two changes. -/
theorem familyDeriv_insertions [Fintype κ] [Fintype ν] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {t : T} (hρ : DifferentiableAt ℝ ρ t) (p₀ p : (ι → ν → ℝ) × (ι → Φ)) (s : T)
    (A a : Fin 4 → M → ℍ[ℝ]) (x : ι → M) (ξ : ι → ℍ[ℝ]) :
    (((C.addPaths L.path).select id).addPaths (L.again id).path).familyDeriv q
      (Insertions.addWeights (fun t j => Insertions.addWeights W L.weight ρ (p₀, t) j)
        (L.again id).weight ρ ∘ fun t => (p, t))
      (Insertions.addShifts (fun t j => Insertions.addShifts φ L.cutoff ρ (p₀, t) j)
        (L.again id).cutoff ρ ∘ fun t => (p, t)) t s A a x ξ =
      (C.addPaths L.path).familyDeriv q (Insertions.addWeights W L.weight ρ ∘ fun t => (p₀ + p, t))
        (Insertions.addShifts φ L.cutoff ρ ∘ fun t => (p₀ + p, t)) t s A a x ξ := by
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine funext fun i => Prod.ext (sum_eq_of_add (fun k => rfl) fun k => ?_) rfl
    refine (add_smul _ _ _).symm.trans (congrArg (· • _) ?_)
    show ρ t * p₀.1 i k * L.weight i k (x i) + ρ t * p.1 i k * L.weight i k (x i) =
      ρ t * (p₀.1 i k + p.1 i k) * L.weight i k (x i)
    ring
  · refine funext fun i => Prod.ext (sum_eq_of_add (fun k => rfl) fun k => ?_) ?_
    · refine (add_smul _ _ _).symm.trans (congrArg (· • _) ?_)
      have h1 : ∀ c : ℝ, fderiv ℝ (fun t => ρ t * c * L.weight i k (x i)) t s =
          fderiv ℝ ρ t s * c * L.weight i k (x i) := fun c => by
        rw [fderiv_mul_const (hρ.mul_const c), fderiv_mul_const hρ]
        simp only [smul_apply, smul_eq_mul]
        ring
      refine (congrArg₂ (· + ·) (h1 (p₀.1 i k)) (h1 (p.1 i k))).trans (Eq.trans ?_
        (h1 (p₀.1 i k + p.1 i k)).symm)
      ring
    · refine congrArg (fun f => fderiv ℝ f t s) (funext fun t => ?_)
      simp only [comp_apply, Insertions.addShifts, again, Prod.snd_add, Pi.add_apply, smul_add,
        add_assoc, id_eq]
  · have h1 := fun y => L.value_insertions (q := q) (W := W) (φ := φ) (ρ := ρ) id (p₀ := p₀)
      (p := p₀ + p) (p' := p) (fun _ => rfl) (fun _ => rfl) t A fun _ => y
    exact funext fun i => Prod.ext
      (congrArg (frameDifferential e · (x i) (ξ i)) (funext fun y => congrArg Prod.fst (h1 y i)))
      (congrArg (frameDifferential e · (x i) (ξ i)) (funext fun y => congrArg Prod.snd (h1 y i)))

end Adjustment

end FurtherProofs.PropertyP
