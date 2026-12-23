/-
Continuous phases and local sections of free actions of the circle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Phase

/-!
# Free actions of the circle

On a compact space with a free action of the circle the element that takes one point of an orbit to
another depends continuously on the two points, and the quotient map has continuous local sections.
For near every orbit there is an equivariant function to the complex plane without zeros.

## Main definition

* `FurtherTheory.Faithful.circlePhase`: the element of the circle between two points.

## Main results

* `FurtherTheory.Faithful.continuousOn_circlePhase`: continuity of the element.
* `FurtherTheory.Faithful.exists_localPhase`: local trivialisations.
* `FurtherTheory.Faithful.exists_continuousOn_section`: local sections.
-/

open Set Filter Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- The element of the circle that takes one point of a fibre to another. -/
def circlePhase {P : Type*} [SMul Circle P] (p q : P) : Circle :=
  Classical.epsilon fun c : Circle => c • p = q

/-- The defining property of the phase between two points of a fibre. -/
theorem circlePhase_smul {P : Type*} [SMul Circle P] {p q : P} (h : ∃ c : Circle, c • p = q) :
    circlePhase p q • p = q :=
  Classical.epsilon_spec h

/-- The point of the circle in the direction of a complex number. -/
def direction (z : ℂ) : Circle := Circle.exp z.arg

theorem norm_mul_direction (z : ℂ) : (‖z‖ : ℂ) * direction z = z := by
  rw [direction, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

theorem direction_mul (c : Circle) {z : ℂ} (hz : z ≠ 0) :
    direction (c * z) = c * direction z := by
  refine Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)) ?_)
  have h := norm_mul_direction (c * z)
  rw [norm_mul, Circle.norm_coe, one_mul] at h
  rw [h, Circle.coe_mul, mul_left_comm, norm_mul_direction]

theorem isInducing_circle_coe : IsInducing ((↑) : Circle → ℂ) := ⟨rfl⟩

theorem continuousOn_direction : ContinuousOn direction {0}ᶜ := by
  refine isInducing_circle_coe.continuousOn_iff.2
    (ContinuousOn.congr (f := fun z : ℂ => z / ‖z‖) ?_ fun z hz => ?_)
  · exact continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
      fun z hz => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  · exact (eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))).2
      ((mul_comm _ _).trans (norm_mul_direction z))

/-- The direction of an equivariant function rotates with the point. -/
theorem direction_eq_mul {T : Type*} [SMul Circle T] {u : T → ℂ}
    (hu : ∀ (c : Circle) p, u (c • p) * c = u p) {p : T} (hp : u p ≠ 0) (c : Circle) :
    direction (u p) = c * direction (u (c • p)) := by
  rw [← hu c, mul_comm, direction_mul _ fun h => hp (by rw [← hu c, h, zero_mul])]

variable {T B X : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T] [MulAction Circle T]
  [ContinuousSMul Circle T] [TopologicalSpace B] [TopologicalSpace X]

variable {π : T → B} (hp : ∀ p q, π p = π q ↔ ∃ c : Circle, c • p = q)
  (hf : ∀ (c : Circle) (p : T), c • p = p → c = 1)
include hp hf

omit [TopologicalSpace B] in
/-- **The phase between two points of a fibre is continuous.** -/
theorem continuousOn_circlePhase :
    ContinuousOn (fun x : T × T => circlePhase x.1 x.2) {x | π x.1 = π x.2} := by
  rintro ⟨p₀, q₀⟩ h₀
  obtain ⟨u, huc, hu, hu₀⟩ := exists_equivariant (hf · p₀)
  obtain ⟨c₀, rfl⟩ := (hp p₀ q₀).1 h₀
  have h1 : u p₀ ≠ 0 := hu₀ ▸ one_ne_zero
  have h2 : u (c₀ • p₀) ≠ 0 := fun h => h1 (by rw [← hu c₀, h, zero_mul])
  have h3 : ContinuousAt (fun x : T × T => direction (u x.1) / direction (u x.2))
      (p₀, c₀ • p₀) := by
    have h4 : ∀ {z : ℂ}, z ≠ 0 → ContinuousAt direction z := fun hz =>
      continuousOn_direction.continuousAt (isOpen_compl_singleton.mem_nhds hz)
    exact (ContinuousAt.comp (f := fun x : T × T => u x.1) (x := (p₀, c₀ • p₀)) (h4 h1)
      (huc.comp continuous_fst).continuousAt).div'
        (ContinuousAt.comp (f := fun x : T × T => u x.2) (x := (p₀, c₀ • p₀)) (h4 h2)
          (huc.comp continuous_snd).continuousAt)
  refine h3.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · have h5 : ∀ᶠ x : T × T in 𝓝 (p₀, c₀ • p₀), u x.1 ≠ 0 :=
      (huc.comp continuous_fst).continuousAt.eventually_ne h1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h5] with x hx hx'
    rw [direction_eq_mul hu hx' (circlePhase x.1 x.2), circlePhase_smul ((hp _ _).1 hx),
      mul_div_cancel_right]
  · show circlePhase p₀ (c₀ • p₀) = _
    rw [direction_eq_mul hu h1 (circlePhase p₀ (c₀ • p₀)), circlePhase_smul ((hp _ _).1 h₀),
      mul_div_cancel_right]

omit [TopologicalSpace B] in
/-- The phase between two continuous maps over one map to the base is continuous. -/
theorem ContinuousOn.circlePhase {S : Set X} {a b : X → T} (ha : ContinuousOn a S)
    (hb : ContinuousOn b S) (h : ∀ x ∈ S, π (a x) = π (b x)) :
    ContinuousOn (fun x => Faithful.circlePhase (a x) (b x)) S :=
  (continuousOn_circlePhase hp hf).comp (ha.prodMk hb) h

/-- **Local trivialisations**: the elements of a free orbit and of the orbits near it are the phases
of the values of a function. -/
theorem exists_localPhase (hπ : IsQuotientMap π) (x₀ : B) : ∃ O, IsOpen O ∧ x₀ ∈ O ∧
    ∃ u : T → ℂ, Continuous u ∧ (∀ (c : Circle) p, u (c • p) * c = u p) ∧
      ∀ ⦃p⦄, π p ∈ O → u p ≠ 0 := by
  obtain ⟨p₀, rfl⟩ := hπ.surjective x₀
  obtain ⟨u, huc, hu, hu₀⟩ := exists_equivariant (hf · p₀)
  have hpre : π ⁻¹' (π '' {p | u p ≠ 0}) = {p | u p ≠ 0} := by
    refine (subset_preimage_image _ _).antisymm' ?_
    rintro p ⟨q, hq, h⟩ h'
    obtain ⟨c, rfl⟩ := (hp _ _).1 h
    exact hq (by rw [← hu c, h', zero_mul])
  exact ⟨π '' {p | u p ≠ 0}, hπ.isOpen_preimage.1 (hpre.symm ▸ isOpen_ne_fun huc continuous_const),
    mem_image_of_mem _ (by simp [hu₀]), u, huc, hu, fun p h => hpre.subset h⟩

/-- **Local sections** of the quotient by a free action of the circle. -/
theorem exists_continuousOn_section (hπ : IsQuotientMap π) (x₀ : B) :
    ∃ (O : Set B) (s : B → T), IsOpen O ∧ x₀ ∈ O ∧ ContinuousOn s O ∧ ∀ x ∈ O, π (s x) = x := by
  obtain ⟨O, hO, hx₀, u, huc, hu, hu₀⟩ := exists_localPhase hp hf hπ x₀
  have hsmul : ∀ (c : Circle) p, π (c • p) = π p := fun c p => ((hp p _).2 ⟨c, rfl⟩).symm
  let s : B → T := fun x =>
    direction (u (Function.surjInv hπ.surjective x)) • Function.surjInv hπ.surjective x
  have hs : ∀ p ∈ π ⁻¹' O, s (π p) = direction (u p) • p := fun p hpO => by
    obtain ⟨c, hc⟩ := (hp _ _).1 (Function.surjInv_eq hπ.surjective (π p)).symm
    show direction (u (Function.surjInv hπ.surjective (π p))) •
      Function.surjInv hπ.surjective (π p) = _
    rw [← hc, direction_eq_mul hu (hu₀ hpO) c, ← mul_smul, mul_comm]
  refine ⟨O, s, hO, hx₀, ?_, fun x hx => ?_⟩
  · refine (hπ.continuousOn_isOpen_iff hO).2 (ContinuousOn.congr ?_ hs)
    exact ContinuousOn.smul (continuousOn_direction.comp huc.continuousOn fun p hpO => hu₀ hpO)
      continuousOn_id
  · obtain ⟨p, rfl⟩ := hπ.surjective x
    rw [hs p hx, hsmul]

end FurtherTheory.Faithful
