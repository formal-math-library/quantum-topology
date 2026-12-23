/-
Holomorphic disks between the real axis and the punctured unit circle, and their moduli spaces.
-/
import Canon.Lemmas.HeegaardFloer.BigonDisk
import Canon.Lemmas.HeegaardFloer.BigonUnique
import Canon.Lemmas.HeegaardFloer.StandardPath
import Canon.Lemmas.HeegaardFloer.WhitneyTranslation

/-!
# The moduli spaces of the bigon

In the complex plane, seen as its own first symmetric product, take the real axis and the unit
circle without the point `-i`.  They meet at `-1` and `1`, and for the standard complex
structure the holomorphic disks between them are known:

* the bigon map `HeegaardFloer.bigonDisk` of the disk onto the upper half disk is a holomorphic
  Whitney disk from `-1` to `1`, and every holomorphic Whitney disk from `-1` to `1` is a
  translate of it (`HeegaardFloer.PlaneModel.isTranslate_bigonDisk_of_differentiableOn`);
* there is no holomorphic Whitney disk from `1` to `-1`
  (`HeegaardFloer.PlaneModel.not_differentiableOn_of_isWhitneyDisk_reversed`).

So the unparametrised moduli space of the class of the bigon is one point, and the moduli spaces
of all other classes from `-1` to `1`, and of all classes from `1` to `-1`, are empty.

Translates of disks form an equivalence relation (`HeegaardFloer.IsTranslate.refl`,
`HeegaardFloer.IsTranslate.symm`, `HeegaardFloer.IsTranslate.trans`), and a translate of a
Whitney disk lies in its class.
-/

open Set Metric Complex

open scoped Manifold

namespace HeegaardFloer

section Translate

variable {X : Type*} [TopologicalSpace X]

/-- Every map of the closed unit disk is a translate of itself. -/
theorem IsTranslate.refl (u : C(closedBall (0 : ℂ) 1, X)) : IsTranslate u u := by
  have h := isTranslate_comp_diskTranslation u (c := 0) (by simp)
  have e : u.comp (diskTranslation 0 (by simp)) = u :=
    ContinuousMap.ext fun z => by simp [diskTranslation_zero]
  rwa [e] at h

/-- A translate of a translate of a map is a translate of the map. -/
theorem IsTranslate.trans {u v w : C(closedBall (0 : ℂ) 1, X)} (huv : IsTranslate u v)
    (hvw : IsTranslate v w) : IsTranslate u w := by
  obtain ⟨c, hc, rfl⟩ := huv.exists_eq_comp_diskTranslation
  obtain ⟨d, hd, rfl⟩ := hvw.exists_eq_comp_diskTranslation
  have h := isTranslate_comp_diskTranslation u (abs_add_div_one_add_mul_lt hc hd)
  have e : u.comp (diskTranslation ((c + d) / (1 + c * d)) (abs_add_div_one_add_mul_lt hc hd)) =
      (u.comp (diskTranslation c hc)).comp (diskTranslation d hd) :=
    ContinuousMap.ext fun z => by simp [diskTranslation_comp hc hd]
  rwa [e] at h

/-- If a map is a translate of another, then the other is a translate of it. -/
theorem IsTranslate.symm {u v : C(closedBall (0 : ℂ) 1, X)} (huv : IsTranslate u v) :
    IsTranslate v u := by
  obtain ⟨c, hc, rfl⟩ := huv.exists_eq_comp_diskTranslation
  have hc' : |-c| < 1 := by rwa [abs_neg]
  have h := isTranslate_comp_diskTranslation (u.comp (diskTranslation c hc)) hc'
  have e : (u.comp (diskTranslation c hc)).comp (diskTranslation (-c) hc') = u :=
    ContinuousMap.ext fun z => by simp [diskTranslation_neg_comp hc]
  rwa [e] at h

/-- Translates of each other have the same translates. -/
theorem IsTranslate.setOf_eq {u v : C(closedBall (0 : ℂ) 1, X)} (huv : IsTranslate u v) :
    {w | IsTranslate v w} = {w | IsTranslate u w} :=
  Set.ext fun _ => ⟨fun h => huv.trans h, fun h => huv.symm.trans h⟩

/-- A Whitney disk and a translate of it that is a Whitney disk lie in the same class. -/
theorem IsTranslate.whitneyClass_eq {u v : C(closedBall (0 : ℂ) 1, X)} (huv : IsTranslate u v)
    {Tα Tβ : Set X} {x y : X} (hu : IsWhitneyDisk Tα Tβ x y u)
    (hv : IsWhitneyDisk Tα Tβ x y v) :
    (Quot.mk _ ⟨u, hu⟩ : WhitneyClass Tα Tβ x y) = Quot.mk _ ⟨v, hv⟩ := by
  obtain ⟨c, hc, rfl⟩ := huv.exists_eq_comp_diskTranslation
  exact (hu.whitneyClass_mk_comp_diskTranslation hc).symm

end Translate

namespace PlaneModel

/-- On the closed disk the extension of a disk is the disk. -/
theorem diskExtension_of_mem (u : C(closedBall (0 : ℂ) 1, ℂ)) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : diskExtension u z = u ⟨z, hz⟩ := by
  unfold diskExtension
  rw [dif_pos hz]

/-- The extension of a disk is continuous on the closed disk. -/
theorem continuousOn_diskExtension (u : C(closedBall (0 : ℂ) 1, ℂ)) :
    ContinuousOn (diskExtension u) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (closedBall (0 : ℂ) 1).domRestrict (diskExtension u) = u := by
    funext z
    exact diskExtension_of_mem u z.2
  rw [h]
  exact u.continuous

/-! ### The bigon between the real axis and the punctured circle -/

/-- The boundary conditions of a Whitney disk between the real axis and the unit circle without
the point `-i`, for its extension to the plane. -/
theorem boundary_of_isWhitneyDisk {u : C(closedBall (0 : ℂ) 1, ℂ)} {x y : ℂ}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} x y u) :
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (diskExtension u z).im = 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → ‖diskExtension u z‖ = 1 ∧ diskExtension u z ≠ -I) ∧
      diskExtension u (-I) = x ∧ diskExtension u I = y := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hmem : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.le
  refine ⟨fun z hz hre => ?_, fun z hz hre => ?_, ?_, ?_⟩
  · rw [diskExtension_of_mem u (hmem z hz)]
    exact h3 ⟨z, hmem z hz⟩ hz hre
  · rw [diskExtension_of_mem u (hmem z hz)]
    exact h4 ⟨z, hmem z hz⟩ hz hre
  · rw [diskExtension_of_mem u (hmem (-I) (by simp))]
    exact h1 ⟨-I, _⟩ rfl
  · rw [diskExtension_of_mem u (hmem I (by simp))]
    exact h2 ⟨I, _⟩ rfl

/-- Every holomorphic Whitney disk from `-1` to `1` between the real axis and the unit circle
without the point `-i` is a translate of the bigon map. -/
theorem isTranslate_bigonDisk_of_differentiableOn {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} (-1) 1 u)
    (hd : DifferentiableOn ℂ (diskExtension u) (ball 0 1)) : IsTranslate bigonDisk u := by
  obtain ⟨hα, hβ, hm, hp⟩ := boundary_of_isWhitneyDisk hu
  obtain ⟨c, hc, hf⟩ := ModelDisk.exists_eq_bigonMap_comp_diskTranslationFun
    (continuousOn_diskExtension u) hd hα hβ hm hp
  refine ⟨c, hc, fun z z' hzz' => ?_⟩
  have e := (eq_diskTranslation_iff hc z z').2 hzz'
  have h := hf z z.2
  rw [diskExtension_of_mem u z.2] at h
  rw [e]
  exact h

/-- There is no holomorphic Whitney disk from `1` to `-1` between the real axis and the unit
circle without the point `-i`. -/
theorem not_differentiableOn_of_isWhitneyDisk_reversed {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} 1 (-1) u) :
    ¬ DifferentiableOn ℂ (diskExtension u) (ball 0 1) := by
  intro hd
  obtain ⟨hα, hβ, hm, hp⟩ := boundary_of_isWhitneyDisk hu
  exact ModelDisk.not_bigon_reversed (continuousOn_diskExtension u) hd hα hβ hm hp

/-! ### The moduli spaces in the model -/

/-- The torus of the real axis in the model `ℂ^1` of the first symmetric product of the
plane. -/
abbrev realAxisTorus : Set (Fin 1 → ℂ) :=
  torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})

/-- The torus of the unit circle without the point `-i` in the model. -/
abbrev puncturedCircleTorus : Set (Fin 1 → ℂ) :=
  torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I})

/-- The standard complex structure of the model, multiplication by `i`, as a constant path of
almost complex structures. -/
noncomputable abbrev standardStructure : ℝ → (Fin 1 → ℂ) → ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) :=
  fun _ _ => (I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ

/-- The standard complex structure of the model is a smooth path of almost complex
structures. -/
theorem isAlmostComplexPath_standardStructure :
    IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ) (X := Fin 1 → ℂ) standardStructure :=
  PlaneModel.isAlmostComplexPath_smul_I 1

/-- The real axis and the unit circle without `-i`, as tori in the first symmetric product of
the plane, meet in the points `-1` and `1`. -/
theorem realAxisTorus_inter_puncturedCircleTorus :
    realAxisTorus ∩ puncturedCircleTorus = {fun _ => -1, fun _ => 1} := by
  rw [realAxisTorus, puncturedCircleTorus, torus_eq, torus_eq]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2, -⟩
    have h3 : ((p 0).re + 1) * ((p 0).re - 1) = 0 := by
      have := Complex.sq_norm (p 0)
      rw [h2, Complex.normSq_apply, h1] at this
      nlinarith
    rcases mul_eq_zero.1 h3 with h | h
    · left
      funext k
      rw [Subsingleton.elim k 0]
      exact Complex.ext (by simp; linarith) (by simp [h1])
    · right
      funext k
      rw [Subsingleton.elim k 0]
      exact Complex.ext (by simp; linarith) (by simp [h1])
  · rintro (rfl | rfl)
    · refine ⟨by simp, by simp, fun h => ?_⟩
      have := congrArg Complex.re h
      simp at this
    · refine ⟨by simp, by simp, fun h => ?_⟩
      have := congrArg Complex.re h
      simp at this

/-- In the model, the bigon map is a Whitney disk from `-1` to `1` between the real axis and
the unit circle without the point `-i`. -/
theorem isWhitneyDisk_planeDisk_bigonDisk :
    IsWhitneyDisk realAxisTorus puncturedCircleTorus (fun _ => -1) (fun _ => 1)
      (planeDisk bigonDisk) :=
  isWhitneyDisk_planeDisk_iff.2 isWhitneyDisk_bigonDisk_punctured

/-- In the model, every holomorphic Whitney disk from `-1` to `1` between the real axis and the
unit circle without the point `-i` is a translate of the bigon map. -/
theorem isTranslate_planeDisk_bigonDisk_of_isHolomorphicDisk
    {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hU : IsWhitneyDisk realAxisTorus puncturedCircleTorus (fun _ => -1) (fun _ => 1) U)
    (hh : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) standardStructure U) :
    IsTranslate (planeDisk bigonDisk) U := by
  rw [← planeDisk_eval U] at hU hh ⊢
  exact isTranslate_planeDisk_iff.2 (isTranslate_bigonDisk_of_differentiableOn
    (isWhitneyDisk_planeDisk_iff.1 hU) ((isHolomorphicDisk_planeDisk_iff _).1 hh))

/-- In the model, no Whitney disk from `1` to `-1` between the real axis and the unit circle
without the point `-i` is holomorphic. -/
theorem not_isHolomorphicDisk_of_isWhitneyDisk_reversed {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hU : IsWhitneyDisk realAxisTorus puncturedCircleTorus (fun _ => 1) (fun _ => -1) U) :
    ¬ IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) standardStructure U := by
  intro hh
  rw [← planeDisk_eval U] at hU hh
  exact not_differentiableOn_of_isWhitneyDisk_reversed (isWhitneyDisk_planeDisk_iff.1 hU)
    ((isHolomorphicDisk_planeDisk_iff _).1 hh)

/-- The class of the bigon map among the Whitney disks from `-1` to `1` between the real axis
and the unit circle without the point `-i`. -/
noncomputable def bigonClass :
    WhitneyClass realAxisTorus puncturedCircleTorus (fun _ => -1) (fun _ => 1) :=
  Quot.mk _ ⟨planeDisk bigonDisk, isWhitneyDisk_planeDisk_bigonDisk⟩

/-- The unparametrised moduli space of the class of the bigon has one point, the orbit of the
bigon map. -/
theorem unparametrizedModuli_bigonClass :
    unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) standardStructure realAxisTorus puncturedCircleTorus
        (fun _ => -1) (fun _ => 1) bigonClass =
      {{V | IsTranslate (planeDisk bigonDisk) V}} := by
  ext O
  simp only [unparametrizedModuli, moduliSpace, Set.mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨U, ⟨-, hU, -, hh⟩, rfl⟩
    exact (isTranslate_planeDisk_bigonDisk_of_isHolomorphicDisk hU hh).setOf_eq
  · rintro rfl
    exact ⟨planeDisk bigonDisk, ⟨isAlmostComplexPath_standardStructure,
      isWhitneyDisk_planeDisk_bigonDisk, rfl, isHolomorphicDisk_planeDisk_bigonDisk⟩, rfl⟩

/-- The unparametrised moduli space of the class of the bigon has exactly one point. -/
theorem ncard_unparametrizedModuli_bigonClass :
    (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) standardStructure realAxisTorus puncturedCircleTorus
      (fun _ => -1) (fun _ => 1) bigonClass).ncard = 1 := by
  rw [unparametrizedModuli_bigonClass, Set.ncard_singleton]

/-- The moduli space of every other class of disks from `-1` to `1` is empty. -/
theorem unparametrizedModuli_eq_empty_of_ne_bigonClass
    {φ : WhitneyClass realAxisTorus puncturedCircleTorus (fun _ => -1) (fun _ => 1)}
    (h : φ ≠ bigonClass) :
    unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) standardStructure realAxisTorus puncturedCircleTorus
      (fun _ => -1) (fun _ => 1) φ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro O ⟨U, ⟨-, hU, hφ, hh⟩, -⟩
  exact h (hφ.symm.trans ((isTranslate_planeDisk_bigonDisk_of_isHolomorphicDisk hU
    hh).whitneyClass_eq isWhitneyDisk_planeDisk_bigonDisk hU).symm)

/-- The moduli space of every class of disks from `1` to `-1` is empty. -/
theorem unparametrizedModuli_reversed_eq_empty
    (φ : WhitneyClass realAxisTorus puncturedCircleTorus (fun _ => 1) (fun _ => -1)) :
    unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) standardStructure realAxisTorus puncturedCircleTorus
      (fun _ => 1) (fun _ => -1) φ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro O ⟨U, ⟨-, hU, -, hh⟩, -⟩
  exact not_isHolomorphicDisk_of_isWhitneyDisk_reversed hU hh

/-- In the model, every Whitney disk from a point to itself between the real axis and the unit
circle without the point `-i` has Maslov index zero, and no other Maslov index. -/
theorem hasMaslovIndex_iff_zero_of_isWhitneyDisk {x : ℂ} {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hU : IsWhitneyDisk realAxisTorus puncturedCircleTorus (fun _ => x) (fun _ => x) U) {μ : ℤ} :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (fun _ => x) (fun _ => x) U μ ↔ μ = 0 := by
  rw [← planeDisk_eval U] at hU ⊢
  rw [hasMaslovIndex_real_puncturedCircle_iff (isWhitneyDisk_planeDisk_iff.1 hU), sub_self]
  constructor
  · intro h
    have := (mul_eq_zero.1 h).resolve_left Real.pi_ne_zero
    exact_mod_cast this
  · rintro rfl
    simp

end PlaneModel

end HeegaardFloer
