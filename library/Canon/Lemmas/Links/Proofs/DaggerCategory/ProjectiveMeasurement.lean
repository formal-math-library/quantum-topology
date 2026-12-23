import Canon.Lemmas.SharedLemmasB.ConjugateLinearDaggers
import Canon.Lemmas.TensorCat.Measurement.Protocol
import Canon.Published.DaggerCategory.ProjectiveMeasurement
import Mathlib.LinearAlgebra.Trace

/-!
# Projective measurements on an object of a dagger category

`TensorCat.Measurement.IsMeasurement meas` asks that, for each measurement `g`, the endomorphisms
`meas g z` are self-adjoint idempotents whose sum is the identity.
`Published.DaggerCategory.IsProjectionValuedMeasure` asks moreover that different ones among them
have composite zero. If the endomorphisms of the object form a finite-dimensional space, as in a
fusion category, this follows from the other conditions, so that the two notions agree. In general
it does not follow.

## Main results

* `Published.Links.ProjectiveMeasurement.isMeasurement_iff`: the two notions agree if the
  endomorphisms form a finite-dimensional space.
* `Published.Links.ProjectiveMeasurement.forall_isProjectionValuedMeasure_iff`: without this
  condition they differ by the orthogonality of the projections.
* `Published.Links.ProjectiveMeasurement.isMeasurement_iff_two_outcomes`: without this condition
  the first notion says that each projection and its complement form a projective measurement, and
  that the sums are the identity.
* `Published.Links.ProjectiveMeasurement.exists_not_isProjectionValuedMeasure`: the difference is
  real, for a single measurement with four outcomes.
-/

universe v u

open CategoryTheory TensorCat.Measurement

namespace Published.Links.ProjectiveMeasurement

/-- Idempotent linear maps on a finite-dimensional space over a field of characteristic zero whose
sum is the identity annihilate each other: by the traces, the dimensions of their ranges add up to
the dimension of the space, so that the ranges are independent. -/
theorem comp_eq_zero_of_sum_eq_one {k V ι : Type*} [Field k] [CharZero k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [Fintype ι] {p : ι → Module.End k V}
    (hp : ∀ i, p i * p i = p i) (hs : ∑ i, p i = 1) {i j : ι} (hij : i ≠ j) : p i * p j = 0 := by
  classical
  let Φ : ((i : ι) → LinearMap.range (p i)) →ₗ[k] V :=
    ∑ i, (LinearMap.range (p i)).subtype ∘ₗ LinearMap.proj i
  have hΦ (w : (i : ι) → LinearMap.range (p i)) : Φ w = ∑ i, (w i : V) := by simp [Φ]
  have hsum (v : V) : ∑ i, p i v = v := by
    rw [← LinearMap.sum_apply, hs, Module.End.one_apply]
  have hsurj : Function.Surjective Φ := fun v =>
    ⟨fun i => ⟨p i v, LinearMap.mem_range_self _ v⟩, (hΦ _).trans (hsum v)⟩
  have hdim : Module.finrank k ((i : ι) → LinearMap.range (p i)) = Module.finrank k V := by
    have h1 (i : ι) : (Module.finrank k (LinearMap.range (p i)) : k) = LinearMap.trace k V (p i) :=
      (LinearMap.IsProj.trace ⟨fun x => LinearMap.mem_range_self _ x, by
        rintro _ ⟨x, rfl⟩; exact LinearMap.congr_fun (hp i) x⟩).symm
    have h2 : LinearMap.trace k V (∑ i, p i) = Module.finrank k V := by
      rw [hs, LinearMap.trace_one]
    rw [Module.finrank_pi_fintype]
    refine Nat.cast_injective (R := k) ?_
    rw [Nat.cast_sum, ← h2, map_sum]
    exact Finset.sum_congr rfl fun i _ => h1 i
  have hinj : Function.Injective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj
  ext v
  have h := @hinj (fun i => ⟨p i (p j v), LinearMap.mem_range_self _ _⟩)
    (Pi.single j ⟨p j v, LinearMap.mem_range_self _ v⟩) (by
      rw [hΦ, hΦ, hsum, Finset.sum_eq_single j]
      · simp
      · intro l _ hl
        simp [hl]
      · simp)
  simpa [hij] using congrArg Subtype.val (congrFun h i)

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [D : TensorCat.DaggerCategory C]
  {Γ Z : Type*} [Fintype Z] {Y : C}

/-- The families of `Published.DaggerCategory.IsProjectionValuedMeasure` are the families of
`TensorCat.Measurement.IsMeasurement` whose different members have composite zero. -/
theorem forall_isProjectionValuedMeasure_iff (meas : Γ → Z → (Y ⟶ Y)) :
    letI := (SharedLemmasB.daggerEquiv C D).1
    (∀ g, DaggerCategory.IsProjectionValuedMeasure (A := Y) (meas g)) ↔
      IsMeasurement meas ∧ ∀ g z z', z ≠ z' → meas g z ≫ meas g z' = 0 :=
  letI := (SharedLemmasB.daggerEquiv C D).1
  ⟨fun h => ⟨⟨fun g => (h g).isSelfAdjointHom, fun g => (h g).idem, fun g => (h g).complete⟩,
    fun g _ _ hz => (h g).ortho hz.symm⟩,
    fun h g => ⟨⟨⟨h.1.comp_self g, fun _ _ hz => h.2 g _ _ hz.symm⟩, h.1.sum_eq g⟩,
      h.1.dagger_eq g⟩⟩

/-- On every object, `TensorCat.Measurement.IsMeasurement` says that each of the projections forms
with its complement a projective measurement with two outcomes,
`Published.DaggerCategory.IsProjectionValuedMeasure`, and that the projections of one measurement
add up to the identity. -/
theorem isMeasurement_iff_two_outcomes (meas : Γ → Z → (Y ⟶ Y)) :
    letI := (SharedLemmasB.daggerEquiv C D).1
    IsMeasurement meas ↔
      (∀ g z, DaggerCategory.IsProjectionValuedMeasure (A := Y) ![meas g z, 𝟙 Y - meas g z]) ∧
        ∀ g, ∑ z, meas g z = 𝟙 Y := by
  let := (SharedLemmasB.daggerEquiv C D).1
  refine ⟨fun h => ⟨fun g z => ?_, h.sum_eq⟩, fun h =>
    ⟨fun g z => (h.1 g z).isSelfAdjointHom 0, fun g z => (h.1 g z).idem 0, h.2⟩⟩
  have h1 : D.dagger (𝟙 Y - meas g z) = 𝟙 Y - meas g z := by
    rw [map_sub, h.dagger_eq g z]
    exact congrArg (· - meas g z) ((SharedLemmasB.daggerEquiv C D).1.dagger_id Y)
  have h2 : (𝟙 Y - meas g z) ≫ (𝟙 Y - meas g z) = 𝟙 Y - meas g z := by
    simp [h.comp_self g z]
  have h3 := (forall_isProjectionValuedMeasure_iff (Γ := Unit)
    fun _ => ![meas g z, 𝟙 Y - meas g z]).2
    ⟨⟨fun _ i => ?_, fun _ i => ?_, fun _ => ?_⟩, fun _ i j hij => ?_⟩
  · exact h3 ()
  · fin_cases i
    exacts [h.dagger_eq g z, h1]
  · fin_cases i
    exacts [h.comp_self g z, h2]
  · simp
  · fin_cases i <;> fin_cases j <;> simp [h.comp_self g z] at hij ⊢

/-- **Projective measurements.** On an object whose endomorphisms form a finite-dimensional space,
`TensorCat.Measurement.IsMeasurement` holds for a family of measurements exactly when each of them
satisfies `Published.DaggerCategory.IsProjectionValuedMeasure`. -/
theorem isMeasurement_iff [FiniteDimensional ℂ (Y ⟶ Y)] (meas : Γ → Z → (Y ⟶ Y)) :
    letI := (SharedLemmasB.daggerEquiv C D).1
    IsMeasurement meas ↔ ∀ g, DaggerCategory.IsProjectionValuedMeasure (A := Y) (meas g) := by
  rw [forall_isProjectionValuedMeasure_iff]
  refine ⟨fun h => ⟨h, fun g z z' hz => ?_⟩, And.left⟩
  have h1 := comp_eq_zero_of_sum_eq_one (p := fun z => Linear.rightComp ℂ Y (meas g z))
    (fun z => LinearMap.ext fun f => by simp [h.comp_self g z]) (LinearMap.ext fun f => by
      simp [← Preadditive.comp_sum, h.sum_eq g]) hz.symm
  simpa using LinearMap.congr_fun h1 (𝟙 Y)

end

/-- A complex linear category with one object. An endomorphism is a pair of linear maps on the space
of all functions `ℂ → ℂ`; the second maps are composed in the opposite order, and scalars act on
them by their conjugates, so that the exchange of the two maps is a dagger. -/
structure Exchange

instance : Category Exchange where
  Hom _ _ := Module.End ℂ (ℂ → ℂ) × Module.End ℂ (ℂ → ℂ)
  id _ := 1
  comp f g := (g.1 * f.1, f.2 * g.2)

instance : Preadditive Exchange where
  homGroup _ _ := inferInstanceAs (AddCommGroup (Module.End ℂ (ℂ → ℂ) × Module.End ℂ (ℂ → ℂ)))
  add_comp _ _ _ f g h := Prod.ext (mul_add h.1 f.1 g.1) (add_mul f.2 g.2 h.2)
  comp_add _ _ _ f g h := Prod.ext (add_mul g.1 h.1 f.1) (mul_add f.2 g.2 h.2)

instance : Linear ℂ Exchange where
  homModule _ _ := @Prod.instModule ℂ (Module.End ℂ (ℂ → ℂ)) (Module.End ℂ (ℂ → ℂ)) _ _ _ _
    (Module.compHom _ (starRingEnd ℂ))
  smul_comp _ _ _ c f g := Prod.ext (mul_smul_comm c g.1 f.1) (smul_mul_assoc (star c) f.2 g.2)
  comp_smul _ _ _ f c g := Prod.ext (smul_mul_assoc c g.1 f.1) (mul_smul_comm (star c) f.2 g.2)

instance : TensorCat.DaggerCategory Exchange where
  dagger :=
    { toFun := fun f => (f.2, f.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun c f => Prod.ext rfl (congrArg (· • f.1) (star_star c).symm) }
  dagger_comp _ _ := rfl
  dagger_dagger _ := rfl

/-- The linear map that sends `f` to the function `x ↦ a x * (f x + c * f (r x))`. -/
def reflect (a r : ℂ → ℂ) (c : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f x := a x * (f x + c * f (r x))
  map_add' f g := funext fun x => by simp only [Pi.add_apply]; ring
  map_smul' b f := funext fun x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The map `reflect a r c` is idempotent if `r` is an involution, `a x + a (r x) = 1` for all `x`,
and `c` is a sign. -/
theorem reflect_mul_self {a r : ℂ → ℂ} {c : ℂ} (hr : ∀ x, r (r x) = x)
    (ha : ∀ x, a x + a (r x) = 1) (hc : c * c = 1) :
    reflect a r c * reflect a r c = reflect a r c := by
  refine LinearMap.ext fun f => funext fun x => ?_
  change a x * (a x * (f x + c * f (r x)) + c * (a (r x) * (f (r x) + c * f (r (r x))))) =
    a x * (f x + c * f (r x))
  rw [hr]
  linear_combination a x * (f x + c * f (r x)) * ha x + a x * a (r x) * f x * hc

/-- Four self-adjoint idempotents of the category `Exchange` have the sum `1`, although two of them
have a composite other than zero: a family of `TensorCat.Measurement.IsMeasurement` that does not
satisfy `Published.DaggerCategory.IsProjectionValuedMeasure`. -/
theorem exists_not_isProjectionValuedMeasure :
    letI := (SharedLemmasB.daggerEquiv Exchange inferInstance).1
    ∃ meas : Unit → Fin 4 → (Exchange.mk ⟶ Exchange.mk), IsMeasurement meas ∧
      ¬ DaggerCategory.IsProjectionValuedMeasure (A := Exchange.mk) (meas ()) := by
  let p : Fin 4 → Module.End ℂ (ℂ → ℂ) :=
    ![reflect id (1 - ·) 1, reflect id (1 - ·) (-1), reflect (1 / 2 - ·) Neg.neg 1,
      reflect (1 / 2 - ·) Neg.neg (-1)]
  have hp (i : Fin 4) : p i * p i = p i := by
    fin_cases i
    · exact reflect_mul_self (by simp) (by simp) (by simp)
    · exact reflect_mul_self (by simp) (by simp) (by simp)
    · exact reflect_mul_self (by simp) (by intro; ring) (by simp)
    · exact reflect_mul_self (by simp) (by intro; ring) (by simp)
  have hs : ∑ i, p i = 1 := by
    refine LinearMap.ext fun f => funext fun x => ?_
    rw [LinearMap.sum_apply, Finset.sum_apply, Fin.sum_univ_four]
    change x * (f x + 1 * f (1 - x)) + x * (f x + -1 * f (1 - x)) +
      (1 / 2 - x) * (f x + 1 * f (-x)) + (1 / 2 - x) * (f x + -1 * f (-x)) = f x
    ring
  refine ⟨fun _ i => (p i, p i), ⟨fun _ _ => rfl, fun _ i => Prod.ext (hp i) (hp i), fun _ =>
    Prod.ext (Prod.fst_sum.trans hs) (Prod.snd_sum.trans hs)⟩, fun h => ?_⟩
  have h1 : p 0 * p 2 = 0 := congrArg Prod.fst (h.ortho (i := 0) (j := 2) (by decide))
  have h2 : (1 : ℂ) * ((1 / 2 - 1) * (1 ^ 2 + 1 * (-1) ^ 2) +
      1 * ((1 / 2 - (1 - 1)) * ((1 - 1) ^ 2 + 1 * (-(1 - 1)) ^ 2))) = 0 :=
    congrFun (LinearMap.congr_fun h1 (· ^ 2)) 1
  norm_num at h2

end Published.Links.ProjectiveMeasurement
