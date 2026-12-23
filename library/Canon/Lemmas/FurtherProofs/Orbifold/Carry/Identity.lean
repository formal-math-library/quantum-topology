/-
The identity of a bundle over a closed three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.NormalSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Numbers
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Slices
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.InnerMap

/-!
# The identity of a bundle

The identity is an isomorphism of a bundle over a closed three-orbifold to itself.  It carries the
orientations and the signs of all limits to themselves.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.carriesSigns_self`: orientations.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.carriesNormalSigns_self`: signs of all limits.
-/

open scoped Quaternion
open MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm carried formMap_one_apply toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsTurn

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}

/-- **The identity** is an isomorphism of each bundle to itself. -/
theorem self [I.Boundaryless] : F.IsTurn F 1 0 := by
  have h1 := isBundleMap_of_mem_gaugeGroup (F := F) (one_mem _) (U := 1)
    fun x q => by simp [LinearIsometryEquiv.symm_apply_eq]
  rw [gaugeTransform_one] at h1
  exact ⟨h1, 0, fun _ => norm_zero.le⟩

/-- The identity carries each connection to itself. -/
theorem carry_one (h : F.IsTurn F 1 0) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : h.carry A = A :=
  funext fun x => PiLp.ext fun i => by
    rw [carry_apply, PiLp.add_apply, formMap_one_apply]
    exact add_zero _

end

/-- Operators which are carried over by the identities. -/
private theorem carried_refl {X Y U W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a : X ≃L[ℝ] X} {b : Y ≃L[ℝ] Y} (ha : ∀ x, a x = x)
    (hb : ∀ y, b y = y) (S : X × U →L[ℝ] Y × W) : carried a b S = S := by
  obtain rfl : a = .refl ℝ X := ContinuousLinearEquiv.ext (funext ha)
  obtain rfl : b = .refl ℝ Y := ContinuousLinearEquiv.ext (funext hb)
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} (h : N.bundle.IsTurn N.bundle 1 0)
  (hP : ∀ A, N.bundle.IsConnection A → N.term.function (h.carry A) = N.term.function A)

theorem classes_one (s : N.CriticalClass) : h.classes hP s = s := by
  obtain ⟨A, rfl⟩ := s.exists_rep
  exact congrArg (fun A => (⟦A⟧ : N.CriticalClass)) (Subtype.ext (h.carry_one A.1))

omit [J.Boundaryless] in
private theorem variation_one (p : ℝ × N.Slice) (a : ImaginaryForm 4) :
    h.cylinder.variation p a = a :=
  toForm.injective <| PiLp.ext fun i => by
    rw [toForm_variation, formMap_one_apply]
    rfl

/-- The forms over the cylinder stay the same. -/
private theorem transfer_one :
    (∀ K, (h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
      fun _ _ => rfl).transfer.jets K = K) ∧
    ∀ f, (h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
      fun _ _ => rfl).transfer.values () f = f := by
  refine ⟨fun K => N.bundle.cylinder.imaginaryForms.injective_jetValue (Lp.ext ?_),
    fun f => Lp.ext ?_⟩
  · exact (h.cylinder.exists_jetEquiv.choose_spec.2 K).trans
      (.of_forall fun p => h.variation_one p _)
  · exact (h.cylinder.exists_lpEquiv.choose_spec f).trans
      (.of_forall fun p => h.variation_one p _)

/-- **The identity carries orientations to themselves.** -/
theorem carriesSigns_self (o : N.Signs) : h.CarriesSigns hP o o := by
  obtain ⟨h1, h2⟩ := h.transfer_one hP
  intro s t z z' hz hzz' p q L hL hi
  have key {x y : ∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass}
      (hxy : x = y) {u u'} (hu : u.1 = u'.1) : (o x).sign u L = (o y).sign u' L := by
    subst hxy
    exact congrArg (fun u => (o x).sign u L) (Subtype.ext hu)
  refine ((congrArg ((o _).sign z') (carried_refl h1 h2 L)).trans (key ?_ ?_)).trans
    (one_mul _).symm
  · rw [classes_one, classes_one]
  · refine hzz'.trans (Prod.ext rfl (funext fun p => PiLp.ext fun i => ?_))
    refine (congrArg (· i) (h.cylinder.carry_apply z.1.2 p)).trans ?_
    rw [PiLp.add_apply, formMap_one_apply]
    exact Fin.cases (add_zero _) (fun _ => add_zero _) i

/-- **The identity carries the signs of all limits to themselves.** -/
theorem carriesNormalSigns_self (D : N.NormalSigns) : h.CarriesNormalSigns hP D D := by
  obtain ⟨h1, h2⟩ := h.transfer_one hP
  obtain ⟨Ψ, h3, h4, h5⟩ := h.exists_isomorphism hP
  have h6 (K) : Ψ.jets K = K := (congrArg (fun e => e K) h3).trans (h1 K)
  have h7 (f) : Ψ.values f = f := (congrArg (fun e => e f) h4).trans (h2 f)
  have h8 : Ψ.Carries D.unitForm D.unitForm := fun f => by rw [h7, h7]
  have h9 (s : SliceDatum.Label D.unitForm) : h8.label s = s := by
    rcases s with B | C
    · exact congrArg Sum.inl (Subtype.ext ((h5 B).trans (h.carry_one B.1)))
    · exact congrArg Sum.inr (Subtype.ext (Ψ.term_eq fun K => by rw [h6, h7]))
  refine ⟨Ψ, h3, h4, h5, h8, fun s => congrArg D.degree (h9 s).symm, fun s t p q S hS hi => ?_⟩
  rw [h9, h9, one_mul]
  exact congrArg (fun S => D.signs s t S) (carried_refl h6 h7 S)

end FurtherProofs.Orbifold.QuaternionBundle.IsTurn
