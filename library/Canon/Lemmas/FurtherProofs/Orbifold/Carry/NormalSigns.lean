/-
Degrees and signs of all limits which correspond along isomorphisms of slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Labels
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Slices
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FormSigns

/-!
# Signs of all limits along isomorphisms of slices

An isomorphism of the forms over the cylinders over two closed three-orbifolds, which respects the
complex structures of two unit one-forms, carries the degrees and the signs of all limits along.  An
isomorphism of two bundles over a closed three-orbifold is an example.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.Isomorphism.CarriesNormalSigns`: degrees and signs which
  correspond.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.CarriesNormalSigns`: they correspond along an
  isomorphism of bundles.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.Isomorphism.CarriesNormalSigns.of_gauge`: **gauge
  transformations** do not matter.
-/

open scoped Quaternion

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (carried corner_carried isInvertible_carried)

/-- Operators which are carried over twice. -/
theorem carried_eq {X Y X' Y' U W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a a' : X ≃L[ℝ] X'} {b b' : Y ≃L[ℝ] Y'} {c : X ≃L[ℝ] X}
    {d : Y ≃L[ℝ] Y} (ha : ∀ x, a' x = a (c x)) (hb : ∀ y, b' y = b (d y))
    (S : X × U →L[ℝ] Y × W) : carried a' b' S = carried a b (carried c d S) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : a'.symm x.1 = c.symm (a.symm x.1) := a'.symm_apply_eq.2 (by simp [ha])
  simp [carried, Prod.map, h1, hb]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N N' : SliceDatum I}

/-- The degrees and the signs of all limits correspond along an isomorphism of the forms. -/
structure SliceDatum.Isomorphism.CarriesNormalSigns (Ψ : N.Isomorphism N') (D : N.NormalSigns)
    (D' : N'.NormalSigns) : Prop where
  carries : Ψ.Carries D.unitForm D'.unitForm
  degree_eq (s : SliceDatum.Label D.unitForm) : D.degree s = D'.degree (carries.label s)
  isMultiple (s t : SliceDatum.Label D.unitForm) :
    InstantonKnot.IsMultiple 1 (N.lines (-1) s.term t.term) (D.signs s t)
      ((D'.signs (carries.label s) (carries.label t)).carried Ψ.jets.symm Ψ.values.symm)

/-- **The degrees and the signs of all limits correspond** under an isomorphism of the bundles of a
slice. -/
def QuaternionBundle.IsTurn.CarriesNormalSigns {B : QuaternionBundle N.frame}
    {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : B.IsTurn N.bundle U b) {P : SliceTerm B}
    (hP : ∀ A, N.bundle.IsConnection A → P.function (h.carry A) = N.term.function A)
    (D : N.NormalSigns) (D' : (N.withBundle B P).NormalSigns) : Prop :=
  ∃ Ψ : N.Isomorphism (N.withBundle B P),
    Ψ.jets = (h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
      fun _ _ => rfl).transfer.jets ∧
    Ψ.values = (h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
      fun _ _ => rfl).transfer.values () ∧ (∀ A, (Ψ.critical A).1 = h.carry A.1) ∧
    Ψ.CarriesNormalSigns D D'

open SliceDatum in
/-- An isomorphism after a gauge transformation carries the same degrees and signs. -/
theorem SliceDatum.Isomorphism.CarriesNormalSigns.of_gauge {Ψ Ψ' : N.Isomorphism N'}
    {D : N.NormalSigns} {D' : N'.NormalSigns} (h : Ψ.CarriesNormalSigns D D')
    (hN : N.term.IsRegular) (γ : N.bundle.gaugeGroup)
    (hj : ∀ K, Ψ'.jets K = Ψ.jets (N.conjugateJets γ K))
    (hv : ∀ f, Ψ'.values f = Ψ.values (N.conjugateLp γ f))
    (hc : ∀ B, Ψ'.critical B = Ψ.critical (γ • B)) : Ψ'.CarriesNormalSigns D D' := by
  have hC : Ψ'.Carries D.unitForm D'.unitForm := fun f => by
    rw [hv, conjugateLp_lpStructure, h.carries, ← hv]
  have hl (s : Label D.unitForm) : hC.label s = h.carries.label (γ • s) := by
    rcases s with B | C
    · exact congrArg Sum.inl (hc B)
    · have h1 (K : N.bundle.cylinder.imaginaryForms.jets) :
          N'.line (.const ℝ (Ψ.term (conjugateTerm γ C.1))) (Ψ'.jets K) =
            Ψ'.values (N.line (.const ℝ C.1) K) := by
        rw [hj, hv]
        exact (Ψ.line_jets (β := .const ℝ (conjugateTerm γ C.1))
          (β' := .const ℝ (Ψ.term (conjugateTerm γ C.1))) (fun _ => rfl) _).trans
            (congrArg Ψ.values (line_conjugateJets γ (c := .const ℝ C.1)
              (c' := .const ℝ (conjugateTerm γ C.1))
              (fun _ => carriesTerm_conjugateTerm γ C.1) K))
      exact congrArg Sum.inr (Subtype.ext (Ψ'.term_eq h1))
  refine ⟨hC, fun s => ?_, fun s t p q S hS i => ?_⟩
  · rw [hl, ← h.degree_eq]
    exact (degree_smul hN D.areNormalSigns.hasParity D.areNormalSigns.degree_eq γ s).symm
  · have h1 := (D.areNormalSigns.isNormalLine (by norm_num)).isKept γ s t S hS i
    have h2 := h.isMultiple (γ • s) (γ • t) (carried (N.conjugateJets γ) (N.conjugateLp γ) S)
      (by rw [corner_carried]; exact Label.conjugate_mem_lines γ hS) (isInvertible_carried i)
    have h3 : ((D'.signs (hC.label s) (hC.label t)).carried Ψ'.jets.symm Ψ'.values.symm) S =
        ((D'.signs (h.carries.label (γ • s)) (h.carries.label (γ • t))).carried Ψ.jets.symm
          Ψ.values.symm) (carried (N.conjugateJets γ) (N.conjugateLp γ) S) := by
      rw [hl, hl]
      exact congrArg (fun S => D'.signs _ _ S) (carried_eq hj hv S)
    exact h3.trans (h2.trans ((one_mul _).trans h1))

end FurtherProofs.Orbifold
