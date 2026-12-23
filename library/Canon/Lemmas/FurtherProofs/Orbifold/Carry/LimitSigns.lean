/-
Degrees and signs of all limits for isomorphic bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NormalDegrees
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.NormalSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Signs

/-!
# Signs of all limits for isomorphic bundles

Let two bundles over a closed three-orbifold be isomorphic, with the same equations.  Then the
degrees and the signs of all limits for one bundle correspond to degrees and signs for the other
one, and these give the orientations which correspond.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.NormalSigns.carry`: the degrees and the signs which
  correspond under an isomorphism of the forms.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.exists_carriesNormalSigns`: **the degrees and
  the signs which correspond** under an isomorphism of the bundles.
-/

open scoped Manifold Quaternion
open Set MeasureTheory
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm IsMultiple Orients carried
  carried_symm_carried corner corner_carried hull isInvertible_carried)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

/-- The operators which are carried back. -/
private theorem corner_carried_symm {E E' F F' U W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] {a : E ≃L[ℝ] E'} {b : F ≃L[ℝ] F'}
    {D : E →L[ℝ] F} {D' : E' →L[ℝ] F'} (h : ∀ x, D' (a x) = b (D x)) {S : E' × U →L[ℝ] F' × W}
    (hS : corner S = D') : corner (carried a.symm b.symm S) = D := by
  rw [corner_carried, hS]
  ext x
  simp [h]

namespace SliceDatum

section

variable {N N' : SliceDatum (𝓡 3)} {Ψ : N.Isomorphism N'} (D : N.NormalSigns) {v : N'.UnitForm}
  (h : Ψ.Carries D.unitForm v) (hN : N.term.IsRegular)

/-- The degrees and the signs of all limits which correspond to given ones. -/
def NormalSigns.carry : N'.NormalSigns where
  unitForm := v
  degree s := D.degree (h.symm.label s)
  degree_inr _ := D.degree_inr _
  signs s t := (D.signs (h.symm.label s) (h.symm.label t)).carried Ψ.jets Ψ.values
  areNormalSigns := h.symm.areNormalSigns hN D.areNormalSigns

omit D in
private theorem term_symm_term (β : N.ZeroTerm) : Ψ.symm.term (Ψ.term β) = β :=
  Ψ.symm.term_eq fun K => by
    obtain ⟨K, rfl⟩ := Ψ.jets.surjective K
    have h1 : N'.line (.const ℝ (Ψ.term β)) (Ψ.jets K) = Ψ.values (N.line (.const ℝ β) K) :=
      Ψ.line_jets (fun _ => rfl) K
    exact (congrArg _ (Ψ.jets.symm_apply_apply K)).trans
      (((congrArg Ψ.values.symm h1).trans (Ψ.values.symm_apply_apply _)).symm)

omit D in
private theorem symm_label_label {u : N.UnitForm} (h : Ψ.Carries u v) (s : Label u) :
    h.symm.label (h.label s) = s := by
  rcases s with B | C
  · exact congrArg Sum.inl (Ψ.critical.symm_apply_apply B)
  · exact congrArg Sum.inr (Subtype.ext (term_symm_term C.1))

/-- **The degrees and the signs correspond.** -/
theorem NormalSigns.carriesNormalSigns_carry : Ψ.CarriesNormalSigns D (D.carry h hN) where
  carries := h
  degree_eq s := congrArg D.degree (symm_label_label h s).symm
  isMultiple s t := by
    have h2 (σ : BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)) :
        (σ.carried Ψ.jets Ψ.values).carried Ψ.jets.symm Ψ.values.symm = σ :=
      congrArg BorderFunction.mk (funext fun p => funext fun q => funext fun S =>
        congrArg σ.toFun (carried_symm_carried S))
    exact ((h2 _).trans (congrArg₂ D.signs (symm_label_label h s)
      (symm_label_label h t))).symm ▸ IsMultiple.refl _ _

end

end SliceDatum

namespace QuaternionBundle.IsTurn

open SliceDatum

variable {N : SliceDatum (𝓡 3)} {B : QuaternionBundle N.frame}
  {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (h : B.IsTurn N.bundle U b) {P : SliceTerm B}
  (hP : ∀ A, N.bundle.IsConnection A → P.function (h.carry A) = N.term.function A)
  {o : N.Signs} {o' : (N.withBundle B P).Signs} (ho : h.CarriesSigns hP o o')

include ho in
/-- The signs at connections which correspond. -/
private theorem sign_eq {a : N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ]
      B.cylinder.imaginaryForms.jets} {c : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume}
    (ha : a = (h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
      fun _ _ => rfl).transfer.jets)
    (hc : c = (h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
      fun _ _ => rfl).transfer.values ())
    {s t : N.CriticalClass} {A : ℝ × N.Slice → FormSpace}
    (hA : A ∈ N.cylinder.withLimits (limits s t)) {s' t' : (N.withBundle B P).CriticalClass}
    (hs : h.classes hP s = s') (ht : h.classes hP t = t')
    (hA' : h.cylinder.carry A ∈ (N.withBundle B P).cylinder.withLimits (limits s' t')) {p q : ℕ}
    {S : B.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin q → ℝ)}
    (hS : corner S = (((N.withBundle B P).family Unit).problem fun _ _ => ()).fieldOperator
      ((), h.cylinder.carry A)) (hi : S.IsInvertible) :
    corner (carried a.symm c.symm S) =
        ((N.family Unit).problem fun _ _ => ()).fieldOperator ((), A) ∧
      (o' (limits s' t')).sign ⟨((), h.cylinder.carry A), hA'⟩ S =
        (o (limits s t)).sign ⟨((), A), hA⟩ (carried a.symm c.symm S) := by
  subst hs ht ha hc
  have h1 := h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
    fun _ _ => rfl
  have h2 := corner_carried_symm (h1.fieldOperator_carry ((), A)) hS
  have hi' := isInvertible_carried (a := h1.transfer.jets.symm)
    (b := (h1.transfer.values ()).symm) hi
  have h3 := ho s t ⟨((), A), hA⟩ ⟨((), h.cylinder.carry A), hA'⟩
    ((N.family Unit).isField_of_isInvertible h2 hi') rfl h2 hi'
  have h4 : carried h1.transfer.jets (h1.transfer.values ())
      (carried h1.transfer.jets.symm (h1.transfer.values ()).symm S) = S :=
    carried_symm_carried (a := h1.transfer.jets.symm) (b := (h1.transfer.values ()).symm) S
  exact ⟨h2, (congrArg (fun S => (o' (limits _ _)).sign ⟨((), h.cylinder.carry A), hA'⟩ S)
    h4).symm.trans (h3.trans (one_mul _))⟩

/-- The degrees and the signs which correspond give the orientations which correspond. -/
private theorem gives_carry {Ψ : N.Isomorphism (N.withBundle B P)}
    (hj : Ψ.jets = (h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
      fun _ _ => rfl).transfer.jets)
    (hv : Ψ.values = (h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
      fun _ _ => rfl).transfer.values ()) (hc : ∀ A, (Ψ.critical A).1 = h.carry A.1)
    {D : N.NormalSigns} {v : (N.withBundle B P).UnitForm} (hΨ : Ψ.Carries D.unitForm v)
    (hN : N.term.IsRegular) {d : N.CriticalClass → ZMod 2} (hD : D.Gives d o)
    {d' : (N.withBundle B P).CriticalClass → ZMod 2} (hd : ∀ s, d' (h.classes hP s) = d s)
    (ho : h.CarriesSigns hP o o') : (D.carry hΨ hN).Gives d' o' := by
  have hc' (C) : h.classes hP ⟦C⟧ = ⟦Ψ.critical C⟧ :=
    congrArg (fun A => (⟦A⟧ : (N.withBundle B P).CriticalClass)) (Subtype.ext (hc C).symm)
  have h0 := (D.carry hΨ hN).areNormalSigns
  have hl (C) : hΨ.symm.label (.inl (Ψ.critical C)) = .inl C :=
    congrArg Sum.inl (Ψ.critical.symm_apply_apply C)
  refine ⟨fun C => ?_, h0.isNormalLine (by norm_num), fun s t => ?_,
    fun C C' A hA hn p q S hS hi => ?_⟩
  · obtain ⟨C, rfl⟩ := Ψ.critical.surjective C
    rw [← hc', hd, ← hD.degree_inl]
    exact congrArg D.degree (hl C)
  · exact (congrArg (fun L => Orients (hull L) ((D.carry hΨ hN).signs s t)) lines_neg).mpr
      (h0.orients t s)
  · obtain ⟨C, rfl⟩ := Ψ.critical.surjective C
    obtain ⟨C', rfl⟩ := Ψ.critical.surjective C'
    obtain ⟨A, rfl⟩ := h.cylinder.carry.surjective A
    have hA₀ : A ∈ N.cylinder.withLimits (limits ⟦C⟧ ⟦C'⟧) :=
      (h.carry_mem_withLimits_limits hP).1 (by rwa [hc', hc'])
    obtain ⟨h1, h2⟩ := h.sign_eq hP ho hj hv hA₀ (hc' C) (hc' C') hA hS hi
    refine h2.trans ((hD.isNormal.sign_eq C C' hA₀ ((h.carry_mem_near_cylinder (hc C) (hc C')).1 hn)
      h1 (isInvertible_carried hi)).trans ?_)
    exact (congrArg₂ (fun s t => D.signs s t (carried Ψ.jets.symm Ψ.values.symm S)) (hl C')
      (hl C)).symm

/-- **The degrees and the signs which correspond** exist for each one-form with the same complex
structure, and they give the orientations which correspond. -/
theorem exists_carriesNormalSigns (hN : N.term.IsRegular) {D : N.NormalSigns}
    {d : N.CriticalClass → ZMod 2} (hD : D.Gives d o) {v : (N.withBundle B P).UnitForm}
    (hv : v.toFun =ᵐ[N.frame.volume] D.unitForm.toFun)
    {d' : (N.withBundle B P).CriticalClass → ZMod 2} (hd : ∀ s, d' (h.classes hP s) = d s)
    (ho : h.CarriesSigns hP o o') : ∃ D' : (N.withBundle B P).NormalSigns, D'.unitForm = v ∧
      D'.Gives d' o' ∧ h.CarriesNormalSigns hP D D' := by
  obtain ⟨Ψ, h1, h2, h3⟩ := h.exists_isomorphism hP
  have h4 : Ψ.Carries D.unitForm v := by
    refine SliceDatum.Isomorphism.carries_of_toFun_ae_eq h (fun f => ?_) hv
    rw [h2]
    exact h.cylinder.exists_lpEquiv.choose_spec f
  exact ⟨D.carry h4 hN, rfl, h.gives_carry hP h1 h2 h3 h4 hN hD hd ho, Ψ, h1, h2, h3,
    D.carriesNormalSigns_carry h4 hN⟩

end QuaternionBundle.IsTurn

end FurtherProofs.Orbifold
