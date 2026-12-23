/-
Orientations for isomorphic bundles over a closed three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NormalSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NormalSystems
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Labels
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Numbers
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Slices
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UniqueSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UnitForms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedLabels

/-!
# Orientations for isomorphic bundles

Let two bundles over a closed three-orbifold be isomorphic, and let perturbations of the
Chern-Simons functions have the same values at corresponding connections. Then the coherent
orientations in normal form for one bundle correspond to coherent orientations in normal form for
the other one.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.IsImage.isTurned`: signs which correspond at one
  gauge transform of each connection correspond.
* `FurtherProofs.Orbifold.FloerSlice.exists_carriesSigns`: **the orientations** which correspond.
-/

open scoped Manifold Quaternion
open Set MeasureTheory
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm IsMultiple IsOperatorClass Orients
  carried carried_symm_carried corner corner_carried hull isInvertible_carried liftForm
  map_inv_of_map_mul subset_hull)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

/-- Signs which are equal for some of the operators are equal for all. -/
private theorem isMultiple_one_of_subset {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {𝒟 𝒟' : Set (E →L[ℝ] F)} {σ τ : BorderFunction E F} (h : 𝒟 ⊆ 𝒟') (hσ : Orients 𝒟' σ)
    (hτ : Orients 𝒟' τ) (h𝒟 : IsOperatorClass 𝒟) (h1 : IsMultiple 1 𝒟 σ τ) :
    IsMultiple 1 𝒟' σ τ := fun p q S hS hi => by
  obtain ⟨_, _, S₀, hS₀, i₀⟩ := h𝒟.exists_isInvertible
  have h2 := (hσ.mul_eq_sign hS (h hS₀) hi i₀).trans (hτ.mul_eq_sign hS (h hS₀) hi i₀).symm
  rw [h1 S₀ hS₀ i₀, one_mul] at h2
  have h3 : σ S₀ ≠ 0 := fun h0 => by simpa [h0] using hσ.mul_self (h hS₀) i₀
  rw [one_mul]
  exact (mul_right_cancel₀ h3 h2).symm

/-- Operators which are carried over in two ways. -/
private theorem carried_comm {E E' F F' U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a : E ≃L[ℝ] E'} {b : F ≃L[ℝ] F'} {c : E ≃L[ℝ] E}
    {d : F ≃L[ℝ] F} {c' : E' ≃L[ℝ] E'} {d' : F' ≃L[ℝ] F'} (hc : ∀ x, c' (a x) = a (c x))
    (hd : ∀ y, d' (b y) = b (d y)) (S : E × U →L[ℝ] F × W) :
    carried c' d' (carried a b S) = carried a b (carried c d S) := by
  have h1 (x : E') : a.symm (c'.symm x) = c.symm (a.symm x) := by
    obtain ⟨x, rfl⟩ := c'.surjective x
    obtain ⟨x, rfl⟩ := a.surjective x
    rw [c'.symm_apply_apply, a.symm_apply_apply, hc, a.symm_apply_apply, c.symm_apply_apply]
  exact ContinuousLinearMap.ext fun x => by simp [carried, Prod.map, h1, hd]

/-- The operators which are carried over. -/
private theorem corner_carried_of_eq {E E' F F' U W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] {a : E ≃L[ℝ] E'} {b : F ≃L[ℝ] F'}
    {D : E →L[ℝ] F} {D' : E' →L[ℝ] F'} (h : ∀ x, D' (a x) = b (D x)) {S : E × U →L[ℝ] F × W}
    (hS : corner S = D) : corner (carried a b S) = D' := by
  rw [corner_carried, hS]
  ext x
  simp [← h]

namespace QuaternionBundle.IsTurn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F F' : QuaternionBundle T}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace} {h : F'.IsTurn F U b} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ}
  {P' : Family F' Λ}

omit [FiniteDimensional ℝ Λ] in
/-- **The signs are carried along** if this is so at one gauge transform of each connection. -/
theorem IsImage.isTurned (hP : h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ()))
    {a : F.imaginaryForms.jets ≃L[ℝ] F'.imaginaryForms.jets} (ha : a = hP.transfer.jets)
    {c : Λ → Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hc : c = hP.transfer.values) {S S' : Set (M → FormSpace)} {o : P.Signs S} {o' : P'.Signs S'}
    (ho : o.IsInvariant) (ho' : o'.IsInvariant)
    {S₀ : Set (M → FormSpace)} (hS : ∀ A ∈ S, F.theory.IsField A → ∃ g : F.boundedGaugeGroup,
      F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A ∈ S₀) (hS₀ : S₀ ⊆ S)
    (hS' : ∀ A ∈ S₀, h.carry A ∈ S') (H : ∀ (A) (hA : A ∈ S₀) (l : Λ) {p q : ℕ}
      {L : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
        Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)},
      corner L = (P.problem fun _ _ => ()).fieldOperator (l, A) → L.IsInvertible →
      corner (carried a (c l) L) = (P'.problem fun _ _ => ()).fieldOperator (l, h.carry A) →
      o'.sign ⟨(l, _), hS' A hA⟩ (carried a (c l) L) = o.sign ⟨(l, _), hS₀ hA⟩ L) :
    hP.transfer.isomorphism.IsTurned o o' 1 := by
  subst ha hc
  rintro ⟨⟨l, A⟩, hA⟩ ⟨z', hz'⟩ hF rfl p q L hL hi
  obtain ⟨g, hg⟩ := hS A hA hF
  obtain ⟨g', hg'⟩ := h.exists_boundedGaugeGroup g
  have h0 : h.carry (F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) =
      F'.gaugeTransform (fun x => (g'.1.1 x)⁻¹) (h.carry A) :=
    (h.gaugeTransform_carry (inv_mem_gaugeGroup g.1.2)
      (fun x => by rw [hg', map_inv_of_map_mul (h.symm_mul x)]) A).symm
  have h1 : corner (carried (conjugateJets g) (conjugateLp g.1).toContinuousLinearEquiv L) =
      (P.problem fun _ _ => ()).fieldOperator (l, F.gaugeTransform (fun x => (g.1.1 x)⁻¹) A) :=
    corner_carried_of_eq (P.fieldOperator_gaugeTransform g (l, A)) hL
  have h2 : corner (carried hP.transfer.jets (hP.transfer.values l) L) =
      (P'.problem fun _ _ => ()).fieldOperator (l, h.carry A) :=
    corner_carried_of_eq (hP.fieldOperator_carry (l, A)) hL
  have h3 := ho g ⟨(l, A), hA⟩ ⟨(l, _), hS₀ hg⟩ hF rfl hL hi
  have h4 := ho' g' ⟨(l, h.carry A), hz'⟩ ⟨(l, _), hS' _ hg⟩ (h.isField_carry.2 hF)
    (Prod.ext rfl h0) h2 (isInvertible_carried hi)
  have h5 := carried_comm (c := conjugateJets g) (d := (conjugateLp g.1).toContinuousLinearEquiv)
    (c' := conjugateJets g') (d' := (conjugateLp g'.1).toContinuousLinearEquiv)
    (hP.transfer.conjugateJets_jets h.symm_mul hg' h.toForm_variation)
    (hP.transfer.conjugateLp_values (l := l) h.symm_mul hg' fun _ _ => rfl) L
  exact h4.symm.trans ((congrArg (o'.sign _) h5).trans ((H _ hg l h1 (isInvertible_carried hi)
    (corner_carried_of_eq (hP.fieldOperator_carry (l, _)) h1)).trans (h3.trans (one_mul _).symm)))

end QuaternionBundle.IsTurn

open SliceDatum in
/-- The signs of the linearised equations at connections with given limits. -/
private theorem SliceDatum.AreNormalSigns.sign_eq {N : SliceDatum (𝓡 3)} (hN : N.term.IsRegular)
    {v : N.UnitForm} {d : Label v → ZMod 2} {σ σ' : Label v → Label v → BorderFunction
      N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    (h : AreNormalSigns d σ) (h' : AreNormalSigns d σ')
    (hσ : ∀ s t, IsMultiple 1 (N.lines (-1) s.term t.term) (σ s t) (σ' s t)) {o : N.Signs}
    (ho : ∀ x : ∀ j, {B // (Sum.elim (fun _ : Fin 1 => N)
        (fun _ : Fin 1 => N) j).term.IsCritical B}, ((N.cylinder.nearSigns o univ x).comap
          (continuous_subtype_val (p := fun y => N.bundle.cylinder.theory.IsField
            y.1.2))).IsGivenBy (fun _ => hull (N.lines 1 (N.term.limitTerm (x (.inl 0)).2.1)
              (N.term.limitTerm (x (.inr 0)).2.1)))
                fun _ => σ' (.inl (x (.inr 0))) (.inl (x (.inl 0))))
    (B B' : {B // N.term.IsCritical B}) {A : ℝ × N.Slice → FormSpace}
    (hA : A ∈ N.cylinder.withLimits (limits ⟦B⟧ ⟦B'⟧))
    (hB : A ∈ N.cylinder.near (fun | .inl _ => B | .inr _ => B')) {p q : ℕ}
    {S : N.bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin q → ℝ)}
    (hS : corner S = ((N.family Unit).problem fun _ _ => ()).fieldOperator ((), A))
    (hi : S.IsInvertible) :
    (o (limits ⟦B⟧ ⟦B'⟧)).sign ⟨((), A), hA⟩ S = σ (.inl B') (.inl B) S := by
  have h6 := (ho fun | .inl _ => B | .inr _ => B').mem
    ⟨⟨((), A), trivial, hB⟩, (N.family Unit).isField_of_isInvertible hS hi⟩
  have h7 : corner S ∈ hull (N.lines 1 (Label.term (.inl B : Label v))
      (Label.term (.inl B' : Label v))) := by
    rw [hS]
    exact h6
  have h8 : IsMultiple 1 (N.lines 1 (Label.term (.inl B : Label v))
      (Label.term (.inl B' : Label v))) (σ (.inl B') (.inl B)) (σ' (.inl B') (.inl B)) :=
    lines_neg (N := N) (ε := 1) ▸ hσ (.inl B') (.inl B)
  have h9 := isMultiple_one_of_subset (subset_hull _) (h.orients (.inl B) (.inl B'))
    (h'.orients (.inl B) (.inl B')) (isGlueing_lines (one_mul 1) (Label.isInvertible_line hN) 0
      (.inl B : Label v) (.inl B) (.inl B')).second h8 S h7 hi
  exact ((h'.isNormal ho).sign_eq _ _ hA hB hS hi).trans (h9.trans (one_mul _))

open SliceDatum in
/-- **Coherent orientations** which are given by prescribed signs in normal form. -/
theorem SliceDatum.AreNormalSigns.exists_isNormal {N : SliceDatum (𝓡 3)} (hN : N.term.IsRegular)
    {v : N.UnitForm} {d : Label v → ZMod 2} {σ : Label v → Label v → BorderFunction
      N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    (h : AreNormalSigns d σ) {d₀ : N.CriticalClass → ZMod 2} (hd₀ : ∀ B, d (.inl B) = d₀ ⟦B⟧) :
    ∃ σ' o, N.IsNormal v o σ' ∧ N.IsCoherent d₀ o ∧ ∀ (B B' : {B // N.term.IsCritical B})
      {A : ℝ × N.Slice → FormSpace} (hA : A ∈ N.cylinder.withLimits (limits ⟦B⟧ ⟦B'⟧)),
      A ∈ N.cylinder.near (fun | .inl _ => B | .inr _ => B') → ∀ {p q : ℕ}
        {S : N.bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
          Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin q → ℝ)},
        corner S = ((N.family Unit).problem fun _ _ => ()).fieldOperator ((), A) →
        S.IsInvertible →
          (o (limits ⟦B⟧ ⟦B'⟧)).sign ⟨((), A), hA⟩ S = σ (.inl B') (.inl B) S := by
  have h0 : (-1 : ℝ) * -1 = 1 := by norm_num
  obtain ⟨σ', o, h1, h2, h3, h4⟩ := exists_isCoherent (h := h0) (h.isNormalLine h0) hN h.hasParity
    h.degree_eq hd₀
  exact ⟨σ', o, h2.isNormal h3, h4, fun B B' A hA hB p q S hS hi =>
    h.sign_eq hN h2 h1 h3 B B' hA hB hS hi⟩

namespace SliceDatum.Isomorphism

variable {N N' : SliceDatum (𝓡 3)} {Ψ : N.Isomorphism N'} {v : N.UnitForm} {u : N'.UnitForm}
  (h : Ψ.Carries v u)
include h

set_option maxHeartbeats 400000 in
-- the complex structures are unfolded
/-- The complex structures correspond along the inverse isomorphism. -/
theorem Carries.symm : Ψ.symm.Carries u v := fun f => by
  obtain ⟨f, rfl⟩ := Ψ.values.surjective f
  exact (congrArg Ψ.values.symm (h f).symm).trans ((Ψ.values.symm_apply_apply _).trans
    (congrArg v.lpStructure (Ψ.values.symm_apply_apply f)).symm)

/-- **Coherent orientations over the other cylinder**, in normal form, which are carried over. -/
theorem Carries.exists_isNormal (hN : N.term.IsRegular) (hN' : N'.term.IsRegular)
    {d : Label v → ZMod 2} {σ : Label v → Label v → BorderFunction
      N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    (hσ : AreNormalSigns d σ) {d₀ : N'.CriticalClass → ZMod 2}
    (hd₀ : ∀ B, d (.inl B) = d₀ ⟦Ψ.critical B⟧) : ∃ σ' o', N'.IsNormal u o' σ' ∧
      N'.IsCoherent d₀ o' ∧ ∀ (B B' : {B // N.term.IsCritical B}) {A : ℝ × N'.Slice → FormSpace}
        (hA : A ∈ N'.cylinder.withLimits (limits ⟦Ψ.critical B⟧ ⟦Ψ.critical B'⟧)),
        A ∈ N'.cylinder.near (fun | .inl _ => Ψ.critical B | .inr _ => Ψ.critical B') →
        ∀ {p q : ℕ} {S : N.bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
          Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin q → ℝ)},
        corner (carried Ψ.jets Ψ.values S) =
          ((N'.family Unit).problem fun _ _ => ()).fieldOperator ((), A) → S.IsInvertible →
        (o' (limits ⟦Ψ.critical B⟧ ⟦Ψ.critical B'⟧)).sign ⟨((), A), hA⟩
          (carried Ψ.jets Ψ.values S) = σ (.inl B') (.inl B) S := by
  have h1 := h.symm.areNormalSigns hN hσ
  have hd (B) : d (h.symm.label (.inl B)) = d₀ ⟦B⟧ := by
    obtain ⟨B, rfl⟩ := Ψ.critical.surjective B
    exact (congrArg (fun B => d (.inl B)) (Ψ.critical.symm_apply_apply B)).trans (hd₀ B)
  obtain ⟨σ', o', h2, h3, h4⟩ := h1.exists_isNormal hN' hd
  refine ⟨σ', o', h2, h3, fun B B' A hA hB p q S hS hi => ?_⟩
  have h5 (B) : h.symm.label (.inl (Ψ.critical B)) = .inl B :=
    congrArg Sum.inl (Ψ.critical.symm_apply_apply B)
  exact (h4 _ _ hA hB hS (isInvertible_carried hi)).trans <| (congrArg₂ (fun s t =>
    (σ s t).carried Ψ.jets Ψ.values (carried Ψ.jets Ψ.values S)) (h5 B') (h5 B)).trans
      (congrArg (fun S => σ (.inl B') (.inl B) S) (carried_symm_carried S))

end SliceDatum.Isomorphism

/-- The complex structures of one one-form for both bundles. -/
theorem SliceDatum.Isomorphism.carries_of_toFun_ae_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J}
    {B : QuaternionBundle N.frame} {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : B.IsTurn N.bundle U b) {P : SliceTerm B}
    {Ψ : N.Isomorphism (N.withBundle B P)}
    (hΨ : ∀ f, Ψ.values f =ᵐ[N.frame.cylinder.volume] fun p => h.cylinder.variation p (f p))
    {v : N.UnitForm} {u : (N.withBundle B P).UnitForm} (huv : u.toFun =ᵐ[N.frame.volume] v.toFun) :
    Ψ.Carries v u := fun f => Lp.ext <| by
  have h0 : ∀ᵐ p ∂N.frame.cylinder.volume, u.toFun p.2 = v.toFun p.2 := by
    rw [N.frame.volume_cylinder]
    exact Measure.quasiMeasurePreserving_snd.ae huv
  filter_upwards [hΨ (v.lpStructure f), v.coeFn_valueTerm f, u.coeFn_valueTerm (Ψ.values f), hΨ f,
    h0] with p h1 h2 h3 h4 h5
  refine h1.trans ((congrArg (h.cylinder.variation p) h2).trans (Eq.trans ?_ h3.symm))
  rw [h4, h5, map_neg, h.cylinder.variation_imaginaryProduct]

/-- Connections over the cylinder which tend to given critical connections. -/
theorem QuaternionBundle.IsTurn.carry_mem_near_cylinder {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J}
    {B : QuaternionBundle N.frame} {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : B.IsTurn N.bundle U b) {P : SliceTerm B}
    {C C' : {A // N.term.IsCritical A}} {D D' : {A // P.IsCritical A}} (hD : D.1 = h.carry C.1)
    (hD' : D'.1 = h.carry C'.1) {A : ℝ × N.Slice → FormSpace} :
    h.cylinder.carry A ∈ (N.withBundle B P).cylinder.near (fun | .inl _ => D | .inr _ => D') ↔
      A ∈ N.cylinder.near (fun | .inl _ => C | .inr _ => C') := by
  refine h.cylinder.carry.surjective.exists.trans (exists_congr fun A₀ => exists_congr fun R => ?_)
  refine and_congr h.cylinder.isConnection_carry (and_congr h.cylinder.isNear_carry
    (forall_congr' fun k => ?_))
  rcases k with k | k
  · exact forall₂_congr fun t y => imp_congr_right fun _ =>
      ⟨fun H => h.carry_eq_liftForm_iff.1 (H.trans (congrArg (fun C => liftForm (C y)) hD)),
        fun H => (h.carry_eq_liftForm_iff.2 H).trans (congrArg (fun C => liftForm (C y)) hD.symm)⟩
  · exact forall₂_congr fun t y => imp_congr_right fun _ =>
      ⟨fun H => h.carry_eq_liftForm_iff.1 (H.trans (congrArg (fun C => liftForm (C y)) hD')),
        fun H => (h.carry_eq_liftForm_iff.2 H).trans (congrArg (fun C => liftForm (C y)) hD'.symm)⟩

open SliceDatum in
/-- Each connection over the cylinder with given limits has a gauge transform which tends to
critical connections of these classes. -/
private theorem SliceDatum.exists_gaugeTransform_mem_near {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J}
    {s t : N.CriticalClass} {A : ℝ × N.Slice → FormSpace} (hF : N.bundle.cylinder.theory.IsField A)
    (hA : A ∈ N.cylinder.withLimits (limits s t)) :
    ∃ g : N.bundle.cylinder.boundedGaugeGroup,
      N.bundle.cylinder.gaugeTransform (fun p => (g.1.1 p)⁻¹) A ∈ {A | ∃ C C', s = ⟦C⟧ ∧ t = ⟦C'⟧ ∧
        A ∈ N.cylinder.near (fun | .inl _ => C | .inr _ => C')} := by
  obtain ⟨C, g, hC, -, hn⟩ :=
    QuaternionBundle.Ends.exists_gaugeTransform_mem_near (W := N.cylinder) hF hA
  refine ⟨g, C (.inl 0), C (.inr 0), (congrFun hC (.inl 0)).symm, (congrFun hC (.inr 0)).symm, ?_⟩
  convert hn using 2
  exact funext (Sum.rec (Fin.forall_fin_one.2 rfl) (Fin.forall_fin_one.2 rfl))

open SliceDatum in
/-- The signs at a connection which tends to given critical connections. -/
private theorem QuaternionBundle.IsTurn.sign_eq_of_near {N : SliceDatum (𝓡 3)}
    {B : QuaternionBundle N.frame} {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : B.IsTurn N.bundle U b) {P : SliceTerm B}
    (hP : ∀ A, N.bundle.IsConnection A → P.function (h.carry A) = N.term.function A)
    {f : {A // N.term.IsCritical A} ≃ {A // P.IsCritical A}} (hf : ∀ A, (f A).1 = h.carry A.1)
    {o : N.Signs} {o' : (N.withBundle B P).Signs} {C C' : {A // N.term.IsCritical A}}
    {s t : N.CriticalClass} (hs : s = ⟦C⟧) (ht : t = ⟦C'⟧) {A : ℝ × N.Slice → FormSpace}
    (hn : A ∈ N.cylinder.near (fun | .inl _ => C | .inr _ => C')) {p q : ℕ}
    {S : N.bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin q → ℝ)}
    {S' : B.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin q → ℝ)}
    (H : ∀ (hA : A ∈ N.cylinder.withLimits (limits ⟦C⟧ ⟦C'⟧)) (hA' : h.cylinder.carry A ∈
      (N.withBundle B P).cylinder.withLimits (limits ⟦f C⟧ ⟦f C'⟧)), h.cylinder.carry A ∈
        (N.withBundle B P).cylinder.near (fun | .inl _ => f C | .inr _ => f C') →
      (o' (limits ⟦f C⟧ ⟦f C'⟧)).sign ⟨((), h.cylinder.carry A), hA'⟩ S' =
        (o (limits ⟦C⟧ ⟦C'⟧)).sign ⟨((), A), hA⟩ S) (hA : A ∈ N.cylinder.withLimits (limits s t))
    (hA' : h.cylinder.carry A ∈
      (N.withBundle B P).cylinder.withLimits (limits (h.classes hP s) (h.classes hP t))) :
    (o' (limits (h.classes hP s) (h.classes hP t))).sign ⟨((), h.cylinder.carry A), hA'⟩ S' =
      (o (limits s t)).sign ⟨((), A), hA⟩ S := by
  subst hs ht
  have key : ∀ D D', f C = D → f C' = D' → ∀ hA' : h.cylinder.carry A ∈
      (N.withBundle B P).cylinder.withLimits (limits ⟦D⟧ ⟦D'⟧), (o' (limits ⟦D⟧ ⟦D'⟧)).sign
        ⟨((), h.cylinder.carry A), hA'⟩ S' = (o (limits ⟦C⟧ ⟦C'⟧)).sign ⟨((), A), hA⟩ S := by
    rintro _ _ rfl rfl hA'
    exact H hA hA' ((h.carry_mem_near_cylinder (hf C) (hf C')).2 hn)
  exact key _ _ (Subtype.ext (hf C)) (Subtype.ext (hf C')) hA'

open SliceDatum in
/-- The signs are carried over if this is so at the connections which tend to given critical
connections. -/
private theorem QuaternionBundle.IsTurn.carriesSigns_of_near {N : SliceDatum (𝓡 3)}
    {B : QuaternionBundle N.frame} {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : B.IsTurn N.bundle U b) {P : SliceTerm B}
    (hP : ∀ A, N.bundle.IsConnection A → P.function (h.carry A) = N.term.function A)
    {Ψ : N.Isomorphism (N.withBundle B P)}
    (hj : Ψ.jets = (h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
      fun _ _ => rfl).transfer.jets)
    (hv : Ψ.values = (h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
      fun _ _ => rfl).transfer.values ()) (hc : ∀ A, (Ψ.critical A).1 = h.carry A.1)
    {o : N.Signs} {o' : (N.withBundle B P).Signs} (ho : ∀ x, (o x).IsInvariant)
    (ho' : ∀ x, (o' x).IsInvariant)
    (H : ∀ (C C' : {A // N.term.IsCritical A}) {A : ℝ × N.Slice → FormSpace}
      (hA : A ∈ N.cylinder.withLimits (limits ⟦C⟧ ⟦C'⟧)),
      A ∈ N.cylinder.near (fun | .inl _ => C | .inr _ => C') → ∀ {p q : ℕ}
        {S : N.bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
          Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin q → ℝ)},
        corner S = ((N.family Unit).problem fun _ _ => ()).fieldOperator ((), A) →
        S.IsInvertible → ∀ {A' : ℝ × N.Slice → FormSpace} (hA' : A' ∈
          (N.withBundle B P).cylinder.withLimits (limits ⟦Ψ.critical C⟧ ⟦Ψ.critical C'⟧)),
        A' ∈ (N.withBundle B P).cylinder.near
          (fun | .inl _ => Ψ.critical C | .inr _ => Ψ.critical C') →
        corner (carried Ψ.jets Ψ.values S) =
          (((N.withBundle B P).family Unit).problem fun _ _ => ()).fieldOperator ((), A') →
        (o' (limits ⟦Ψ.critical C⟧ ⟦Ψ.critical C'⟧)).sign ⟨((), A'), hA'⟩
          (carried Ψ.jets Ψ.values S) = (o (limits ⟦C⟧ ⟦C'⟧)).sign ⟨((), A), hA⟩ S) :
    h.CarriesSigns hP o o' := fun s t => by
  have h0 (A) (hA : A ∈ {A | ∃ C C', s = ⟦C⟧ ∧ t = ⟦C'⟧ ∧
      A ∈ N.cylinder.near (fun | .inl _ => C | .inr _ => C')}) :
      A ∈ N.cylinder.withLimits (limits s t) := by
    obtain ⟨C, C', rfl, rfl, hn⟩ := hA
    convert N.cylinder.near_subset _ hn using 3 with k
    rcases k with k | k <;> rfl
  refine IsImage.isTurned _ hj (funext fun _ => hv) (ho _) (ho' _)
    (fun A hA hF => exists_gaugeTransform_mem_near hF hA) h0
    (fun A hA => (h.carry_mem_withLimits_limits hP).2 (h0 A hA)) fun A hA _ _ _ S hS hi hS' => ?_
  obtain ⟨C, C', hs, ht, hn⟩ := hA
  exact h.sign_eq_of_near hP hc hs ht hn (fun hA hA' hn' => H C C' hA hn hS hi hA' hn' hS') _ _

/-- **Signs in normal form** over the cylinder are carried over to an isomorphic bundle. -/
theorem FloerSlice.exists_carriesSigns (N : FloerSlice) {B : QuaternionBundle N.frame}
    {U : N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : N.Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : B.IsTurn N.bundle U b) {P : SliceTerm B}
    (hP : ∀ A, N.bundle.IsConnection A → P.function (h.carry A) = N.datum.term.function A) :
    ∃ (u : (N.datum.withBundle B P).UnitForm) (o : (N.datum.withBundle B P).Signs),
      u.toFun = N.unitForm.toFun ∧ (∃ σ, SliceDatum.IsNormal u o σ) ∧
      SliceDatum.IsCoherent (fun s => N.degree ((h.classes (N := N.datum) hP).symm s)) o ∧
      h.CarriesSigns (N := N.datum) hP N.signs o := by
  obtain ⟨Ψ, hj, hv, hc⟩ := h.exists_isomorphism (N := N.datum) hP
  obtain ⟨u, hu⟩ := SliceDatum.exists_unitForm_of_isSmooth (N := N.datum.withBundle B P)
    N.isSmooth_unitForm N.unitForm.norm_eq_one
  have hC : Ψ.Carries N.unitForm u := by
    refine SliceDatum.Isomorphism.carries_of_toFun_ae_eq h (fun f => ?_) (.of_eq hu)
    rw [hv]
    exact h.cylinder.exists_lpEquiv.choose_spec f
  obtain ⟨σ, hσ⟩ := N.isNormal
  obtain ⟨d, hd, hdσ⟩ := exists_areNormalSigns hσ
  have hc' (C) : h.classes (N := N.datum) hP ⟦C⟧ = ⟦Ψ.critical C⟧ :=
    congrArg (fun A => (⟦A⟧ : (N.datum.withBundle B P).CriticalClass)) (Subtype.ext (hc C).symm)
  obtain ⟨σ', o, h1, h2, h3⟩ := hC.exists_isNormal N.isRegular (h.isRegular (N := N.datum) hP
    N.isRegular) hdσ (d₀ := fun s => N.degree ((h.classes (N := N.datum) hP).symm s)) fun C =>
      (hd C).trans (congrArg N.degree ((Equiv.eq_symm_apply _).2 (hc' C)))
  exact ⟨u, o, hu, ⟨σ', h1⟩, h2, h.carriesSigns_of_near (N := N.datum) hP hj hv hc
    N.isCoherent.isInvariant h2.isInvariant fun C C' _ hA hn _ _ _ hS hi _ hA' hn' hS' =>
      (h3 C C' hA' hn' hS' hi).trans (hσ.sign_eq C C' hA hn hS hi).symm⟩

end FurtherProofs.Orbifold
