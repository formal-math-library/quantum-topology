/-
Equations over cylinders which correspond give isomorphisms of the forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Isomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CarriedGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Monopole.Transport.Orientations
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CarriedPieces
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitClasses

/-!
# Isomorphisms from equations which correspond

Let the equations over the cylinders over two closed three-orbifolds correspond in a way which does
not depend on the time. Then this is an isomorphism of the forms over the cylinders, which carries
the linear operators along.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.IsStatic`: the equations correspond independently of the
  time.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.IsStatic.exists_isomorphism`: the isomorphism of the forms.
-/

open scoped Quaternion
open MeasureTheory
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)
open FurtherProofs.InstantonKnot (ImaginaryForm formMap imaginaryPair liftForm toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

section Slices

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H H' : Type*} [TopologicalSpace H]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X X' : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [TopologicalSpace X'] [OrbifoldSpace I' X'] [CompactSpace X'] [MeasurableSpace X'] [BorelSpace X']
  [T2Space X'] {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V} {F' : MetricBundle T' V}
  {G : MetricBundle T.cylinder W} {G' : MetricBundle T'.cylinder W} {ρ : W ≃L[ℝ] V}

/-- The slices of the images of square integrable sections, in other coordinates. -/
private theorem sliceEquiv_image (hρ : IsParallel G F.cylinder ρ.toContinuousLinearMap)
    (hρ' : IsParallel G' F'.cylinder ρ.toContinuousLinearMap)
    {Φ : SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F'} {σ : X' → X} {A : X' → W →L[ℝ] W}
    (hΦ : ∀ v y q, v (σ y) = ρ q → Φ v y = ρ (A y q)) {a : G.jets ≃L[ℝ] G'.jets}
    {b : Lp W 2 T.cylinder.volume ≃L[ℝ] Lp W 2 T'.cylinder.volume}
    (hab : ∀ J, G'.jetValue (a J) = b (G.jetValue J))
    (ha : ∀ (J : G.jets) w, G.IsJet J.1 w → G'.IsJet (a J).1 fun p => A p.2 (w (p.1, σ p.2)))
    (f : Lp W 2 T.cylinder.volume) :
    F'.sliceEquiv (ρ.compLpL T'.cylinder.volume 2 (b f)) =ᵐ[volume] fun t =>
      completionCongr Φ (F.sliceEquiv (ρ.compLpL T.cylinder.volume 2 f) t) := by
  let φ := (completionCongr Φ).toContinuousLinearEquiv.toContinuousLinearMap
  suffices key : F'.sliceEquiv (ρ.compLpL T'.cylinder.volume 2 (b f)) =
      φ.compLpL 2 volume (F.sliceEquiv (ρ.compLpL T.cylinder.volume 2 f)) by
    rw [key]
    exact φ.coeFn_compLpL _
  have hw : DenseRange fun k : G.smoothSections => G.jetValue (G.smoothJet k) :=
    (MetricBundle.denseRange_jetValue G).comp MetricBundle.denseRange_smoothJet
      G.jetValue.continuous
  refine hw.induction_on f (isClosed_eq (F'.sliceEquiv.continuous.comp
    ((ContinuousLinearEquiv.continuous _).comp b.continuous))
      ((ContinuousLinearMap.continuous _).comp (F.sliceEquiv.continuous.comp
        (ContinuousLinearEquiv.continuous _)))) fun k => Lp.ext ?_
  have hk := MetricBundle.isJet_smoothJet k
  have hk' := ha _ _ hk
  have h1 := hρ.isSmooth hk.isSmooth
  have h2 := hρ'.isSmooth hk'.isSmooth
  rw [← hab]
  have h3 : ρ.compLpL T.cylinder.volume 2 (G.jetValue (G.smoothJet k)) =ᵐ[T.cylinder.volume]
      fun p => ρ (k.1 p) := by
    filter_upwards [ρ.coeFn_compLpL T.cylinder.volume 2 (G.jetValue (G.smoothJet k)), hk.fst_ae_eq]
      with p h3 h4
    exact h3.trans (congrArg ρ h4)
  have h4 : ρ.compLpL T'.cylinder.volume 2 (G'.jetValue (a (G.smoothJet k))) =ᵐ[T'.cylinder.volume]
      fun p => ρ (A p.2 (k.1 (p.1, σ p.2))) := by
    filter_upwards [ρ.coeFn_compLpL T'.cylinder.volume 2 (G'.jetValue (a (G.smoothJet k))),
      hk'.fst_ae_eq] with p h3 h4
    exact h3.trans (congrArg ρ h4)
  filter_upwards [h1.coeFn_sliceEquiv h3, h2.coeFn_sliceEquiv h4, φ.coeFn_compLpL (p := 2)
    (F.sliceEquiv (ρ.compLpL T.cylinder.volume 2 (G.jetValue (G.smoothJet k))))] with t h5 h6 h7
  refine h6.trans (Eq.trans ?_ ((congrArg (completionCongr Φ) h5).symm.trans h7.symm))
  exact (congrArg _ (DFunLike.ext _ _ fun y => (hΦ (h1.path t) y _ rfl).symm)).trans
    (completionCongr_coe Φ _).symm

end Slices

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N N' : SliceDatum I}

/-- The equations over the cylinders correspond in a way which does not depend on the time. -/
structure IsStatic
    (S : ((N.family Unit).problem fun _ _ => ()).Transfer ((N'.family Unit).problem fun _ _ => ()))
    (σ : N'.Slice → N.Slice) (U : N'.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  map_mul (y : N'.Slice) (p q : ℍ[ℝ]) : U y (p * q) = U y p * U y q
  map_eq (p : ℝ × N'.Slice) : S.map p = (p.1, σ p.2)
  variation_eq (p : ℝ × N'.Slice) (a : ImaginaryForm 4) :
    toForm (S.variation p a) = formMap 1 (U p.2 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (toForm a)
  value_eq (p : ℝ × N'.Slice) (a : FormSpace) :
    S.value () p a = formMap 1 (U p.2 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a

namespace IsStatic

variable
  {S : ((N.family Unit).problem fun _ _ => ()).Transfer ((N'.family Unit).problem fun _ _ => ())}
  {σ : N'.Slice → N.Slice} {U : N'.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : IsStatic S σ U)
include h

private theorem coeFn_values (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    S.values () f =ᵐ[N'.frame.cylinder.volume] fun p => S.variation p (f (S.map p)) := by
  filter_upwards [S.coeFn_values () f] with p hp
  exact toForm.injective (hp.trans ((h.value_eq p _).trans (h.variation_eq p _).symm))

private theorem jetValue_jets (J : N.bundle.cylinder.imaginaryForms.jets) :
    N'.bundle.cylinder.imaginaryForms.jetValue (S.jets J) =
      S.values () (N.bundle.cylinder.imaginaryForms.jetValue J) := by
  refine MetricBundle.jets_induction (P := fun J => N'.bundle.cylinder.imaginaryForms.jetValue
    (S.jets J) = S.values () (N.bundle.cylinder.imaginaryForms.jetValue J)) (isClosed_eq
      (N'.bundle.cylinder.imaginaryForms.jetValue.continuous.comp S.jets.continuous)
      ((S.values ()).continuous.comp N.bundle.cylinder.imaginaryForms.jetValue.continuous))
        (fun J w _ hJ => Lp.ext ?_) J
  filter_upwards [((S.isJet_iff J w).2 hJ).fst_ae_eq, h.coeFn_values _,
    (S.ae_iff _).2 hJ.fst_ae_eq] with p h1 h2 h3
  exact h1.trans ((congrArg _ h3.symm).trans h2.symm)

private theorem isCarriedAlong : IsCarriedAlong (F := N.bundle.cylinder.imaginaryForms)
    (F₁ := N'.bundle.cylinder.imaginaryForms) S.jets (S.values ()) (fun p => (p.1, σ p.2))
    (fun p => (S.variation (0, p.2) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4))
    fun p => (S.variation (0, p.2) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) := by
  have h1 (p : ℝ × N'.Slice) (a : ImaginaryForm 4) :
      S.variation p a = S.variation (0, p.2) a :=
    toForm.injective ((h.variation_eq p a).trans (h.variation_eq (0, p.2) a).symm)
  have h2 (f) : S.values () f =ᵐ[N'.frame.cylinder.volume]
      fun p => S.variation (0, p.2) (f (p.1, σ p.2)) := by
    filter_upwards [h.coeFn_values f] with p hp
    rw [hp, h1, h.map_eq]
  refine ⟨?_, fun J => ?_, h2⟩
  · rw [← funext h.map_eq]
    exact fun s hs => (S.ae_iff (· ∈ s)).2 hs
  · exact (h.jetValue_jets J).symm ▸ h2 _

/-- **The slices** of the forms which correspond. -/
private theorem sliceEquiv_values
    {Φ : SmoothSection N.bundle.imaginaryPairs ≃ₗᵢ[ℝ] SmoothSection N'.bundle.imaginaryPairs}
    (hΦ : ∀ v y q, v (σ y) = imaginaryPair q → Φ v y = imaginaryPair (S.variation (0, y) q))
    (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    N'.bundle.imaginaryPairs.sliceEquiv (toPairs N'.frame (S.values () f)) =ᵐ[volume]
      fun t => completionCongr Φ (N.bundle.imaginaryPairs.sliceEquiv (toPairs N.frame f) t) := by
  have h1 (p : ℝ × N'.Slice) (a : ImaginaryForm 4) :
      S.variation p a = S.variation (0, p.2) a :=
    toForm.injective ((h.variation_eq p a).trans (h.variation_eq (0, p.2) a).symm)
  refine sliceEquiv_image (ρ := imaginaryPair.toContinuousLinearEquiv)
    N.bundle.isParallel_imaginaryPair N'.bundle.isParallel_imaginaryPair
    (A := fun y => (S.variation (0, y) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4)) hΦ h.jetValue_jets
    (fun J w hJ => ?_) f
  have h2 := (S.isJet_iff J w).2 hJ
  simp only [h1, h.map_eq] at h2
  exact h2

omit h in
/-- The linearised equations at constant connections which correspond. -/
private theorem line_limitTerm {A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : N.bundle.IsConnection A) {A' : N'.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA' : N'.bundle.IsConnection A')
    (hAA' : S.isomorphism.field (fun p => liftForm (A p.2)) = fun p => liftForm (A' p.2))
    (J : N.bundle.cylinder.imaginaryForms.jets) :
    N'.line (.const ℝ (N'.term.limitTerm hA')) (S.jets J) =
      S.values () (N.line (.const ℝ (N.term.limitTerm hA)) J) := by
  have h1 := S.fieldOperator_pairs (l := ()) (isField_constant hA) (.of_forall fun _ _ _ => rfl) J
  have h2 := DFunLike.congr_fun (N'.operator_const_eq_line hA' ()) (S.jets J)
  have h3 := DFunLike.congr_fun (N.operator_const_eq_line hA ()) J
  refine h2.symm.trans (Eq.trans ?_ (congrArg (S.values ()) h3))
  exact (congrArg (fun A => (N'.family Unit).operator () A (S.jets J)) hAA'.symm).trans h1

/-- **Isomorphisms of slices** from equations over the cylinders which correspond. -/
theorem exists_isomorphism
    {Φ : SmoothSection N.bundle.imaginaryPairs ≃ₗᵢ[ℝ] SmoothSection N'.bundle.imaginaryPairs}
    (hΦ : ∀ v y q, v (σ y) = imaginaryPair q → Φ v y = imaginaryPair (S.variation (0, y) q))
    {c : (N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) ≃ (N'.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}
    (hc : ∀ A, S.isomorphism.field (fun p => liftForm (A p.2)) = fun p => liftForm (c A p.2))
    (hcA : ∀ A, N.bundle.IsConnection A → N'.bundle.IsConnection (c A))
    (hcC : ∀ A, N.term.IsCritical A ↔ N'.term.IsCritical (c A))
    {g : N.bundle.gaugeGroup ≃ N'.bundle.gaugeGroup} (hg : ∀ u y, (g u).1 y = U y (u.1 (σ y)))
    (hgc : ∀ u A, c (N.bundle.gaugeTransform (u⁻¹).1 A) =
      N'.bundle.gaugeTransform ((g u)⁻¹).1 (c A)) :
    ∃ Ψ : N.Isomorphism N', Ψ.jets = S.jets ∧ Ψ.values = S.values () ∧
      ∀ A, (Ψ.critical A).1 = c A.1 := by
  have h0 (u : N.bundle.gaugeGroup) (p : ℝ × N'.Slice) :
      (N'.constantGauge (g u)).1.1 p = U p.2 ((N.constantGauge u).1.1 (S.map p)) := by
    rw [h.map_eq]
    exact hg u p.2
  exact ⟨{
    jets := S.jets
    values := S.values ()
    pairs := completionCongr Φ
    critical := c.subtypeEquiv hcC
    gauge := g
    jetValue_jets := h.jetValue_jets
    sliceEquiv_values := h.sliceEquiv_values hΦ
    isCarried_cuts := fun ε hε a r => MetricFrame.End.isCarried_laterPieces_along
      (Ψ := N.frame.cylinderEnd ε hε) (Ψ₁ := N'.frame.cylinderEnd ε hε)
      (fun c => (N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
      (fun c => (N'.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _) rfl
      (σ := σ) (A₀ := fun y => (S.variation (0, y) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4))
      (B₀ := fun y => (S.variation (0, y) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4))
      h.isCarriedAlong a r
    reference := (N.term.limitTerm QuaternionBundle.isConnection_zero,
      N'.term.limitTerm (hcA _ QuaternionBundle.isConnection_zero))
    line_reference := line_limitTerm _ _ (hc _)
    line_critical := fun A => line_limitTerm _ _ (hc _)
    critical_smul := fun u A => Subtype.ext (hgc u A.1)
    conjugateJets_jets := fun u => S.conjugateJets_jets (R := fun _ => 1) (V := fun p => U p.2)
      (fun p => h.map_mul p.2) (h0 u) h.variation_eq
    conjugateLp_values := fun u => S.conjugateLp_values (R := fun _ => 1) (V := fun p => U p.2)
      (fun p => h.map_mul p.2) (h0 u) h.value_eq }, rfl, rfl, fun _ => rfl⟩

end IsStatic

end SliceDatum

end FurtherProofs.Orbifold
