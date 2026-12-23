/-
Coherent orientations under equivalences of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CarriedGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CarriedPieces
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Limits
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.Orbifold.Monopole.Transport.Orientations
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MatchedFamilies

/-!
# Coherent orientations and equivalences over orbifolds

Let two orbifolds with ends be equivalent, by a homeomorphism which is the identity far out on the
ends, and let a family of metrics and perturbations correspond to another one.  At the regular
points the frames of the metrics correspond up to rotations, which are the same for all parameters.
Then coherent orientations of the one family are carried to coherent orientations of the other one.
They count the same solutions.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.IsImage.isMatching_symm`: the image of a
  family and the family correspond.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.IsImage.exists_isCoherent`: **coherent
  orientations of the image**.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Function Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm carried formMap map_inv_of_map_mul toForm)
open OrbifoldSpace (lift lift_mem_regular_iff proj regular)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ]

namespace QuaternionBundle.IsEquivalence

variable [I.Boundaryless] [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [OrbifoldSpace I' N]
  [I'.Boundaryless] [MeasurableSpace N] [BorelSpace N] [T2Space N] {T' : MetricFrame I' N 4}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}

/-- The distances of connections which correspond. -/
private theorem exists_sectionDist_le (h : F'.IsEquivalence F j U K) :
    ∃ C : ℝ≥0, ∀ A B : M → FormSpace,
      T.sectionDist A B ≤ C * T'.sectionDist (h.carry A) (h.carry B) ∧
        T'.sectionDist (h.carry A) (h.carry B) ≤ C * T.sectionDist A B := by
  obtain ⟨C, hC⟩ := h.exists_eLpNorm_le
  have h1 (A B : M → FormSpace) (x : N) : h.carry A x - h.carry B x =
      formMap (h.matrix x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A (j x) - B (j x)) := by
    rw [map_sub]
    exact add_sub_add_right_eq_sub _ _ _
  have h4 : (C : ℝ≥0∞) ≤ (max 1 C : ℝ≥0) := by exact_mod_cast le_max_right 1 C
  have h5 : ((max 1 C : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le (le_max_left _ _)).ne'
  refine ⟨max 1 C, fun A B => ?_⟩
  have h2 := hC fun x => A x - B x
  simp only [← h1] at h2
  by_cases h6 : AEStronglyMeasurable (fun x => A x - B x) T.volume
  · have h3 := h2.1 h6
    have h3' := h2.2 h3.1
    rw [MetricFrame.sectionDist_eq h6, MetricFrame.sectionDist_eq h3.1]
    exact ⟨max_le ((h3'.2 2 one_le_two).trans (mul_le_mul' h4 (le_max_left _ _)))
      ((h3'.2 4 (by norm_num)).trans (mul_le_mul' h4 (le_max_right _ _))),
        max_le ((h3.2 2 one_le_two).trans (mul_le_mul' h4 (le_max_left _ _)))
          ((h3.2 4 (by norm_num)).trans (mul_le_mul' h4 (le_max_right _ _)))⟩
  · have h7 : ¬AEStronglyMeasurable (fun x => h.carry A x - h.carry B x) T'.volume :=
      fun h7 => h6 (h2.2 h7).1
    rw [MetricFrame.sectionDist, MetricFrame.sectionDist, iInf_neg h6, iInf_neg h7,
      ENNReal.mul_top h5]
    exact ⟨le_top, le_top⟩

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends S ε}
  {W' : F'.Ends S ε} {R : ℝ}
  (hj : ∀ k t y, R < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))

include hj in
/-- Connections near one with given limits correspond. -/
private theorem carry_mem_near (h : F'.IsEquivalence F j U K)
    {B : ∀ k, {B // (S k).term.IsCritical B}} {A : M → FormSpace} :
    h.carry A ∈ W'.near B ↔ A ∈ W.near B := by
  obtain ⟨r, hr⟩ := h.exists_carry_map_eq hj
  constructor
  · rintro ⟨A₀, R₀, hA₀, hA, hB⟩
    obtain ⟨A₁, rfl⟩ := h.carry.surjective A₀
    refine ⟨A₁, max R₀ r, h.isConnection_carry.1 hA₀, h.isNear_carry.1 hA, fun k t y ht => ?_⟩
    obtain ⟨ht, ht'⟩ := max_lt_iff.1 ht
    exact (hr A₁ k t y ht').symm.trans (hB k t y ht)
  · rintro ⟨A₀, R₀, hA₀, hA, hB⟩
    refine ⟨h.carry A₀, max R₀ r, h.isConnection_carry.2 hA₀, h.isNear_carry.2 hA,
      fun k t y ht => ?_⟩
    obtain ⟨ht, ht'⟩ := max_lt_iff.1 ht
    exact (hr A₀ k t y ht').trans (hB k t y ht)

variable {h : F'.IsEquivalence F j U K} {P : Family F Λ} {P' : Family F' Λ}
  (hP : h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ()))

/-- The correspondence of the problems. -/
abbrev IsImage.ofFamilies : (P.problem fun _ _ => ()).Transfer (P'.problem fun _ _ => ()) :=
  hP.transfer P.continuous_metric P'.continuous_metric

variable (hl : ∀ l l' x, lift (I := I') x ∈ regular →
  h.turn (P'.metric l) (P.metric l) x = h.turn (P'.metric l') (P.metric l') x)
include hl

private theorem IsImage.ae_value_eq : ∀ᵐ x ∂T'.volume, ∀ l l',
    hP.ofFamilies.value l x = hP.ofFamilies.value l' x := by
  refine T'.ae_volume_iff.2 ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 T'.volume_cover_compl_regular] with y hy l l'
  refine ContinuousLinearEquiv.ext (funext fun a => ?_)
  have h1 (l : Λ) : hP.ofFamilies.value l (proj y) a = formMap (PropertyP.valueTurn
    (h.turn (P'.metric l) (P.metric l) (proj y))) (U (proj y)).symm a := rfl
  rw [h1, h1, hl l l' _ (lift_mem_regular_iff.2 (not_not.1 hy))]

/-- The values correspond in the same way for all parameters. -/
theorem IsImage.values_eq (l l' : Λ) :
    hP.ofFamilies.values l = hP.ofFamilies.values l' := by
  refine ContinuousLinearEquiv.ext (funext fun f => Lp.ext ?_)
  filter_upwards [hP.ofFamilies.coeFn_values l f, hP.ofFamilies.coeFn_values l' f,
    hP.ae_value_eq hl] with x h1 h2 h3
  exact toForm.injective (h1.trans (Eq.trans (by rw [h3 l l']) h2.symm))

/-- The linearised equations correspond. -/
private theorem IsImage.fieldOperator_carry (l : Λ) (z : Λ × (M → FormSpace))
    (J : F.imaginaryForms.jets) :
    (P'.problem fun _ _ => ()).fieldOperator (z.1, h.carry z.2) (hP.ofFamilies.jets J) =
      hP.ofFamilies.values l ((P.problem fun _ _ => ()).fieldOperator z J) := by
  obtain ⟨l', A⟩ := z
  by_cases hA : F.theory.IsField A
  · rw [hP.values_eq hl l l']
    exact hP.ofFamilies.fieldOperator_pairs (hl := hP.ae_value_eq hl) (hA := hA) J
  · have hA' : ¬F'.theory.IsField (h.carry A) := fun hA' => hA (h.isField_carry.1 hA')
    have h1 : (P'.problem fun _ _ => ()).fieldOperator (l', h.carry A) = 0 := if_neg hA'
    have h2 : (P.problem fun _ _ => ()).fieldOperator (l', A) = 0 := if_neg hA
    rw [h1, h2]
    exact (map_zero (hP.ofFamilies.values l)).symm

variable [J.Boundaryless]
include hj

/-- The image of a family and the family correspond. -/
theorem IsImage.isMatching_symm (l : Λ) : Ends.IsMatching W' W P' P h.carry.symm
    (hP.transfer P.continuous_metric P'.continuous_metric).jets.symm
      ((hP.transfer P.continuous_metric P'.continuous_metric).values l).symm
        (fun _ => id) (fun _ => id) (fun _ => .refl ℝ _) fun _ => .refl ℝ _ where
  exists_sectionDist_le := h.exists_sectionDist_le.imp fun C hC A B => by
    simpa using (hC (h.carry.symm A) (h.carry.symm B)).1
  isField {A} hA := h.isField_carry.1 ((h.carry.apply_symm_apply A).symm ▸ hA)
  mem_withLimits {x A} hA :=
    (h.carry_mem_withLimits hj).1 ((h.carry.apply_symm_apply A).symm ▸ hA)
  mem_near {B A} hA := (h.carry_mem_near hj).1 ((h.carry.apply_symm_apply A).symm ▸ hA)
  mk_apply _ _ := rfl
  fieldOperator_apply z J := by
    have h1 := hP.fieldOperator_carry hl l (z.1, h.carry.symm z.2) (hP.ofFamilies.jets.symm J)
    refine (hP.ofFamilies.values l).eq_symm_apply.2 (h1.symm.trans ?_)
    exact congrArg₂ (fun A J => (P'.problem fun _ _ => ()).fieldOperator (z.1, A) J)
      (h.carry.apply_symm_apply z.2) (hP.ofFamilies.jets.apply_symm_apply J)
  exists_boundedGaugeGroup g := by
    obtain ⟨g', hg⟩ := h.exists_boundedGaugeGroup g
    refine ⟨g', fun A => ?_, fun J => ?_, fun f => ?_⟩
    · rw [h.carry.symm_apply_eq, h.carry_gaugeTransform (inv_mem_gaugeGroup g'.1.2)
        (v := fun x => (g.1.1 x)⁻¹) (fun x => by rw [hg, map_inv_of_map_mul (h.symm_mul x)]),
        h.carry.apply_symm_apply]
    · have h1 := hP.conjugateJets_jets P.continuous_metric P'.continuous_metric hg
        (hP.ofFamilies.jets.symm J)
      exact hP.ofFamilies.jets.eq_symm_apply.2 (h1.symm.trans
        (congrArg (conjugateJets g) (hP.ofFamilies.jets.apply_symm_apply J)))
    · have h1 := hP.conjugateLp_values P.continuous_metric P'.continuous_metric hg l
        ((hP.ofFamilies.values l).symm f)
      exact (hP.ofFamilies.values l).eq_symm_apply.2 (h1.symm.trans
        (congrArg (conjugateLp g.1) ((hP.ofFamilies.values l).apply_symm_apply f)))
  eventually_isCarried k := (hP.eventually_isCarried hj _ _ l k).mono fun r hr => hr.symm

variable [FiniteDimensional ℝ Λ]

/-- The numbers of solutions for orientations which correspond. -/
private theorem IsImage.number_eq_of_sign_eq {x : ∀ k, (S k).CriticalClass}
    {o : P.Signs (W.withLimits x)} {o' : P'.Signs (W'.withLimits x)} (ho : o'.IsInvariant) {l : Λ}
    (hoo : ∀ z z' {p q : ℕ} (L : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)), z'.1 = (z.1.1, h.carry z.1.2) →
        o'.sign z' (carried hP.ofFamilies.jets (hP.ofFamilies.values l) L) = o.sign z L)
    (V : Set Λ) : (P'.problem fun _ _ => ()).number {z | z.2 ∈ W'.withLimits x ∧ z.1 ∈ V} o'.sgn =
      (P.problem fun _ _ => ()).number {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} o.sgn := by
  have h1 : hP.ofFamilies.isomorphism.IsTurned o o' 1 := by
    intro z z' hz hzz' p q L hL hi
    have h2 := hoo z z' L hzz'
    rw [hP.values_eq hl l z.1.1] at h2
    exact h2.trans (one_mul _).symm
  have h2 := F'.theory.isCondition_of_contDiff (f := fun _ : Λ => ()) contDiff_const
  exact (h1.number_eq (C := {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V})
    (C' := {z | z.2 ∈ W'.withLimits x ∧ z.1 ∈ V}) (fun z hz => hz.2.1) (fun z hz => hz.2.1)
      (fun z hz => and_congr_left' (h.carry_mem_withLimits hj)) fun z hz w hw =>
        ho.sgn_eq h2 hz.1.isField hw.1.isField hz.2.1 hw.2.1).trans (one_mul _)

variable {r : κ → ℕ} {d : ∀ k, (S k).CriticalClass → ZMod 2} {o₀ : ∀ k, (S k).Signs}

/-- The orientations of the image count the same solutions. -/
theorem IsImage.number_signs {o : ∀ x, P.Signs (W.withLimits x)} (ho : W.IsCoherent r d o₀ P o)
    (l : Λ) (x : ∀ k, (S k).CriticalClass) (V : Set Λ) :
    (P'.problem fun _ _ => ()).number {z | z.2 ∈ W'.withLimits x ∧ z.1 ∈ V}
        ((hP.isMatching_symm (W := W) (W' := W') hj hl l).signs o x).sgn =
      (P.problem fun _ _ => ()).number {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} (o x).sgn := by
  have h1 := hP.isMatching_symm (W := W) (W' := W') hj hl l
  refine hP.number_eq_of_sign_eq hj hl ((h1.isCoherent_signs ho).isInvariant x) (l := l)
    (fun z z' p q L hz => ?_) V
  have h2 : (⟨(z'.1.1, h.carry.symm z'.1.2), h1.mem_withLimits z'.2⟩ :
      T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ W.withLimits x}) = z :=
    Subtype.ext (Prod.ext (congrArg Prod.fst hz :)
      (h.carry.symm_apply_eq.2 (congrArg Prod.snd hz)))
  have h3 (a : F.imaginaryForms.jets ≃L[ℝ] F'.imaginaryForms.jets)
      (b : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume) :
      carried a.symm b.symm (carried a b L) = L :=
    ContinuousLinearMap.ext fun x => by simp [carried, Prod.map]
  exact congrArg₂ (fun z L => (o x).sign z L) h2 (h3 _ _)

include hP in
/-- **Coherent orientations of the image.**  They count the same solutions. -/
theorem IsImage.exists_isCoherent {o : ∀ x, P.Signs (W.withLimits x)}
    (ho : W.IsCoherent r d o₀ P o) : ∃ o' : ∀ x, P'.Signs (W'.withLimits x),
      W'.IsCoherent r d o₀ P' o' ∧ ∀ x (V : Set Λ),
        (P'.problem fun _ _ => ()).number {z | z.2 ∈ W'.withLimits x ∧ z.1 ∈ V} (o' x).sgn =
          (P.problem fun _ _ => ()).number {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} (o x).sgn :=
  ⟨_, (hP.isMatching_symm hj hl 0).isCoherent_signs ho, hP.number_signs hj hl ho 0⟩

end QuaternionBundle.IsEquivalence

end FurtherProofs.Orbifold
