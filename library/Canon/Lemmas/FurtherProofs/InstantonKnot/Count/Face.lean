/-
The solutions over a face of the space of parameters.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Regular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SignSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Composite
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ParameterGraph
import Canon.Lemmas.FurtherProofs.SingularCube.FaceMaps

/-!
# Solutions over a face

The parameters of a family of metrics and perturbations may be restricted to a face, where one of
them is a function of the other ones.  The solutions over the face are those of the restricted
family, with the same dimensions and the same signs, up to a sign which belongs to the face.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.isRegularTo_level_faceTime`: regular solutions over a face.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SignSystem.number_level_faceTime`: **the
  number of solutions over a face**.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.SingularCube (faceTime faceMap faceTime_faceMap symm_faceMap_fst
  faceMap_faceTime contDiff_faceMap contDiff_faceTime)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace Bordism

section Face

variable {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] (e : (Λ' × ℝ) ≃L[ℝ] Λ) {g : Λ' → ℝ}

theorem fderiv_faceMap (hg : ContDiff ℝ ∞ g) (t : ℝ) (l : Λ') : fderiv ℝ (faceMap e g t) l =
    (e : Λ' × ℝ →L[ℝ] Λ) ∘L (ContinuousLinearMap.id ℝ Λ').prod (fderiv ℝ g l) := by
  have h1 := (hg.differentiable (by simp) l).hasFDerivAt
  exact (e.hasFDerivAt.comp l ((hasFDerivAt_id l).prodMk (h1.const_add t))).fderiv

theorem hasFDerivAt_faceTime (hg : ContDiff ℝ ∞ g) (t : ℝ) (l : Λ') :
    HasFDerivAt (faceTime e g) ((.snd ℝ Λ' ℝ - fderiv ℝ g l ∘L .fst ℝ Λ' ℝ) ∘L
      (e.symm : Λ →L[ℝ] Λ' × ℝ)) (faceMap e g t l) := by
  have h1 : HasFDerivAt g (fderiv ℝ g l) (e.symm (faceMap e g t l)).1 := by
    rw [symm_faceMap_fst]
    exact (hg.differentiable (by simp) l).hasFDerivAt
  exact (hasFDerivAt_snd.sub (h1.comp (e.symm (faceMap e g t l)) hasFDerivAt_fst)).comp
    (faceMap e g t l) e.symm.hasFDerivAt

end Face

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Λ' : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  {P : Family F Λ} {C : ℝ≥0}
  {e : (Λ' × ℝ) ≃L[ℝ] Λ} {g : Λ' → ℝ} {t : ℝ} {l : Λ'} {A : M → FormSpace}

/-- The linearised problems over a face. -/
private theorem exists_isLinearization (hC : F.imaginaryForms.IsEmbedded C) (hg : ContDiff ℝ ∞ g)
    (hz : (P.problem fun _ _ => ()).IsSolution (faceMap e g t l, A)) :
    ∃ L, (P.problem fun _ _ => ()).IsLinearization (faceMap e g t l, A) L ∧
      ((P.comp (contDiff_faceMap e hg t)).problem fun _ _ => ()).IsLinearization (l, A)
        (onGraph e (fderiv ℝ g l) L) ∧
      ((P.problem fun _ _ => ()).level (fun l _ => faceTime e g l) t).IsLinearization
        (faceMap e g t l, A) (withGraph e (fderiv ℝ g l) L) := by
  obtain ⟨L, hL⟩ := P.exists_isLinearization
    (F.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const) hz.isField hC
  have h1 := Family.isLinearization_comp hC (contDiff_faceMap e hg t) hz hL
  have h2 := hL.level (u := fun l _ => faceTime e g l) (c := fun y => faceTime e g y.1)
    (fun _ _ _ _ => rfl) (((contDiff_faceTime e hg).comp contDiff_fst).differentiable (by simp) _) t
  have h3 : HasFDerivAt (fun y : Λ × F.imaginaryForms.jets => faceTime e g y.1) _
      (faceMap e g t l, 0) :=
    (hasFDerivAt_faceTime e hg t l).comp (faceMap e g t l, (0 : F.imaginaryForms.jets))
      (f := Prod.fst) hasFDerivAt_fst
  rw [fderiv_faceMap e hg] at h1
  exact ⟨L, hL, h1, (congrArg (Problem.IsLinearization _ _)
    (congrArg (withCondition L) h3.fderiv)).mp h2⟩

/-- Regular solutions over a face. -/
private theorem isRegular_level_iff (hC : F.imaginaryForms.IsEmbedded C) (hg : ContDiff ℝ ∞ g)
    (hz : (P.problem fun _ _ => ()).IsSolution (faceMap e g t l, A)) :
    ((P.problem fun _ _ => ()).level (fun l _ => faceTime e g l) t).IsRegular
      (faceMap e g t l, A) ↔
        ((P.comp (contDiff_faceMap e hg t)).problem fun _ _ => ()).IsRegular (l, A) := by
  obtain ⟨L, -, h1, h2⟩ := exists_isLinearization hC hg hz
  exact ⟨fun ⟨L', h, hi⟩ => ⟨_, h1, isInvertible_withGraph_iff.1 (h.eq h2 ▸ hi)⟩,
    fun ⟨L', h, hi⟩ => ⟨_, h2, isInvertible_withGraph_iff.2 (h.eq h1 ▸ hi)⟩⟩

/-- The dimension of solutions over a face. -/
private theorem hasDimension_of_level (hC : F.imaginaryForms.IsEmbedded C) (hg : ContDiff ℝ ∞ g)
    (hz : (P.problem fun _ _ => ()).IsSolution (faceMap e g t l, A)) {d : ℤ}
    (h : ((P.problem fun _ _ => ()).level (fun l _ => faceTime e g l) t).HasDimension
      (faceMap e g t l, A) d) :
    ((P.comp (contDiff_faceMap e hg t)).problem fun _ _ => ()).HasDimension (l, A) d := by
  obtain ⟨L, -, h1, h2⟩ := exists_isLinearization hC hg hz
  obtain ⟨L', hL', hF, rfl⟩ := h
  obtain rfl := hL'.eq h2
  obtain ⟨h3, h4⟩ := isFredholm_withParameter_onGraph hF
  let R : Problem F.theory (Λ' × ℝ) Unit :=
    ((P.comp (contDiff_faceMap e hg t)).problem fun _ _ => ()).comp Prod.fst
  have h5 : R.AgreesNear (((P.comp (contDiff_faceMap e hg t)).problem fun _ _ => ()).comp Prod.fst)
      (l, 0) := .of_forall fun _ => ⟨rfl, rfl, rfl⟩
  have h6 : HasFDerivAt (Prod.snd : Λ' × ℝ → ℝ) ((1 : ℝ) • .snd ℝ Λ' ℝ) (l, 0) := by
    rw [one_smul]
    exact hasFDerivAt_snd
  exact h5.hasDimension_iff.1 (Problem.HasDimension.of_level (u := fun p _ => p.2) (a := 0)
    ((h5.exists_isLinearization_level_iff h6).2 ⟨_, h1, h3, h4⟩))

/-- **Regular families over a face** of the parameters. -/
theorem isRegularTo_level_faceTime (hC : F.imaginaryForms.IsEmbedded C) (hg : ContDiff ℝ ∞ g)
    {S : Set (M → FormSpace)} {U : Set Λ'} {k : ℤ}
    (h : ((P.comp (contDiff_faceMap e hg t)).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ S ∧ z.1 ∈ U} k) :
    ((P.problem fun _ _ => ()).level (fun l _ => faceTime e g l) t).IsRegularTo
      {z | z.2 ∈ S ∧ (e.symm z.1).1 ∈ U} k := by
  rintro ⟨m, A⟩ hz L hL hF hd
  obtain ⟨hz, hm⟩ := Problem.mem_solutions_level.1 hz
  obtain ⟨l, rfl⟩ : ∃ l, faceMap e g t l = m := ⟨_, (congrArg (faceMap e g · _) hm).symm.trans
    (faceMap_faceTime e m)⟩
  obtain ⟨L', -, h1, h2⟩ := exists_isLinearization hC hg hz.1
  obtain ⟨L₀, hL₀, hF₀, hd₀⟩ := hasDimension_of_level hC hg hz.1 ⟨L, hL, hF, rfl⟩
  have h3 := hz.2.2
  rw [symm_faceMap_fst] at h3
  rw [hL.eq h2]
  refine surjective_withGraph ?_
  rw [← hL₀.eq h1]
  exact h (l, A) ⟨⟨hz.1.1, hz.1.2, hz.1.3⟩, hz.2.1, h3⟩ L₀ hL₀ hF₀ (hd₀.trans_le hd)

end Bordism

namespace QuaternionBundle.Ends.SignSystem

open Bordism

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {Q : Perturbation F} {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2}
  {o₀ : ∀ k, (N k).Signs} (σ : W.SignSystem Q r d o₀) {Λ Λ' : Type} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [FiniteDimensional ℝ Λ'] {P : Family F Λ} (hP : P.IsOver W Q) {C : ℝ≥0}

/-- **The number of solutions over a face** of the parameters. -/
theorem number_level_faceTime (hC : F.imaginaryForms.IsEmbedded C) (e : (Λ' × ℝ) ≃L[ℝ] Λ)
    {g : Λ' → ℝ} (hg : ContDiff ℝ ∞ g) (t : ℝ) (U : Set Λ') (x : ∀ k, (N k).CriticalClass) :
    ((P.problem fun _ _ => ()).level (fun l _ => faceTime e g l) t).number
        {z | z.2 ∈ W.withLimits x ∧ (e.symm z.1).1 ∈ U} (σ.signs hP x).sgn =
      basisSign e * (lastSign Λ' * lastSign Unit) *
        σ.number (hP.comp (contDiff_faceMap e hg t)) U x := by
  classical
  let P₀ := (P.comp (contDiff_faceMap e hg t)).problem (Φ := Unit) fun _ _ => ()
  let P₁ := (P.problem fun _ _ => ()).level (fun l _ => faceTime e g l) t
  let K₀ : Set (Λ' × (M → FormSpace)) := {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U}
  let K₁ : Set (Λ × (M → FormSpace)) := {z | z.2 ∈ W.withLimits x ∧ (e.symm z.1).1 ∈ U}
  have h0 {l l' : Λ'} (h : faceMap e g t l = faceMap e g t l') : l = l' := by
    simpa only [symm_faceMap_fst] using congrArg (fun m => (e.symm m).1) h
  have h1 {l : Λ'} {A : M → FormSpace} :
      (faceMap e g t l, A) ∈ P₁.solutions K₁ ↔ (l, A) ∈ P₀.solutions K₀ := by
    refine Problem.mem_solutions_level.trans ((and_iff_left (faceTime_faceMap e l)).trans
      (and_congr ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩ (and_congr_right' ?_)))
    rw [symm_faceMap_fst]
  let f : P₀.solutions K₀ ≃ P₁.solutions K₁ := .ofBijective
    (fun z => ⟨(faceMap e g t z.1.1, z.1.2), h1.2 z.2⟩) ⟨fun z w h => Subtype.ext
      (Prod.ext (h0 (congrArg (fun z => z.1.1) h)) (congrArg (fun z => z.1.2) h)),
        fun ⟨⟨m, A⟩, hz⟩ => by
          obtain ⟨l, rfl⟩ : ∃ l, faceMap e g t l = m := ⟨_, (congrArg (faceMap e g · _)
            (Problem.mem_solutions_level.1 hz).2).symm.trans (faceMap_faceTime e m)⟩
          exact ⟨⟨(l, A), h1.1 hz⟩, rfl⟩⟩
  let q : Quotient (P₀.setoid K₀) ≃ Quotient (P₁.setoid K₁) :=
    Quotient.congr f fun z w => and_congr_left' ⟨congrArg (faceMap e g t), h0⟩
  rw [number, Problem.number, Problem.number, Problem.count, Problem.count, ← smul_eq_mul,
    smul_finsum]
  refine (finsum_eq_of_bijective q q.bijective fun c => ?_).symm
  have h2 : q c = ⟦f c.out⟧ := (congrArg q c.out_eq).symm
  obtain ⟨h3, h4⟩ := h2 ▸ Quotient.mk_out (s := P₁.setoid K₁) (f c.out)
  have h5 := (Problem.mem_solutions_level.1 (f c.out).2).1.1
  have h6 : P₁.IsRegular (f c.out).1 ↔ P₀.IsRegular c.out.1 := isRegular_level_iff hC hg h5
  have hu : F.theory.IsCondition fun (l : Λ) (_ : M → FormSpace) => ((), faceTime e g l - t) :=
    F.theory.isCondition_of_contDiff (f := fun l => ((), faceTime e g l - t))
      (contDiff_const.prodMk ((contDiff_faceTime e hg).sub contDiff_const))
  have h7 {z} (hz : z ∈ P₁.solutions K₁) {w} (hw : w ∈ P₁.solutions K₁) (h : z.1 = w.1)
      (h' : F.IsGaugeEquivalent z.2 w.2) (hr : P₁.IsRegular z) : P₁.IsRegular w ∧
        (σ.signs hP x).sgn (Ψ := Unit × ℝ) z (P₁.linearization z) =
          (σ.signs hP x).sgn (Ψ := Unit × ℝ) w (P₁.linearization w) :=
    ((σ.isCoherent hP).isInvariant x).sgn_eq hu hz.1.isField hw.1.isField hz.2.1 hw.2.1 h h' hr
  by_cases h8 : P₀.IsRegular c.out.1
  · obtain ⟨h9, h10⟩ := h7 (f c.out).2 (q c).out.2 h3.symm (F.theory.equivalence.symm h4) (h6.2 h8)
    obtain ⟨L, hL, hL₀, hL₁⟩ := exists_isLinearization hC hg h5
    refine (congrArg _ (if_pos h8)).trans (Eq.trans ?_ (h10.trans (if_pos h9).symm))
    have h11 : P₁.linearization (f c.out).1 = _ := hL₁.linearization_eq
    have h12 : P₀.linearization c.out.1 = _ := hL₀.linearization_eq
    have h13 : (onGraph e (fderiv ℝ g c.out.1.1) L).IsInvertible := by
      obtain ⟨L', hL', hi⟩ := h8
      exact hL'.eq hL₀ ▸ hi
    have h14 : (f c.out).1 ∈ {z : Λ × (M → FormSpace) | z.2 ∈ W.withLimits x} := c.out.2.2.1
    rw [h11, h12]
    refine Eq.symm ((dif_pos h14).trans (((σ.signs hP x).signOf_withGraph
      (z := ⟨(f c.out).1, h14⟩) (Family.fst_comp_eq_fieldOperator hL h5.isField) h13).trans ?_))
    refine congrArg _ (Eq.symm ((dif_pos c.out.2.2.1).trans ?_))
    exact (σ.sign_eq hP (hP.comp (contDiff_faceMap e hg t)) (P.agreesAt_comp _ _).symm x
      c.out.2.2.1 _).symm
  · rw [if_neg h8, if_neg fun h => h8 (h6.1 (h7 (q c).out.2 (f c.out).2 h3 h4 h).1), smul_zero]

end QuaternionBundle.Ends.SignSystem

end FurtherProofs.InstantonKnot
