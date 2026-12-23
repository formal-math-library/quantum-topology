/-
Continuation maps commute with the map `U` on homology.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.ChainMaps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Functions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.SectionPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.EndZeros

/-!
# Continuation maps and the map `U`

The map `U` of a datum counts trajectories on which a function of the slice at time zero vanishes.
On a four-manifold with one incoming and one outgoing end the monopoles on which such a function
vanishes on a slice far out on the incoming end are counted by the continuation map after `U`, and
by `U` after the continuation map on the outgoing end.  If both functions are sections of one line
bundle over the monopoles, then these numbers have the same effect up to a chain homotopy.  Its
entries count monopoles of dimension one.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.exists_map_action_sub_eq`: continuation
  maps commute with `U` up to a homotopy.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.map_action_sub_mem_range`: continuation
  maps commute with `U` on homology.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Set Function Filter Manifold Module MeasureTheory
open FurtherProofs.AdmissibleFloer
open MonopoleFloer (integralCut IsGenericSection)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The sign between the zeros on the cylinder and the map `U`. -/
private def cutSign : ℤ := lastSign Unit * lastSign ℂ * frameSign Complex.basisOneI

private theorem isUnit_cutSign : IsUnit cutSign :=
  ((Int.isUnit_iff.2 (lastSign_eq Unit)).mul (Int.isUnit_iff.2 (lastSign_eq ℂ))).mul
    (.of_mul_eq_one _ (frameSign_mul_self _))

/-- The map `U` counts zeros of an equivariant function. -/
private theorem CountedDatum.exists_cutFunction (N : CountedDatum) {p : N.Slice}
    (σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ})
    (A : PhaseAtlas N.frame) :
    ∃ p τ f g, N.toSliceDatum.IsBasepointFactor p A.character τ ∧
      N.toSliceDatum.IsEquivariantFunction A.character f ∧
      N.toSliceDatum.IsEquivariantFunction A.character g ∧ N.toSliceDatum.IsCutFunction f g 3 ∧
      ∀ s t, ((N.toSliceDatum.family (Unit × ℝ)).problem (SliceDatum.cutCondition f g)).number
        {u | u.2 ∈ withLimits N.toSliceDatum.cylinder.toEnd (SliceDatum.limits s t) ∧ |u.1.2| < 1}
          (N.normalSigns.signs.withParameter (SliceDatum.limits s t)).sgn =
            cutSign * integralCut N.orientation σ s t := by
  obtain ⟨τ, f, g, hτ, hf, hg, h, h1⟩ := N.isRegular.exists_integralCut_eq N.orientation σ A
  refine ⟨p, τ, f, g, hτ, hf, hg, h, fun s t => ?_⟩
  exact (h.number_eq (by norm_num) N.isRegular hτ hf hg (N.hasOfficialCutSigns hτ hf hg h)
    N.isCoherent_normalSigns.withParameter.isInvariant (U := {l | |l.2| < 1}) (by simp) s t).trans
      (congrArg (cutSign * ·) (congrFun₂ h1 s t).symm)

/-- A matrix with a common factor. -/
private theorem mapOfMatrix_eq_smul {α β : Type*} [Finite β] {z : α → β → ℤ}
    {L : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)} {e : ℤ} (h : ∀ a b, z a b = e * L (.single a 1) b) :
    mapOfMatrix z = e • L :=
  Finsupp.lhom_ext' fun a => LinearMap.ext_ring (Finsupp.ext fun b =>
    (mapOfMatrix_single_apply ..).trans ((one_mul _).trans (h a b)))

namespace SpincBundle.Continuation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {N N' : CountedDatum} {W : S.Continuation N N'}

/-- **Zeros of sections of one line bundle** have the same effect up to a homotopy, whose entries
count monopoles of dimension one. -/
private theorem exists_zeroNumber_homotopy (hE : finrank ℝ E = 4) {P : S.Family Unit}
    (hP : P.IsOver W) (hr : P.IsRegularOver W (fun _ _ => ()) univ 2) {ψ : (M → ℂ) → ℂ}
    (hψ : ∀ g, ContMDiff I 𝓘(ℝ, ℂ) ∞ g → (∀ x, ‖g x‖ = 1) → ‖ψ g‖ = 1)
    {F G F' G' : (M → PairSpace) → ℂ} (hF : S.IsSection ψ F) (hG : S.IsSection ψ G)
    (hF' : S.IsSection ψ F') (hG' : S.IsSection ψ G') (h : P.HasRegularZeros W F G)
    (h' : P.HasRegularZeros W F' G') :
    ∃ L : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ),
      mapOfMatrix (fun a b => W.signs.zeroNumber hP F G (limits a b)) -
        mapOfMatrix (fun a b => W.signs.zeroNumber hP F' G' (limits a b)) =
          N'.differential ∘ₗ L + L ∘ₗ N.differential ∧
      ∀ a b, L (.single a 1) b ≠ 0 → ∃ v ∈ withLimits W.toEnd (limits a b),
        (P.problem fun _ _ => ()).IsSolution ((), v) ∧
          (P.problem fun _ _ => ()).HasDimension ((), v) 1 := by
  classical
  have := N'.isRegular.finite_criticalClass
  obtain ⟨C, U, hU, t, h1⟩ := W.signs.exists_zeroNumber_sub_eq hE hP hr hψ hF hG hF' hG' h h'
  let o := W.signs.signs hU.hasRegularEnds.toIsCylindrical
  let n a b := ((P.constant ((Unit × ℝ) × ℝ)).problem C).number
    {z | z.2 ∈ withLimits W.toEnd (limits a b) ∧ z.1 ∈ U} (o (limits a b)).sgn
  let u : ℤ := -(t * productSign (ℂ × ℝ) ℝ)
  have hu : (-1 : ℤ) ^ finrank ℝ (ℂ × ℝ) = -1 ∧ (-1 : ℤ) ^ finrank ℝ ((Unit × ℝ) × ℝ) = 1 := by
    simp [finrank_zero_of_subsingleton (M := Unit), pow_succ]
  have h2 : mapOfMatrix (fun a b => W.signs.zeroNumber hP F G (limits a b)) -
      mapOfMatrix (fun a b => W.signs.zeroNumber hP F' G' (limits a b)) =
        N'.differential ∘ₗ (u • mapOfMatrix n) + (u • mapOfMatrix n) ∘ₗ N.differential := by
    refine Finsupp.lhom_ext' fun a => LinearMap.ext_ring (Finsupp.ext fun b => ?_)
    have h3 := h1 (limits a b) (hasLoss a b hE hU)
    rw [← Finset.mul_sum, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique,
      Sum.elim_inl, Sum.elim_inr] at h3
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.lsingle_apply,
      mapOfMatrix_single_apply, one_mul, smul_eq_mul, map_smul] at h3 ⊢
    rw [h3, hu.1, hu.2]
    ring
  refine ⟨_, h2, fun a b hab => ?_⟩
  have h3 : n a b ≠ 0 := fun h0 => hab (by simp [mapOfMatrix_single_apply, h0])
  obtain ⟨q, hq⟩ := not_forall.1 fun h0 => h3 (finsum_eq_zero_of_forall_eq_zero h0)
  have h4 := q.out.2.1
  refine ⟨q.out.1.2, q.out.2.2.1, ⟨h4.1, h4.2, rfl⟩, (hr.hasRegularEnds.hasDimension_constant_iff
    hU.hasRegularEnds.isCondition h4 q.out.2.2.1).1 ?_⟩
  convert (of_not_not fun h => hq (if_neg h) :
    ((P.constant ((Unit × ℝ) × ℝ)).problem C).IsRegular q.out.1).hasDimension using 1
  simp [finrank_prod, Complex.finrank_real_complex, finrank_zero_of_subsingleton (M := Unit)]

/-- **Continuation maps commute with `U`** up to a homotopy that counts monopoles of dimension one,
if the characters of both ends belong to one line bundle. -/
theorem exists_map_action_sub_eq (hE : finrank ℝ E = 4) {P : S.Family Unit}
    (hP : P.IsOver W) (hr : P.IsRegularOver W (fun _ _ => ()) univ 2)
    (hs : ∀ (A : PhaseAtlas N.frame) (A' : PhaseAtlas N'.frame) {t t' : ℝ}, t < 0 → 0 < t' →
      ∃ θ : (M → PairSpace) → ℂ, (∀ v, ‖θ v‖ = 1) ∧ S.IsSection (fun g =>
        A.character (fun y => g ((Ends.toEnd W (.inl ())).map (t, y))) *
          conj (A'.character fun y => g ((Ends.toEnd W (.inr ())).map (t', y)))) θ)
    {p p'} (σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ})
    (σ' : {σ // IsGenericSection N'.isLocalFrameOn N'.field N'.perturbation p' σ}) :
    ∃ L : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ),
      W.map hP.isCylindrical ∘ₗ mapOfMatrix
          (fun a b : N.CriticalClass => integralCut N.orientation σ a b) -
        mapOfMatrix (fun a b : N'.CriticalClass => integralCut N'.orientation σ' a b) ∘ₗ
          W.map hP.isCylindrical = N'.differential ∘ₗ L + L ∘ₗ N.differential ∧
      ∀ a b, L (.single a 1) b ≠ 0 → ∃ v ∈ withLimits W.toEnd (limits a b),
        (P.problem fun _ _ => ()).IsSolution ((), v) ∧
          (P.problem fun _ _ => ()).HasDimension ((), v) 1 := by
  have := N.isRegular.finite_criticalClass
  have := N'.isRegular.finite_criticalClass
  obtain ⟨A⟩ := nonempty_phaseAtlas N.isLocalFrameOn
  obtain ⟨A'⟩ := nonempty_phaseAtlas N'.isLocalFrameOn
  obtain ⟨p, θ, f, g, hθ, hf, hg, h, hn⟩ := N.exists_cutFunction σ A
  obtain ⟨p', θ', f', g', hθ', hf', hg', h', hn'⟩ := N'.exists_cutFunction σ' A'
  obtain ⟨e, he⟩ := W.signs.exists_eventually_hasRegularZeros hE
    (Sum.rec (fun _ => N.isCoherent_normalSigns.isInvariant)
      fun _ => N'.isCoherent_normalSigns.isInvariant) hP
    (hr.of_withLimits zero_le_two hr.hasRegularEnds fun x => ⟨x, rfl⟩)
  obtain ⟨R, ⟨h1, h2⟩, hR⟩ := (((he (.inl ()) hθ hf hg h hn).and
    (he (.inr ()) hθ' hf' hg' h' hn')).and (eventually_gt_atTop 0)).exists
  obtain ⟨w, hw, hws⟩ := hs A A' (t := -1 * R) (t' := 1 * R) (by linarith) (by linarith)
  let l := (Ends.toEnd W (.inl ())).toNeck
  let l' := (Ends.toEnd W (.inr ())).toNeck
  have hl : -1 * R ∈ l.times := show (0 : ℝ) < -1 * (-1 * R) by linarith
  have hl' : 1 * R ∈ l'.times := show (0 : ℝ) < 1 * (1 * R) by linarith
  let ψ (u : M → ℂ) : ℂ := A.character fun y => u (l.map (-1 * R, y))
  have hsF {F} (hF : N.toSliceDatum.IsEquivariantFunction A.character F) :
      S.IsSection ψ fun v => F (l.slice v (-1 * R)) := l.isSection_slice hF hl
  have hsF' {F} (hF : N'.toSliceDatum.IsEquivariantFunction A'.character F) :
      S.IsSection ψ fun v => w v * F (l'.slice v (1 * R)) :=
    (hws.mul (l'.isSection_slice hF hl')).congr fun u hu hu1 => by
      have h3 := hθ'.norm_character (l'.comp_mem_gaugeGroup hu hu1 hl')
      refine (mul_assoc _ _ _).trans ((congrArg _ ?_).trans (mul_one _))
      refine (Complex.conj_mul' _).trans ?_
      exact_mod_cast (congrArg (· ^ 2) h3).trans (one_pow 2)
  have hw' : (fun (r : Unit × ℝ) v => zeroPair (w v * f' (l'.slice v (1 * R)))
      (w v * g' (l'.slice v (1 * R))) r.2) =
        fun r v => zeroPair (f' (l'.slice v (1 * R))) (g' (l'.slice v (1 * R))) r.2 :=
    funext₂ fun r v => zeroPair_mul (hw v)
  obtain ⟨L, h3, hL⟩ := exists_zeroNumber_homotopy hE hP hr
    (fun u hu hu1 => hθ.norm_character (l.comp_mem_gaugeGroup hu hu1 hl)) (hsF hf) (hsF hg)
      (hsF' hf') (hsF' hg') h1.1 ((congrArg (Family.IsRegularOver _ W · _ 0) hw').mpr h2.1)
  let m : ∀ k, (slices N N' k).CriticalClass → (slices N N' k).CriticalClass → ℤ := Sum.rec
    (fun _ (s t : N.CriticalClass) => cutSign * integralCut N.orientation σ s t)
      fun _ (s t : N'.CriticalClass) => cutSign * integralCut N'.orientation σ' s t
  have h4 : mapOfMatrix (fun a b => W.signs.zeroNumber hP (fun v => f (l.slice v (-1 * R)))
      (fun v => g (l.slice v (-1 * R))) (limits a b)) =
        (e : ℤ) • W.map hP.isCylindrical ∘ₗ mapOfMatrix fun s t : N.CriticalClass =>
          cutSign * integralCut N.orientation σ s t :=
    mapOfMatrix_eq_smul fun a b => (h1.2 (limits a b)).trans
      (congrArg (_ * ·) (lossNumber_inl m (W.signs.number hP.isCylindrical univ) a b))
  have h5 : mapOfMatrix (fun a b => W.signs.zeroNumber hP (fun v => w v * f' (l'.slice v (1 * R)))
      (fun v => w v * g' (l'.slice v (1 * R))) (limits a b)) =
        (e : ℤ) • (mapOfMatrix fun s t : N'.CriticalClass =>
          cutSign * integralCut N'.orientation σ' s t) ∘ₗ W.map hP.isCylindrical :=
    mapOfMatrix_eq_smul fun a b => (congrArg (fun C => ((P.constant (Unit × ℝ)).problem C).number
      _ _) hw').trans ((h2.2 (limits a b)).trans
        (congrArg (_ * ·) (lossNumber_inr m (W.signs.number hP.isCylindrical univ) a b)))
  have h6 {α β : Type} [Finite β] (z : α → β → ℤ) :
      mapOfMatrix (fun a b => cutSign * z a b) = cutSign • mapOfMatrix z :=
    mapOfMatrix_eq_smul fun a b => congrArg (cutSign * ·)
      ((mapOfMatrix_single_apply ..).trans (one_mul _)).symm
  rw [h4, h5, h6, h6, LinearMap.comp_smul, LinearMap.smul_comp] at h3
  have h7 := Int.isUnit_mul_self (e.isUnit.mul isUnit_cutSign)
  refine ⟨((e : ℤ) * cutSign) • L, ?_, fun a b hab => hL a b fun h => hab ?_⟩
  · rw [LinearMap.comp_smul, LinearMap.smul_comp, ← smul_add, ← h3]
    linear_combination (norm := module) -h7 • (W.map hP.isCylindrical ∘ₗ mapOfMatrix
        (fun a b : N.CriticalClass => integralCut N.orientation σ a b) -
      mapOfMatrix (fun a b : N'.CriticalClass => integralCut N'.orientation σ' a b) ∘ₗ
        W.map hP.isCylindrical)
  · rw [LinearMap.smul_apply, Finsupp.smul_apply, h, smul_zero]

/-- **Continuation maps commute with `U`** on homology, if the characters of both ends belong to one
line bundle. -/
theorem map_action_sub_mem_range (hE : finrank ℝ E = 4) {P : S.Family Unit}
    (hP : P.IsOver W) (hr : P.IsRegularOver W (fun _ _ => ()) univ 2)
    (hs : ∀ (A : PhaseAtlas N.frame) (A' : PhaseAtlas N'.frame) {t t' : ℝ}, t < 0 → 0 < t' →
      ∃ θ : (M → PairSpace) → ℂ, (∀ v, ‖θ v‖ = 1) ∧ S.IsSection (fun g =>
        A.character (fun y => g ((Ends.toEnd W (.inl ())).map (t, y))) *
          conj (A'.character fun y => g ((Ends.toEnd W (.inr ())).map (t', y)))) θ)
    {p p'} (σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ})
    (σ' : {σ // IsGenericSection N'.isLocalFrameOn N'.field N'.perturbation p' σ})
    {x : N.CriticalClass →₀ ℤ} (hx : N.differential x = 0) :
    W.map hP.isCylindrical (mapOfMatrix
        (fun a b : N.CriticalClass => integralCut N.orientation σ a b) x) -
      mapOfMatrix (fun a b : N'.CriticalClass => integralCut N'.orientation σ' a b)
        (W.map hP.isCylindrical x) ∈ LinearMap.range N'.differential := by
  obtain ⟨L, hL, -⟩ := exists_map_action_sub_eq hE hP hr hs σ σ'
  refine ⟨L x, ((congrArg (· x) hL).trans ?_).symm⟩
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hx, map_zero, add_zero]

end SpincBundle.Continuation

end FurtherProofs.MonopoleKnot
