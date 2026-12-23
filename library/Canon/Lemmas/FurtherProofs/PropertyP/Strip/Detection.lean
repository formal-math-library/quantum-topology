/-
The terms in a strip of tori detect the cokernel of the linearised equation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.EndDetection
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.GaugePart
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.Span
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.Terms

/-!
# Detection by the terms in a strip of tori

On an end of a framed four-manifold let the perturbation not depend on the connection on a strip of
tori.  If the two translations of the strip belong to anticommuting quaternions, the holonomies
along the loops in some of the tori at late times span the imaginary quaternions, for every
solution.  So a form orthogonal to the range of the linearised equation and to all terms which are
given by these holonomies vanishes on an open set, and by unique continuation it is zero.

## Main definition

* `FurtherProofs.PropertyP.TorusStrip.terms Φ q T₀`: the terms in the strip after the time `T₀`.

## Main results

* `FurtherProofs.PropertyP.TorusStrip.ae_eq_zero_of_terms`: detection on a strip.
* `FurtherProofs.PropertyP.TorusStrip.eq_zero_of_terms`: detection.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ}

namespace TorusStrip

variable (Φ : TorusStrip e G) (b : ℝ)

omit [BoundarylessManifold I M] in
theorem isOpen_region (he : IsLocalFrameOn I E ∞ e univ) : IsOpen (Φ.region b) :=
  Φ.isOpen_image_coord he ((isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 0)).union
      (isOpen_lt continuous_const (continuous_apply 1)))) fun _ hp => hp.1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
theorem smul_mem_region (g : G) {x : M} (hx : x ∈ Φ.region b) : g • x ∈ Φ.region b := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨m, n, h⟩ := Φ.exists_smul_eq g
  rw [h p hp.1]
  exact mem_image_of_mem _ (by simpa using hp)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
theorem isPreconnected_region : IsPreconnected (Φ.region b) := by
  have h0 : ∀ (i : Fin 4) (c : ℝ), Convex ℝ {p : Fin 4 → ℝ | c < p i} := fun i c =>
    convex_halfSpace_gt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).isLinear c
  have h1 : {p : Fin 4 → ℝ | 0 < p 0 ∧ (b < p 0 ∨ 1 < p 1)} =
      {p | 0 < p 0} ∩ {p | b < p 0} ∪ {p | 0 < p 0} ∩ {p | 1 < p 1} := by
    ext p
    exact and_or_left
  have h2 : IsPreconnected {p : Fin 4 → ℝ | 0 < p 0 ∧ (b < p 0 ∨ 1 < p 1)} := by
    rw [h1]
    refine IsPreconnected.union ![max 0 b + 1, 2, 0, 0] ?_ ?_
      ((h0 0 0).inter (h0 0 b)).isPreconnected ((h0 0 0).inter (h0 1 1)).isPreconnected
    · exact ⟨(le_max_left 0 b).trans_lt (lt_add_one _), (le_max_right 0 b).trans_lt (lt_add_one _)⟩
    · exact ⟨(le_max_left 0 b).trans_lt (lt_add_one _), one_lt_two (α := ℝ)⟩
  exact h2.image _ (Φ.contMDiffOn_coord.continuousOn.mono fun p hp => hp.1)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

variable (q) in
/-- The terms in the strip after the time `T₀`. -/
def terms (T₀ : ℝ) : Set (FiniteTerm I e q) :=
  {R | ∃ a b, T₀ ≤ a ∧ R.1.IsStripTerm Φ (Icc a b)}

variable [SigmaCompactSpace M] [T2Space M] [Fintype G] {P : Perturbation (I := I) e q}
  {A : Fin 4 → M → ℍ[ℝ]} {C C₁ : ℝ≥0} {ht : IsTwist e q} {hA : IsConnection I q A}
  {hm : MemLp (deformationPotential he A) ∞ (frameVolume e)} {hC : IsEmbedded he q C}
  {hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)} {σ : M → ℝ}

/-- **Forms orthogonal to the terms in a strip** and to the range of the linearised equation vanish
on the strip. -/
theorem ae_eq_zero_of_terms (hab : q Φ.first * q Φ.second = -(q Φ.second * q Φ.first))
    (hσ : IsExhaustion e σ) {B : ℝ} (hB : ∀ x i j k, |structureFunction he i j k x| ≤ B) {K : ℝ}
    (hK : ∀ i x, ‖A i x‖ ≤ K) (hgap : HasGap (I := I) e q A C₁) (hsol : IsSolution he P A)
    (hb : P.IsQuietOn (Φ.region b)) {T₀ : ℝ}
    {w : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hw : ∀ J, ⟪w, sliceDeriv P ht hA hm hC hd 0 J⟫ = 0)
    (hR : ∀ R ∈ Φ.terms q T₀, ⟪w, perturbationForm hA R.2⟫ = 0) :
    ∀ᵐ x ∂frameVolume e, x ∈ Φ.region b → w.1 x = 0 := by
  obtain ⟨s, x, r, h2, hr, hs, hx, hr0, hli⟩ :=
    Φ.exists_linearIndependent_holonomy he ht hab hA hsol.integrable (max b T₀ + 1)
  set γ := Φ.loops 0 x h2 hr
  obtain ⟨f, hf, hf'⟩ := w.2
  have hw0 := ae_apply_zero_eq_zero ht hA hm hC hd hσ hB hK hgap hsol hw
  have h3 := γ.ae_eq_zero_of_integral_term ht he
    (h := fun m => (Φ.loops m x h2 hr).holonomy q A)
    (fun m => PathFamily.contDiff_holonomy hA) hli hf' ((Lp.memLp w.1).ae_eq hf)
    (by filter_upwards [hw0, hf] with x hx hx' using hx' ▸ hx) fun m v hv => by
      obtain ⟨R, hR1, hR2⟩ := Φ.exists_isStripTerm ht he m hx h2 hr (w := v) fun i =>
        ⟨(hv i).contDiff, (hv i).hasCompactSupport, (hv i).tsupport_subset⟩
      have h5 := hR1.support_ne_top (by linarith) ht he
      rw [← hR ⟨R, h5⟩ ⟨_, _, by linarith [le_max_right b T₀], hR1⟩, inner_perturbationForm]
      refine integral_congr_ae ?_
      filter_upwards [hf] with x hx
      rw [hx, hR2]
      rfl
  obtain ⟨Ψ, -, hΨ, -⟩ := γ.exists_partialDiffeomorph he
  have h4 : IsOpen (γ.coord '' γ.box) := hΨ ▸ Ψ.open_target
  have h5 : ![s, x, 0, 0] ∈ γ.box := Metric.mem_ball_self hr0
  have h6 : γ.coord ![s, x, 0, 0] ∈ Φ.region b := by
    have h7 : γ.coord ![s, x, 0, 0] = Φ.coord ![s, x, 0, 0] :=
      extendTime_of_one_le (one_le_two.trans h2)
    rw [h7]
    refine mem_image_of_mem _ ⟨two_pos.trans_le h2, Or.inl ?_⟩
    show b < s
    linarith [le_max_left b T₀]
  exact hb.ae_eq_zero (Φ.isOpen_region b he) (fun g x hx => Φ.smul_mem_region b g hx)
    ((Φ.isPreconnected_region b).image _ continuous_quot_mk.continuousOn) hσ hB hw h4
    ⟨_, h6, mem_image_of_mem _ h5⟩ (by
      filter_upwards [h3, hf] with x hx hx' hxO using hx'.trans (hx hxO))

/-- **The terms in strips of tori detect the cokernel** of the linearised equation at every
solution, if the strips meet all components modulo the group. -/
theorem eq_zero_of_terms {ν κ : Type*} [Countable ν] {Φ : ν → TorusStrip e G} {b : ν → ℝ}
    (hab : ∀ m, q (Φ m).first * q (Φ m).second = -(q (Φ m).second * q (Φ m).first))
    (hσ : IsExhaustion e σ) {B : ℝ} (hB : ∀ x i j k, |structureFunction he i j k x| ≤ B) {K : ℝ}
    (hK : ∀ i x, ‖A i x‖ ≤ K) (hgap : HasGap (I := I) e q A C₁) (hsol : IsSolution he P A)
    {Ω : Set M} {t : κ → M → ℝ} {N : κ → Set M} {T : κ → Set ℝ} (hP : P.IsSliced Ω t N)
    (hS : IsNeckSystem G he Ω t N T) (htG : ∀ (k : κ) (g : G), ∀ x ∈ N k, t k (g • x) = t k x)
    (hb : ∀ m, P.IsQuietOn ((Φ m).region (b m)))
    (hΩ : ∀ x, ∃ m, ∃ y ∈ Ω ∩ (Φ m).region (b m),
      Quotient.mk (MulAction.orbitRel G M) y ∈ connectedComponent (Quotient.mk _ x)) {T₀ : ℝ}
    {w : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hw : ∀ J, ⟪w, sliceDeriv P ht hA hm hC hd 0 J⟫ = 0)
    (hR : ∀ m, ∀ R ∈ (Φ m).terms q T₀, ⟪w, perturbationForm hA R.2⟫ = 0) : w = 0 := by
  refine hP.eq_zero_of_forall_exists hS htG hσ hB hw
    (isOpen_iUnion fun m => (Φ m).isOpen_region (b m) he) (fun x => ?_) ?_
  · obtain ⟨m, y, hy, hxy⟩ := hΩ x
    exact ⟨y, ⟨hy.1, mem_iUnion_of_mem m hy.2⟩, hxy⟩
  · filter_upwards [ae_all_iff.2 fun m =>
      (Φ m).ae_eq_zero_of_terms (b m) (hab m) hσ hB hK hgap hsol (hb m) hw (hR m)] with x hx hxO
    obtain ⟨m, hm⟩ := mem_iUnion.1 hxO
    exact hx m hm

end TorusStrip

end FurtherProofs.PropertyP
