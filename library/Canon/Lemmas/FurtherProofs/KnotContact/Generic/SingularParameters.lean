/-
Structures with singular solutions lie in a closed set without interior.
-/
import Canon.Lemmas.Analysis.ParametrisedTransversality.Generic
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.LinearBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.NearMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.EquationDerivative
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.EquationFactor
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Operator

/-!
# Singular parameters

Let the linearised equation of a holomorphic map be Fredholm, and onto together with the variations
of the almost complex structure.  Then near the map the structures with a singular solution lie in a
closed set without interior: this is parametrised transversality for the universal equation, whose
derivative is the linearised equation up to a bounded field of isomorphisms.

## Main results

* `KnotContact.IsUniversalMap.fderiv_apply`: the derivative of the universal equation.
* `KnotContact.IsUniversalMap.exists_singular_parameters`
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily punctured)
open Gluing (Motion)
open ScaledHalfPlane (IsMarking area operator scale sections)

/-- The derivative of a curve of integrable functions is that of their values. -/
theorem ae_eq_of_hasDerivAt {α E : Type*} {mα : MeasurableSpace α} {m : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℝ → Lp E p m}
    {f' : Lp E p m} (hf : HasDerivAt f f' 0) {g : ℝ → α → E} (hg : ∀ᶠ ε in 𝓝 0, f ε =ᵐ[m] g ε)
    {g' : α → E} (hg' : ∀ᵐ z ∂m, HasDerivAt (fun ε => g ε z) (g' z) 0) : f' =ᵐ[m] g' := by
  have h1 := tendstoInMeasure_of_tendsto_Lp (hasDerivAt_iff_tendsto_slope_zero.1 hf)
  obtain ⟨e, he, h2⟩ := h1.exists_seq_tendsto_ae'
  have h3 : ∀ᶠ n in atTop, f (e n) =ᵐ[m] g (e n) :=
    (he.mono_right nhdsWithin_le_nhds).eventually hg
  obtain ⟨M, hM⟩ := eventually_atTop.1 h3
  have h4 : ∀ᵐ z ∂m, ∀ n, M ≤ n → f (e n) z = g (e n) z :=
    ae_all_iff.2 fun n => by
      by_cases hn : M ≤ n
      · filter_upwards [hM n hn] with z hz _ using hz
      · exact .of_forall fun z h => absurd h hn
  have h5 : ∀ᵐ z ∂m, ∀ n, ((e n)⁻¹ • (f (0 + e n) - f 0) : Lp E p m) z =
      (e n)⁻¹ • (f (0 + e n) z - f 0 z) := ae_all_iff.2 fun n => by
    filter_upwards [Lp.coeFn_smul (e n)⁻¹ (f (0 + e n) - f 0), Lp.coeFn_sub (f (0 + e n)) (f 0)]
      with z h6 h7
    rw [h6, Pi.smul_apply, h7, Pi.sub_apply]
  filter_upwards [h2, hg', h4, h5, hg.self_of_nhds] with z h2 h3 h4 h5 h6
  refine tendsto_nhds_unique h2 (((hasDerivAt_iff_tendsto_slope_zero.1 h3).comp he).congr' ?_)
  filter_upwards [eventually_ge_atTop M] with n hn
  rw [h5, Function.comp_apply, h6, zero_add, h4 n hn]

/-- An operator on a product with a space of finite dimension is Fredholm if its restriction to the
other factor is. -/
theorem isFredholm_of_comp_inl {X F V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {T : X × V →L[ℝ] F} (hT : (T.comp (.inl ℝ X V)).IsFredholm) :
    T.IsFredholm := by
  obtain ⟨v, hv⟩ := hT.exists_isQuasiInverse
  have h1 : (LinearMap.fst ℝ X V).IsQuasiInverse (LinearMap.inl ℝ X V) := by
    refine ⟨LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_,
      LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_⟩
    · have h0 : LinearMap.fst ℝ X V ∘ₗ LinearMap.inl ℝ X V - .id = 0 := sub_eq_zero.2 rfl
      rw [h0]
      exact .zero
    · have h0 := (LinearMap.HasFiniteRange.of_finite_dom (f := -LinearMap.inr ℝ X V)).comp_right
        (LinearMap.snd ℝ X V)
      refine (congrArg LinearMap.HasFiniteRange (LinearMap.ext fun x => Prod.ext ?_ ?_)).mpr h0
      · simp
      · simp
  exact .of_isQuasiInverse (v := (ContinuousLinearMap.inl ℝ X V) ∘L v) (.of_comp_left h1 hv)

variable {𝒯 : Set Target} {L : Set Phase} {J W : Phase → Phase →L[ℝ] Phase} {T : Target}
  {μ : ℕ → Phase → Phase →L[ℝ] Phase} {X : Finset ℂ} {C : ℝ} {u : ℂ → Phase} {t₀ : Parameters}
  {N : Phase → Phase} {w : ℂ → ℝ} {U : Type} [Fintype U] {m : Motion U} {Z : Finset ℝ}

variable (h : IsVariedFamily J W μ) (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) (hT : T ∈ 𝒯)
  (hX : IsMarking X) (hu : IsBoundedMap L X C u) (hm : m.IsMotion Z) (ht₀ : ‖t₀‖ < 1)
  (hTt : EqOn T.acs (vary J (W + combine μ t₀)) punctured)
  (hol : ∀ z ∈ upperHalf \ X, fderivWithin ℝ u upperHalf z 1 +
    T.acs (u z) (fderivWithin ℝ u upperHalf z Complex.I) = 0)
  {F : ℝ → Submodule ℝ Vec} {ρ : ℝ}
  {Φ : (sections X w F × (U → ℝ)) × Parameters → Lp Vec 4 (area X w)}
  (hΦ : IsUniversalMap N T.acs J W μ X w F u m ρ Φ)
include h h𝒯 hN hT hX hu hm ht₀ hTt hol hΦ

/-- The given map is a zero of the universal equation, whose derivative there is the linearised
equation together with the variations of the structure, up to a bounded field of isomorphisms. -/
theorem IsUniversalMap.fderiv_apply : Φ (0, t₀) = 0 ∧ ∀ (ξ : sections X w F) (s : Parameters),
    fderiv ℝ Φ (0, t₀) ((ξ, 0), s) =ᵐ[area X w] fun z => frameEndomorphism T.acs
      (fun x => ContinuousLinearMap.id ℝ Phase - (W + combine μ t₀) x) u z
        (operator X w F (linearTerm N T.acs u) ξ z -
          scale X z • variationVector T.acs J (W + combine μ t₀) (combine μ s) u z) := by
  have hJ' := h𝒯.contDiffOn_acs T hT
  obtain ⟨M, hM⟩ := hN.exists_norm_linearTerm_le h𝒯 C
  obtain ⟨hlc, hlb⟩ := hM T hT X u hX hu
  have hop := ScaledHalfPlane.coeFn_operator (F := F)
    (ScaledHalfPlane.isBoundedField_symbol (w := w) hX hlc hlb)
  have hae := ScaledHalfPlane.ae_mem_area X w
  have hWc : ∀ y : Phase, y.2 ≠ 0 → IsContraction (J y) ((W + combine μ t₀) y) :=
    h.isContraction t₀ ht₀
  obtain ⟨_, _, hi⟩ := exists_complexFrame_bound h𝒯 C
  replace hi {z : ℂ} (hz : z ∈ upperHalf \ X) :=
    (hi T hT _ (hu.fibre_ne_zero z hz) (hu.norm_le z hz)).1
  have hW₀ : ContinuousOn (W + combine μ t₀) {x | x.2 ≠ 0} :=
    h.contDiffOn_base.continuousOn.add (h.contDiffOn_combine t₀).continuousOn
  have hinv {z : ℂ} (hz : z ∈ upperHalf \ X) (v : Phase) :
      (ContinuousLinearMap.id ℝ Phase - (W + combine μ t₀) (u z))
        ((ContinuousLinearMap.id ℝ Phase - (W + combine μ t₀) (u z)).inverse v) = v :=
    (hWc _ (hu.fibre_ne_zero z hz)).isInvertible_sub.self_apply_inverse v
  have hU : IsOpen (ball (0 : sections X w F × (U → ℝ)) ρ ×ˢ (univ : Set Parameters)) :=
    isOpen_ball.prod isOpen_univ
  have h0 : ((0 : sections X w F × (U → ℝ)), t₀) ∈ ball (0 : sections X w F × (U → ℝ)) ρ ×ˢ
      (univ : Set Parameters) := ⟨mem_ball_self hΦ.pos, mem_univ _⟩
  have hd := ((hΦ.contDiffOn.contDiffAt (hU.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  have hslope {z : ℂ} (hz : z ∈ upperHalf) : Gluing.slope (m.map 0) z = Complex.I := by
    have h1 : m.map 0 = id := funext hm.map_zero
    have h2 := (hasFDerivWithinAt_id (𝕜 := ℝ) z upperHalf).fderivWithin
      (ScaledHalfPlane.uniqueDiffOn_upperHalf z hz)
    rw [Gluing.slope, h1, h2]
    simp
  refine ⟨?_, fun ξ s => ?_⟩
  · refine Lp.ext ?_
    filter_upwards [hΦ.ae_eq 0 0 t₀ (by simpa using hΦ.pos), Lp.coeFn_zero Vec 4 (area X w), hae,
      Lp.coeFn_zero (Vec × Vec × Vec) 4 (area X w)] with z h1 h2 hz h3
    have h4 : (((0 : sections X w F) : Lp (Vec × Vec × Vec) 4 (area X w)) : ℂ → Vec × Vec × Vec) z =
        0 := h3
    rw [show ((0 : sections X w F × (U → ℝ)), t₀) = ((0, 0), t₀) from rfl, h1, h2, h4, hslope hz.1]
    refine variedEquation_zero (hWc _ (hu.fibre_ne_zero z hz)) ?_
    have h5 := hTt (hu.fibre_ne_zero z hz)
    rw [vary] at h5
    rw [← h5, map_smul, ← smul_add, hol z hz, smul_zero]
  · have h1 : HasDerivAt (fun ε : ℝ => Φ ((ε • ξ, 0), t₀ + ε • s))
        (fderiv ℝ Φ (0, t₀) ((ξ, 0), s)) 0 := by
      have h2 (Y : Type _) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (y : Y) :
          HasDerivAt (fun ε : ℝ => ε • y) y 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const y
      exact hd.comp_hasDerivAt_of_eq (0 : ℝ) (((h2 _ ξ).prodMk (hasDerivAt_const (0 : ℝ)
        (0 : U → ℝ))).prodMk ((h2 _ s).const_add t₀)) (by simp; rfl)
    refine ae_eq_of_hasDerivAt h1 (g := fun ε z => variedEquation N T.acs J
      (W + combine μ (t₀ + ε • s)) (u z) (scale X z • fderivWithin ℝ u upperHalf z 1)
        (scale X z • fderivWithin ℝ u upperHalf z Complex.I) Complex.I (ε • (ξ.1 z).1)
          (ε • (ξ.1 z).2.1) (ε • (ξ.1 z).2.2)) ?_ ?_
    · have h2 : ContinuousAt (fun ε : ℝ => ‖(ε • ξ, (0 : U → ℝ))‖) 0 := by fun_prop
      filter_upwards [h2.eventually_lt continuousAt_const (by simpa using hΦ.pos)] with ε hε
      filter_upwards [hΦ.ae_eq (ε • ξ) 0 (t₀ + ε • s) hε, Lp.coeFn_smul ε ξ.1, hae] with z h3 h4 hz
      rw [h3, Submodule.coe_smul, h4, hslope hz.1]
      rfl
    · filter_upwards [hop ξ, hae] with z h2 hz
      have hx := hu.fibre_ne_zero z hz
      have hopen := isOpen_fibre_ne_zero.mem_nhds hx
      have h3 := hasDerivAt_variedEquation (W := W + combine μ t₀) (ν := combine μ s)
        (J := J) (X := scale X z • fderivWithin ℝ u upperHalf z 1)
        (Y := scale X z • fderivWithin ℝ u upperHalf z Complex.I)
        (Ω := fun ε => W + combine μ (t₀ + ε • s)) hN.contDiffOn hJ' (h𝒯.apply_apply T hT _ hx)
        hx (hi hz) (h.isCylindrical.contDiffOn.continuousOn.continuousAt hopen)
        (hW₀.continuousAt hopen) ((h.contDiffOn_combine s).continuousOn.continuousAt hopen)
        (fun y hy => hTt hy) hWc (by rw [map_smul, ← smul_add, hol z hz, smul_zero])
        (fun ε y hy => by
          rw [Pi.add_apply, h.combine_add _ _ hy, IsVariationFamily.combine_smul, Pi.add_apply,
            add_assoc]) (ξ.1 z).1 (ξ.1 z).2.1 (ξ.1 z).2.2
      refine h3.congr_deriv ?_
      rw [← smul_linearTerm, h2, ScaledHalfPlane.symbol_apply]
      simp only [frameEndomorphism, variationVector, ContinuousLinearMap.comp_apply, map_sub,
        map_smul, (hi hz).self_apply_inverse, hinv hz, ← smul_sub, smul_apply]

/-- **Singular parameters.**  If the linearised equation is Fredholm and onto together with the
variations of the structure, then the structures for which a small zero of the universal equation is
not regular lie in a closed set without interior. -/
theorem IsUniversalMap.exists_singular_parameters
    (hfred : (operator X w F (linearTerm N T.acs u)).IsFredholm)
    (honto : ∀ g : Lp Vec 4 (area X w), ∃ (ξ : sections X w F) (s : Parameters),
      g =ᵐ[area X w] fun z => operator X w F (linearTerm N T.acs u) ξ z +
        scale X z • variationVector T.acs J (W + combine μ t₀) (combine μ s) u z) :
    ∃ ε > 0, ∃ S : Set Parameters, IsClosed S ∧ interior S = ∅ ∧
      ∀ x : sections X w F × (U → ℝ), ∀ t, ‖x‖ < ε → ‖t - t₀‖ < ε → Φ (x, t) = 0 → t ∉ S →
        Function.Surjective ((fderiv ℝ Φ (x, t)).comp (.inl ℝ _ _)) := by
  obtain ⟨hzero, hD⟩ := hΦ.fderiv_apply h h𝒯 hN hT hX hu hm ht₀ hTt hol
  obtain ⟨e, he⟩ := h.exists_factorEquiv h𝒯 hT hu ht₀ hTt w
  have hU : IsOpen (ball (0 : sections X w F × (U → ℝ)) ρ ×ˢ (univ : Set Parameters)) :=
    isOpen_ball.prod isOpen_univ
  have h0 : ((0 : sections X w F × (U → ℝ)), t₀) ∈ ball (0 : sections X w F × (U → ℝ)) ρ ×ˢ
      (univ : Set Parameters) := ⟨mem_ball_self hΦ.pos, mem_univ _⟩
  have hcomp : CompleteSpace (sections X w F) := Submodule.topologicalClosure.completeSpace _
  have hsurj : Function.Surjective (fderiv ℝ Φ (0, t₀)) := fun g => by
    obtain ⟨ξ, s, hg⟩ := honto (e.symm g)
    refine ⟨((ξ, 0), -s), Lp.ext ?_⟩
    have h1 := he (e.symm g)
    rw [e.apply_symm_apply] at h1
    filter_upwards [hD ξ (-s), hg, h1] with z h2 h3 h4
    have h5 : combine μ (-s) (u z) = -combine μ s (u z) := by
      rw [← neg_one_smul ℝ s, IsVariationFamily.combine_smul]
      exact neg_one_smul ℝ (combine μ s (u z))
    rw [h2, h4, h3]
    simp only [variationVector, h5, neg_apply, map_neg, smul_neg, sub_neg_eq_add]
  have hA : ((fderiv ℝ Φ (0, t₀)).comp
      (.inl ℝ (sections X w F × (U → ℝ)) Parameters)).IsFredholm := by
    refine isFredholm_of_comp_inl ?_
    have h1 : ((fderiv ℝ Φ (0, t₀)).comp (.inl ℝ (sections X w F × (U → ℝ)) Parameters)).comp
        (.inl ℝ (sections X w F) (U → ℝ)) = (e : Lp Vec 4 (area X w) →L[ℝ] Lp Vec 4 (area X w)) ∘L
          operator X w F (linearTerm N T.acs u) ∘L
            (ContinuousLinearEquiv.refl ℝ (sections X w F) : sections X w F →L[ℝ] sections X w F) :=
      ContinuousLinearMap.ext fun ξ => Lp.ext (by
        filter_upwards [hD ξ 0, he (operator X w F (linearTerm N T.acs u) ξ)] with z h2 h3
        have h4 : combine μ 0 (u z) = 0 :=
          (tsum_congr fun i => zero_smul ℝ (μ i (u z))).trans tsum_zero
        refine h2.trans (Eq.trans ?_ h3.symm)
        simp only [variationVector, h4, zero_apply, map_zero, smul_zero, sub_zero])
    rw [h1]
    exact (FloerAnalysis.isFredholm_equiv_comp hfred (.refl ℝ _) e).1
  obtain ⟨V, hV, hcl, hint⟩ := ParametrisedTransversality.exists_nhds_singular_parameters hU
    hΦ.contDiffOn h0 hzero hsurj hA
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨ε, hε, _, hcl, hint, fun x t hx ht h1 h2 => by_contra fun h3 => h2 ⟨(x, t), ⟨hsub ?_, h1,
    h3⟩, rfl⟩⟩
  rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_eq_norm]
  exact max_lt hx ht

end KnotContact

end
