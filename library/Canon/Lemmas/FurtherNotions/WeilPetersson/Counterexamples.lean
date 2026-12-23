/-
Maps of the hyperbolic plane that are no coverings, for counterexamples.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.AxisWeight
import Canon.Lemmas.FurtherNotions.WeilPetersson.Potential
import Canon.Lemmas.Teichmuller.Penner.VaryingLength
import Mathlib.NumberTheory.ModularForms.Basic

/-!
# Maps of the hyperbolic plane for counterexamples

* `collapse` keeps the points of an open square of the half-plane and sends all others to one point.
  Integrals over a set with one point in each fibre are integrals over the square, where they can be
  compared.
* `inclusion` is an injective map to the once-punctured torus, and `fold` sends two points to one if
  they differ by the half turn `z ↦ -1 / z`.  No geodesic is closed for these maps.
* The Möbius transformations that respect a covering are those of its group, up to sign.
-/

open UpperHalfPlane MeasureTheory Teichmuller Filter Topology
open scoped MatrixGroups ModularForm

noncomputable section

namespace FurtherNotions.WeilPetersson.Counterexamples

/-! ### The square -/

/-- The open square `0 < x < 1`, `1 < y < 2`. -/
def square : Set ℍ := {z | z.re ∈ Set.Ioo 0 1 ∧ z.im ∈ Set.Ioo 1 2}

/-- The square is open. -/
theorem isOpen_square : IsOpen square :=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)

/-- The centre of the square. -/
def centre : ℍ := ⟨⟨1 / 2, 3 / 2⟩, by norm_num⟩

/-- The centre belongs to the square. -/
theorem centre_mem : centre ∈ square := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [centre, re, im]

open Classical in
/-- The map that keeps the points of the square and sends all others to one point. -/
def collapse (z : ℍ) : Option square :=
  if h : z ∈ square then some ⟨z, h⟩ else none

/-- A transformation that respects the fibres is the identity. -/
theorem eq_one_or_eq_neg_one {γ : SL(2, ℝ)} (h : ∀ z, collapse (γ • z) = collapse z) :
    γ = 1 ∨ γ = -1 := by
  refine sl2_eq_one_or_neg_one_of_eventually_fix γ centre ?_
  filter_upwards [isOpen_square.mem_nhds centre_mem] with z hz
  have h1 := h z
  rw [collapse, collapse, dif_pos hz] at h1
  split_ifs at h1 with h2
  exact congrArg Subtype.val (Option.some_injective _ h1)

/-- A point has area zero. -/
theorem volume_singleton (w : ℍ) : volume ({w} : Set ℍ) = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral, Set.image_singleton]
  exact setLIntegral_measure_zero _ _ (measure_singleton _)

/-- A set with one point in each fibre is the square, up to a null set. -/
theorem ae_eq_square {D : Set ℍ} (hb : Set.BijOn collapse D Set.univ) : D =ᵐ[volume] square := by
  obtain ⟨w, hw, hw0⟩ := hb.surjOn (Set.mem_univ none)
  have hsub : square ⊆ D := fun z hz => by
    obtain ⟨u, hu, h⟩ := hb.surjOn (Set.mem_univ (some ⟨z, hz⟩))
    rw [collapse] at h
    split_ifs at h with h1
    have h2 : u = z := congrArg Subtype.val (Option.some_injective _ h)
    rwa [← h2]
  have hD : D \ square ⊆ {w} := fun z hz => hb.injOn hz.1 hw (by rw [hw0, collapse, dif_neg hz.2])
  exact (ae_le_set.2 (measure_mono_null hD (volume_singleton w))).antisymm
    (LE.le.eventuallyLE hsub)

/-- There is a measurable set with one point in each fibre. -/
theorem exists_bijOn : ∃ D : Set ℍ, MeasurableSet D ∧ Set.BijOn collapse D Set.univ := by
  have hI : I ∉ square := fun h => lt_irrefl (1 : ℝ) (by simpa using h.2.1)
  refine ⟨insert I square, isOpen_square.measurableSet.insert _, fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · rintro z (rfl | hz) w (rfl | hw) h
    · rfl
    · simp [collapse, hI, hw] at h
    · simp [collapse, hI, hz] at h
    · simpa [collapse, hz, hw] using h
  · rintro (_ | ⟨z, hz⟩) -
    · exact ⟨I, Set.mem_insert _ _, by simp [collapse, hI]⟩
    · exact ⟨z, Set.mem_insert_of_mem _ hz, by simp [collapse, hz]⟩

/-- Constant functions are cusp forms for the trivial group. -/
theorem exists_constant {G : Subgroup SL(2, ℝ)} (hG : ∀ γ ∈ G, γ = 1 ∨ γ = -1) (c : ℂ) :
    ∃ φ : CuspForm (G.map Matrix.SpecialLinearGroup.toGL) 4, ∀ z, φ z = c := by
  refine ⟨⟨⟨fun _ => c, ?_⟩, mdifferentiable_const, ?_⟩, fun _ => rfl⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    funext z
    refine (slash_coe_apply γ (fun _ => c) 4 z).trans ?_
    rcases hG γ hγ with rfl | rfl <;> norm_num [denom]
  · rintro d ⟨_, ⟨γ, hγ, rfl⟩, hp, -⟩
    have h := (Matrix.GeneralLinearGroup.isParabolic_iff_of_upperTriangular
      (by rcases hG γ hγ with rfl | rfl <;> simp)).1 hp
    rcases hG γ hγ with rfl | rfl <;> simp at h

/-- Integrals of powers of the height over the square grow with the exponent. -/
theorem integral_lt {a b : ℕ} (h : a < b) :
    ∫ z in square, z.im ^ a < ∫ z in square, z.im ^ b := by
  let K : Set ℍ := (fun q : ℝ × Set.Icc (1 : ℝ) 2 => (⟨⟨q.1, q.2⟩, by
    have := q.2.2.1
    show (0 : ℝ) < q.2
    linarith⟩ : ℍ)) '' (Set.Icc 0 1 ×ˢ Set.univ)
  have hK : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_univ).image
      (UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_)
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hsub : square ⊆ K := fun z hz =>
    ⟨(z.re, ⟨z.im, hz.2.1.le, hz.2.2.le⟩), ⟨⟨hz.1.1.le, hz.1.2.le⟩, Set.mem_univ _⟩, rfl⟩
  have hint (n : ℕ) : IntegrableOn (fun z : ℍ => z.im ^ n) square :=
    ((continuous_im.pow n).continuousOn.integrableOn_compact hK).mono_set hsub
  rw [← sub_pos, ← integral_sub (hint b) (hint a)]
  have h0 : 0 ≤ᵐ[volume.restrict square] fun z : ℍ => z.im ^ b - z.im ^ a :=
    ae_restrict_of_forall_mem isOpen_square.measurableSet fun z hz =>
      sub_nonneg.2 (pow_le_pow_right₀ hz.2.1.le h.le)
  refine (setIntegral_pos_iff_support_of_nonneg_ae h0 ((hint b).sub (hint a))).2 ?_
  refine (isOpen_square.measure_pos _ ⟨_, centre_mem⟩).trans_le (measure_mono fun z hz => ⟨?_, hz⟩)
  exact (sub_pos.2 (pow_lt_pow_right₀ hz.2.1 h)).ne'

/-- The field `(1/3) y³ ∂/∂z` has the Beltrami differential `(i/2) y²`. -/
theorem exists_hasFDerivAt (z : ℂ) : ∃ F' : ℂ →L[ℝ] ℂ,
    HasFDerivAt (fun w : ℂ => ((1 / 3 * w.im ^ 3 : ℝ) : ℂ)) F' z ∧
      F' 1 + Complex.I * F' Complex.I = Complex.I * z.im ^ 2 := by
  have h1 : HasFDerivAt (fun w : ℂ => 1 / 3 * w.im ^ 3) _ z :=
    (Complex.imCLM.hasFDerivAt.pow 3).const_mul _
  refine ⟨_, Complex.ofRealCLM.hasFDerivAt.comp z h1, ?_⟩
  simp

/-! ### Maps without closed geodesics -/

/-- A point of the Teichmüller space of the once-punctured torus. -/
def metric : FiniteAreaSpace Surface.puncturedTorus :=
  exists_lengthFunction_eq_sin.choose_spec.choose 0

/-- The point of the circle with the angle `arctan x` determines `x`. -/
theorem exp_arctan_injective : Function.Injective fun x => Circle.exp (Real.arctan x) := by
  intro x y h
  have e (x : ℝ) : Complex.arg (Circle.exp (Real.arctan x)) = Real.arctan x :=
    Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan x, Real.pi_pos])
      (by linarith [Real.arctan_lt_pi_div_two x, Real.pi_pos])
  have h1 := congrArg (fun c : Circle => Complex.arg c) h
  simp only [e] at h1
  exact Real.arctan_injective h1

/-- An injective map of the half-plane to the once-punctured torus. -/
def inclusion (z : ℍ) : Surface.puncturedTorus :=
  ⟨(Circle.exp (Real.arctan z.re), Circle.exp (Real.arctan z.im)), fun h =>
    z.im_ne_zero (exp_arctan_injective ((congrArg Prod.snd h).trans (by simp)))⟩

/-- The map is injective. -/
theorem inclusion_injective : Function.Injective inclusion := fun _ _ h =>
  UpperHalfPlane.ext_re_im (exp_arctan_injective (congrArg (fun q => q.1.1) h))
    (exp_arctan_injective (congrArg (fun q => q.1.2) h))

/-- Only the identity respects the map. -/
theorem eq_one_or_eq_neg_one_of_inclusion {γ : SL(2, ℝ)}
    (h : ∀ z, inclusion (γ • z) = inclusion z) : γ = 1 ∨ γ = -1 :=
  sl2_eq_one_or_neg_one_of_eventually_fix γ I (.of_forall fun z => inclusion_injective (h z))

/-- The identity changes no vector field. -/
theorem slash_sub_eq_zero {γ : SL(2, ℝ)} (h : ∀ z, inclusion (γ • z) = inclusion z) (W : ℍ → ℂ)
    (z : ℍ) : (W ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ)) z - W z = 0 := by
  rw [slash_coe_apply, inclusion_injective (h z)]
  rcases eq_one_or_eq_neg_one_of_inclusion h with rfl | rfl <;> norm_num [denom]

/-- The half turn `z ↦ -1 / z`. -/
def halfTurn : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- The half turn in coordinates. -/
theorem coe_halfTurn_smul (z : ℍ) : ((halfTurn • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
  rw [sl2_smul_coe]
  simp [halfTurn]

/-- The map `z ↦ z - 1 / z`. -/
def fold (z : ℍ) : Surface.puncturedTorus :=
  inclusion ⟨z + (halfTurn • z : ℍ), by
    have h1 := z.im_pos
    have h2 := (halfTurn • z).im_pos
    rw [Complex.add_im]
    exact add_pos h1 h2⟩

/-- The half turn respects the map. -/
theorem fold_halfTurn (z : ℍ) : fold (halfTurn • z) = fold z := by
  refine congrArg inclusion (UpperHalfPlane.ext ?_)
  have hz := z.ne_zero
  simp only [coe_halfTurn_smul]
  field_simp
  ring

/-- The fibres of the map are the orbits of the half turn. -/
theorem eq_or_eq_of_fold_eq {z w : ℍ} (h : fold w = fold z) :
    w = z ∨ w = halfTurn • z := by
  have hz := z.ne_zero
  have hw := w.ne_zero
  have h1 := congrArg UpperHalfPlane.coe (inclusion_injective h)
  simp only [coe_halfTurn_smul] at h1
  have h2 : ((w : ℂ) - z) * (w * z + 1) = 0 := by
    field_simp at h1
    linear_combination h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact .inl (UpperHalfPlane.ext (sub_eq_zero.1 h3))
  · refine .inr (UpperHalfPlane.ext ?_)
    rw [coe_halfTurn_smul, eq_div_iff hz]
    linear_combination h3

/-- **No geodesic is closed** for a map that sends at most two points to one. -/
theorem not_closed {S : Type*} {p : ℍ → S}
    (hp : ∀ z w, p w = p z → w = z ∨ w = halfTurn • z) {c : Circle → S} {g : SL(2, ℝ)}
    {L : ℝ} (hL : 0 < L) (h : ∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
      p (g • (⟨Real.exp (L * s), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • I)) : False := by
  set a : ℝ → ℍ := fun s => g • (⟨Real.exp (L * s), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • I
  have ha (s t : ℝ) (hst : a s = a t) : s = t := by
    have h1 := congrArg UpperHalfPlane.im (smul_left_cancel g hst)
    simpa [hL.ne'] using h1
  have hn (n : ℕ) : p (a n) = p (a 0) := by
    rw [← h, ← h, mul_zero, Circle.exp_zero]
    exact_mod_cast congrArg c (Circle.exp_two_pi_mul_int n)
  have h1 := hp _ _ (hn 1)
  have h2 := hp _ _ (hn 2)
  rcases h1 with h1 | h1
  · simpa using ha _ _ h1
  rcases h2 with h2 | h2
  · simpa using ha _ _ h2
  · have := ha _ _ (h1.trans h2.symm)
    norm_num at this

/-! ### Deck transformations -/

/-- A transformation that respects a covering belongs to its group, up to sign. -/
theorem mem_or_neg_mem {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S}
    (hp : IsUniformization Δ p) {g : SL(2, ℝ)} (hg : ∀ u, p (g • u) = p u) : g ∈ Δ ∨ -g ∈ Δ := by
  obtain ⟨k, hk, h⟩ := (hp.2.2.2 I (g • I)).1 (hg I).symm
  have h1 (u : ℍ) : p ((k⁻¹ * g) • u) = p u := by
    rw [mul_smul, ← hg u]
    exact ((hp.2.2.2 (g • u) (k⁻¹ • g • u)).2 ⟨k⁻¹, inv_mem hk, rfl⟩).symm
  rcases sl2_eq_one_or_neg_one_of_isLocalHomeomorph p hp.2.2.1 (k⁻¹ * g) h1 I
    (by rw [mul_smul, ← h, inv_smul_smul]) with e | e
  · rw [inv_mul_eq_one] at e
    exact .inl (e ▸ hk)
  · have h2 : -g = k := by
      rw [inv_mul_eq_iff_eq_mul] at e
      simp [e]
    exact .inr (h2 ▸ hk)

end FurtherNotions.WeilPetersson.Counterexamples
