/-
A flat bundle without spinors on every surface of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Twist
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Factor
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Cover

/-!
# Theta characteristics without sections

On every surface of genus two there is a character with values `±1` for which the scalar
representation of rank two has no spinors: if four characters that differ by a group of order four
all had spinors, then their products would be one-forms with values in flat real line bundles, and
these form spaces of dimension one.

## Main results

* `FurtherTheory.Faithful.Szego.exists_add_eq_zero`: twisted one-forms are proportional.
* `FurtherTheory.Faithful.Szego.exists_hasNoSpinor`: a flat bundle without spinors exists.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful.Szego

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ε : Γ →* ℤˣ}

/-- The primitive of a one-form with values in a flat real line bundle. -/
theorem primitive_moebius_of_sign {f F : ℂ → ℂ}
    (hfε : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      f (moebius (ι γ) z) = (ε γ : ℤ) * automorphyFactor (ι γ) z ^ 2 * f z)
    (hF : ∀ z ∈ upperHalfPlaneSet, HasDerivAt F (f z) z) (hF0 : F I = 0) (γ : Γ) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    F (moebius (ι γ) z) = (ε γ : ℤ) * F z + F (moebius (ι γ) I) := by
  refine eqOn_of_hasDerivAt (q := fun z => (ε γ : ℤ) * f z) (F := fun z => F (moebius (ι γ) z))
    (G := fun z => (ε γ : ℤ) * F z + F (moebius (ι γ) I)) (fun w hw => ?_)
    (fun w hw => ((hF w hw).const_mul _).add_const _) (by simp [hF0]) hz
  refine ((hF _ (moebius_mem (ι γ) hw)).comp w (hasDerivAt_moebius (ι γ) hw)).congr_deriv ?_
  show f (moebius (ι γ) w) * (automorphyFactor (ι γ) w ^ 2)⁻¹ = _
  rw [hfε γ w hw, mul_right_comm, mul_assoc _ (_ ^ 2),
    mul_inv_cancel₀ (pow_ne_zero 2 (automorphyFactor_ne_zero _ hw)), mul_one]

/-- **Holomorphic one-forms with values in a flat real line bundle on a surface of genus two are
proportional.** -/
theorem exists_add_eq_zero (h : IsProperCocompact ι) {J : Type*} [Fintype J]
    (hJ : Fintype.card J ≤ 4) {X : J → Γ} (hX : Subgroup.closure (range X) = ⊤) (hε : ε ≠ 1)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hfε : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      f (moebius (ι γ) z) = (ε γ : ℤ) * automorphyFactor (ι γ) z ^ 2 * f z)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet)
    (hgε : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      g (moebius (ι γ) z) = (ε γ : ℤ) * automorphyFactor (ι γ) z ^ 2 * g z) :
    ∃ a b : ℂ, (a, b) ≠ 0 ∧ ∀ z ∈ upperHalfPlaneSet, a * f z + b * g z = 0 := by
  obtain ⟨F, hF, hF0⟩ := exists_primitive_eq_zero hf
  obtain ⟨G, hG, hG0⟩ := exists_primitive_eq_zero hg
  have hFγ := fun γ {z} hz => primitive_moebius_of_sign (z := z) hfε hF hF0 γ hz
  have hGγ := fun γ {z} hz => primitive_moebius_of_sign (z := z) hgε hG hG0 γ hz
  let L : ((ℂ × ℂ) × ℝ) →ₗ[ℝ] J → ℝ :=
    { toFun := fun v i => (v.1.1 * F (moebius (ι (X i)) I) + v.1.2 * G (moebius (ι (X i)) I)).re -
        v.2 * (1 - (ε (X i) : ℤ))
      map_add' := fun v w => funext fun i => by simp; ring
      map_smul' := fun c v => funext fun i => by simp; ring }
  obtain ⟨⟨⟨a, b⟩, c⟩, hL, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simp; omega))
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have key : ∀ γ, (a * F (moebius (ι γ) I) + b * G (moebius (ι γ) I)).re =
      c * (1 - ((ε γ : ℤ) : ℝ)) := fun γ => by
    have e : ∀ (n : ℤ) (u v u' v' : ℂ), (a * (n * u + u') + b * (n * v + v')).re =
        n * (a * u + b * v).re + (a * u' + b * v').re := fun n u v u' v' => by
      rw [show a * (n * u + u') + b * (n * v + v') =
        ((n : ℝ) : ℂ) * (a * u + b * v) + (a * u' + b * v') by push_cast; ring, add_re,
        re_ofReal_mul]
    have hγ : γ ∈ Subgroup.closure (range X) := hX ▸ Subgroup.mem_top γ
    induction hγ using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact sub_eq_zero.1 (congrFun hL i)
    | one => simp [moebius_one hI, hF0, hG0]
    | mul x y _ _ hx hy =>
      rw [map_mul, moebius_mul _ _ hI, hFγ x (moebius_mem _ hI), hGγ x (moebius_mem _ hI), e, hx,
        hy, map_mul]
      push_cast
      ring
    | inv x _ hx =>
      have h1 := hFγ x (moebius_mem (ι x⁻¹) hI)
      have h2 := hGγ x (moebius_mem (ι x⁻¹) hI)
      have h3 := e (ε x) (F (moebius (ι x⁻¹) I)) (G (moebius (ι x⁻¹) I)) (F (moebius (ι x) I))
        (G (moebius (ι x) I))
      rw [← h1, ← h2, map_inv, moebius_moebius_inv _ hI, hF0, hG0, hx] at h3
      rw [map_inv, map_inv, Int.units_inv_eq_self]
      rcases Int.units_eq_one_or (ε x) with h4 | h4 <;> rw [h4] at h3 ⊢ <;> simp at h3 ⊢ <;>
        linarith
  refine ⟨a, b, fun h0 => hε (MonoidHom.eq_of_eqOn_dense hX ?_), fun z hz => ?_⟩
  · rintro _ ⟨i, rfl⟩
    have h1 := congrFun hL i
    have hc : c ≠ 0 := fun hc => hv (by rw [h0, hc]; rfl)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h0
    rcases Int.units_eq_one_or (ε (X i)) with h2 | h2
    · rw [h2, MonoidHom.one_apply]
    · simp [L, h2, hc] at h1
  · let ω : differentials (ι.comp ε.ker.subtype) :=
      ⟨upperHalfPlaneSet.indicator fun z => a * f z + b * g z,
        ((hf.const_mul a).add (hg.const_mul b)).congr fun z hz => indicator_of_mem hz _,
        fun γ z hz => by
          rw [indicator_of_mem hz, indicator_of_mem (moebius_mem _ hz)]
          change a * f (moebius (ι γ) z) + b * g (moebius (ι γ) z) =
            automorphyFactor (ι γ) z ^ 2 * (a * f z + b * g z)
          rw [hfε γ z hz, hgε γ z hz, MonoidHom.mem_ker.1 γ.2]
          push_cast
          ring, fun z hz => indicator_of_notMem hz _⟩
    have hω1 : ∀ z ∈ upperHalfPlaneSet, ω.1 z = a * f z + b * g z := fun z hz =>
      indicator_of_mem hz fun z => a * f z + b * g z
    have hω : EqOn (primitive ω) (fun z => a * F z + b * G z) upperHalfPlaneSet :=
      eqOn_of_hasDerivAt (fun z hz => hasDerivAt_primitive ω hz) (fun z hz => by
        rw [hω1 z hz]
        exact ((hF z hz).const_mul a).add ((hG z hz).const_mul b)) (by
          rw [primitive_I, hF0, hG0, mul_zero, mul_zero, add_zero])
    have h1 := eq_zero_of_re_periods (isProperCocompact_comp_subtype h ε.ker) (q := ω) fun γ => by
      rw [hω (moebius_mem _ hI)]
      refine (key γ).trans ?_
      rw [MonoidHom.mem_ker.1 γ.2]
      simp
    rw [← hω1 z hz, h1]
    rfl

/-- If a product of two holomorphic functions on the half-plane vanishes, so does one of them. -/
theorem eq_zero_or_of_mul {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (h : ∀ z ∈ upperHalfPlaneSet, f z * g z = 0) :
    (∀ z ∈ upperHalfPlaneSet, f z = 0) ∨ ∀ z ∈ upperHalfPlaneSet, g z = 0 :=
  (hf.analyticOnNhd isOpen_upperHalfPlaneSet).eq_zero_or_eq_zero_of_mul_eq_zero
    (hg.analyticOnNhd isOpen_upperHalfPlaneSet) h convex_upperHalfPlaneSet.isPreconnected

/-- **One of four theta characteristics has no sections.** -/
theorem exists_forall_eq_zero (h : IsProperCocompact ι) {J : Type*} [Fintype J]
    (hJ : Fintype.card J ≤ 4) {X : J → Γ} (hX : Subgroup.closure (range X) = ⊤) {σ : Γ →* ℤˣ}
    (hσ : σ ≠ 1) (hε : ε ≠ 1) (hσε : σ * ε ≠ 1) :
    ∃ δ : Γ →* ℤˣ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet →
      (∀ γ, ∀ z ∈ upperHalfPlaneSet,
        f (moebius (ι γ) z) = (δ γ : ℤ) * automorphyFactor (ι γ) z * f z) →
      ∀ z ∈ upperHalfPlaneSet, f z = 0 := by
  by_contra! hn
  choose f hf hfδ x hx hfx using hn
  have hsq : ∀ u : ℤˣ, ((u : ℤ) : ℂ) * (u : ℤ) = 1 := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hne : ∀ δ, ¬∀ z ∈ upperHalfPlaneSet, f δ z = 0 := fun δ h0 => hfx δ (h0 _ (hx δ))
  have hprod : ∀ δ δ' z, z ∈ upperHalfPlaneSet → ∀ γ,
      f δ (moebius (ι γ) z) * f δ' (moebius (ι γ) z) =
        ((δ * δ') γ : ℤ) * automorphyFactor (ι γ) z ^ 2 * (f δ z * f δ' z) := fun δ δ' z hz γ => by
    rw [hfδ δ γ z hz, hfδ δ' γ z hz, MonoidHom.mul_apply]
    push_cast
    ring
  have hex : ∀ {δ₁ δ₂ δ₃ δ₄ ε : Γ →* ℤˣ}, ε ≠ 1 → δ₁ * δ₂ = ε → δ₃ * δ₄ = ε →
      ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ ∀ z ∈ upperHalfPlaneSet, a * (f δ₁ z * f δ₂ z) +
        b * (f δ₃ z * f δ₄ z) = 0 := fun {δ₁ δ₂ δ₃ δ₄ ε} hε h1 h2 => by
    obtain ⟨a, b, hab, h0⟩ := exists_add_eq_zero h hJ hX hε ((hf δ₁).mul (hf δ₂))
      (fun γ z hz => h1 ▸ hprod δ₁ δ₂ z hz γ) ((hf δ₃).mul (hf δ₄))
      fun γ z hz => h2 ▸ hprod δ₃ δ₄ z hz γ
    refine ⟨a, b, fun ha => ?_, fun hb => ?_, h0⟩
    · have hb : b ≠ 0 := fun hb => hab (by rw [ha, hb]; rfl)
      exact (eq_zero_or_of_mul (hf δ₃) (hf δ₄) fun z hz => by simpa [ha, hb] using h0 z hz).elim
        (hne _) (hne _)
    · have ha : a ≠ 0 := fun ha => hab (by rw [ha, hb]; rfl)
      exact (eq_zero_or_of_mul (hf δ₁) (hf δ₂) fun z hz => by simpa [ha, hb] using h0 z hz).elim
        (hne _) (hne _)
  have hσσ : σ * σ = 1 := MonoidHom.ext fun γ => by simp
  obtain ⟨a, b, ha, hb, h1⟩ := hex (δ₁ := 1) (δ₂ := ε) (δ₃ := σ) (δ₄ := σ * ε) hε (one_mul _)
    (by rw [← mul_assoc, hσσ, one_mul])
  obtain ⟨c, d, hc, hd, h2⟩ := hex (δ₁ := 1) (δ₂ := σ * ε) (δ₃ := σ) (δ₄ := ε) hσε (one_mul _) rfl
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (b * c / (a * d)) two_pos
  have hk0 : k ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero, eq_comm, div_eq_zero_iff] at hk
    simp [ha, hb, hc, hd] at hk
  have h3 : ∀ z ∈ upperHalfPlaneSet, (f 1 z * f σ z) *
      ((f ε z - k * f (σ * ε) z) * (f ε z + k * f (σ * ε) z)) = 0 := fun z hz => by
    have e1 := h1 z hz
    have e2 := h2 z hz
    have e3 : a * d * k ^ 2 = b * c := by rw [hk]; field_simp
    refine (mul_eq_zero.1 (?_ : a * d * _ = 0)).resolve_left (mul_ne_zero ha hd)
    linear_combination d * f σ z * f ε z * e1 - b * f σ z * f (σ * ε) z * e2 -
      f 1 z * f σ z * f (σ * ε) z ^ 2 * e3
  have hm := (hf ε).sub ((hf (σ * ε)).const_mul k)
  have hp := (hf ε).add ((hf (σ * ε)).const_mul k)
  have h4 : ∃ l : ℂ, ∀ z ∈ upperHalfPlaneSet, f ε z = l * f (σ * ε) z := by
    rcases eq_zero_or_of_mul ((hf 1).mul (hf σ)) (hm.mul hp) h3 with h4 | h4
    · rcases eq_zero_or_of_mul (hf 1) (hf σ) h4 with h5 | h5
      exacts [absurd h5 (hne _), absurd h5 (hne _)]
    · rcases eq_zero_or_of_mul hm hp h4 with h5 | h5
      · exact ⟨k, fun z hz => sub_eq_zero.1 (h5 z hz)⟩
      · exact ⟨-k, fun z hz => by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left (h5 z hz)⟩
  obtain ⟨l, hl⟩ := h4
  obtain ⟨γ, hγ⟩ : ∃ γ, σ γ ≠ 1 := by
    by_contra! h0
    exact hσ (MonoidHom.ext h0)
  refine hne ε fun z hz => ?_
  have e1 := hl _ (moebius_mem (ι γ) hz)
  rw [hfδ ε γ z hz, hfδ (σ * ε) γ z hz, MonoidHom.mul_apply,
    (Int.units_eq_one_or _).resolve_left hγ, neg_one_mul] at e1
  have e2 := hl z hz
  have e3 : (2 * ((ε γ : ℤ) * automorphyFactor (ι γ) z)) * f ε z = 0 := by
    push_cast at e1
    linear_combination e1 + (ε γ : ℤ) * automorphyFactor (ι γ) z * e2
  refine (mul_eq_zero.1 e3).resolve_left (mul_ne_zero two_ne_zero (mul_ne_zero ?_
    (automorphyFactor_ne_zero _ hz)))
  exact left_ne_zero_of_mul_eq_one (hsq (ε γ))

/-- A character with values `±1` as a scalar representation of rank two. -/
theorem exists_rep_eq_smul (δ : Γ →* ℤˣ) : ∃ ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
    ∀ γ, (ρ γ).1 = ((δ γ : ℤ) : ℂ) • 1 := by
  have hsq : ∀ u : ℤˣ, ((u : ℤ) : ℂ) * (u : ℤ) = 1 := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  exact ⟨{
    toFun := fun γ => ⟨((δ γ : ℤ) : ℂ) • 1, Matrix.mem_specialUnitaryGroup_iff.2
      ⟨Matrix.mem_unitaryGroup_iff.2 (by
        rw [star_smul, star_one, smul_mul_smul_comm, mul_one, star_def, map_intCast, hsq,
          one_smul]), by rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, sq, hsq]⟩⟩
    map_one' := Subtype.ext (by simp)
    map_mul' := fun a b => Subtype.ext (by simp [smul_smul, mul_comm]) }, fun γ => rfl⟩

/-- **A flat bundle without spinors exists** on every surface of genus two. -/
theorem exists_hasNoSpinor {ι : RelatorGroup 2 →* SL(2, ℝ)} (h : IsProperCocompact ι) :
    ∃ (δ : RelatorGroup 2 →* ℤˣ) (ρ : RelatorGroup 2 →* Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ γ, (ρ γ).1 = ((δ γ : ℤ) : ℂ) • 1) ∧ HasNoSpinor ι ρ := by
  have hchar : ∀ c : Fin 2 × Fin 2 → ℤˣ, ∃ σ : RelatorGroup 2 →* ℤˣ,
      ∀ x, σ (PresentedGroup.of x) = c x := fun c =>
    ⟨PresentedGroup.toGroup (f := c) (by
      rintro r rfl
      exact lift_surfaceWord_comm mul_comm c), fun x => PresentedGroup.toGroup.of _⟩
  obtain ⟨σ, hσ⟩ := hchar fun x => if x = (0, 0) then -1 else 1
  obtain ⟨ε, hε⟩ := hchar fun x => if x = (0, 1) then -1 else 1
  have hX : Subgroup.closure (range (PresentedGroup.of : Fin 2 × Fin 2 → RelatorGroup 2)) = ⊤ :=
    PresentedGroup.closure_range_of _
  obtain ⟨δ, hδ⟩ := exists_forall_eq_zero h (by simp) hX (σ := σ) (ε := ε)
    (fun h0 => by simpa [h0] using hσ (0, 0)) (fun h0 => by simpa [h0] using hε (0, 1)) fun h0 => by
      have h1 := DFunLike.congr_fun h0 (PresentedGroup.of (0, 0))
      simp [hσ, hε] at h1
  obtain ⟨ρ, hρ⟩ := exists_rep_eq_smul δ
  refine ⟨δ, ρ, hρ, fun s hs z hz => funext fun i => hδ (fun z => s z i)
    (differentiableOn_pi.1 hs.differentiableOn i) (fun γ w hw => ?_) z hz⟩
  rw [hs.equivariant γ w hw, hρ, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, Pi.smul_apply,
    smul_eq_mul, mul_comm (automorphyFactor _ _)]

end FurtherTheory.Faithful.Szego
