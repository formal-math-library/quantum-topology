/-
Independent sheets of a map to a modification of an induced bundle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Abel
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Cover
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Line.HeckeMaps

/-!
# Independent sheets

A map from a flat unitary bundle to the modification of an induced bundle at one point has one row
for every sheet of the cyclic covering.  If some sheets are independent and the sheets next to them
depend on them, the quotient of the minors is a multiplicative function on the covering, with at
most two poles.

## Main definitions

* `LaszloRigidity.IsIndependent`: sheets with independent rows.

## Main results

* `LaszloRigidity.IsHeckeMap.exists_hasMultiplier`: the quotient of the minors.
-/

open Complex Set Filter Topology Matrix
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful
open scoped MatrixGroups

noncomputable section

namespace LaszloRigidity

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {N : ℕ}

/-- The rows of the sheets `s` have a minor that is not zero. -/
def IsIndependent (ψ : ℂ → Matrix (ZMod N) (Fin N) ℂ) (s : α → ZMod N) : Prop :=
  ∃ φ : α → Fin N, ∀ z ∈ upperHalfPlaneSet,
    meromorphicOrderAt (fun w => minors ((ψ w).submatrix s id) φ) z ≠ ⊤

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ε : Γ →* Multiplicative (ZMod N)}
  {u : Γ → ZMod N → ℂ} {τ : Γ → Matrix (Fin N) (Fin N) ℂ} {k : ZMod N} {p b z : ℂ}
  {ψ : ℂ → Matrix (ZMod N) (Fin N) ℂ} {s s' : α → ZMod N} {n : ℤ}

namespace IsHeckeMap

/-- Independent sheets have independent rows at most points. -/
theorem eventually_linearIndependent (h : IsHeckeMap ι ε u τ k p b ψ) (hs : IsIndependent ψ s)
    (hz : z ∈ upperHalfPlaneSet) :
    ∀ᶠ w in 𝓝[≠] z, LinearIndependent ℂ ((ψ w).submatrix s id).row := by
  obtain ⟨φ, hφ⟩ := hs
  filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (h.meromorphicAt_minors hz s φ)).1 (hφ z hz)] with w hw
    using linearIndependent_of_minors_ne_zero hw

/-- Sheets with independent rows at points next to one point are independent. -/
theorem isIndependent_of_frequently (h : IsHeckeMap ι ε u τ k p b ψ) (hz : z ∈ upperHalfPlaneSet)
    (hs : ∃ᶠ w in 𝓝[≠] z, LinearIndependent ℂ ((ψ w).submatrix s id).row) : IsIndependent ψ s := by
  by_contra h0
  have h1 : ∀ φ : α → Fin N,
      meromorphicOrderAt (fun w => minors ((ψ w).submatrix s id) φ) z = ⊤ := fun φ => by
    by_contra h1
    have hm : MeromorphicOn (fun w => minors ((ψ w).submatrix s id) φ) upperHalfPlaneSet :=
      fun w hw => h.meromorphicAt_minors hw s φ
    exact h0 ⟨φ, fun z' hz' => hm.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_im_gt 0).isPreconnected hz hz' h1⟩
  refine hs ?_
  filter_upwards [eventually_all.2 fun φ => meromorphicOrderAt_eq_top_iff.1 (h1 φ)] with w hw hw'
  obtain ⟨φ, hφ⟩ := exists_minors_ne_zero hw'
  exact hφ (hw φ)

/-- No sheets are independent. -/
theorem isIndependent_of_isEmpty [IsEmpty α] (h : IsHeckeMap ι ε u τ k p b ψ) (s : α → ZMod N) :
    IsIndependent ψ s :=
  h.isIndependent_of_frequently (by simp [upperHalfPlaneSet] : I ∈ upperHalfPlaneSet)
    (Eventually.frequently (Eventually.of_forall fun _ => linearIndependent_empty_type))

/-- Some of the independent sheets are independent. -/
theorem isIndependent_comp (h : IsHeckeMap ι ε u τ k p b ψ) (hs : IsIndependent ψ s) {f : β → α}
    (hf : Function.Injective f) : IsIndependent ψ (s ∘ f) :=
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  h.isIndependent_of_frequently hI
    ((h.eventually_linearIndependent hs hI).mono fun _ hw => hw.comp f hf).frequently

/-- Independent sheets are different. -/
theorem injective_of_isIndependent (h : IsHeckeMap ι ε u τ k p b ψ) (hs : IsIndependent ψ s) :
    Function.Injective s := fun a a' haa => by
  obtain ⟨w, hw⟩ := (h.eventually_linearIndependent hs
    (by simp [upperHalfPlaneSet] : I ∈ upperHalfPlaneSet)).exists
  exact hw.injective (funext fun l => congrArg (fun j => ψ w j l) haa)

/-- The deck transformations move independent sheets to independent sheets. -/
theorem isIndependent_add (h : IsHeckeMap ι ε u τ k p b ψ) (hu : ∀ γ j, ‖u γ j‖ = 1)
    (hτ : ∀ γ, τ γ ∈ unitaryGroup (Fin N) ℂ) (hε : Function.Surjective ε) (hs : IsIndependent ψ s)
    (e : ZMod N) : IsIndependent ψ fun a => s a + e := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨γ, hγ⟩ := hε (Multiplicative.ofAdd e)
  refine h.isIndependent_of_frequently hI (Eventually.frequently ?_)
  filter_upwards [h.sum_norm_minors_moebius hu hτ γ hI s,
    (tendsto_moebius_nhdsNE (ι γ) hI).eventually
      (h.eventually_linearIndependent hs (moebius_mem (ι γ) hI))] with w hw hw'
  obtain ⟨φ, hφ⟩ := exists_minors_ne_zero hw'
  have h1 : 0 < ∑ φ, ‖minors ((ψ (moebius (ι γ) w)).submatrix s id) φ‖ ^ 2 :=
    (by positivity : 0 < ‖minors ((ψ (moebius (ι γ) w)).submatrix s id) φ‖ ^ 2).trans_le
      (Finset.single_le_sum (f := fun φ => ‖minors ((ψ (moebius (ι γ) w)).submatrix s id) φ‖ ^ 2)
        (fun φ _ => sq_nonneg _) (Finset.mem_univ φ))
  rw [hw, hγ] at h1
  obtain ⟨φ', -, hφ'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1.ne'
  exact linearIndependent_of_minors_ne_zero fun h0 => hφ' (by
    rw [toAdd_ofAdd, h0, norm_zero, sq, zero_mul])

/-- **Sheets that depend on others** have proportional minors. -/
theorem exists_factor (h : IsHeckeMap ι ε u τ k p b ψ) (hs : IsIndependent ψ s)
    (hs' : ∀ a, ¬IsIndependent ψ fun o : Option α => o.elim (s' a) s) :
    ∃ f : ℂ → ℂ, MeromorphicOn f upperHalfPlaneSet ∧ ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z,
      ∀ φ, minors ((ψ w).submatrix s' id) φ = f w * minors ((ψ w).submatrix s id) φ := by
  have hI := hs
  obtain ⟨φ₀, hφ₀⟩ := hs
  refine ⟨fun w => minors ((ψ w).submatrix s' id) φ₀ / minors ((ψ w).submatrix s id) φ₀,
    fun z hz => (h.meromorphicAt_minors hz s' φ₀).fun_div (h.meromorphicAt_minors hz s φ₀),
    fun z hz => ?_⟩
  have h1 : ∀ a, ∀ᶠ w in 𝓝[≠] z, ¬LinearIndependent ℂ
      ((ψ w).submatrix (fun o : Option α => o.elim (s' a) s) id).row := fun a =>
    not_frequently.1 fun h0 => hs' a (h.isIndependent_of_frequently hz h0)
  filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (h.meromorphicAt_minors hz s φ₀)).1 (hφ₀ z hz), eventually_all.2 h1] with w hw hw' φ
  obtain ⟨c, hc⟩ := exists_minors_eq_mul (V := (ψ w).submatrix s id) (V' := (ψ w).submatrix s' id)
    fun a => by
      by_contra h0
      exact hw' a (linearIndependent_option.2 ⟨linearIndependent_of_minors_ne_zero hw, h0⟩)
  rw [hc, hc, mul_div_cancel_right₀ _ hw]

/-- A transformation moves the orders of the minors. -/
theorem hasOrderAt_moebius (h : IsHeckeMap ι ε u τ k p b ψ) (hu : ∀ γ j, ‖u γ j‖ = 1)
    (hτ : ∀ γ, τ γ ∈ unitaryGroup (Fin N) ℂ) (γ : Γ) (hz : z ∈ upperHalfPlaneSet)
    (hn : HasOrderAt (fun w => minors ((ψ w).submatrix s id)) (moebius (ι γ) z) n) :
    HasOrderAt (fun w => minors ((ψ w).submatrix (fun a => s a + (ε γ).toAdd) id)) z n := by
  have h1 := analyticAt_moebius (ι γ) hz
  refine (hn.comp h1.1 h1.2).of_norm (fun φ => ?_) (fun φ => h.meromorphicAt_minors hz _ φ) ?_
  · exact (h.meromorphicAt_minors (moebius_mem _ hz) s φ).comp_analyticAt h1.1
  · filter_upwards [h.sum_norm_minors_moebius hu hτ γ hz s] with w hw using hw.symm

/-- The quotient of the minors is multiplicative on the covering. -/
theorem apply_moebius_factor (h : IsHeckeMap ι ε u τ k p b ψ)
    (hτ : ∀ γ, τ γ ∈ unitaryGroup (Fin N) ℂ) (hs : IsIndependent ψ s) {f : ℂ → ℂ}
    (hf : ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z,
      ∀ φ, minors ((ψ w).submatrix s' id) φ = f w * minors ((ψ w).submatrix s id) φ)
    {γ : Γ} (hγ : (ε γ).toAdd = 0) (hz : z ∈ upperHalfPlaneSet) : ∀ᶠ w in 𝓝[≠] z,
      f (moebius (ι γ) w) = (∏ a, u γ (s' a)) / (∏ a, u γ (s a)) * f w := by
  have hγz := moebius_mem (ι γ) hz
  filter_upwards [hf z hz, (tendsto_moebius_nhdsNE (ι γ) hz).eventually ((hf _ hγz).and
    (h.eventually_linearIndependent hs hγz)), h.submatrix_moebius hτ γ hz s,
      h.submatrix_moebius hτ γ hz s'] with w h1 h2 h3 h4
  obtain ⟨φ, hφ⟩ := exists_minors_ne_zero h2.2
  have h5 := h2.1 φ
  simp only [h3, h4, hγ, add_zero, minors_diagonal_mul, minors_mul, h1, mul_left_comm _ (f w),
    ← Finset.mul_sum] at h5 hφ
  have h6 := mul_ne_zero_iff.1 hφ
  rw [div_mul_eq_mul_div, eq_div_iff h6.1]
  refine mul_right_cancel₀ h6.2 ?_
  linear_combination -h5

variable {lam : ZMod N → ε.ker →* Circle} {t : Γ} {ν : ℂ → ℤ}

/-- **The quotient of the minors** of two sets of sheets that span each other. -/
theorem exists_hasMultiplier (h : IsHeckeMap ι ε u τ k p b ψ) (hu : ∀ γ j, ‖u γ j‖ = 1)
    (hτ : ∀ γ, τ γ ∈ unitaryGroup (Fin N) ℂ) (hlam : ∀ (γ : ε.ker) j, u γ j = lam j γ)
    (hs : IsIndependent ψ s)
    (hs' : ∀ a, ¬IsIndependent ψ fun o : Option α => o.elim (s a + (ε t).toAdd) s) :
    ∃ ν : ℂ → ℤ, (∀ z ∈ upperHalfPlaneSet,
      HasOrderAt (fun w => minors ((ψ w).submatrix s id)) z (ν z)) ∧
        HasMultiplier (ι.comp ε.ker.subtype) (fun z => ν (moebius (ι t) z) - ν z)
          ((∏ a, lam (s a + (ε t).toAdd)) / ∏ a, lam (s a)) := by
  obtain ⟨f, hf, hfm⟩ := h.exists_factor hs hs'
  obtain ⟨φ₀, hφ₀⟩ := id hs
  choose! ν hν using fun z (hz : z ∈ upperHalfPlaneSet) =>
    exists_hasOrderAt (m := fun w => minors ((ψ w).submatrix s id)) (hφ₀ z hz)
  refine ⟨ν, hν, f, hf, fun γ z hz => ?_, fun z hz => ?_⟩
  · filter_upwards [h.apply_moebius_factor hτ hs hfm (γ := γ) γ.2 hz] with w hw
    have h1 : ∀ g : α → Circle, ((∏ a, g a : Circle) : ℂ) = ∏ a, (g a : ℂ) := fun g =>
      map_prod Circle.coeHom g _
    refine hw.trans ?_
    simp only [MonoidHom.div_apply, MonoidHom.finsetProd_apply, Circle.coe_div, h1, hlam]
  · exact (hν z hz).order_eq (h.hasOrderAt_moebius hu hτ t hz (hν _ (moebius_mem (ι t) hz)))
      (fun φ => h.meromorphicAt_minors hz s φ) (hf z hz) (hfm z hz)

/-- The minors of the sheets have poles in one orbit on the covering at most. -/
theorem nonneg_add_orbitDivisor (h : IsHeckeMap ι ε u τ k p b ψ) (hp : p ∈ upperHalfPlaneSet)
    (hk : k ≠ 0) (hu : ∀ γ j, ‖u γ j‖ = 1) (hτ : ∀ γ, τ γ ∈ unitaryGroup (Fin N) ℂ)
    (hs : Function.Injective s) (hsk : ∀ a, s a ≠ 0 → ∃ a', s a' = s a + k)
    (hz : z ∈ upperHalfPlaneSet)
    (hn : HasOrderAt (fun w => minors ((ψ w).submatrix s id)) z n) :
    0 ≤ n + orbitDivisor (ι.comp ε.ker.subtype) p z := by
  by_cases hz' : ∃ γ, moebius (ι γ) p = z
  · obtain ⟨γ, rfl⟩ := hz'
    obtain ⟨h1, φ, hφ⟩ := h.hasOrderAt_moebius hu hτ γ hp hn
    have hs1 : Function.Injective fun a => s a + (ε γ).toAdd := (add_left_injective _).comp hs
    by_cases hγ : (ε γ).toAdd = 0
    · have h4 : orbitDivisor (ι.comp ε.ker.subtype) p (moebius (ι γ) p) = 1 :=
        orbitDivisor_of_mem ⟨⟨γ, MonoidHom.mem_ker.2 hγ⟩, rfl⟩
      have h2 := hφ ▸ h.neg_one_le_order_minors hp hk hs1 φ
      have h3 : -1 ≤ n := by exact_mod_cast h2
      omega
    · have h2 := hφ ▸ h.order_minors_nonneg hp hk hs1 (fun a ha => by
        obtain ⟨a', ha'⟩ := hsk a fun h0 => hγ (by simpa [h0] using ha)
        exact ⟨a', by rw [ha', add_right_comm, ha, zero_add]⟩) φ
      exact add_nonneg (by exact_mod_cast h2) (orbitDivisor_nonneg _ _)
  · obtain ⟨h1, φ, hφ⟩ := hn
    have h2 := hφ ▸ meromorphicOrderAt_minors_nonneg (fun a l => h.meromorphicOn _ l z hz)
      (fun a l => h.order_nonneg z hz (not_exists.1 hz') _ l) φ
    exact add_nonneg (by exact_mod_cast h2) (orbitDivisor_nonneg _ _)

/-- **The divisor of the minors**: at most one pole, and then at most one zero on the covering. -/
theorem exists_divisor [ε.ker.FiniteIndex] (h : IsHeckeMap ι ε u τ k p b ψ)
    (hι : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (hk : k ≠ 0) (hu : ∀ γ j, ‖u γ j‖ = 1)
    (hτ : ∀ γ, τ γ ∈ unitaryGroup (Fin N) ℂ) (hs : Function.Injective s)
    (hsk : ∀ a, s a ≠ 0 → ∃ a', s a' = s a + k)
    (hν : ∀ z ∈ upperHalfPlaneSet,
      HasOrderAt (fun w => minors ((ψ w).submatrix s id)) z (ν z)) :
    ∃ E : ℂ → ℤ, (E = 0 ∨ ∃ x ∈ upperHalfPlaneSet, E = orbitDivisor (ι.comp ε.ker.subtype) x) ∧
      ∀ z ∈ upperHalfPlaneSet, ν z = E z - orbitDivisor (ι.comp ε.ker.subtype) p z := by
  set ι' := ι.comp ε.ker.subtype with hι'
  have hc := isProperCocompact_comp_subtype hι ε.ker
  have hfree' : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι' γ) z = z → γ = 1 :=
    fun γ z hz hγ => Subtype.ext (hfree γ z hz hγ)
  have hνγ : ∀ (γ : ε.ker), ∀ z ∈ upperHalfPlaneSet, ν (moebius (ι' γ) z) = ν z := fun γ z hz => by
    have h1 := h.hasOrderAt_moebius hu hτ γ hz (hν _ (moebius_mem (ι γ) hz))
    simp only [show (ε γ).toAdd = 0 from γ.2, add_zero] at h1
    exact h1.unique (hν z hz)
  have h0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ ν z + orbitDivisor ι' p z := fun z hz =>
    h.nonneg_add_orbitDivisor hp hk hu hτ hs hsk hz (hν z hz)
  by_cases hx : ∃ x ∈ upperHalfPlaneSet, 0 < ν x + orbitDivisor ι' p x
  · obtain ⟨x, hx, hx0⟩ := hx
    obtain ⟨F, a, ha⟩ := exists_hasMultiplier_sub hfree' hc hp hx
    have hinv : IsNormInvariant ι' fun w φ => a w * minors ((ψ w).submatrix s id) φ := by
      refine ⟨fun φ z hz => (ha.meromorphicOn z hz).fun_mul (h.meromorphicAt_minors hz s φ),
        fun γ z hz => ?_⟩
      filter_upwards [ha.apply_moebius γ z hz, h.sum_norm_minors_moebius hu hτ γ hz s] with w h1 h2
      simp only [show (ε γ).toAdd = 0 from γ.2, add_zero] at h2
      simp only [norm_mul, mul_pow, ← Finset.mul_sum, h1, Circle.norm_coe, one_mul]
      exact congrArg _ h2
    have hord : ∀ z ∈ upperHalfPlaneSet, HasOrderAt
        (fun w φ => a w * minors ((ψ w).submatrix s id) φ) z
          ((orbitDivisor ι' p - orbitDivisor ι' x) z + ν z) := fun z hz =>
      (hν z hz).smul (fun φ => h.meromorphicAt_minors hz s φ) (ha.meromorphicOn z hz)
        (ha.order_eq z hz) (Eventually.of_forall fun w φ => rfl)
    have hnn : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (orbitDivisor ι' p - orbitDivisor ι' x) z + ν z :=
      fun z hz => by
        rw [Pi.sub_apply]
        by_cases hz' : ∃ γ, moebius (ι' γ) x = z
        · have h1 := orbitDivisor_of_mem hz'
          obtain ⟨γ, rfl⟩ := hz'
          have h2 := hνγ γ x hx
          have h3 := ha.divisor_moebius γ hx
          rw [Pi.sub_apply, Pi.sub_apply, orbitDivisor_self hx] at h3
          omega
        · have h1 := orbitDivisor_of_notMem hz'
          have h2 := h0 z hz
          omega
    refine ⟨orbitDivisor ι' x, Or.inr ⟨x, hx, rfl⟩, fun z hz => ?_⟩
    have h1 := (hord z hz).unique (hinv.hasOrderAt_zero hc (fun z hz φ => ?_) ⟨x, hx, ?_⟩ hz)
    · rw [Pi.sub_apply] at h1
      omega
    · exact le_trans (by exact_mod_cast hnn z hz) ((hord z hz).1 φ)
    · obtain ⟨φ, hφ⟩ := (hord x hx).2
      exact ⟨φ, hφ ▸ WithTop.coe_ne_top⟩
  · push Not at hx
    refine ⟨0, Or.inl rfl, fun z hz => ?_⟩
    have h1 := hx z hz
    have h2 := h0 z hz
    rw [Pi.zero_apply]
    omega

/-- The minors of full sets of sheets have neither poles nor zeros. -/
theorem order_eq_zero [ε.ker.FiniteIndex] (h : IsHeckeMap ι ε u τ k p b ψ)
    (hι : IsProperCocompact ι) (hp : p ∈ upperHalfPlaneSet) (hk : k ≠ 0)
    (hu : ∀ γ j, ‖u γ j‖ = 1) (hτ : ∀ γ, τ γ ∈ unitaryGroup (Fin N) ℂ)
    (hs : Function.Injective s) (hsk : ∀ a, ∃ a', s a' = s a + k)
    (hν : ∀ z ∈ upperHalfPlaneSet,
      HasOrderAt (fun w => minors ((ψ w).submatrix s id)) z (ν z)) (hz : z ∈ upperHalfPlaneSet) :
    ν z = 0 := by
  have h1 : ∀ (e : ZMod N) (φ : α → Fin N), 0 ≤
      meromorphicOrderAt (fun w => minors ((ψ w).submatrix (fun a => s a + e) id) φ) p :=
    fun e φ => by
      have hs1 : Function.Injective fun a => s a + e := (add_left_injective e).comp hs
      refine h.order_minors_nonneg hp hk hs1 (fun a ha => ?_) φ
      obtain ⟨a', ha'⟩ := hsk a
      exact ⟨a', by rw [ha', add_right_comm, ha, zero_add]⟩
  have h0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ ν z := fun z hz => by
    by_cases hz' : ∃ γ, moebius (ι γ) p = z
    · obtain ⟨γ, rfl⟩ := hz'
      obtain ⟨-, φ, hφ⟩ := h.hasOrderAt_moebius hu hτ γ hp (hν _ hz)
      exact_mod_cast hφ ▸ h1 _ φ
    · obtain ⟨-, φ, hφ⟩ := hν z hz
      exact_mod_cast hφ ▸ meromorphicOrderAt_minors_nonneg (fun a l => h.meromorphicOn _ l z hz)
        (fun a l => h.order_nonneg z hz (not_exists.1 hz') _ l) φ
  have hinv : IsNormInvariant (ι.comp ε.ker.subtype)
      fun w => minors ((ψ w).submatrix s id) := by
    refine ⟨fun φ z hz => h.meromorphicAt_minors hz s φ, fun γ z hz => ?_⟩
    filter_upwards [h.sum_norm_minors_moebius hu hτ γ hz s] with w h2
    simp only [show (ε γ).toAdd = 0 from γ.2, add_zero] at h2
    exact h2
  refine (hν z hz).unique (hinv.hasOrderAt_zero (isProperCocompact_comp_subtype hι ε.ker)
    (fun z hz φ => le_trans (by exact_mod_cast h0 z hz) ((hν z hz).1 φ)) ⟨z, hz, ?_⟩ hz)
  obtain ⟨φ, hφ⟩ := (hν z hz).2
  exact ⟨φ, hφ ▸ WithTop.coe_ne_top⟩

end IsHeckeMap

end LaszloRigidity

end
