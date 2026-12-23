/-
Surgery on a tube by an open piece with a projection to the fibre of the tube.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Laws
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bordism.OpenSurgery.Basic

/-!
# Surgery on a tube

A tube `τ : V × C → N` of a compact manifold `C` in a closed oriented manifold `N`, an open piece
`P` with a projection to `V`, and an end `b` of `P` parametrised by `ℝ × (V × C)` and compatible
with the projection give a surgery: the time `exp s` at `τ (v, y)` is glued to `b (s, (v, y))`.
A map of `N` and a map of `P` which agree along the end give bordant maps, and the new one takes
no value of the old map in the tube of radius `1 / 4`.

## Main results

* `BordismB.exists_isBordantMap_tubeSurgery`: the surgery.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

namespace FurtherProofs.RationalSurgery.BordismB

open _root_.BordismB

/-- The bump used for the height of a surgery: `0` up to `1/8` and `1` from `3/8`. -/
def surgeryBump (x : ℝ) : ℝ := Real.smoothTransition (4 * x - 1 / 2)

/-- The bump is smooth. -/
theorem contDiff_surgeryBump : ContDiff ℝ ∞ surgeryBump :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The bump vanishes up to `1/8`. -/
theorem surgeryBump_eq_zero {x : ℝ} (h : x ≤ 1 / 8) : surgeryBump x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The bump is `1` from `3/8`. -/
theorem surgeryBump_eq_one {x : ℝ} (h : 3 / 8 ≤ x) : surgeryBump x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The derivative of the bump is positive where its value is neither `0` nor `1`. -/
theorem exists_hasDerivAt_surgeryBump_pos {x : ℝ} (h0 : surgeryBump x ≠ 0)
    (h1 : surgeryBump x ≠ 1) : ∃ d, 0 < d ∧ HasDerivAt surgeryBump d x := by
  have hlo : 0 < 4 * x - 1 / 2 := not_le.1 fun h => h0 (Real.smoothTransition.zero_of_nonpos h)
  have hhi : 4 * x - 1 / 2 < 1 := not_le.1 fun h => h1 (Real.smoothTransition.one_of_one_le h)
  refine ⟨deriv Real.smoothTransition (4 * x - 1 / 2) * 4,
    mul_pos (Real.deriv_smoothTransition_pos hlo hhi) (by norm_num), ?_⟩
  have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (4 * x - 1 / 2)).hasDerivAt.comp x (((hasDerivAt_id x).const_mul 4).sub_const (1 / 2))
  exact h.congr_deriv (by ring)

/-- A real function whose derivative along some curve is not zero has a surjective
differential. -/
theorem surjective_mfderiv_of_hasDerivAt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {h : M → ℝ} {c : ℝ → M} {l₀ d : ℝ}
    (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h (c l₀)) (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c l₀)
    (hd : HasDerivAt (h ∘ c) d l₀) (hd0 : d ≠ 0) {x : M} (hx : c l₀ = x) :
    Surjective (mfderiv I 𝓘(ℝ, ℝ) h x) := fun u => by
  subst hx
  have h1 := (hh.hasMFDerivAt.comp l₀ hc.hasMFDerivAt).mfderiv
  rw [hd.hasFDerivAt.hasMFDerivAt.mfderiv] at h1
  let t : ℝ := HDiv.hDiv (show ℝ from u) d
  refine ⟨mfderiv 𝓘(ℝ, ℝ) I c l₀ t, ?_⟩
  refine (congrArg (fun L => L t) h1).symm.trans ?_
  exact div_mul_cancel₀ (show ℝ from u) hd0

/-- **Surgery on a tube.** -/
theorem exists_isBordantMap_tubeSurgery {m j : ℕ} (N : ClosedOrientedManifold m)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {C : Type} [TopologicalSpace C] [ChartedSpace G C] [IsManifold J ∞ C] [CompactSpace C]
    [Nonempty C]
    (oV : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) (EuclideanSpace ℝ (Fin j)))
    (oC : Manifold.Orientation J C) (τ : EuclideanSpace ℝ (Fin j) × C → N.carrier)
    (hτi : Injective τ)
    (hτd : ∀ q, IsLocalDiffeomorphAt (𝓘(ℝ, EuclideanSpace ℝ (Fin j)).prod J) (𝓡 m) ∞ τ q)
    (hτo : ∀ q, (oV.prod oC).PreservesAt N.orientation τ q)
    {P : Type} [TopologicalSpace P] [T2Space P] [SigmaCompactSpace P]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) P] [IsManifold (𝓡∂ (m + 1)) ∞ P]
    [BoundarylessManifold (𝓡∂ (m + 1)) P] (oP : Manifold.Orientation (𝓡∂ (m + 1)) P)
    (π : P → EuclideanSpace ℝ (Fin j))
    (hπ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) ∞ π)
    (hπd : ∀ y, Surjective (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) π y))
    (b : ℝ × (EuclideanSpace ℝ (Fin j) × C) → P) (hbi : Injective b)
    (hbd : ∀ r, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin j)).prod J))
      (𝓡∂ (m + 1)) ∞ b r)
    (hbo : ∀ r, (Manifold.lineOrientation.prod (oV.prod oC)).PreservesAt oP b r)
    (hπb : ∀ r, π (b r) = r.2.1)
    (hclosed : ∀ s₀, IsClosed (b '' {r | r.1 ≤ s₀}))
    (hcompact : ∀ s₀ R, IsCompact ({y | ‖π y‖ ≤ R} \ b '' {r | r.1 < s₀}))
    {Y : Type} [TopologicalSpace Y] (f : C(N.carrier, Y)) (g : C(P, Y))
    (hfg : ∀ r : ℝ × (EuclideanSpace ℝ (Fin j) × C), f (τ r.2) = g (b r)) :
    ∃ (L : ClosedOrientedManifold m) (f₁ : C(L.carrier, Y)), IsBordantMap f f₁ ∧
      range f₁ ⊆ f '' (τ '' {q | ‖q.1‖ < 1 / 4})ᶜ ∪ g '' {y | 1 / 4 ≤ ‖π y‖} := by
  let V := EuclideanSpace ℝ (Fin j)
  have : Nonempty N.carrier := ⟨τ (0, Classical.arbitrary C)⟩
  have : IsManifold J 1 C := IsManifold.of_le (n := ∞) (by simp)
  -- the profiles
  let Γ : V → ℝ := fun v => surgeryBump (‖v‖ ^ 2)
  have hΓ : ContDiff ℝ ∞ Γ := contDiff_surgeryBump.comp (contDiff_norm_sq ℝ)
  have hΓ1 : ∀ v : V, 1 ≤ ‖v‖ → Γ v = 1 := fun v hv => surgeryBump_eq_one (by nlinarith)
  have hΓ0 : ∀ v : V, ‖v‖ < 1 / 4 → Γ v = 0 := fun v hv =>
    surgeryBump_eq_zero (by nlinarith [norm_nonneg v])
  have hray : ∀ v : V, Γ v ≠ 0 → Γ v ≠ 1 →
      ∃ d, d ≠ 0 ∧ HasDerivAt (fun l : ℝ => Γ (l • v)) d 1 := fun v h0 h1 => by
    obtain ⟨d, hd, hdd⟩ := exists_hasDerivAt_surgeryBump_pos h0 h1
    have hv : 0 < ‖v‖ ^ 2 := by
      rcases (norm_nonneg v).lt_or_eq with h | h
      · positivity
      · exact absurd (hΓ0 v (by rw [← h]; norm_num)) h0
    refine ⟨d * (2 * ‖v‖ ^ 2), by positivity, ?_⟩
    have h2 : HasDerivAt (fun l : ℝ => l ^ 2 * ‖v‖ ^ 2) (2 * ‖v‖ ^ 2) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖v‖ ^ 2)
    have h3 := HasDerivAt.comp (h₂ := surgeryBump) (1 : ℝ) (by simpa using hdd) h2
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun l => ?_)
    show surgeryBump (‖l • v‖ ^ 2) = surgeryBump (l ^ 2 * ‖v‖ ^ 2)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hτc : ∀ R, IsClosed (τ '' {q | ‖q.1‖ ≤ R}) := fun R => by
    have h : IsClosed (τ '' (Metric.closedBall (0 : V) R ×ˢ univ)) :=
      (((isCompact_closedBall (0 : V) R).prod (isCompact_univ (X := C))).image
        (continuous_iff_continuousAt.2 fun q => (hτd q).contMDiffAt.continuousAt)).isClosed
    rwa [show Metric.closedBall (0 : V) R ×ˢ (univ : Set C) = {q | ‖q.1‖ ≤ R} from
      Set.ext fun q => by simp [Metric.mem_closedBall, dist_zero_right]] at h
  -- the height on the manifold
  let γN : N.carrier → ℝ := extend τ (fun q => Γ q.1) fun _ => 1
  have hγτ : ∀ q, γN (τ q) = Γ q.1 := fun q => hτi.extend_apply _ _ q
  have hγout : ∀ x, x ∉ range τ → γN x = 1 := fun x hx =>
    extend_apply' _ _ _ fun ⟨q, hq⟩ => hx ⟨q, hq⟩
  have hγs : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ γN := fun x => by
    by_cases hx : x ∈ range τ
    · obtain ⟨q, rfl⟩ := hx
      refine (hτd q).contMDiffAt_comp_iff.1 ?_
      rw [show γN ∘ τ = fun q => Γ q.1 from funext hγτ]
      exact hΓ.contMDiff.comp contMDiff_fst q
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hτc 1).isOpen_compl.mem_nhds fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩] with z hz
      by_cases hz' : z ∈ range τ
      · obtain ⟨q, rfl⟩ := hz'
        rw [hγτ]
        exact hΓ1 _ (le_of_lt (not_le.1 fun h => hz ⟨q, h, rfl⟩))
      · exact hγout z hz'
  let hL : ℝ × N.carrier → ℝ := fun q => surgeryBump q.1 * γN q.2
  have hLs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ) ∞ hL :=
    (contDiff_surgeryBump.contMDiff.comp contMDiff_fst).mul (hγs.comp contMDiff_snd)
  -- the height on the piece
  let hP : P → ℝ := extend b (fun r => surgeryBump (Real.exp r.1) * Γ r.2.1) (Γ ∘ π)
  have hPb : ∀ r, hP (b r) = surgeryBump (Real.exp r.1) * Γ r.2.1 := fun r =>
    hbi.extend_apply _ _ r
  have hPout : ∀ y, y ∉ range b → hP y = Γ (π y) := fun y hy =>
    extend_apply' _ _ _ fun ⟨r, hr⟩ => hy ⟨r, hr⟩
  have hPlate : ∀ y, y ∉ b '' {r | r.1 ≤ 0} → hP y = Γ (π y) := fun y hy => by
    by_cases hy' : y ∈ range b
    · obtain ⟨r, rfl⟩ := hy'
      rw [hPb, hπb, surgeryBump_eq_one (le_trans (by norm_num)
        (Real.one_le_exp (le_of_lt (not_le.1 fun h => hy ⟨r, h, rfl⟩)))), one_mul]
    · exact hPout y hy'
  have hPs : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ hP := fun y => by
    by_cases hy : y ∈ range b
    · obtain ⟨r, rfl⟩ := hy
      refine (hbd r).contMDiffAt_comp_iff.1 ?_
      rw [show hP ∘ b = fun r => surgeryBump (Real.exp r.1) * Γ r.2.1 from funext hPb]
      exact ((contDiff_surgeryBump.comp Real.contDiff_exp).contMDiff.comp contMDiff_fst).mul
        (hΓ.contMDiff.comp (contMDiff_fst.comp contMDiff_snd)) r
    · refine (hΓ.contMDiff.comp hπ y).congr_of_eventuallyEq ?_
      filter_upwards [(hclosed 0).isOpen_compl.mem_nhds fun ⟨r, _, hr⟩ => hy ⟨r, hr⟩] with z hz
      exact hPlate z hz
  let a : ℝ × (V × C) → ℝ × N.carrier := fun r => (Real.exp r.1, τ r.2)
  have hexp : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.exp := fun t =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y => Real.contDiff_exp.contMDiff y) (by
        rw [mfderiv_eq_fderiv, (Real.hasDerivAt_exp t).hasFDerivAt.fderiv]
        have hb : Bijective fun u : ℝ => u * Real.exp t :=
          ⟨fun _ _ h => mul_right_cancel₀ (Real.exp_ne_zero t) h,
            fun u => ⟨u / Real.exp t, div_mul_cancel₀ u (Real.exp_ne_zero t)⟩⟩
        exact hb)
  obtain ⟨L, f₁, hf₁, hr₁⟩ := exists_isBordantMap_openGluing (m := m) N oP
    (I := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, V).prod J)) (R := ℝ × (V × C))
    (Manifold.lineOrientation.prod (oV.prod oC)) a b
    (fun r r' h => Prod.ext (Real.exp_injective (Prod.mk.inj h).1) (hτi (Prod.mk.inj h).2)) hbi
    (fun r => (hexp r.1).prodMap (hτd r.2)) hbd
    (fun r => Manifold.Orientation.PreservesAt.prodMap
      (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (Real.hasDerivAt_exp r.1)
        (Real.exp_pos _) _) (hτo r.2)
      ((Real.differentiable_exp r.1).mdifferentiableAt) ((hτd r.2).mdifferentiableAt (by simp)))
    hbo (fun r => Real.exp_pos r.1)
    (fun q hq y hy => by
      by_cases ht : 0 < q.1
      · refine ⟨{q | 0 < q.1} ∩ Prod.snd ⁻¹' (τ '' {p | ‖p.1‖ ≤ ‖π y‖ + 1})ᶜ,
          {z | ‖π z‖ < ‖π y‖ + 1},
          (isOpen_lt continuous_const continuous_fst).inter
            ((hτc _).isOpen_compl.preimage continuous_snd),
          isOpen_lt hπ.continuous.norm continuous_const, ⟨ht, fun ⟨p, _, hp⟩ => hq
            ⟨(Real.log q.1, p), Prod.ext (Real.exp_log ht) hp⟩⟩,
          lt_add_one ‖π y‖, fun r hr hr' => hr.2 ⟨r.2, ?_, rfl⟩⟩
        show ‖r.2.1‖ ≤ _
        rw [← hπb r]
        exact le_of_lt hr'
      · refine ⟨{q | q.1 < Real.exp 0}, (b '' {r | r.1 ≤ 0})ᶜ,
          isOpen_lt continuous_fst continuous_const, (hclosed 0).isOpen_compl,
          lt_of_le_of_lt (not_lt.1 ht) (Real.exp_pos 0), fun ⟨r, _, hr⟩ => hy ⟨r, hr⟩,
          fun r hr hr' => hr' ⟨r, (Real.exp_lt_exp.1 hr).le, rfl⟩⟩)
    hL hP hLs hPs
    (fun r => by
      show surgeryBump (Real.exp r.1) * γN (τ r.2) = hP (b r)
      rw [hγτ, hPb])
    (fun q hq => by
      show surgeryBump q.1 * γN q.2 = 0
      rw [surgeryBump_eq_zero (by linarith), zero_mul])
    (c := 1 / 4) (δ₀ := 1 / 8) (by norm_num) (by norm_num)
    (fun q hq => by
      have hq' : surgeryBump q.1 * γN q.2 = 1 / 4 := hq
      have hh := hLs.mdifferentiable (by simp) q
      by_cases h1 : γN q.2 = 1
      · rw [h1, mul_one] at hq'
        obtain ⟨d, hd, hdd⟩ := exists_hasDerivAt_surgeryBump_pos (x := q.1)
          (by rw [hq']; norm_num) (by rw [hq']; norm_num)
        exact surjective_mfderiv_of_hasDerivAt_comp (c := fun t : ℝ => (t, q.2)) (l₀ := q.1) hh
          ((contMDiff_id.prodMk contMDiff_const).mdifferentiableAt (n := ∞) (by simp))
          ((hdd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
            show surgeryBump t * γN q.2 = surgeryBump t
            rw [h1, mul_one]))) hd.ne' rfl
      · obtain ⟨p, hp⟩ : q.2 ∈ range τ := not_not.1 fun h => h1 (hγout _ h)
        have hb0 : surgeryBump q.1 ≠ 0 := fun h => by rw [h, zero_mul] at hq'; norm_num at hq'
        rw [← hp, hγτ] at h1 hq'
        obtain ⟨d, hd, hdd⟩ := hray p.1 (fun h => by rw [h, mul_zero] at hq'; norm_num at hq') h1
        have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m))
            (fun l : ℝ => (q.1, τ (l • p.1, p.2))) 1 :=
          mdifferentiableAt_const.prodMk (((hτd _).mdifferentiableAt (by simp)).comp (1 : ℝ)
            ((mdifferentiableAt_iff_differentiableAt.2
              (differentiableAt_id.smul_const p.1)).prodMk mdifferentiableAt_const))
        have := surjective_mfderiv_of_hasDerivAt_comp (h := hL) (l₀ := (1 : ℝ))
          (c := fun l : ℝ => (q.1, τ (l • p.1, p.2))) (hLs.mdifferentiable (by simp) _) hc
          ((hdd.const_mul (surgeryBump q.1)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun l => by
              show surgeryBump q.1 * γN (τ (l • p.1, p.2)) = surgeryBump q.1 * Γ (l • p.1)
              rw [hγτ])) (mul_ne_zero hb0 hd) (x := q)
          (show (q.1, τ ((1 : ℝ) • p.1, p.2)) = q by rw [one_smul]; exact Prod.ext rfl hp)
        exact this)
    (fun y hy => by
      by_cases hy' : y ∈ range b
      · obtain ⟨⟨s, v, z⟩, rfl⟩ := hy'
        rw [hPb] at hy
        have hb0 : surgeryBump (Real.exp s) ≠ 0 := fun h => by
          rw [h, zero_mul] at hy; norm_num at hy
        have hbs : ∀ u, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, V).prod J)) (𝓡∂ (m + 1)) b u :=
          fun u => (hbd u).mdifferentiableAt (by simp)
        by_cases h1 : Γ v = 1
        · simp only [h1, mul_one] at hy
          obtain ⟨d, hd, hdd⟩ := exists_hasDerivAt_surgeryBump_pos hb0 (by rw [hy]; norm_num)
          exact surjective_mfderiv_of_hasDerivAt_comp (h := hP) (l₀ := s)
            (c := fun l : ℝ => b (l, (v, z))) (hPs.mdifferentiable (by simp) _)
            ((hbs _).comp s (mdifferentiableAt_id.prodMk mdifferentiableAt_const))
            ((hdd.comp s (Real.hasDerivAt_exp s)).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun l => by
                show hP (b (l, (v, z))) = surgeryBump (Real.exp l)
                rw [hPb, h1, mul_one]))
            (mul_ne_zero hd.ne' (Real.exp_ne_zero s)) rfl
        · obtain ⟨d, hd, hdd⟩ := hray v
            (fun h => by simp only [h, mul_zero] at hy; norm_num at hy) h1
          have := surjective_mfderiv_of_hasDerivAt_comp (h := hP) (l₀ := (1 : ℝ))
            (c := fun l : ℝ => b (s, (l • v, z))) (hPs.mdifferentiable (by simp) _)
            ((hbs _).comp (1 : ℝ) (mdifferentiableAt_const.prodMk
              ((mdifferentiableAt_iff_differentiableAt.2
                (differentiableAt_id.smul_const v)).prodMk mdifferentiableAt_const)))
            ((hdd.const_mul (surgeryBump (Real.exp s))).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun l => by
                show hP (b (s, (l • v, z))) = surgeryBump (Real.exp s) * Γ (l • v)
                rw [hPb])) (mul_ne_zero hb0 hd) (x := b (s, (v, z)))
            (show b (s, ((1 : ℝ) • v, z)) = _ by rw [one_smul])
          exact this
      · have hev : hP =ᶠ[𝓝 y] Γ ∘ π := by
          filter_upwards [(hclosed 0).isOpen_compl.mem_nhds fun ⟨r, _, hr⟩ => hy' ⟨r, hr⟩] with z hz
          exact hPlate z hz
        rw [hev.eq_of_nhds] at hy
        change Γ (π y) = 1 / 4 at hy
        obtain ⟨d, hd, hdd⟩ := hray (π y) (by rw [hy]; norm_num) (by rw [hy]; norm_num)
        rw [hev.mfderiv_eq, mfderiv_comp y (hΓ.contMDiff.mdifferentiable (by simp) _)
          (hπ.mdifferentiable (by simp) y)]
        have := surjective_mfderiv_of_hasDerivAt_comp (h := Γ) (l₀ := (1 : ℝ))
          (c := fun l : ℝ => l • π y) (hΓ.contMDiff.mdifferentiable (by simp) _)
          (mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_id.smul_const _)) hdd hd
          (x := π y) (one_smul ℝ (π y))
        intro u
        obtain ⟨w, hw⟩ := this u
        obtain ⟨x, hx⟩ := hπd y w
        exact ⟨x, (congrArg _ hx).trans hw⟩)
    (T := 1) (KP := {y | ‖π y‖ ≤ 1} \ b '' {r | r.1 < 0}) (hcompact 0 1)
    (fun q hq hle => by
      have h1 : surgeryBump q.1 = 1 := surgeryBump_eq_one (by linarith)
      change surgeryBump q.1 * γN q.2 ≤ _ at hle
      rw [h1, one_mul] at hle
      obtain ⟨p, hp⟩ : q.2 ∈ range τ := not_not.1 fun h => by
        rw [hγout _ h] at hle
        norm_num at hle
      have hn : ‖p.1‖ ≤ 1 := le_of_lt (not_le.1 fun h => by
        rw [← hp, hγτ, hΓ1 _ h] at hle
        norm_num at hle)
      refine ⟨(Real.log q.1, p), Prod.ext (Real.exp_log (by linarith)) hp,
        by simpa [hπb] using hn, ?_⟩
      rintro ⟨r, hr, he⟩
      rw [hbi he] at hr
      exact absurd hr (not_lt.2 (Real.log_nonneg hq.le)))
    (fun y hy hle => by
      by_cases hy' : y ∈ range b
      · obtain ⟨r, rfl⟩ := hy'
        refine ⟨r, rfl, ?_⟩
        show Real.exp r.1 ≤ 1
        rcases not_and_or.1 hy with h | h
        · have h1 : 1 < ‖r.2.1‖ := by simpa [hπb] using h
          rw [hPb, hΓ1 _ h1.le, mul_one] at hle
          by_contra h2
          rw [surgeryBump_eq_one (by linarith [not_le.1 h2])] at hle
          norm_num at hle
        · obtain ⟨r', hr', he⟩ := not_not.1 h
          rw [hbi he] at hr'
          exact Real.exp_le_one_iff.2 (le_of_lt hr')
      · refine absurd hle ?_
        rw [hPout y hy', hΓ1 _ ?_]
        · norm_num
        · refine le_of_lt (not_le.1 fun h => hy ⟨h, fun ⟨r, _, hr⟩ => hy' ⟨r, hr⟩⟩))
    (Y := Y) (f.comp ⟨Prod.snd, continuous_snd⟩) g (fun r => hfg r)
  refine ⟨L, f₁, hf₁, hr₁.trans (union_subset_union ?_ (image_mono fun y hy => ?_))⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨q.2, fun ⟨p, hp, he⟩ => ?_, rfl⟩
    change surgeryBump q.1 * γN q.2 = 1 / 4 at hq
    rw [← he, hγτ, hΓ0 _ hp, mul_zero] at hq
    norm_num at hq
  · show 1 / 4 ≤ ‖π y‖
    refine not_lt.1 fun h => ?_
    change hP y = 1 / 4 at hy
    by_cases hy' : y ∈ range b
    · obtain ⟨r, rfl⟩ := hy'
      rw [hPb, hΓ0 _ (by rwa [hπb] at h), mul_zero] at hy
      norm_num at hy
    · rw [hPout y hy', hΓ0 _ h] at hy
      norm_num at hy

end FurtherProofs.RationalSurgery.BordismB
