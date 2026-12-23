/-
The points of the moduli spaces over a family of cobordisms of links, and orbits.
-/
import Canon.Lemmas.InstantonFloer.ConnectionClasses
import Canon.Lemmas.FurtherProofs.SingularCobordism.FamilySolutions

/-!
# Points of moduli spaces over a family and orbits

The points of the moduli space over a family of cobordisms are pairs of a parameter and a gauge
class.  Two points at one parameter are equal when two of their connections have the same orbit
under all smooth functions with values in the unit quaternions off the surface and the sheet.

## Main results

* `Supplements.InstantonFamilies.hasEnds_reference`: the ends of the cobordism at a parameter.
* `Supplements.InstantonFamilies.familyClass_eq_iff`: points and orbits.
-/

open scoped Manifold Quaternion
open SingularInstanton TranslationFamily Supplements.CobordismGauge
open Metric (sphere)
open FurtherProofs.Orbifold
open FurtherProofs.Orbifold.OrbifoldSpace (Cover proj)

noncomputable section

namespace Supplements.InstantonFamilies

/-- Gauge transformations along a curve, for a product. -/
private theorem gauge_mul_curve {g u k : ℝ → ℍ[ℝ]} {s : ℝ} (hg : DifferentiableAt ℝ g s)
    (hu : DifferentiableAt ℝ u s) (h0 : g s ≠ 0) (hk : ∀ r, g r ≠ 0 → k r = g r * u r)
    (c : ℍ[ℝ]) :
    (u s)⁻¹ * ((g s)⁻¹ * c * g s + (g s)⁻¹ * deriv g s) * u s + (u s)⁻¹ * deriv u s =
      (k s)⁻¹ * c * k s + (k s)⁻¹ * deriv k s := by
  have hev : ∀ᶠ r in nhds s, k r = g r * u r := (hg.continuousAt.eventually_ne h0).mono hk
  have e : deriv k s = deriv g s * u s + g s * deriv u s :=
    ((hg.hasDerivAt.mul hu.hasDerivAt).congr_of_eventuallyEq hev).deriv
  rw [e, hk s h0]
  simp only [mul_inv_rev, mul_add, add_mul, mul_assoc, inv_mul_cancel_left₀ h0]
  abel

/-- Gauge transformations of forms on the sphere in terms of a curve. -/
private theorem exists_gauge_curve (a : Fin 3) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    ∃ c : ℝ → ℍ[ℝ], c 0 = x ∧ DifferentiableAt ℝ c 0 ∧ (∀ s, ‖c s‖ = 1) ∧
      ∀ (f : ℍ[ℝ] → ℍ[ℝ]) (B : Form), gaugeTransform f B a x =
        (f x)⁻¹ * B a x * f x + (f x)⁻¹ * deriv (fun s => f (c s)) 0 := by
  have hu (s : ℝ) : ‖Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp
    fin_cases a <;> simp [imUnit, Real.cos_sq_add_sin_sq]
  have hd : DifferentiableAt ℝ
      (fun s : ℝ => x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)) 0 :=
    (((Real.differentiable_cos 0).smul_const (1 : ℍ[ℝ])).add
      ((Real.differentiable_sin 0).smul_const (imUnit a))).const_mul x
  refine ⟨fun s => x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a), by simp, hd,
    fun s => ?_, fun _ _ => rfl⟩
  show ‖x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)‖ = 1
  rw [norm_mul, hu, hx, one_mul]

/-- Smooth functions off the surface are differentiable along curves. -/
private theorem differentiableAt_curve {W : ℝ → Set ℍ[ℝ]}
    (hW : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W p.1}) {g : ℝ → ℍ[ℝ] → ℍ[ℝ]}
    (hg : ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat)
      (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1})
    {b : ℝ → ℝ} {c : ℝ → ℍ[ℝ]} {s : ℝ} (hb : DifferentiableAt ℝ b s)
    (hc : DifferentiableAt ℝ c s) (hn : ∀ r, ‖c r‖ = 1) (hs : c s ∈ W (b s)) :
    DifferentiableAt ℝ (fun r => g (b r) (c r)) s := by
  have e (r : ℝ) : ‖c r‖⁻¹ • c r = c r := by rw [hn, inv_one, one_smul]
  have hm : (b s, c s) ∈ {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W p.1} := by
    show ‖c s‖⁻¹ • c s ∈ W (b s)
    rw [e s]
    exact hs
  have h := ((hg.contDiffAt (hW.mem_nhds hm)).differentiableAt (by simp)).comp s (hb.prodMk hc)
  have e' : (fun r => g (b r) (c r)) =
      (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2)) ∘ fun r => (b r, c r) :=
    funext fun r => congrArg (g (b r)) (e r).symm
  rw [e']
  exact h

/-- The inverse of quaternions is smooth. -/
private theorem contDiffAt_quaternion_inv {q : ℍ[ℝ]} (hq : q ≠ 0) :
    ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) (fun p : ℍ[ℝ] => p⁻¹) q := by
  have h := contDiffAt_ringInverse ℝ (n := ((⊤ : ENat) : WithTop ENat)) (Units.mk0 q hq)
  rw [Ring.inverse_eq_inv'] at h
  exact h

/-- Connections in one orbit have the same orbit. -/
private theorem cobordismGaugeOrbit_eq_of_mem {W : ℝ → Set ℍ[ℝ]}
    (hW : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W p.1}) (hn : ∀ t, ∀ x ∈ W t, ‖x‖ = 1)
    {A C : PairPath} (hA : A ∈ cobordismGaugeOrbit W C) :
    cobordismGaugeOrbit W A = cobordismGaugeOrbit W C := by
  obtain ⟨g, hg, hg1, hgA⟩ := hA
  have h0 : ∀ t, ∀ x ∈ W t, g t x ≠ 0 := fun t x hx =>
    norm_ne_zero_iff.1 (by rw [hg1 t x hx]; exact one_ne_zero)
  have key : ∀ u k : ℝ → ℍ[ℝ] → ℍ[ℝ], ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat)
      (fun p : ℝ × ℍ[ℝ] => u p.1 (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1} →
      (∀ t x, g t x ≠ 0 → k t x = g t x * u t x) → ∀ t, ∀ x ∈ W t,
      (u t x)⁻¹ * (A t).1 x * u t x + (u t x)⁻¹ * deriv (fun s => u s x) t =
        (k t x)⁻¹ * (C t).1 x * k t x + (k t x)⁻¹ * deriv (fun s => k s x) t ∧
      ∀ a : Fin 3, gaugeTransform (u t) (A t).2 a x = gaugeTransform (k t) (C t).2 a x := by
    intro u k hu hk t x hx
    have hx1 := hn t x hx
    refine ⟨?_, fun a => ?_⟩
    · rw [(hgA t x hx).1]
      exact gauge_mul_curve (g := fun s => g s x) (u := fun s => u s x) (k := fun s => k s x)
        (s := t)
        (differentiableAt_curve hW hg (b := id) (c := fun _ => x) differentiableAt_id
          (differentiableAt_const x) (fun _ => hx1) hx)
        (differentiableAt_curve hW hu (b := id) (c := fun _ => x) differentiableAt_id
          (differentiableAt_const x) (fun _ => hx1) hx)
        (h0 t x hx) (fun r => hk r x) ((C t).1 x)
    · obtain ⟨c, hc0, hcd, hcn, hcf⟩ := exists_gauge_curve a hx1
      have hcx : c 0 ∈ W t := by
        rw [hc0]
        exact hx
      have h := gauge_mul_curve (g := fun s => g t (c s)) (u := fun s => u t (c s))
        (k := fun s => k t (c s)) (s := 0)
        (differentiableAt_curve hW hg (b := fun _ => t) (differentiableAt_const t) hcd hcn hcx)
        (differentiableAt_curve hW hu (b := fun _ => t) (differentiableAt_const t) hcd hcn hcx)
        (h0 t (c 0) hcx) (fun r => hk t (c r)) ((C t).2 a x)
      simp only [hc0] at h
      rw [hcf (u t), hcf (k t), (hgA t x hx).2 a, hcf (g t)]
      exact h
  refine Set.ext fun D => ⟨?_, ?_⟩
  · rintro ⟨u, hu, hu1, huD⟩
    refine ⟨fun t x => g t x * u t x, hg.mul hu, fun t x hx => ?_, fun t x hx => ?_⟩
    · show ‖g t x * u t x‖ = 1
      rw [norm_mul, hg1 t x hx, hu1 t x hx, one_mul]
    · have h := key u (fun t x => g t x * u t x) hu (fun _ _ _ => rfl) t x hx
      exact ⟨(huD t x hx).1.trans h.1, fun a => ((huD t x hx).2 a).trans (h.2 a)⟩
  · rintro ⟨k, hk, hk1, hkD⟩
    have hi : ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat)
        (fun p : ℝ × ℍ[ℝ] => (g p.1 (‖p.2‖⁻¹ • p.2))⁻¹) {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1} :=
      fun p hp => (contDiffAt_quaternion_inv
        (h0 p.1 (‖p.2‖⁻¹ • p.2) hp)).comp_contDiffWithinAt p (hg p hp)
    refine ⟨fun t x => (g t x)⁻¹ * k t x, hi.mul hk, fun t x hx => ?_, fun t x hx => ?_⟩
    · show ‖(g t x)⁻¹ * k t x‖ = 1
      rw [norm_mul, norm_inv, hg1 t x hx, hk1 t x hx, inv_one, one_mul]
    · have h := key (fun t x => (g t x)⁻¹ * k t x) k (hi.mul hk)
        (fun t x h => (mul_inv_cancel_left₀ h _).symm) t x hx
      exact ⟨(hkD t x hx).1.trans h.1.symm, fun a => ((hkD t x hx).2 a).trans (h.2 a).symm⟩

/-- The cone over the complement of a closed set in the cylinder is open. -/
private theorem isOpen_cone {S : Set (ℝ × ℍ[ℝ])} (hS : IsClosed S) :
    IsOpen {p : ℝ × ℍ[ℝ] | ‖‖p.2‖⁻¹ • p.2‖ = 1 ∧ (p.1, ‖p.2‖⁻¹ • p.2) ∉ S} := by
  have ho : IsOpen {p : ℝ × ℍ[ℝ] | p.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hc : ContinuousOn (fun p : ℝ × ℍ[ℝ] => (p.1, ‖p.2‖⁻¹ • p.2)) {p | p.2 ≠ 0} :=
    continuousOn_fst.prodMk
      ((continuousOn_snd.norm.inv₀ fun p hp => norm_ne_zero_iff.2 hp).smul continuousOn_snd)
  have e : {p : ℝ × ℍ[ℝ] | ‖‖p.2‖⁻¹ • p.2‖ = 1 ∧ (p.1, ‖p.2‖⁻¹ • p.2) ∉ S} =
      {p | p.2 ≠ 0} ∩ (fun p : ℝ × ℍ[ℝ] => (p.1, ‖p.2‖⁻¹ • p.2)) ⁻¹' Sᶜ := by
    refine Set.ext fun p => ⟨fun h => ⟨fun h0 => ?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    · have h2 : p.2 = 0 := h0
      have h1 : ‖‖p.2‖⁻¹ • p.2‖ = 1 := h.1
      rw [h2, smul_zero, norm_zero] at h1
      exact zero_ne_one h1
    · have h0 : p.2 ≠ 0 := h.1
      show ‖‖p.2‖⁻¹ • p.2‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  rw [e]
  exact hc.isOpen_inter_preimage ho hS.isOpen_compl

variable {n n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ β₁ β₀ β₁' β₀' : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {K : Finset (Fin n)} {hK : K.Nonempty}
  {S : (Fin n → ℝ) → Set (ℝ × ℍ[ℝ])} {W : (Fin n → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin n → ℝ) → Gram4}
  {P : (Fin n → ℝ) → ℝ → Form → Form} {A₀ : (Fin n → ℝ) → PairPath} {τ : Fin n → ℝ}
  {P' : ℝ → Form → Form} {A B : PairPath} {O O' : Set PairPath}

/-- **The ends of the cobordism at a parameter**, with the connections between limits. -/
theorem hasEnds_reference (h : IsSingularCobordism (W τ) (G τ) P' (A₀ τ) (S τ) (lower K hK τ)
      (upper K hK τ) a₁ a₀) :
    HasEnds (W τ) (G τ) a₁ a₀ (TranslationFamily.reference K hK A₀ τ M₁ M₀) := by
  obtain ⟨Ω, f₁, f₀, ⟨hlt, hW⟩, -, -, h⟩ := h
  have hl := neg_abs_le (lower K hK τ)
  have hu := le_abs_self (upper K hK τ)
  refine ⟨|lower K hK τ| + |upper K hK τ| + 1, fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : t ≤ lower K hK τ - 1 := by linarith [abs_nonneg (upper K hK τ)]
    have h2 := (h t).1 (h1.trans (sub_le_self _ zero_le_one))
    refine ⟨hW ▸ h2.sliceComplement_eq, fun x hx => ⟨(h2.2.2 x hx).1.1, fun β₁ β₀ => ?_⟩⟩
    simp only [TranslationFamily.reference,
      Real.smoothTransition.one_of_one_le (show 1 ≤ lower K hK τ - t by linarith),
      Real.smoothTransition.zero_of_nonpos (show t - upper K hK τ ≤ 0 by linarith)]
    simp [(h2.2.2 x hx).1.2]
  · have h1 : upper K hK τ + 1 ≤ t := by linarith [abs_nonneg (lower K hK τ)]
    have h2 := (h t).2.1 ((le_add_of_nonneg_right zero_le_one).trans h1)
    refine ⟨hW ▸ h2.sliceComplement_eq, fun x hx => ⟨(h2.2.2 x hx).1.1, fun β₁ β₀ => ?_⟩⟩
    simp only [TranslationFamily.reference,
      Real.smoothTransition.one_of_one_le (show 1 ≤ t - upper K hK τ by linarith),
      Real.smoothTransition.zero_of_nonpos (show lower K hK τ - t ≤ 0 by linarith)]
    simp [(h2.2.2 x hx).1.2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {F : QuaternionBundle T} {R : Gram4}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {j : X → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **Points of the moduli space over a family and orbits.**  Two points at one parameter are equal
when two of their connections have the same orbit. -/
theorem familyClass_eq_iff (hD : IsStructureOf D (S τ) (G τ))
    (hj : ∀ y : Cover I X, D.IsCoverAt I (j ∘ proj) y) (hjs : Function.Surjective j)
    (h : IsCobordism (W τ) (G τ) (A₀ τ) R F (cylinderPoint ∘ j))
    (hS : IsSingularCobordism (W τ) (G τ) P' (A₀ τ) (S τ) (lower K hK τ) (upper K hK τ) a₁ a₀)
    (hR : ∀ β₁ ∈ configurationSpace Γ₁.complement a₁.metric M₁,
      ∀ β₀ ∈ configurationSpace Γ₀.complement a₀.metric M₀, IsOrbifoldForm (S τ) (W τ) (G τ) (A₀ τ)
        (TranslationFamily.reference K hK A₀ τ M₁ M₀ β₁ β₀ - A₀ τ))
    {hτ : τ ∈ parameterSpace K}
    (hO : (⟨τ, hτ⟩, O) ∈ moduliSpace K hK W G P A₀ a₁ a₀ β₁ β₀)
    (hO' : (⟨τ, hτ⟩, O') ∈ moduliSpace K hK W G P A₀ a₁ a₀ β₁' β₀') (hA : A ∈ O) (hB : B ∈ O') :
    O = O' ↔ cobordismGaugeOrbit (W τ) A = cobordismGaugeOrbit (W τ) B := by
  obtain ⟨-, _, -, _, -, C, -, e⟩ := hO
  obtain ⟨-, _, -, _, -, C', -, e'⟩ := hO'
  have hn : ∀ t, ∀ x ∈ W τ t, ‖x‖ = 1 := by
    intro t x hx
    obtain ⟨_, _, _, ⟨-, hW⟩, -⟩ := hS
    rw [hW] at hx
    exact hx.1
  have hopen : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W τ p.1} := by
    obtain ⟨Ω, _, _, ⟨-, hW⟩, ⟨hs, hΩ, -⟩, -⟩ := hS
    have h1 : IsClosed (S τ) := by
      refine isClosed_of_closure_subset fun p hp => ?_
      have hc : IsClosed {q : ℝ × ℍ[ℝ] | ‖q.2‖ = 1} :=
        isClosed_eq continuous_snd.norm continuous_const
      have hp1 : ‖p.2‖ = 1 := closure_minimal (fun q hq => hs.1 q hq) hc hp
      obtain ⟨U, ζ, hpU, hU, hζ, hz⟩ := hs.2 p.1 p.2 hp1
      have e1 : ∀ q : ℝ × ℍ[ℝ], ‖q.2‖ = 1 → ‖q.2‖⁻¹ • q.2 = q.2 := fun q hq => by
        rw [hq, inv_one, one_smul]
      have hd : ∀ q ∈ U, ‖q.2‖ = 1 →
          q ∈ {p : ℝ × ℍ[ℝ] | p.2 ≠ 0 ∧ (p.1, ‖p.2‖⁻¹ • p.2) ∈ U} := by
        intro q hq hq1
        refine ⟨norm_ne_zero_iff.1 (by rw [hq1]; exact one_ne_zero), ?_⟩
        show (q.1, ‖q.2‖⁻¹ • q.2) ∈ U
        rw [e1 q hq1]
        exact hq
      have hw : ContinuousWithinAt (fun q : ℝ × ℍ[ℝ] => ζ q.1 (‖q.2‖⁻¹ • q.2)) (U ∩ S τ) p :=
        (hζ.continuousOn p (hd p hpU hp1)).mono fun q hq => hd q hq.1 (hs.1 q hq.2)
      have hm : Set.MapsTo (fun q : ℝ × ℍ[ℝ] => ζ q.1 (‖q.2‖⁻¹ • q.2)) (U ∩ S τ) {0} := by
        intro q hq
        show ζ q.1 (‖q.2‖⁻¹ • q.2) = 0
        rw [e1 q (hs.1 q hq.2)]
        exact (hz.1 q.1 q.2 (hs.1 q hq.2) hq.1).2 hq.2
      have h0 := hw.mem_closure (hU.inter_closure ⟨hpU, hp⟩) hm
      rw [closure_singleton] at h0
      have h0' : ζ p.1 (‖p.2‖⁻¹ • p.2) = 0 := h0
      rw [e1 p hp1] at h0'
      exact (hz.1 p.1 p.2 hp1 hpU).1 h0'
    have h2 : IsClosed Ω := hΩ.1
    have h3 : {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ sliceComplement (S τ) Ω p.1} =
        {p | ‖‖p.2‖⁻¹ • p.2‖ = 1 ∧ (p.1, ‖p.2‖⁻¹ • p.2) ∉ S τ ∪ Ω} := by
      ext p
      simp [sliceComplement, and_assoc]
    rw [hW, h3]
    exact isOpen_cone (h1.union h2)
  have key : ∀ {A C : PairPath}, A ∈ cobordismGaugeOrbit (W τ) C →
      cobordismGaugeOrbit (W τ) A = cobordismGaugeOrbit (W τ) C :=
    fun hA => cobordismGaugeOrbit_eq_of_mem hopen hn hA
  exact (Eq.congr e e').trans (Eq.congr (key (e.subset hA)) (key (e'.subset hB))).symm

end Supplements.InstantonFamilies
