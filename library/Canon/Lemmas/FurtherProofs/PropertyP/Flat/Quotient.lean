/-
Flat connections on the product of a torus and a vector space, twisted on the torus.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.UnitPair
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Frame
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Descend

/-!
# Flat connections on the product of an odd torus and a vector space

The quotient of a vector space by the translations by the multiples of two vectors is the product of
a torus and a vector space.  A flat connection on it whose twists along the torus anticommute is
gauge equivalent to the trivial one.

## Main definitions

* `FurtherProofs.PropertyP.IsOddMap I q p s g`: two translations of a vector space are carried to
  symmetries of the manifold whose twists anticommute.
* `FurtherProofs.PropertyP.IsOddQuotient I q p s g`: moreover the vector space covers the
  manifold.

## Main results

* `FurtherProofs.PropertyP.IsOddMap.exists_isFrameAlong`: flat connections have twisted parallel
  frames on the vector space, by `FurtherProofs.PropertyP.IsFrameAlong.eq_or_eq_neg` unique up to
  sign.
* `FurtherProofs.PropertyP.IsOddQuotient.isGaugeEquivalent_zero`: flat connections are trivial.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

/-- Anticommuting unit quaternions are square roots of minus one. -/
theorem isUnitPair_of_anticommute {c : Fin 2 → ℍ[ℝ]} (h1 : ∀ k, ‖c k‖ = 1)
    (h : c 0 * c 1 = -(c 1 * c 0)) : IsUnitPair c := by
  have h2 : ∀ {a b : ℍ[ℝ]}, ‖a‖ = 1 → ‖b‖ = 1 → a * b = -(b * a) → a * a = -1 :=
    fun {a b} ha hb hab => by
      have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by simp [hb])
      have h3 : a.re = 0 := by
        have h4 : (b⁻¹ * (a * b)).re = a.re := by
          rw [re_mul_comm]
          simp [hb0]
        rw [hab, mul_neg, ← mul_assoc, inv_mul_cancel₀ hb0, one_mul, Quaternion.re_neg] at h4
        linarith
      have h4 := Quaternion.self_mul_star a
      rw [Quaternion.star_eq_neg.2 h3, Quaternion.normSq_eq_norm_mul_self, ha, mul_neg] at h4
      rw [← neg_neg (a * a), h4]
      simp
  refine ⟨fun k => ?_, h⟩
  fin_cases k
  · exact h2 (h1 0) (h1 1) h
  · exact h2 (h1 1) (h1 0) ((neg_eq_iff_eq_neg.2 h).symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {G : Type*} [Group G] [MulAction G M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The smooth map `p` carries the translations of the vector space `P` by two vectors to symmetries
of the manifold whose twists anticommute. -/
structure IsOddMap (q : G → ℍ[ℝ]) (p : P → M) (s : Fin 2 → P) (g : Fin 2 → G) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, P) I ∞ p
  apply_add (k : Fin 2) (y : P) : p (y + s k) = g k • p y
  anticommute : q (g 0) * q (g 1) = -(q (g 1) * q (g 0))

/-- The vector space `P` covers the manifold, and the elements of the group lift to the translations
by the integral combinations of two vectors; the twists of the two vectors anticommute. -/
structure IsOddQuotient (q : G → ℍ[ℝ]) (p : P → M) (s : Fin 2 → P) (g : Fin 2 → G) : Prop
    extends IsOddMap I q p s g where
  bijective_mfderiv (y : P) : Function.Bijective (mfderiv 𝓘(ℝ, P) I p y)
  surjective : Function.Surjective p
  exists_eq (h : G) (y z : P) : p z = h • p y → ∃ n : Fin 2 → ℤ, z = y + ∑ k, n k • s k

variable {I} {q : G → ℍ[ℝ]} {p : P → M} {s : Fin 2 → P} {g : Fin 2 → G}

variable {ι : Type*} {e : ι → (x : M) → TangentSpace I x}

/-- **Functions twisted along the two vectors** are twisted functions on the manifold. -/
theorem IsOddMap.mul_eq_of_apply_add (h : IsOddMap I q p s g) (ht : IsTwist e q) {u : P → ℍ[ℝ]}
    (hu : ∀ k y, u (y + s k) * q (g k) = q (g k) * u y) {f : G} {y z : P} (hyz : p z = f • p y)
    (hn : ∃ n : Fin 2 → ℤ, z = y + ∑ k, n k • s k) : u z * q f = q f * u y := by
  have h1 := ht.apply_one
  let Λ : AddSubgroup P :=
    { carrier := {v | ∃ f : G, ∀ y, p (y + v) = f • p y ∧ u (y + v) * q f = q f * u y}
      zero_mem' := ⟨1, fun y => by
        rw [add_zero, one_smul]
        rcases h1 with h2 | h2 <;> simp [h2]⟩
      add_mem' := by
        rintro v w ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨b * a, fun y => ⟨by rw [← add_assoc, (hb _).1, (ha _).1, mul_smul], ?_⟩⟩
        have h2 : u (y + (v + w)) * (q b * q a) = q b * q a * u y := by
          rw [← add_assoc, ← mul_assoc, (hb _).2, mul_assoc, (ha _).2, mul_assoc]
        rcases ht.mul b a with h3 | h3 <;> rw [h3]
        · exact h2
        · rw [mul_neg, neg_mul, h2]
      neg_mem' := by
        rintro v ⟨a, ha⟩
        refine ⟨a⁻¹, fun y => ?_⟩
        have h2 := ha (y + -v)
        rw [neg_add_cancel_right] at h2
        refine ⟨by rw [h2.1, inv_smul_smul], ?_⟩
        have h3 : q a ≠ 0 := norm_ne_zero_iff.1 (by simp [ht.norm_eq_one])
        have h4 : q a⁻¹ = (q a)⁻¹ ∨ q a⁻¹ = -(q a)⁻¹ := by
          have h5 : q a * q a⁻¹ = 1 ∨ q a * q a⁻¹ = -1 := by
            rcases ht.mul a a⁻¹ with h6 | h6 <;> rw [mul_inv_cancel] at h6 <;>
              rcases h1 with h7 | h7 <;> rw [h7] at h6
            · exact Or.inl h6.symm
            · exact Or.inr h6.symm
            · exact Or.inr (neg_eq_iff_eq_neg.1 h6.symm)
            · exact Or.inl (neg_injective h6.symm)
          rcases h5 with h6 | h6
          · exact Or.inl (eq_inv_of_mul_eq_one_right h6)
          · refine Or.inr (mul_left_cancel₀ h3 ?_)
            rw [h6, mul_neg, mul_inv_cancel₀ h3]
        have h5 : u (y + -v) * (q a)⁻¹ = (q a)⁻¹ * u y := by
          rw [eq_inv_mul_iff_mul_eq₀ h3, ← mul_assoc, ← h2.2, mul_assoc, mul_inv_cancel₀ h3,
            mul_one]
        rcases h4 with h6 | h6 <;> rw [h6]
        · exact h5
        · rw [mul_neg, neg_mul, h5] }
  obtain ⟨n, rfl⟩ := hn
  obtain ⟨a, ha⟩ : ∑ k, n k • s k ∈ Λ := Λ.sum_mem fun k _ =>
    Λ.zsmul_mem ⟨g k, fun y => ⟨h.apply_add k y, hu k y⟩⟩ (n k)
  have h2 : a = f := by
    have h3 := (ha y).1
    rw [hyz] at h3
    have h4 : (a⁻¹ * f) • p y = p y := by rw [mul_smul, h3, inv_smul_smul]
    exact inv_mul_eq_one.1 (ht.eq_one_of_smul_eq _ _ h4)
  exact h2 ▸ (ha y).2

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [Fintype ι]
  [FiniteDimensional ℝ P] {he : IsLocalFrameOn I E ∞ e univ} {A : ι → M → ℍ[ℝ]}

/-- A flat connection has a parallel frame on the vector space which is twisted on the manifold. -/
theorem IsOddMap.exists_isFrameAlong (h : IsOddMap I q p s g) (ht : IsTwist e q)
    (hA : IsConnection I q A) (hF : ∀ i j x, curvature he A i j x = 0) : ∃ u : P → ℍ[ℝ],
      IsFrameAlong (.id ℝ P) (formPullback he p A) univ u ∧
        ∀ k y, u (y + s k) * q (g k) = q (g k) * u y := by
  have hp := contMDiffOn_univ.2 h.contMDiff
  have hα : IsConnectionOn (formPullback he p A) univ :=
    ⟨contDiffOn_formPullback isOpen_univ hp fun i => (hA i).1,
      fun x v _ => re_formPullback (fun i => (hA i).2.1) v⟩
  have hflat : ∀ x ∈ univ, ∀ v w : P, formCurvature (formPullback he p A) x
      (ContinuousLinearMap.id ℝ P v) (ContinuousLinearMap.id ℝ P w) = 0 := fun x hx v w => by
    simp [curvature_formPullback isOpen_univ hp (fun i => (hA i).1) hx, hF]
  obtain ⟨f, hf, -⟩ := FurtherProofs.PropertyP.exists_isFrameAlong hα isOpen_univ hflat
    (σ := id) (h := fun _ => 1) (fun x s => rfl) contDiff_id (fun _ _ _ _ => mem_univ _)
    contDiffOn_const fun _ _ => norm_one
  have hq0 : ∀ a, q a ≠ 0 := fun a => norm_ne_zero_iff.1 (by simp [ht.norm_eq_one])
  have hc : ∀ k, ∃ c : ℍ[ℝ], ‖c‖ = 1 ∧ ∀ y, f (y + s k) = q (g k) * f y * c := fun k => by
    have hadd : ∀ y v, formPullback he p A (y + s k) v =
        q (g k) * formPullback he p A y v * (q (g k))⁻¹ := fun y v => by
      have h1 := formPullback_comp (he := he) (A := A) (p := p) (φ := fun z => z + s k) (y := y)
        ((h.contMDiff _).mdifferentiableAt (by simp)) (differentiableAt_id.add_const _)
      have h2 : p ∘ (fun z => z + s k) = fun z => g k • p z := funext (h.apply_add k)
      rw [h2, fderiv_add_const, fderiv_fun_id] at h1
      rw [← formPullback_smul ht hA ((h.contMDiff y).mdifferentiableAt (by simp)) (g k) v, h1]
      rfl
    have hfk : IsFrameAlong (.id ℝ P) (formPullback he p A) univ
        fun y => (q (g k))⁻¹ * f (y + s k) := by
      have h1 : ContDiff ℝ ∞ f := contDiffOn_univ.1 hf.contDiffOn
      refine ⟨(contDiff_const.mul (h1.comp (contDiff_id.add contDiff_const))).contDiffOn,
        fun x _ => by simp [hf.norm_eq_one, ht.norm_eq_one], fun x v _ => ?_⟩
      have h2 : HasFDerivAt (fun y => f (y + s k)) (fderiv ℝ f (x + s k)) x :=
        (h1.differentiable (by simp) _).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (s k))
      rw [(h2.const_mul _).fderiv, smul_apply, smul_eq_mul, hf.fderiv_eq _ _ (mem_univ _)]
      have h3 := hadd x v
      rw [ContinuousLinearMap.id_apply, h3]
      simp [mul_assoc, hq0]
    refine ⟨star (f 0) * ((q (g k))⁻¹ * f (0 + s k)), ?_, fun y => ?_⟩
    · simp [hf.norm_eq_one, ht.norm_eq_one]
    · have h1 := hf.eq_mul_of_isPreconnected hα isOpen_univ hfk isOpen_univ isPreconnected_univ
        (x := 0) (s₀ := 0) (s := y) (fun _ _ => mem_univ _) (mem_univ _) (mem_univ _)
      simp only [ContinuousLinearMap.id_apply, zero_add, add_zero] at h1 ⊢
      rw [mul_assoc, ← h1, mul_inv_cancel_left₀ (hq0 _)]
  choose c hc1 hc using hc
  have hf0 : f 0 ≠ 0 := norm_ne_zero_iff.1 (by simp [hf.norm_eq_one])
  have hcc : c 0 * c 1 = -(c 1 * c 0) := by
    have h1 := hc 0 (0 + s 1)
    have h2 := hc 1 (0 + s 0)
    rw [hc 1] at h1
    rw [add_right_comm, h1, hc 0] at h2
    have h3 : q (g 0) * q (g 1) * f 0 * (c 1 * c 0) = q (g 1) * q (g 0) * f 0 * (c 0 * c 1) := by
      simpa only [mul_assoc] using h2
    have h4 : q (g 1) * q (g 0) * f 0 ≠ 0 := mul_ne_zero (mul_ne_zero (hq0 _) (hq0 _)) hf0
    rw [h.anticommute, neg_mul, neg_mul, ← mul_neg] at h3
    exact (mul_left_cancel₀ h4 h3).symm
  obtain ⟨w, hw, hwc⟩ := (isUnitPair_of_anticommute hc1 hcc).exists_conj_eq
    (isUnitPair_of_anticommute (c := fun k => (q (g k))⁻¹) (by simp [ht.norm_eq_one]) (by
      rw [← mul_inv_rev, ← mul_inv_rev, h.anticommute, inv_neg, neg_neg]))
  have hf1 : ContDiff ℝ ∞ f := contDiffOn_univ.1 hf.contDiffOn
  refine ⟨fun y => f y * w, ⟨(hf1.mul contDiff_const).contDiffOn,
    fun x _ => by simp [hf.norm_eq_one, hw], fun x v _ => ?_⟩, fun k y => ?_⟩
  · rw [fderiv_mul_const' (hf1.differentiable (by simp) x)]
    simpa [mul_assoc] using congrArg (· * w) (hf.fderiv_eq x v (mem_univ _))
  · dsimp only
    rw [hc, mul_assoc (q (g k) * f y), hwc, mul_assoc, mul_assoc w, inv_mul_cancel₀ (hq0 _),
      mul_one, mul_assoc]

omit [BoundarylessManifold I M] [FiniteDimensional ℝ P] in
/-- A parallel frame carries the connection to the trivial one. -/
theorem gaugeTransform_eq_zero_of_isFrameAlong {u : P → ℍ[ℝ]} {v : M → ℍ[ℝ]} {y : P}
    (hu : IsFrameAlong (.id ℝ P) (formPullback he p A) univ u)
    (hp : MDifferentiableAt 𝓘(ℝ, P) I p y) (hp' : Function.Surjective (mfderiv 𝓘(ℝ, P) I p y))
    (hv : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) v (p y)) (hvu : v ∘ p =ᶠ[𝓝 y] u) (i : ι) :
    gaugeTransform e v A i (p y) = 0 := by
  obtain ⟨w, hw⟩ : ∃ w : P, mfderiv 𝓘(ℝ, P) I p y w = e i (p y) := hp' _
  have h1 : frameDeriv e i v (p y) = -(A i (p y) * u y) := by
    have h2 : fderiv ℝ u y w = -(formPullback he p A y w * u y) := hu.fderiv_eq y w (mem_univ y)
    have h3 : formPullback he p A y w = A i (p y) :=
      (congrArg (fun z => Manifold.ofFrame he A (p y) ![z]) hw).trans
        (Manifold.ofFrame_apply_frame he A i (p y))
    have h4 := mfderiv_comp y hv hp
    rw [hvu.mfderiv_eq, mfderiv_eq_fderiv] at h4
    rw [← h3, ← h2]
    exact (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) v (p y)) hw.symm).trans (DFunLike.congr_fun h4 w).symm
  have h2 : v (p y) = u y := hvu.eq_of_nhds
  rw [gaugeTransform, h1, h2, mul_neg, mul_assoc, add_neg_cancel]

omit [FiniteDimensional ℝ P] in
/-- **Twisted parallel frames** are unique up to sign. -/
theorem IsFrameAlong.eq_or_eq_neg {α : P → P →L[ℝ] ℍ[ℝ]} (hα : IsConnectionOn α univ)
    {u v : P → ℍ[ℝ]} (hu : IsFrameAlong (.id ℝ P) α univ u) (hv : IsFrameAlong (.id ℝ P) α univ v)
    {c : Fin 2 → ℍ[ℝ]} (hc : IsUnitPair c) (hus : ∀ k y, u (y + s k) * c k = c k * u y)
    (hvs : ∀ k y, v (y + s k) * c k = c k * v y) : v = u ∨ v = -u := by
  set d := star (u 0) * v 0 with hd
  have h1 : ∀ y, v y = u y * d := fun y => by
    have h2 := hu.eq_mul_of_isPreconnected hα isOpen_univ hv isOpen_univ isPreconnected_univ
      (x := 0) (s₀ := 0) (s := y) (fun _ _ => mem_univ _) (mem_univ _) (mem_univ _)
    simpa only [ContinuousLinearMap.id_apply, zero_add, add_zero] using h2
  have h2 : ∀ y, u y ≠ 0 := fun y => norm_ne_zero_iff.1 (by simp [hu.norm_eq_one])
  have h3 : ‖d‖ = 1 := by simp [hd, hu.norm_eq_one, hv.norm_eq_one]
  refine (hc.eq_one_or_of_commute h3 fun k => mul_left_cancel₀ (h2 (0 + s k)) ?_).imp
    (fun h => funext fun y => by rw [h1, h, mul_one]) fun h => funext fun y => by
      rw [h1, h, mul_neg, mul_one, Pi.neg_apply]
  rw [← mul_assoc, ← h1, hvs, h1, ← mul_assoc, ← hus, mul_assoc]

/-- **Flat connections are gauge equivalent to the trivial one.** -/
theorem IsOddQuotient.isGaugeEquivalent_zero (h : IsOddQuotient I q p s g) (ht : IsTwist e q)
    (hA : IsConnection I q A) (hF : ∀ i j x, curvature he A i j x = 0) :
    IsGaugeEquivalent e q A 0 := by
  obtain ⟨u, hu, hus⟩ := h.exists_isFrameAlong ht hA hF
  have hu1 : ContDiff ℝ ∞ u := contDiffOn_univ.1 hu.contDiffOn
  have hq0 : ∀ a, q a ≠ 0 := fun a => norm_ne_zero_iff.1 (by simp [ht.norm_eq_one])
  have hl : ∀ y ∈ univ, IsLocalDiffeomorphAt 𝓘(ℝ, P) I ∞ p y := fun y _ =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun z => h.contMDiff z) (h.bijective_mfderiv y)
  obtain ⟨v, hv, -, hvs⟩ := exists_descend (K := 𝓘(ℝ, ℍ[ℝ])) isOpen_univ hl
    hu1.contMDiff.contMDiffOn (fun y _ z _ hyz => by
      have h0 := hyz.symm.trans (one_smul G _).symm
      have h1 := h.mul_eq_of_apply_add ht hus (f := 1) h0 (h.exists_eq 1 y z h0)
      rcases ht.apply_one with h2 | h2 <;> rw [h2] at h1 <;> simpa using h1.symm) fun _ => 1
  have hv' : ∀ y, v (p y) = u y := fun y => hv y (mem_univ y)
  have hvc : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v := fun x => by
    obtain ⟨y, rfl⟩ := h.surjective x
    exact hvs y (mem_univ y)
  have hvg : v ∈ gaugeGroup I q := by
    refine ⟨hvc, fun x => ?_, fun a x => ?_⟩
    · obtain ⟨y, rfl⟩ := h.surjective x
      rw [hv', hu.norm_eq_one y (mem_univ y)]
    · obtain ⟨y, rfl⟩ := h.surjective x
      obtain ⟨z, hz⟩ := h.surjective (a • p y)
      rw [← hz, hv', hv']
      exact h.mul_eq_of_apply_add ht hus hz (h.exists_eq a y z hz)
  refine ⟨v, hvg, funext fun i => funext fun x => ?_⟩
  obtain ⟨y, rfl⟩ := h.surjective x
  exact gaugeTransform_eq_zero_of_isFrameAlong hu ((h.contMDiff y).mdifferentiableAt (by simp))
    (h.bijective_mfderiv y).2 ((hvc _).mdifferentiableAt (by simp))
    (Filter.Eventually.of_forall hv') i

end FurtherProofs.PropertyP
