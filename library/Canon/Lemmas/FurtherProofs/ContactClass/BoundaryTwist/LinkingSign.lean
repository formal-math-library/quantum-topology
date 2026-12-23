/-
The sign at which two circles cross on a surface of space, from their linking with a core.
-/
import Canon.Lemmas.Knot.CurveLoop
import Canon.Lemmas.Knot.LinkingJump
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Crossing signs and linking numbers

Two closed curves on the zero set of a function on space cross once.  On the side where the function
is not negative each of them is homotopic, off a closed curve `κ`, to a loop that winds along `κ` a
number of times.  The linking number of the first curve, pushed to one side or to the other, with
the second one changes by the sign of the crossing, so this sign is given by the windings and the
linking numbers with `κ`.

## Main definition

* `FurtherProofs.ContactClass.IsWound f κ c ℓ m`: the homotopies.

## Main results

* `FurtherProofs.ContactClass.exists_push`: curves are pushed to both sides.
* `FurtherProofs.ContactClass.sign_crossing_eq`: the sign of the crossing.
-/

open Set Filter Function Topology Knot
open scoped Real unitInterval ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {O : Set (EuclideanSpace ℝ (Fin 3))}
  {κ β γ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A closed curve on the zero set of a function is pushed to both sides of it. -/
theorem exists_push (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hβ : ContDiff ℝ ∞ β)
    (hp : Periodic β (2 * π)) (hβO : ∀ s, β s ∈ O) (h0 : ∀ s, f (β s) = 0)
    (h1 : ∀ s, fderiv ℝ f (β s) ≠ 0) :
    ∃ ν : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ ν ∧ Periodic ν (2 * π) ∧
      (∀ s, 0 < fderiv ℝ f (β s) (ν s)) ∧
      ∃ ε > (0 : ℝ), ∀ u ∈ Ioc 0 ε, ∀ s, 0 < f (β s + u • ν s) ∧ f (β s + -u • ν s) < 0 := by
  set ν : ℝ → EuclideanSpace ℝ (Fin 3) := fun s =>
    (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f (β s)) with hν
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) O := hf.fderiv_of_isOpen hO (by simp)
  have hνs : ContDiff ℝ ∞ ν :=
    (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.contDiff.comp
      (hdf.comp_contDiff hβ hβO)
  have hνp : Periodic ν (2 * π) := fun s => by simp only [hν, hp s]
  have hpos : ∀ s, 0 < fderiv ℝ f (β s) (ν s) := fun s => by
    have h : fderiv ℝ f (β s) (ν s) = inner ℝ (ν s) (ν s) := by
      rw [hν, InnerProductSpace.toDual_symm_apply]
    rw [h, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 fun h2 => h1 s
      ((InnerProductSpace.toDual ℝ _).symm.map_eq_zero_iff.1 h2)) 2
  refine ⟨ν, hνs, hνp, hpos, ?_⟩
  -- the function grows along the field near the curve
  set G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => β p.2 + p.1 • ν p.2 with hG
  have hGc : Continuous G := by
    have := hβ.continuous
    have := hνs.continuous
    fun_prop
  have hopen : IsOpen {p : ℝ × ℝ | G p ∈ O ∧ 0 < fderiv ℝ f (G p) (ν p.2)} := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ f (G p) (ν p.2)) (G ⁻¹' O) :=
      (hdf.continuousOn.comp hGc.continuousOn fun p hp => hp).clm_apply
        (hνs.continuous.comp continuous_snd).continuousOn
    exact hc.isOpen_inter_preimage (hO.preimage hGc) isOpen_Ioi
  obtain ⟨u, v, hu, hv, hu0, hIv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)) hopen (by
      rintro ⟨a, s⟩ ⟨ha, -⟩
      obtain rfl : a = 0 := ha
      simpa [hG] using ⟨hβO s, hpos s⟩)
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu 0 (hu0 rfl)
  have hmem : ∀ a ∈ Icc (-(ε / 2)) (ε / 2), ∀ s,
      G (a, s) ∈ O ∧ 0 < fderiv ℝ f (G (a, s)) (ν s) := by
    intro a ha s
    have ht := toIcoMod_mem_Ico Real.two_pi_pos 0 s
    have hs : s = toIcoMod Real.two_pi_pos 0 s + toIcoDiv Real.two_pi_pos 0 s * (2 * π) := by
      rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
    have e1 : ν s = ν (toIcoMod Real.two_pi_pos 0 s) := by
      conv_lhs => rw [hs]
      exact hνp.int_mul _ _
    have e2 : G (a, s) = G (a, toIcoMod Real.two_pi_pos 0 s) := by
      have e3 : β s = β (toIcoMod Real.two_pi_pos 0 s) := by
        conv_lhs => rw [hs]
        exact hp.int_mul _ _
      simp only [hG, e1, e3]
    rw [e1, e2]
    refine huv ⟨hεu ?_, hIv ⟨ht.1, ?_⟩⟩
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact (abs_le.2 ha).trans_lt (half_lt_self hε)
    · linarith [ht.2]
  have hder : ∀ s, ∀ a ∈ Icc (-(ε / 2)) (ε / 2),
      HasDerivAt (fun a => f (G (a, s))) (fderiv ℝ f (G (a, s)) (ν s)) a := fun s a ha => by
    have h2 : HasDerivAt (fun a : ℝ => G (a, s)) (ν s) a := by
      simpa [hG] using ((hasDerivAt_id a).smul_const (ν s)).const_add (β s)
    exact (((hf.contDiffAt (hO.mem_nhds (hmem a ha s).1)).differentiableAt
      (by simp)).hasFDerivAt).comp_hasDerivAt a h2
  have hmono : ∀ s, StrictMonoOn (fun a => f (G (a, s))) (Icc (-(ε / 2)) (ε / 2)) := fun s =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun a ha => (hder s a ha).continuousAt.continuousWithinAt) fun a ha => by
        have ha' := interior_subset ha
        rw [(hder s a ha').deriv]
        exact (hmem a ha' s).2
  have hzero : ∀ s, f (G (0, s)) = 0 := fun s => by simpa [hG] using h0 s
  refine ⟨ε / 2, half_pos hε, fun a ha s => ⟨?_, ?_⟩⟩
  · exact (hzero s).symm.trans_lt (hmono s ⟨by linarith, by linarith⟩
      ⟨by linarith [ha.1], ha.2⟩ ha.1)
  · exact (hmono s ⟨by linarith [ha.2], by linarith [ha.1]⟩ ⟨by linarith, by linarith⟩
      (neg_lt_zero.2 ha.1)).trans_eq (hzero s)

/-- The closed curve `c` is homotopic off the curve `κ` to the loop `ℓ`, and `ℓ` to the curve that
runs `m` times along `κ`, both where the function `f` is not negative. -/
structure IsWound (f : EuclideanSpace ℝ (Fin 3) → ℝ) (κ c : ℝ → EuclideanSpace ℝ (Fin 3))
    (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))) (m : ℤ) : Prop where
  exists_off : ∃ H : C(I × Circle, EuclideanSpace ℝ (Fin 3)),
    (∀ s, H (0, Circle.exp s) = c s) ∧ (∀ z, H (1, z) = ℓ z) ∧
      ∀ p, 0 ≤ f (H p) ∧ H p ∉ range κ
  exists_along : ∃ H : C(I × Circle, EuclideanSpace ℝ (Fin 3)),
    (∀ z, H (0, z) = ℓ z) ∧ (∀ s, H (1, Circle.exp s) = κ (m * s)) ∧ ∀ p, 0 ≤ f (H p)

/-- The end of the first homotopy misses the curve. -/
theorem IsWound.notMem {c : ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))}
    {m : ℤ} (h : IsWound f κ c ℓ m) (z : Circle) : ℓ z ∉ range κ := by
  obtain ⟨H, -, h1, h2⟩ := h.exists_off
  exact h1 z ▸ (h2 _).2

/-- Linking with a curve on the other side is a multiple of the linking with `κ`. -/
theorem IsWound.linkingWith_eq {J c : ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))} {m : ℤ} (h : IsWound f κ c ℓ m)
    (hκ : ContDiff ℝ 1 κ) (hpκ : Periodic κ (2 * π)) (hJ : ContDiff ℝ 1 J)
    (hpJ : Periodic J (2 * π)) (hfJ : ∀ t, f (J t) < 0) (hfκ : ∀ t, 0 < f (κ t))
    (C : C(Circle, EuclideanSpace ℝ (Fin 3))) (hC : ∀ s, C (Circle.exp s) = c s)
    (hCJ : ∀ z, C z ∉ range J) (L : C(Circle, EuclideanSpace ℝ (Fin 3)))
    (hL : ∀ t, L (Circle.exp t) = J t) (hLκ : ∀ z, L z ∉ range κ) :
    linkingWith hJ hpJ C hCJ = m * linkingWith hκ hpκ L hLκ := by
  obtain ⟨H, h0, h1, h2⟩ := h.exists_off
  obtain ⟨H', h0', h1', h2'⟩ := h.exists_along
  have hoff : ∀ x, 0 ≤ f x → x ∉ range J := by
    rintro _ hx ⟨t, rfl⟩
    exact (hfJ t).not_ge hx
  set k := curveLoop κ hκ.continuous hpκ
  have hk : ∀ t, k (Circle.exp t) = κ t := curveLoop_exp κ hκ.continuous hpκ
  have hkJ : ∀ z, k z ∉ range J := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_eq z
    exact hk t ▸ hoff _ (hfκ t).le
  have hkm : ∀ z, k (z ^ m) ∉ range J := fun z => hkJ _
  have e1 := linkingWith_eq_of_homotopy hJ hpJ hCJ (fun z => h1 z ▸ hoff _ (h2 _).1) H
    (fun p => hoff _ (h2 p).1) (fun z => by
      obtain ⟨t, rfl⟩ := exists_exp_eq z
      rw [h0, hC]) h1
  have e2 := linkingWith_eq_of_homotopy hJ hpJ (ℓ' := k.comp (Circle.zpowMap m))
    (fun z => h1 z ▸ hoff _ (h2 _).1) hkm H' (fun p => hoff _ (h2' p)) h0' fun z => by
      obtain ⟨t, rfl⟩ := exists_exp_eq z
      have h3 : Circle.zpowMap m (Circle.exp t) = Circle.exp (m * t) := by
        rw [← zsmul_eq_mul, Circle.exp_zsmul]
        rfl
      rw [h1', ContinuousMap.comp_apply, h3, hk]
  have e3 : linkingWith hJ hpJ (k.comp (Circle.zpowMap m)) hkm = linkingWith hJ hpJ k hkJ * m :=
    (loopLinking_comp hJ hpJ ⟨fun z => ⟨k z, hkJ z⟩, k.continuous.subtype_mk _⟩
      (Circle.zpowMap m)).trans (congrArg _ (Circle.degree_zpow m))
  rw [e1, e2, e3, mul_comm, linkingWith_symm hJ hpJ hκ hpκ L k hkJ hLκ hL hk]

/-- On a plane spanned by two vectors the sign of the triple product with a third vector tells its
side. -/
theorem sign_tripleProduct_eq {a b v w : EuclideanSpace ℝ (Fin 3)}
    {df : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} (ha : df a = 0) (hb : df b = 0) (hv : 0 < df v)
    (hw : 0 < df w) :
    Real.sign (tripleProduct a b v) = Real.sign (tripleProduct a b w) := by
  have h : tripleProduct a b v • w =
      tripleProduct w b v • a + tripleProduct a w v • b + tripleProduct a b w • v := by
    ext i
    fin_cases i <;> simp [tripleProduct, Matrix.det_fin_three] <;> ring
  have h1 := congrArg df h
  simp only [map_add, map_smul, ha, hb, smul_eq_mul, mul_zero, zero_add] at h1
  have h2 : tripleProduct a b v = df v / df w * tripleProduct a b w := by
    field_simp
    linarith
  have h3 : 0 < df v / df w := div_pos hv hw
  rw [h2]
  rcases lt_trichotomy (tripleProduct a b w) 0 with h4 | h4 | h4
  · rw [Real.sign_of_neg h4, Real.sign_of_neg (mul_neg_of_pos_of_neg h3 h4)]
  · rw [h4, mul_zero]
  · rw [Real.sign_of_pos h4, Real.sign_of_pos (mul_pos h3 h4)]

/-- The linking of `κ` with the curve pushed to the negative side is that with the loop `ℓ`. -/
theorem IsWound.linkingWith_push {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : C(Circle, EuclideanSpace ℝ (Fin 3))} {m : ℤ} (h : IsWound f κ c ℓ m)
    (hκ : ContDiff ℝ 1 κ) (hpκ : Periodic κ (2 * π)) (hfκ : ∀ t, 0 < f (κ t))
    (P : C(I × Circle, EuclideanSpace ℝ (Fin 3))) (hP0 : ∀ s, P (0, Circle.exp s) = c s)
    (hP : ∀ p, f (P p) ≤ 0) (L : C(Circle, EuclideanSpace ℝ (Fin 3))) (hL : ∀ z, P (1, z) = L z)
    (hLκ : ∀ z, L z ∉ range κ) :
    linkingWith hκ hpκ L hLκ = linkingWith hκ hpκ ℓ h.notMem := by
  obtain ⟨H, h0, h1, h2⟩ := h.exists_off
  have hoff : ∀ p, P p ∉ range κ := by
    rintro p ⟨t, ht⟩
    exact ((hfκ t).trans_eq (congrArg f ht)).not_ge (hP p)
  have hPH : ∀ z, P (0, z) = H (0, z) := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_eq z
    rw [hP0, h0]
  rw [← linkingWith_eq_of_homotopy hκ hpκ (ℓ := P.comp ⟨fun z => (0, z), by fun_prop⟩)
    (fun z => hoff _) hLκ P hoff (fun z => rfl) hL]
  exact linkingWith_eq_of_homotopy hκ hpκ (fun z => hoff _) h.notMem H (fun p => (h2 p).2)
    (fun z => (hPH z).symm) h1

/-- **The sign of a crossing from linking numbers.**  Two closed curves on the zero set of a
function cross once.  On the side where the function is not negative they are homotopic, off the
curve `κ`, to loops that wind `m` and `n` times along `κ`. -/
theorem sign_crossing_eq (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hκ : ContDiff ℝ 1 κ)
    (hpκ : Periodic κ (2 * π)) (hfκ : ∀ t, 0 < f (κ t)) (hβ : ContDiff ℝ ∞ β)
    (hpβ : Periodic β (2 * π)) (hβO : ∀ s, β s ∈ O) (hβ0 : ∀ s, f (β s) = 0)
    (hβ1 : ∀ s, fderiv ℝ f (β s) ≠ 0) (hγ : ContDiff ℝ ∞ γ) (hpγ : Periodic γ (2 * π))
    (hγO : ∀ s, γ s ∈ O) (hγ0 : ∀ s, f (γ s) = 0) (hγ1 : ∀ s, fderiv ℝ f (γ s) ≠ 0)
    {s₀ t₀ : ℝ} (h0 : β s₀ = γ t₀)
    (honly : ∀ s t, β s = γ t →
      (∃ k : ℤ, s = s₀ + k * (2 * π)) ∧ ∃ k : ℤ, t = t₀ + k * (2 * π))
    {ℓβ ℓγ : C(Circle, EuclideanSpace ℝ (Fin 3))} {m n : ℤ} (hwβ : IsWound f κ β ℓβ m)
    (hwγ : IsWound f κ γ ℓγ n) {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < fderiv ℝ f (β s₀) v)
    (hD : tripleProduct (deriv β s₀) (deriv γ t₀) v ≠ 0) :
    ((m * linkingWith hκ hpκ ℓγ hwγ.notMem - n * linkingWith hκ hpκ ℓβ hwβ.notMem : ℤ) : ℝ) =
      Real.sign (tripleProduct (deriv β s₀) (deriv γ t₀) v) := by
  obtain ⟨ν, hν, hpν, hνf, ε, hε, hνε⟩ := exists_push hO hf hβ hpβ hβO hβ0 hβ1
  obtain ⟨μ, hμ, hpμ, -, η, hη, hμη⟩ := exists_push hO hf hγ hpγ hγO hγ0 hγ1
  have hcd : ∀ {c ν : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ c → ContDiff ℝ ∞ ν → ∀ u : ℝ,
      ContDiff ℝ 1 fun s => c s + u • ν s := fun hc hν u =>
    (hc.add (hν.const_smul u)).of_le (by simp)
  have hper : ∀ {c ν : ℝ → EuclideanSpace ℝ (Fin 3)}, Periodic c (2 * π) → Periodic ν (2 * π) →
      ∀ u : ℝ, Periodic (fun s => c s + u • ν s) (2 * π) := fun hc hν u s => by
    simp only [hc s, hν s]
  -- the loops and the homotopies of pushing
  set B := curveLoop β hβ.continuous hpβ
  set N := curveLoop ν hν.continuous hpν
  set C := curveLoop γ hγ.continuous hpγ
  set M := curveLoop μ hμ.continuous hpμ
  have hB : ∀ s, B (Circle.exp s) = β s := curveLoop_exp _ _ _
  have hN : ∀ s, N (Circle.exp s) = ν s := curveLoop_exp _ _ _
  have hC : ∀ s, C (Circle.exp s) = γ s := curveLoop_exp _ _ _
  have hM : ∀ s, M (Circle.exp s) = μ s := curveLoop_exp _ _ _
  have hside : ∀ {c ν : ℝ → EuclideanSpace ℝ (Fin 3)} {ε : ℝ}, 0 < ε → (∀ s, f (c s) = 0) →
      (∀ u ∈ Ioc 0 ε, ∀ s, 0 < f (c s + u • ν s) ∧ f (c s + -u • ν s) < 0) →
      ∀ (u : I) (s : ℝ), 0 ≤ f (c s + (u * ε : ℝ) • ν s) ∧ f (c s + (u * -ε : ℝ) • ν s) ≤ 0 := by
    intro c ν ε hε hc h u s
    rcases u.2.1.eq_or_lt with hu | hu
    · simp [← hu, hc s]
    · rw [mul_neg]
      exact (h (u * ε) ⟨mul_pos hu hε, mul_le_of_le_one_left hε.le u.2.2⟩ s).imp le_of_lt le_of_lt
  let P : ∀ (c ν : C(Circle, EuclideanSpace ℝ (Fin 3))) (ε : ℝ),
      C(I × Circle, EuclideanSpace ℝ (Fin 3)) := fun c ν ε =>
    ⟨fun p => c p.2 + (p.1 * ε : ℝ) • ν p.2, by fun_prop⟩
  have hBside := hside hε hβ0 hνε
  have hCside := hside hη hγ0 hμη
  have hεI : ε ∈ Ioc 0 ε := ⟨hε, le_rfl⟩
  have hηI : η ∈ Ioc 0 η := ⟨hη, le_rfl⟩
  -- the first curve on the negative side
  have e1 : linkingIntegral (fun s => β s + -ε • ν s) γ =
      n * linkingWith hκ hpκ ℓβ hwβ.notMem * (4 * π) := by
    have hCJ : ∀ z, C z ∉ range fun s => β s + -ε • ν s := by
      rintro z ⟨s, hs⟩
      obtain ⟨t, rfl⟩ := exists_exp_eq z
      rw [hC] at hs
      exact (hνε ε hεI s).2.ne ((congrArg f hs).trans (hγ0 t))
    rw [← linkingWith_mul_eq (hcd hβ hν (-ε)) (hper hpβ hpν (-ε)) (hγ.of_le (by simp)) C hCJ hC]
    have hLκ : ∀ z, P B N (-ε) (1, z) ∉ range κ := by
      rintro z ⟨s, hs⟩
      obtain ⟨t, rfl⟩ := exists_exp_eq z
      have h2 := (hBside 1 t).2
      rw [← hB, ← hN] at h2
      exact ((hfκ s).trans_eq (congrArg f hs)).not_ge h2
    rw [hwγ.linkingWith_eq hκ hpκ (hcd hβ hν (-ε)) (hper hpβ hpν (-ε))
      (fun t => (hνε ε hεI t).2) hfκ C hC hCJ
      ((P B N (-ε)).comp ⟨fun z => (1, z), by fun_prop⟩) (fun t => by simp [P, hB, hN]) hLκ,
      hwβ.linkingWith_push hκ hpκ hfκ (P B N (-ε)) (fun s => by simp [P, hB]) (fun p => by
        obtain ⟨t, ht⟩ := exists_exp_eq p.2
        have h2 := (hBside p.1 t).2
        rwa [← hB, ← hN, ht] at h2) _ (fun z => rfl) hLκ]
    push_cast
    ring
  -- the first curve on the positive side: push the second one to the negative side
  have e2 : linkingIntegral (fun s => β s + ε • ν s) γ =
      m * linkingWith hκ hpκ ℓγ hwγ.notMem * (4 * π) := by
    have hoff : ∀ x, f x ≤ 0 → x ∉ range fun s => β s + ε • ν s := by
      rintro _ hx ⟨s, rfl⟩
      exact (hνε ε hεI s).1.not_ge hx
    have hoff' : ∀ x, 0 ≤ f x → x ∉ range fun s => γ s + -η • μ s := by
      rintro _ hx ⟨s, rfl⟩
      exact (hμη η hηI s).2.not_ge hx
    have hP : ∀ p, f (P C M (-η) p) ≤ 0 := fun p => by
      obtain ⟨t, ht⟩ := exists_exp_eq p.2
      have h2 := (hCside p.1 t).2
      rwa [← hC, ← hM, ht] at h2
    have hQ : ∀ p, 0 ≤ f (P B N ε p) := fun p => by
      obtain ⟨t, ht⟩ := exists_exp_eq p.2
      have h2 := (hBside p.1 t).1
      rwa [← hB, ← hN, ht] at h2
    have hCJ : ∀ z, C z ∉ range fun s => β s + ε • ν s := fun z => by
      obtain ⟨t, rfl⟩ := exists_exp_eq z
      exact hC t ▸ hoff _ (hγ0 t).le
    have hBJ : ∀ z, B z ∉ range fun s => γ s + -η • μ s := fun z => by
      obtain ⟨t, rfl⟩ := exists_exp_eq z
      exact hB t ▸ hoff' _ (hβ0 t).ge
    rw [← linkingWith_mul_eq (hcd hβ hν ε) (hper hpβ hpν ε) (hγ.of_le (by simp)) C hCJ hC]
    have hLκ : ∀ z, P C M (-η) (1, z) ∉ range κ := by
      rintro z ⟨s, hs⟩
      exact ((hfκ s).trans_eq (congrArg f hs)).not_ge (hP _)
    rw [linkingWith_eq_of_homotopy (hcd hβ hν ε) (hper hpβ hpν ε)
        (ℓ' := (P C M (-η)).comp ⟨fun z => (1, z), by fun_prop⟩) hCJ (fun z => hoff _ (hP _))
        (P C M (-η)) (fun p => hoff _ (hP p)) (fun z => by simp [P]) (fun z => rfl),
      linkingWith_symm (hcd hβ hν ε) (hper hpβ hpν ε) (hcd hγ hμ (-η)) (hper hpγ hpμ (-η))
        ((P B N ε).comp ⟨fun z => (1, z), by fun_prop⟩) _ _ (fun z => hoff' _ (hQ _))
        (fun t => by simp [P, hB, hN]) (fun t => by simp [P, hC, hM]),
      ← linkingWith_eq_of_homotopy (hcd hγ hμ (-η)) (hper hpγ hpμ (-η)) hBJ
        (fun z => hoff' _ (hQ _)) (P B N ε) (fun p => hoff' _ (hQ p)) (fun z => by simp [P])
        (fun z => rfl),
      hwβ.linkingWith_eq hκ hpκ (hcd hγ hμ (-η)) (hper hpγ hpμ (-η)) (fun t => (hμη η hηI t).2) hfκ
        B hB hBJ ((P C M (-η)).comp ⟨fun z => (1, z), by fun_prop⟩)
        (fun t => by simp [P, hC, hM]) hLκ,
      hwγ.linkingWith_push hκ hpκ hfκ (P C M (-η)) (fun s => by simp [P, hC]) hP _ (fun z => rfl)
        hLκ]
    push_cast
    ring
  -- the two linking numbers differ by the sign of the crossing
  have hder : deriv (fun u : ℝ => β s₀ + u • ν s₀) 0 - deriv (fun _ : ℝ => γ t₀) 0 = ν s₀ := by
    rw [deriv_const, sub_zero]
    exact (((hasDerivAt_id (0 : ℝ)).smul_const (ν s₀)).const_add (β s₀)).deriv.trans (one_smul _ _)
  have hzero : (fun s => β s + (0 : ℝ) • ν s) = β := by simp
  have htan : ∀ {c : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ c → (∀ s, c s ∈ O) →
      (∀ s, f (c s) = 0) → ∀ s, fderiv ℝ f (c s) (deriv c s) = 0 := fun {c} hc hcO hc0 s => by
    have h1 := ((hf.contDiffAt (hO.mem_nhds (hcO s))).differentiableAt (by simp)).hasFDerivAt
    have h2 := h1.comp_hasDerivAt s (hc.differentiable (by simp) s).hasDerivAt
    rw [show f ∘ c = fun _ => 0 from funext hc0] at h2
    exact h2.unique (hasDerivAt_const s 0)
  have hsign : Real.sign (tripleProduct (deriv β s₀) (deriv γ t₀) v) =
      Real.sign (tripleProduct (deriv β s₀) (deriv γ t₀) (ν s₀)) :=
    sign_tripleProduct_eq (htan hβ hβO hβ0 s₀) (h0 ▸ htan hγ hγO hγ0 t₀) hv (hνf s₀)
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hjump := linkingIntegral_sub_eq_of_crossing (g₁ := fun u s => β s + u • ν s)
    (g₂ := fun _ t => γ t) (neg_lt_zero.2 hε) hε (s₀ := s₀) (t₀ := t₀)
    (((hβ.comp contDiff_snd).add (contDiff_fst.smul (hν.comp contDiff_snd))).of_le h2)
    ((hγ.comp contDiff_snd).of_le h2) (fun u s => by rw [hpβ s, hpν s]) (fun _ => hpγ)
    (by simpa using h0) (fun u hu s t hst => by
      have h2 : f (β s + u • ν s) = 0 := (congrArg f hst).trans (hγ0 t)
      have h3 : u = 0 := by
        rcases lt_trichotomy u 0 with h3 | h3 | h3
        · have := (hνε (-u) ⟨by linarith, by linarith [hu.1]⟩ s).2
          rw [neg_neg, h2] at this
          exact absurd this (lt_irrefl _)
        · exact h3
        · exact absurd h2 (hνε u ⟨h3, hu.2⟩ s).1.ne'
      exact ⟨h3, honly s t (by simpa [h3] using hst)⟩)
    (by
      rw [hder, hzero]
      exact fun h2 => hD (Real.sign_eq_zero_iff.1 (hsign.trans (Real.sign_eq_zero_iff.2 h2))))
  rw [e1, e2, hder, hzero, ← hsign, ← sub_mul, mul_comm (4 * π)] at hjump
  push_cast
  exact mul_right_cancel₀ (by positivity) hjump

end FurtherProofs.ContactClass

end
