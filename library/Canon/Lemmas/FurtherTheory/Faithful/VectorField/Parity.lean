/-
Deck transformations of order two and multiplicative functions with two poles.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Deck

/-!
# Deck transformations of order two

A deck transformation `t` of a closed surface whose square is the identity of the surface, and
multiplicative functions with two poles.

## Main results

* `FurtherTheory.Faithful.IsDeck.exists_moebius_of_invariant`: a function on the surface that `t`
  leaves invariant does not have exactly two simple poles.
* `FurtherTheory.Faithful.IsDeck.apply_eq_one`: the phases of the divisor `t x - x + t y - y` are
  trivial on a transformation that no unitary character distinguishes from its conjugate.
* `FurtherTheory.Faithful.IsDeck.hasMultiplier_of_isPartner`: if a general point `x` and its partner
  are the poles of a multiplicative function with odd phases, then these are the phases of
  `t x - x`.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {φ : Γ ≃* Γ} {t : SL(2, ℝ)} {τ a : Γ} {η : ℂ}
  {ω₀ ω₁ : differentials ι} {F : Γ →* Circle} {D : ℂ → ℤ} {f : ℂ → ℂ} {x y p q z w : ℂ}

/-- An invariant function with a pole, minus a constant. -/
theorem IsMultiplicative.exists_sub_const (hf : IsMultiplicative ι 1 D f)
    (hx : x ∈ upperHalfPlaneSet) (hDx : D x < 0) (c : ℂ) :
    ∃ D', IsMultiplicative ι 1 D' (fun w => f w - c) ∧
      (∀ z ∈ upperHalfPlaneSet, D z < 0 → D' z = D z) ∧
      (∀ z ∈ upperHalfPlaneSet, 0 ≤ D z → 0 ≤ D' z) ∧
      ∀ z ∈ upperHalfPlaneSet, Tendsto f (𝓝[≠] z) (𝓝 c) → 0 < D' z := by
  have hg : MeromorphicOn (fun w => f w - c) upperHalfPlaneSet := fun z hz =>
    (hf.meromorphicOn z hz).sub (MeromorphicAt.const _ _)
  have h0 : ∀ z ∈ upperHalfPlaneSet, D z < 0 → meromorphicOrderAt (fun w => f w - c) z = D z :=
    fun z hz hDz => by
      rw [meromorphicOrderAt_sub_const_of_neg (by rw [hf.order_eq z hz]; exact_mod_cast hDz),
        hf.order_eq z hz]
  have htop : ∀ z ∈ upperHalfPlaneSet,
      ((meromorphicOrderAt (fun w => f w - c) z).untop₀ : WithTop ℤ) =
        meromorphicOrderAt (fun w => f w - c) z := fun z hz =>
    WithTop.coe_untop₀_of_ne_top (hg.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_im_gt 0).isPreconnected hx hz (by
        rw [h0 x hx hDx]
        exact WithTop.coe_ne_top))
  refine ⟨fun z => (meromorphicOrderAt (fun w => f w - c) z).untop₀, ⟨hg, fun γ z hz => ?_,
    fun z hz => (htop z hz).symm⟩, fun z hz hDz => ?_, fun z hz hDz => ?_, fun z hz hc => ?_⟩
  · filter_upwards [hf.apply_moebius γ z hz] with w hw
    simp [hw]
  · exact_mod_cast (htop z hz).trans (h0 z hz hDz)
  · have h1 := meromorphicOrderAt_sub_const_nonneg (hf.meromorphicOn z hz)
      (by rw [hf.order_eq z hz]; exact_mod_cast hDz) c
    rw [← htop z hz] at h1
    exact_mod_cast h1
  · have h1 := one_le_meromorphicOrderAt_sub_const (hf.meromorphicOn z hz) hc
    rw [← htop z hz] at h1
    exact_mod_cast h1

namespace IsDeck

/-- The orbits of the image of a point under a transformation whose square is in the group. -/
theorem orbitDivisor_moebius (ht : IsDeck ι φ t) (hτ : t * t = ι τ) (hp : p ∈ upperHalfPlaneSet)
    (hz : z ∈ upperHalfPlaneSet) :
    orbitDivisor ι p (moebius t z) = orbitDivisor ι (moebius t p) z := by
  have h1 : moebius t (moebius t z) = moebius (ι τ) z := by rw [← moebius_mul _ _ hz, hτ]
  have h2 : (∃ γ, moebius (ι γ) p = moebius t z) ↔ ∃ γ, moebius (ι γ) (moebius t p) = z := by
    rw [← ht.exists_moebius_iff hp (moebius_mem _ hz), h1]
    exact ⟨fun h => exists_moebius_trans (moebius_mem _ hp) h (exists_moebius_symm hz ⟨τ, rfl⟩),
      fun h => exists_moebius_trans (moebius_mem _ hp) h ⟨τ, rfl⟩⟩
  by_cases hz' : ∃ γ, moebius (ι γ) p = moebius t z
  · rw [orbitDivisor_of_mem hz', orbitDivisor_of_mem (h2.1 hz')]
  · rw [orbitDivisor_of_notMem hz', orbitDivisor_of_notMem fun h => hz' (h2.2 h)]

end IsDeck

/-- No function on the surface has exactly a general point and its image as simple poles. -/
theorem IsMultiplicative.ne_neg_one_of_isEigenform (hf : IsMultiplicative ι 1 D f)
    (h : IsProperCocompact ι) (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (h₀ : IsEigenform t 1 ω₀.1) (h₁ : IsEigenform t η ω₁.1) (hη : η ≠ 1)
    (hx : x ∈ upperHalfPlaneSet) (hx₀ : ω₀.1 x ≠ 0) (hx₁ : ω₁.1 x ≠ 0)
    (hD : ∀ z ∈ upperHalfPlaneSet, 0 ≤ D z + orbitDivisor ι (moebius t x) z + orbitDivisor ι x z) :
    D x ≠ -1 := fun hDx => by
  have s1 : ω₀.1 (moebius t x) * ω₁.1 x - ω₁.1 (moebius t x) * ω₀.1 x = 0 :=
    hf.differentials_eq_zero h (moebius_mem t hx) hx (hfree · x hx) hDx hD
      (ω := ω₀.1 (moebius t x) • ω₁ - ω₁.1 (moebius t x) • ω₀) (by
        change ω₀.1 (moebius t x) * ω₁.1 (moebius t x) -
          ω₁.1 (moebius t x) * ω₀.1 (moebius t x) = 0
        ring)
  refine mul_ne_zero (sub_ne_zero.2 hη) (mul_ne_zero hx₀ hx₁) ?_
  linear_combination -deriv (moebius t) x * s1 + ω₁.1 x * h₀ x hx - ω₀.1 x * h₁ x hx

/-- A function on the surface that a transformation of order two leaves invariant does not have
exactly two simple poles. -/
theorem IsDeck.exists_moebius_of_invariant (ht : IsDeck ι φ t) (hτ : t * t = ι τ)
    (h : IsProperCocompact ι) (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (h₀ : IsEigenform t 1 ω₀.1) (h₁ : IsEigenform t η ω₁.1) (hη : η ≠ 1)
    (hx : x ∈ upperHalfPlaneSet) (hx₀ : ω₀.1 x ≠ 0) (hx₁ : ω₁.1 x ≠ 0)
    (hf : IsMultiplicative ι 1 D f)
    (hft : ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, f (moebius t w) = f w)
    (hp : p ∈ upperHalfPlaneSet) (hq : q ∈ upperHalfPlaneSet)
    (hD : EqOn D (orbitDivisor ι q + orbitDivisor ι (moebius t q) - orbitDivisor ι p -
      orbitDivisor ι (moebius t p)) upperHalfPlaneSet) :
    (∃ γ, moebius (ι γ) p = q) ∨ ∃ γ, moebius (ι γ) (moebius t p) = q := by
  by_contra hn
  rw [not_or] at hn
  obtain ⟨n1, n2⟩ := hn
  have hTx := moebius_mem t hx
  have hTp := moebius_mem t hp
  have hTq := moebius_mem t hq
  have n := fun p z => orbitDivisor_nonneg (ι := ι) p z
  have n1' : ¬∃ γ, moebius (ι γ) q = p := fun hs => n1 (exists_moebius_symm hq hs)
  have n2' : ¬∃ γ, moebius (ι γ) q = moebius t p := fun hs => n2 (exists_moebius_symm hq hs)
  have e1 := ht.not_exists p hp
  have e1' : ¬∃ γ, moebius (ι γ) (moebius t p) = p := fun hs => e1 (exists_moebius_symm hTp hs)
  have e2 := ht.not_exists x hx
  have e2' : ¬∃ γ, moebius (ι γ) (moebius t x) = x := fun hs => e2 (exists_moebius_symm hTx hs)
  have hDp : D p = -1 := by
    rw [hD hp]
    simp [orbitDivisor_of_notMem n1', ← ht.orbitDivisor_moebius hτ hq hp,
      orbitDivisor_of_notMem n2', orbitDivisor_self hp, orbitDivisor_of_notMem e1']
  have hDTp : D (moebius t p) = -1 := by
    rw [hD hTp]
    simp [orbitDivisor_of_notMem n2', orbitDivisor_of_notMem fun hs =>
      n1' ((ht.exists_moebius_iff hq hp).1 hs), orbitDivisor_self hTp, orbitDivisor_of_notMem e1]
  have key : ∀ z ∈ upperHalfPlaneSet, 0 ≤ D z + orbitDivisor ι p z +
      orbitDivisor ι (moebius t p) z := fun z hz => by
    rw [hD hz]
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith [n q z, n (moebius t q) z]
  by_cases hxp : ∃ γ, moebius (ι γ) p = x
  · have hxp' := exists_moebius_symm hp hxp
    refine hf.ne_neg_one_of_isEigenform h hfree h₀ h₁ hη hx hx₀ hx₁ (fun z hz => ?_) ?_
    · rw [orbitDivisor_congr hx hp hxp',
        orbitDivisor_congr hTx hTp ((ht.exists_moebius_iff hx hp).2 hxp')]
      linarith [key z hz]
    · obtain ⟨γ, rfl⟩ := hxp
      rw [hf.divisor_moebius γ hp, hDp]
  by_cases hxTp : ∃ γ, moebius (ι γ) (moebius t p) = x
  · have hxTp' := exists_moebius_symm hTp hxTp
    refine hf.ne_neg_one_of_isEigenform h hfree h₀ h₁ hη hx hx₀ hx₁ (fun z hz => ?_) ?_
    · rw [orbitDivisor_congr hx hTp hxTp', ← ht.orbitDivisor_moebius hτ hx hz,
        orbitDivisor_congr hx hTp hxTp', ht.orbitDivisor_moebius hτ hTp hz, ← moebius_mul _ _ hp,
        hτ, orbitDivisor_congr (moebius_mem _ hp) hp (exists_moebius_symm hp ⟨τ, rfl⟩)]
      exact key z hz
    · obtain ⟨γ, rfl⟩ := hxTp
      rw [hf.divisor_moebius γ hTp, hDTp]
  have hDx : 0 ≤ D x := by
    have := key x hx
    rwa [orbitDivisor_of_notMem hxp, orbitDivisor_of_notMem hxTp, add_zero, add_zero] at this
  have hDTx : 0 ≤ D (moebius t x) := by
    have := key _ hTx
    rwa [ht.orbitDivisor_moebius hτ hp hx, orbitDivisor_of_notMem hxTp,
      orbitDivisor_of_notMem fun hs => hxp ((ht.exists_moebius_iff hp hx).1 hs), add_zero,
      add_zero] at this
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hf.meromorphicOn x hx)
    (by rw [hf.order_eq x hx]; exact_mod_cast hDx)
  obtain ⟨c', hc'⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hf.meromorphicOn _ hTx)
    (by rw [hf.order_eq _ hTx]; exact_mod_cast hDTx)
  obtain rfl := tendsto_nhds_unique hc
    ((hc'.comp (tendsto_moebius_nhdsNE t hx)).congr' (hft x hx))
  obtain ⟨D', hf', k1, k2, k3⟩ := hf.exists_sub_const hp (by omega) c
  obtain ⟨w, hw, hDw⟩ := HasMultiplier.exists_eq_add_sub h hfree ⟨_, hf'⟩ hp hTp e1
    (by rw [k1 _ hTp (by omega)]; omega) (fun z hz => by
      by_cases hDz : D z < 0
      · rw [k1 z hz hDz]
        exact key z hz
      · linarith [k2 z hz (not_lt.1 hDz), n p z, n (moebius t p) z]) hx (k3 x hx hc)
  have hwT : ∃ γ, moebius (ι γ) w = moebius t x := by
    by_contra hs
    have h1 := k3 _ hTx hc'
    rw [hDw hTx] at h1
    simp only [Pi.sub_apply, Pi.add_apply, orbitDivisor_of_notMem hs, orbitDivisor_of_notMem e2]
      at h1
    linarith [n p (moebius t x), n (moebius t p) (moebius t x)]
  have hf'' := hf'.inv
  rw [inv_one] at hf''
  refine hf''.ne_neg_one_of_isEigenform h hfree h₀ h₁ hη hx hx₀ hx₁ (fun z hz => ?_) ?_
  · simp only [Pi.neg_apply, hDw hz, Pi.sub_apply, Pi.add_apply, orbitDivisor_congr hw hTx hwT]
    linarith [n p z, n (moebius t p) z]
  · simp [hDw hx, orbitDivisor_congr hw hTx hwT, orbitDivisor_self hx, orbitDivisor_of_notMem e2',
      orbitDivisor_of_notMem hxp, orbitDivisor_of_notMem hxTp]

/-- **The parity of the phases.**  The phases of the divisor `t x - x + t y - y` are trivial on a
transformation that no unitary character distinguishes from its conjugate under `t`. -/
theorem IsDeck.apply_eq_one (ht : IsDeck ι φ t) (hτ : t * t = ι τ) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (ha : ∀ ψ : Γ →* Circle, ψ (φ a) = ψ a) (hx : x ∈ upperHalfPlaneSet)
    (hy : y ∈ upperHalfPlaneSet)
    (hF : HasMultiplier ι (orbitDivisor ι (moebius t x) - orbitDivisor ι x +
      (orbitDivisor ι (moebius t y) - orbitDivisor ι y)) F) : F a = 1 := by
  obtain ⟨M, m, hm⟩ := exists_hasMultiplier_sub hfree h (moebius_mem t hx) hx
  obtain ⟨K, k, hk⟩ := exists_hasMultiplier_sub hfree h hy hx
  have hm' : HasMultiplier ι (-(orbitDivisor ι (moebius t x) - orbitDivisor ι x))
      (M.comp φ.toMonoidHom) := by
    refine HasMultiplier.congr ⟨_, hm.comp t φ.toMonoidHom ht.mul_eq⟩ fun z hz => ?_
    simp only [Function.comp_apply, Pi.sub_apply, Pi.neg_apply, ht.orbitDivisor_moebius hτ hx hz,
      ht.orbitDivisor_moebius hτ (moebius_mem t hx) hz]
    rw [← moebius_mul _ _ hx, hτ,
      orbitDivisor_congr (moebius_mem _ hx) hx (exists_moebius_symm hx ⟨τ, rfl⟩)]
    ring
  have hk' : HasMultiplier ι (orbitDivisor ι (moebius t y) - orbitDivisor ι (moebius t x))
      (K.comp φ.toMonoidHom) := by
    refine HasMultiplier.congr ⟨_, hk.comp t φ.toMonoidHom ht.mul_eq⟩ fun z hz => ?_
    simp only [Function.comp_apply, Pi.sub_apply, ht.orbitDivisor_moebius hτ hx hz,
      ht.orbitDivisor_moebius hτ hy hz]
  have h1 := congr($(hm'.unique h (HasMultiplier.inv ⟨_, hm⟩)) a)
  have h2 := congr($(hF.unique h ((((HasMultiplier.mul ⟨_, hm⟩ ⟨_, hm⟩).mul hk').mul
    (HasMultiplier.inv ⟨_, hk⟩)).congr fun z _ => by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring)) a)
  simp only [MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply] at h1 h2
  have h3 := ha M
  have h4 := ha K
  change M (φ a) = (M a)⁻¹ at h1
  change F a = M a * M a * K (φ a) * (K a)⁻¹ at h2
  rw [h2, h4, mul_inv_cancel_right, mul_eq_one_iff_eq_inv, ← h1, h3]

/-- The product of a multiplicative function and its image under a transformation of order two. -/
theorem IsDeck.norm (ht : IsDeck ι φ t) (hτ : t * t = ι τ) (hf : IsMultiplicative ι F D f)
    (hF : ∀ γ, F γ * F (φ γ) = 1) (hFτ : F τ = 1) :
    IsMultiplicative ι 1 (D + D ∘ moebius t) (f * f ∘ moebius t) ∧
      ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z,
        (f * f ∘ moebius t) (moebius t w) = (f * f ∘ moebius t) w := by
  refine ⟨?_, fun z hz => ?_⟩
  · have h1 := hf.mul (hf.comp t φ.toMonoidHom ht.mul_eq)
    rwa [show F * F.comp φ.toMonoidHom = 1 from MonoidHom.ext hF] at h1
  · filter_upwards [hf.apply_moebius τ z hz,
      nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w hw hwU
    rw [Pi.mul_apply, Pi.mul_apply, Function.comp_apply, Function.comp_apply, ← moebius_mul _ _ hwU,
      hτ, hw, hFτ, Circle.coe_one, one_mul, mul_comm]

/-- **Partners with a function of degree two.**  If the orbits of `x` and of its partner `y` are the
poles of a multiplicative function, whose phases change the sign of a transformation as in
`IsDeck.apply_eq_one`, then these are the phases of the divisor `t x - x`. -/
theorem IsDeck.hasMultiplier_of_isPartner (ht : IsDeck ι φ t) (hτ : t * t = ι τ)
    (h : IsProperCocompact ι) (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (h₀ : IsEigenform t 1 ω₀.1) (h₁ : IsEigenform t η ω₁.1) (hη : η ≠ 1)
    (hx : IsGeneral t ω₀ ω₁ x) (hy : y ∈ upperHalfPlaneSet) (hxy : ¬∃ γ, moebius (ι γ) x = y)
    (hxy' : IsPartner ι t x y) (ha : ∀ ψ : Γ →* Circle, ψ (φ a) = ψ a) (hF : ∀ γ, F γ * F (φ γ) = 1)
    (hFτ : F τ = 1) (hFa : F a ≠ 1) (hf : IsMultiplicative ι F D f) (hDx : D x = -1)
    (hDy : D y = -1)
    (hD : ∀ z ∈ upperHalfPlaneSet, 0 ≤ D z + orbitDivisor ι x z + orbitDivisor ι y z) :
    HasMultiplier ι (orbitDivisor ι (moebius t x) - orbitDivisor ι x) F := by
  obtain ⟨f1, b0, b1, -, -⟩ := ht.relation h hfree h₀ h₁ hx hy hxy hxy'
  obtain ⟨u, hu⟩ := hxy'
  have hxU := hx.mem
  have hTx := moebius_mem t hxU
  have hTy := moebius_mem t hy
  have n := fun p z => orbitDivisor_nonneg (ι := ι) p z
  obtain ⟨v1, v2⟩ := ht.norm hτ hf hF hFτ
  obtain ⟨p, hp, hDp⟩ := HasMultiplier.exists_pos h ⟨_, hf⟩ hxU (by omega)
  obtain ⟨q, hq, hDq⟩ := HasMultiplier.exists_eq_add_sub h hfree ⟨_, hf⟩ hxU hy hxy (by omega) hD hp
    hDp
  have hTT : orbitDivisor ι (moebius t (moebius t x)) = orbitDivisor ι x := by
    rw [← moebius_mul _ _ hxU, hτ]
    exact orbitDivisor_congr (moebius_mem _ hxU) hxU (exists_moebius_symm hxU ⟨τ, rfl⟩)
  have hTp := moebius_mem t hp
  have hTq := moebius_mem t hq
  have hqy : ¬∃ γ, moebius (ι γ) y = q := fun hs => by
    have h1 := hDq hy
    simp only [Pi.sub_apply, Pi.add_apply, hDy, orbitDivisor_self hy, orbitDivisor_of_notMem hxy,
      ← orbitDivisor_congr hy hq hs] at h1
    linarith [n p y]
  have hpy : ¬∃ γ, moebius (ι γ) y = p := fun ⟨γ, hs⟩ => by
    rw [← hs, hf.divisor_moebius γ hy] at hDp
    omega
  have hDT : ∀ z ∈ upperHalfPlaneSet, (D + D ∘ moebius t) z = orbitDivisor ι p z +
      orbitDivisor ι q z - orbitDivisor ι x z - orbitDivisor ι y z +
      (orbitDivisor ι (moebius t p) z + orbitDivisor ι (moebius t q) z -
        orbitDivisor ι (moebius t x) z - orbitDivisor ι (moebius t y) z) := fun z hz => by
    simp only [Pi.add_apply, Function.comp_apply, hDq hz, hDq (moebius_mem t hz), Pi.sub_apply,
      ht.orbitDivisor_moebius hτ hp hz, ht.orbitDivisor_moebius hτ hq hz,
      ht.orbitDivisor_moebius hτ hxU hz, ht.orbitDivisor_moebius hτ hy hz]
  by_cases hpx : ∃ γ, moebius (ι γ) (moebius t x) = p
  · have d1 := orbitDivisor_congr hTx hp hpx
    have d2 := orbitDivisor_congr (moebius_mem t hTx) hTp ((ht.exists_moebius_iff hTx hp).2 hpx)
    rw [hTT] at d2
    rcases ht.exists_moebius_of_invariant hτ h hfree h₀ h₁ hη hxU hx.left hx.right v1 v2 hy hq
      (fun z hz => by
        rw [hDT z hz, ← d1, ← d2]
        simp only [Pi.sub_apply, Pi.add_apply]
        ring) with hs | hs
    · exact absurd hs hqy
    · refine absurd (ht.apply_eq_one hτ h hfree ha hxU hy (HasMultiplier.congr ⟨_, hf⟩
        fun z hz => ?_)) hFa
      rw [hDq hz, ← d1, ← orbitDivisor_congr hTy hq hs]
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
  obtain ⟨r, hr⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hu.meromorphicOn p hp) (by
    rw [hu.order_eq p hp]
    simp only [Pi.sub_apply, Pi.add_apply, orbitDivisor_of_notMem hpx, orbitDivisor_of_notMem hpy,
      sub_zero]
    exact_mod_cast add_nonneg (n x p) (n (moebius t y) p))
  have huy : (orbitDivisor ι x + orbitDivisor ι (moebius t y) - orbitDivisor ι (moebius t x) -
      orbitDivisor ι y) y = -1 := by
    simp [orbitDivisor_of_notMem hxy, orbitDivisor_of_notMem f1, orbitDivisor_self hy,
      orbitDivisor_of_notMem fun hs => ht.not_exists y hy (exists_moebius_symm hTy hs)]
  obtain ⟨D', hg, k1, k2, k3⟩ := hu.exists_sub_const hy (by omega) r
  obtain ⟨p', hp', hDp'⟩ := HasMultiplier.exists_eq_add_sub h hfree ⟨_, hg⟩ hTx hy f1
    (by rw [k1 y hy (by omega)]; omega) (fun z hz => by
      have h1 := k1 z hz
      have h2 := k2 z hz
      simp only [Pi.sub_apply, Pi.add_apply] at h1 h2
      have h3 := n x z
      have h4 := n (moebius t y) z
      have h5 := n (moebius t x) z
      have h6 := n y z
      omega) hp (k3 p hp hr)
  obtain ⟨w1, w2⟩ := ht.norm hτ hg (F := 1) (by simp) (by simp)
  have hG := v1.mul w1.inv
  rw [inv_one, mul_one] at hG
  rcases ht.exists_moebius_of_invariant hτ h hfree h₀ h₁ hη hxU hx.left hx.right hG
    (fun z hz => by
      filter_upwards [v2 z hz, w2 z hz] with w h1 h2
      exact congr($h1 * ($h2)⁻¹)) hp' hq (fun z hz => by
      rw [Pi.add_apply, hDT z hz]
      simp only [Pi.neg_apply, Pi.add_apply, Function.comp_apply, hDp' hz,
        hDp' (moebius_mem t hz), Pi.sub_apply, ht.orbitDivisor_moebius hτ hp hz,
        ht.orbitDivisor_moebius hτ hp' hz, ht.orbitDivisor_moebius hτ hTx hz,
        ht.orbitDivisor_moebius hτ hy hz, hTT]
      ring) with hs | hs
  · have h1 := hf.mul hg.inv
    rw [inv_one, mul_one] at h1
    refine HasMultiplier.congr ⟨_, h1⟩ fun z hz => ?_
    simp only [Pi.add_apply, Pi.neg_apply, hDq hz, hDp' hz, Pi.sub_apply,
      orbitDivisor_congr hp' hq hs]
    ring
  · have h1 := hf.mul hg.inv
    rw [inv_one, mul_one] at h1
    refine absurd (ht.apply_eq_one hτ h hfree ha hxU hp' (HasMultiplier.congr ⟨_, h1⟩
      fun z hz => ?_)) hFa
    simp only [Pi.add_apply, Pi.neg_apply, hDq hz, hDp' hz, Pi.sub_apply,
      orbitDivisor_congr (moebius_mem t hp') hq hs]
    ring

end FurtherTheory.Faithful
