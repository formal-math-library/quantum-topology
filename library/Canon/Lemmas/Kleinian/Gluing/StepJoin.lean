/-
A short curve at a typical point is joined to a curve one step up.
-/
import Canon.Lemmas.Kleinian.Gluing.FrontierRigidity
import Canon.Lemmas.Kleinian.Gluing.Oriented
import Canon.Lemmas.Kleinian.Gluing.SchwarzStep

/-!
# Joining curves along one step of gluing

One step of gluing at the disc `j` is seen in a plane domain, the exterior of the deformed partner
of `j`.  It is an image of the half plane in the chart of `j` one step up, and the translates of
the other discs of the piece of the partner lie in it as images of their charts one step down.  A
curve below that is short enough near a typical point gives an element of such a translate which,
in a torsion-free part of the piece, commutes with the stabiliser of the partner.  So it lies in
that stabiliser, and the element to which the gluing carries it gives a curve which is joined to
the first and, by the lemma of Schwarz, is no longer and passes no farther from the point above.

## Main definitions

* `Kleinian.Gluing.StepPlane`: the plane picture, with `IsBelow` for the translates inside.

## Main results

* `Kleinian.Gluing.CurveModel.exists_joined_of_near`: the joined curve above.
-/

open Hyperbolic Metric Set UpperHalfPlane Kleinian.Deformation
open scoped ENNReal MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Gluing

/-- Orientation-preserving isometries that agree on a Jordan disc are equal. -/
theorem eq_of_eqOn_isJordanDisc {g h : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hg : g ∈ orientationPreserving) (hh : h ∈ orientationPreserving) {U : Set (OnePoint ℂ)}
    (hU : IsJordanDisc U) (he : EqOn (sphereMap g) (sphereMap h) U) : g = h := by
  obtain ⟨A, hA⟩ := mul_mem (inv_mem hh) hg
  have hcl : EqOn (sphereMap g) (sphereMap h) (closure U) :=
    he.closure (sphereHomeomorph g).continuous (sphereHomeomorph h).continuous
  have key : ∀ u ∈ frontier U, moebiusAtInfinity A u = u := fun u hu => by
    rw [← sphereMap_moebius, hA, sphereMap_mul, hcl (frontier_subset_closure hu),
      sphereMap_inv_apply]
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := hU.exists_three_mem_frontier
  have h1 := moebius_eq_one_of_fixes_three hab hac hbc (key a ha) (key b hb) (key c hc)
  rw [hA, inv_mul_eq_one] at h1
  exact h1.symm

namespace GluingData

variable {I J : Type*} {𝒢 : GluingData I J}

variable (𝒢) in
/-- The translate by `g₀` of the disc `k` lies in the piece of the partner of `j` and is another
one than the partner. -/
def IsBelow (j k : J) (g₀ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) : Prop :=
  𝒢.piece k = 𝒢.piece (𝒢.τ j) ∧ g₀ ∈ 𝒢.G (𝒢.piece (𝒢.τ j)) ∧
    sphereMap g₀ '' 𝒢.U k ≠ 𝒢.U (𝒢.τ j)

/-- An element on the disc of a translate that shares a power with an element of the stabiliser
of the partner lies in that stabiliser itself. -/
theorem IsValid.conj_mem_stab (hv : 𝒢.IsValid) {j k : J}
    {g₀ y y₀ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} (hb : 𝒢.IsBelow j k g₀)
    (hy : IsLoxodromic y) (hys : y ∈ 𝒢.stab k) {b b' : ℤ} (hb' : b' ≠ 0) (he : y₀ ^ b = y ^ b')
    {n : ℕ} (hn : 0 < n) (hpow : g₀ * y₀ ^ n * g₀⁻¹ ∈ 𝒢.stab (𝒢.τ j)) :
    g₀ * y * g₀⁻¹ ∈ 𝒢.stab (𝒢.τ j) := by
  obtain ⟨hk, hg₀, hne⟩ := hb
  set r := g₀ * y * g₀⁻¹ with hr
  have hrG : r ∈ 𝒢.G (𝒢.piece (𝒢.τ j)) := mul_mem (mul_mem hg₀ (hk ▸ hys.1)) (inv_mem hg₀)
  have hone : sphereMap 1 '' 𝒢.U (𝒢.τ j) = 𝒢.U (𝒢.τ j) := by
    rw [show sphereMap 1 = id from funext sphereMap_one, image_id]
  have htr : ∀ f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
      sphereMap f '' (sphereMap g₀ '' 𝒢.U k) = sphereMap (f * g₀) '' 𝒢.U k := fun f => by
    rw [image_image]
    exact image_congr fun x _ => (sphereMap_mul _ _ x).symm
  refine ⟨hrG, ?_⟩
  have key := (hy.conj g₀).zpow_image_eq_iff ((hv.isJordanDisc k).sphereMap_image g₀)
    (hv.isJordanDisc (𝒢.τ j)).isOpen (hv.isJordanDisc (𝒢.τ j)).isConnected
    (hv.isJordanDisc (𝒢.τ j)).exists_ne_notMem (fun i => ?_) (fun i => ?_) (fun i => ?_)
    ⟨1, one_ne_zero, ?_⟩ ⟨b' * n, mul_ne_zero hb' (Int.natCast_ne_zero.2 hn.ne'), ?_⟩ 1
  · rw [← hr, zpow_one] at key
    exact key.1 (mem_setStabiliser_image_iff.2 (by simpa [hr, mul_assoc] using hys.2))
  · rw [htr]
    exact hv.image_eq_or_disjoint hk hk (mul_mem (zpow_mem hrG i) hg₀) hg₀
  · simpa only [hone] using hv.image_eq_or_disjoint rfl rfl (zpow_mem hrG i) (one_mem _)
  · exact hv.image_eq_or_disjoint rfl hk (zpow_mem hrG i) hg₀
  · rw [zpow_one]
    exact mem_setStabiliser_image_iff.2 (by simpa [mul_assoc] using hys.2)
  · rw [conj_zpow, zpow_mul, ← he, ← zpow_mul, mul_comm b, zpow_mul, zpow_natCast, ← conj_zpow]
    exact (setStabiliser _).zpow_mem hpow.2 b

/-- Elements with a common power are carried to elements with a common power. -/
theorem IsValid.zpow_eq_of_carries (hv : 𝒢.IsValid) {j : J}
    {g g' h h' : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hg : g ∈ setStabiliser (𝒢.U (𝒢.τ j))) (hg' : g' ∈ setStabiliser (𝒢.U (𝒢.τ j)))
    (hc : 𝒢.Carries (𝒢.τ j) g h) (hc' : 𝒢.Carries (𝒢.τ j) g' h') (hh : h ∈ orientationPreserving)
    (hh' : h' ∈ orientationPreserving) {b b' : ℤ} (he : g ^ b = g' ^ b') : h ^ b = h' ^ b' := by
  refine eq_of_eqOn_isJordanDisc (zpow_mem hh b) (zpow_mem hh' b') (hv.isJordanDisc j)
    fun u hu => ?_
  have hv' : 𝒢.f j u ∈ 𝒢.U (𝒢.τ j) := hv.mapsTo j hu
  have h1 := hc.zpow hg b _ hv'
  have h2 := hc'.zpow hg' b' _ hv'
  rw [hv.leftInv j u hu] at h1 h2
  rw [← h1, ← h2, he]

end GluingData

/-- The plane picture of one step of gluing at the disc `j`: the chart of the exterior of the
deformed partner, the charts of the translates inside, the motions of the plane, and the matrices
of a torsion-free part of the piece of the partner. -/
structure StepPlane {I J : Type*} (𝒢 : GluingData I J) (j : J) where
  /-- The chart of the disc `j` one step up, onto the exterior of the partner. -/
  top : ℂ → ℂ
  /-- The charts of the translates, one step down. -/
  below : J → (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) → ℂ → ℂ
  /-- The motions of the plane. -/
  move : (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) → ℂ → ℂ
  /-- The torsion-free part of the piece of the partner. -/
  part : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
  /-- Its matrices. -/
  matrix : part →* SL(2, ℂ)

variable {I J : Type*} {𝒢 : GluingData I J} {X : Type*} {j : J}

/-- The charts are univalent, the translates lie inside, the motions are read as the actions of
the model below and above, elements carried by the gluing acting alike, and the part is torsion
free, contains a power with exponent at most `M` of each element and is faithfully represented by
matrices that act as the motions. -/
structure StepPlane.IsValid (S : StepPlane 𝒢 j) (Φ : CurveModel 𝒢 X) (x z : X) (M : ℕ) :
    Prop where
  /-- The chart above is holomorphic. -/
  differentiableOn_top : DifferentiableOn ℂ S.top {w : ℂ | 0 < w.im}
  /-- The chart above is injective. -/
  injOn_top : InjOn S.top {w : ℂ | 0 < w.im}
  /-- The charts below are holomorphic. -/
  differentiableOn_below : ∀ k g₀, 𝒢.IsBelow j k g₀ →
    DifferentiableOn ℂ (S.below k g₀) {w : ℂ | 0 < w.im}
  /-- The charts below are injective. -/
  injOn_below : ∀ k g₀, 𝒢.IsBelow j k g₀ → InjOn (S.below k g₀) {w : ℂ | 0 < w.im}
  /-- The translates lie inside. -/
  below_subset : ∀ k g₀, 𝒢.IsBelow j k g₀ →
    S.below k g₀ '' {w : ℂ | 0 < w.im} ⊆ S.top '' {w : ℂ | 0 < w.im}
  /-- A conjugate moves a translate as the element moves the disc below. -/
  move_below : ∀ k g₀, 𝒢.IsBelow j k g₀ → ∀ y (hy : y ∈ 𝒢.stab k) (w : ℍ),
    S.move (g₀ * y * g₀⁻¹) (S.below k g₀ w) = S.below k g₀ (Φ.act x k ⟨y, hy⟩ w)
  /-- The stabiliser of the partner moves the exterior as the carried element moves the disc
  above. -/
  move_top : ∀ y ∈ 𝒢.stab (𝒢.τ j), ∀ y' (hy' : y' ∈ 𝒢.stab j), 𝒢.Carries (𝒢.τ j) y y' →
    ∀ w : ℍ, S.move y (S.top w) = S.top (Φ.act z j ⟨y', hy'⟩ w)
  /-- The part lies in the piece. -/
  part_le : S.part ≤ 𝒢.G (𝒢.piece (𝒢.τ j))
  /-- It preserves the orientation and has no torsion. -/
  good : ∀ g ∈ S.part, g ∈ orientationPreserving ∧ (IsOfFinOrder g → g = 1)
  /-- It contains a bounded power of each element. -/
  exists_pow_mem : ∀ g ∈ 𝒢.G (𝒢.piece (𝒢.τ j)), ∃ n : ℕ, 0 < n ∧ n ≤ M ∧ g ^ n ∈ S.part
  /-- The matrices represent it faithfully. -/
  matrix_injective : Function.Injective S.matrix
  /-- The matrices act as the motions on the translates that they preserve. -/
  moebiusMap_matrix : ∀ k g₀, 𝒢.IsBelow j k g₀ → ∀ g : S.part,
    g₀⁻¹ * (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) * g₀ ∈ 𝒢.stab k →
      ∀ w : ℍ, S.matrix g 1 0 * S.below k g₀ w + S.matrix g 1 1 ≠ 0 ∧
        moebiusMap (S.matrix g) (S.below k g₀ w) = S.move g (S.below k g₀ w)

namespace CurveModel

variable {Φ : CurveModel 𝒢 X} {A : ℝ≥0∞}

/-- **A joined curve above.**  If at a point above every short translation of a subdomain by the
part commutes with the stabiliser of the partner, then a short curve near the point below is
joined to a curve above that is no longer and no farther from the point. -/
theorem exists_joined_of_near (hv : 𝒢.IsValid) (hΦ : Φ.IsValid A) {x z : X} {S : StepPlane 𝒢 j}
    {M : ℕ} (hS : S.IsValid Φ x z M)
    (hcar : ∀ y ∈ 𝒢.stab (𝒢.τ j), IsLoxodromic y → ∀ y' ∈ 𝒢.stab j,
      𝒢.Carries (𝒢.τ j) y y' → IsLoxodromic y')
    {ε R : ℝ} {τ : ℍ}
    (hplane : ∀ (g : S.part) (k : ℂ → ℂ) (σ : ℍ) (act : ℍ → ℍ) (e : ℍ ≃ᵢ ℍ)
      (a : {x : ℝ // 0 < x}),
      DifferentiableOn ℂ k {w : ℂ | 0 < w.im} → InjOn k {w : ℂ | 0 < w.im} →
      k '' {w : ℂ | 0 < w.im} ⊆ S.top '' {w : ℂ | 0 < w.im} → k σ = S.top τ →
      (∀ w : ℍ, S.matrix g 1 0 * k w + S.matrix g 1 1 ≠ 0) →
      (∀ w : ℍ, moebiusMap (S.matrix g) (k w) = k (act w)) →
      (∀ w, e (act w) = a • e w) → (a : ℝ) ≠ 1 → |Real.log a| ≤ ε →
      dist σ (act σ) ≤ M * R → ∃ h : S.part,
        (h : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) ∈ 𝒢.stab (𝒢.τ j) ∧ h ≠ 1 ∧
          Commute (S.matrix g) (S.matrix h))
    {k : J} {g₀ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hb : 𝒢.IsBelow j k g₀) {σ : ℍ} (hσ : S.below k g₀ σ = S.top τ) {c : 𝒢.Curve}
    (hshort : Φ.length x c < ε / M) (hnear : Φ.Near x R (k, σ) c) :
    ∃ c', GluingData.Curve.Joined c c' ∧ Φ.length z c' ≤ Φ.length x c ∧
      Φ.Near z R (j, τ) c' := by
  obtain ⟨p₀, hp₀, hlen₀⟩ := Φ.exists_elementLength_lt hshort
  obtain ⟨y₁, hy₁, hs₁, hc₁, hd₁⟩ := hnear
  obtain ⟨y₀, hy₀, hs₀, P, a₀, hc₀, -, ha₀, hle₀, hdil₀, hd₀⟩ :=
    exists_member_of_near hΦ (p := p₀) (hy₁ := hy₁) (hs₁ := hs₁) (hc₁.trans hp₀.symm) hd₁
  dsimp only at hd₁ hd₀
  -- the power in the torsion-free part
  have hgG : g₀ * y₀ * g₀⁻¹ ∈ 𝒢.G (𝒢.piece (𝒢.τ j)) :=
    mul_mem (mul_mem hb.2.1 (hb.1 ▸ hs₀.1)) (inv_mem hb.2.1)
  obtain ⟨n, hn, hnM, hnmem⟩ := hS.exists_pow_mem _ hgG
  rw [conj_pow] at hnmem
  have hM : (0 : ℝ) < M := by exact_mod_cast hn.trans_le hnM
  have hnM' : (n : ℝ) ≤ M := by exact_mod_cast hnM
  have hback : g₀⁻¹ * (g₀ * y₀ ^ n * g₀⁻¹) * g₀ = y₀ ^ n := by group
  have hsn : y₀ ^ n ∈ 𝒢.stab k := pow_mem hs₀ n
  have hln : IsLoxodromic (y₀ ^ n) := by
    simpa using hy₀.zpow (n := (n : ℤ)) (Int.natCast_ne_zero.2 hn.ne')
  have hpowact : ∀ w, dist w (Φ.act x k ⟨y₀ ^ n, hsn⟩ w) ≤ n * dist w (Φ.act x k ⟨y₀, hs₀⟩ w) :=
    fun w => hΦ.dist_pow_le x k ⟨y₀, hs₀⟩ w n
  obtain ⟨Q, a, ha, hdil⟩ := hΦ.exists_dilation x k ⟨y₀ ^ n, hsn⟩ hln
  have hlog : |Real.log (a : ℝ)| ≤ ε := by
    rw [← infDisplacement_of_dilation hdil]
    refine (infDisplacement_le _ (P • UpperHalfPlane.I)).trans ((hpowact _).trans ?_)
    rw [hdil₀, inv_smul_smul, dist_smul, dist_I_smul]
    calc (n : ℝ) * |Real.log a₀| ≤ M * |Real.log a₀| := by gcongr
      _ ≤ ε := by
        have h := hle₀.trans_lt hlen₀
        rw [lt_div_iff₀ hM] at h
        linarith
  obtain ⟨h, hhs, hh1, hcomm⟩ := hplane ⟨_, hnmem⟩ (S.below k g₀) σ
    (Φ.act x k ⟨y₀ ^ n, hsn⟩) (IsometryEquiv.constSMul Q⁻¹) a
    (hS.differentiableOn_below k g₀ hb) (hS.injOn_below k g₀ hb) (hS.below_subset k g₀ hb) hσ
    (fun w => (hS.moebiusMap_matrix k g₀ hb ⟨_, hnmem⟩ (by rwa [hback]) w).1)
    (fun w => by
      rw [(hS.moebiusMap_matrix k g₀ hb ⟨_, hnmem⟩ (by rwa [hback]) w).2]
      exact hS.move_below k g₀ hb _ hsn w)
    (fun w => by simp [hdil]) ha hlog
    ((hpowact σ).trans (mul_le_mul hnM' hd₀ dist_nonneg hM.le))
  have hgn : g₀ * y₀ ^ n * g₀⁻¹ ∈ 𝒢.stab (𝒢.τ j) :=
    hv.mem_stab_of_commute hS.part_le hS.good hb.1 hb.2.1 (hln.conj g₀) hnmem (by rwa [hback])
      h.2 (fun e => hh1 (Subtype.ext e)) hhs
      (Commute.map (Commute.symm (show Commute (⟨_, hnmem⟩ : S.part) h from
        hS.matrix_injective (by rw [map_mul, map_mul, hcomm.eq]))) S.part.subtype)
  -- the carried elements
  have hmember : ∀ y (hys : y ∈ 𝒢.stab k), IsLoxodromic y → ∀ b b' : ℤ, b' ≠ 0 →
      y₀ ^ b = y ^ b' → g₀ * y * g₀⁻¹ ∈ 𝒢.stab (𝒢.τ j) ∧ ∃ y' ∈ 𝒢.stab j,
        IsLoxodromic y' ∧ 𝒢.Carries (𝒢.τ j) (g₀ * y * g₀⁻¹) y' := by
    intro y hys hy b b' hb' he
    have hys' := hv.conj_mem_stab hb hy hys hb' he hn hgn
    obtain ⟨y', hy's, hcar'⟩ := hv.exists_carries (𝒢.τ j) _ hys'
    rw [hv.τ_τ] at hy's
    exact ⟨hys', y', hy's, hcar _ hys' (hy.conj g₀) y' hy's hcar', hcar'⟩
  have hschwarz : ∀ y (hys : y ∈ 𝒢.stab k) y' (hy's : y' ∈ 𝒢.stab j),
      g₀ * y * g₀⁻¹ ∈ 𝒢.stab (𝒢.τ j) → 𝒢.Carries (𝒢.τ j) (g₀ * y * g₀⁻¹) y' →
      dist τ (Φ.act z j ⟨y', hy's⟩ τ) ≤ dist σ (Φ.act x k ⟨y, hys⟩ σ) ∧
      infDisplacement (Φ.act z j ⟨y', hy's⟩) ≤ infDisplacement (Φ.act x k ⟨y, hys⟩) :=
    fun y hys y' hy's hg hc => by
    have hU := hS.move_below k g₀ hb y hys
    have hV := hS.move_top _ hg y' hy's hc
    exact ⟨dist_le_of_intertwined hS.differentiableOn_top hS.injOn_top
      (hS.differentiableOn_below k g₀ hb) (hS.injOn_below k g₀ hb) (hS.below_subset k g₀ hb)
      hU hV hσ, infDisplacement_le_of_intertwined hS.differentiableOn_top hS.injOn_top
      (hS.differentiableOn_below k g₀ hb) (hS.injOn_below k g₀ hb) (hS.below_subset k g₀ hb)
      hU hV⟩
  obtain ⟨hg₀s, h₀, hh₀s, hh₀, hcar₀⟩ := hmember y₀ hs₀ hy₀ 1 1 one_ne_zero rfl
  refine ⟨GluingData.CurveElement.curve ⟨(j, h₀), hh₀, hh₀s⟩, ?_, ?_, ?_⟩
  · refine ⟨⟨(k, y₀), hy₀, hs₀⟩, ⟨(j, h₀), hh₀, hh₀s⟩, hc₀.trans hp₀, rfl, ?_⟩
    have hlink := GluingData.linked_of_mem_stab (k := 𝒢.τ j) (g₀ := g₀⁻¹) (h' := h₀) hb.1.symm
      (hb.1 ▸ inv_mem hb.2.1) (fun e => hb.2.2 ?_) hy₀ hs₀ (by simpa using hg₀s)
      (by rwa [hv.τ_τ]) hh₀ (by simpa using hcar₀)
    · rwa [hv.τ_τ] at hlink
    · rw [← e, image_image]
      simp [sphereMap_apply_inv]
  · refine Φ.le_length fun p hp => ?_
    obtain ⟨y, hy, hys, Q', a', -, ⟨b, b', hb0, hb'0, he⟩, -, hle, hdil', -⟩ :=
      exists_member_of_near hΦ (p := p) (hy₁ := hy₀) (hs₁ := hs₀) (hc₀.trans (hp₀.trans hp.symm))
        hd₀
    obtain ⟨hys', y', hy's, hy', hcar'⟩ := hmember y hys hy b b' hb'0 he
    have hpow : h₀ ^ b = y' ^ b' := hv.zpow_eq_of_carries hg₀s.2 hys'.2 hcar₀ hcar'
      hh₀.mem_orientationPreserving hy'.mem_orientationPreserving
      (by rw [conj_zpow, conj_zpow, he])
    refine le_trans ?_ ((infDisplacement_of_dilation hdil').le.trans hle)
    refine le_trans ?_ (hschwarz y hys y' hy's hys' hcar').2
    refine le_of_eq_of_le (congrArg (Φ.length z) ?_)
      (Φ.length_le_elementLength z ⟨(j, y'), hy', hy's⟩)
    exact GluingData.CurveElement.curve_eq_iff.2
      ⟨rfl, 1, one_mem _, b, b', hb0, hb'0, by rw [hpow]; simp⟩
  · exact ⟨h₀, hh₀, hh₀s, rfl, (hschwarz y₀ hs₀ h₀ hh₀s hg₀s hcar₀).1.trans hd₀⟩

end CurveModel

end Kleinian.Gluing
