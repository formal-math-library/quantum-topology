/-
The rank two cusps of a group of Poincaré extensions.
-/
import Canon.Hyperbolic.Cusp
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.Rigidity.Parabolic
import Canon.Lemmas.Hyperbolic.StructureTransport
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Rank two cusps and their horoballs

Let `Γ` be a group of Poincaré extensions which acts freely and properly discontinuously.  Two
commuting independent elements are translations in one coordinate `P`; the translations of `Γ` in
that coordinate form a lattice.  By the inequality of Shimizu and Leutbecher, with a translation
in each of two coordinates, horoballs above the lengths of these translations meet only if an
element carries one centre to the other, and then an element that keeps the centre is a
translation.

## Main results

* `Hyperbolic.exists_cuspCoordinate`: the coordinate of two commuting independent elements.
* `Hyperbolic.lowerLeft_eq_zero_of_horoballs_meet`: meeting high horoballs have one centre.
* `Hyperbolic.exists_eq_translation_of_lowerLeft_eq_zero`: what keeps a centre is a translation.
* `Hyperbolic.exists_cuspLattice`: the translations in a coordinate form a copy of `ℤ²`.
* `Hyperbolic.CompleteStructure.isClosed_proj_image_high`: the images of high closed horoballs
  are closed.
-/

noncomputable section

open Matrix Complex Metric Set
open scoped MatrixGroups

namespace Hyperbolic

open UpperHalfSpace

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- Conjugation keeps proper discontinuity. -/
theorem finite_comap_conj
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (c : UpperHalfSpace) (r : ℝ) :
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace | g ∈ Γ.comap (MulAut.conj h).toMonoidHom ∧
      (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite := by
  refine ((hpd (h c) r).preimage (MulAut.conj h).injective.injOn).subset ?_
  rintro g ⟨hg, _, ⟨x, hx, rfl⟩, hgx⟩
  refine ⟨hg, h (g x), ⟨h x, ?_, ?_⟩, ?_⟩
  · rw [mem_closedBall, h.dist_eq]
    exact mem_closedBall.1 hx
  · show (h * g * h⁻¹) (h x) = _
    simp
  · rw [mem_closedBall, h.dist_eq]
    exact mem_closedBall.1 hgx

/-- A conjugate of a translation, evaluated. -/
theorem conj_translation_smul (P : SL(2, ℂ)) (u : ℂ) (p : UpperHalfSpace) :
    (moebius P * translation u * (moebius P)⁻¹) (P • p) = P • translation u p := by
  show moebius P (translation u ((moebius P)⁻¹ (moebius P p))) = _
  rw [IsometryEquiv.inv_apply_self]
  rfl

variable
  (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
    g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)

include hpd in
/-- Shimizu's inequality for two cusps: with translations by `v` and `w` in the coordinates `P`
and `Q`, the lower left entry `c` of an element seen from `Q` in `P` is zero or
`1 ≤ |c|² |v| |w|`. -/
theorem lowerLeft_eq_zero_or_one_le {P Q M : SL(2, ℂ)} {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hPv : moebius P * translation v * (moebius P)⁻¹ ∈ Γ)
    (hQw : moebius Q * translation w * (moebius Q)⁻¹ ∈ Γ) (hM : moebius M ∈ Γ) :
    (P⁻¹ * M * Q) 1 0 = 0 ∨ 1 ≤ ‖(P⁻¹ * M * Q) 1 0‖ ^ 2 * ‖v‖ * ‖w‖ := by
  set h := P⁻¹ * M * Q with hh
  have hmem : moebius (h * translationMatrix w * h⁻¹) ∈
      Γ.comap (MulAut.conj (moebius P)).toMonoidHom := by
    show moebius P * moebius (h * translationMatrix w * h⁻¹) * (moebius P)⁻¹ ∈ Γ
    have e : moebius P * moebius (h * translationMatrix w * h⁻¹) * (moebius P)⁻¹ =
        moebius M * (moebius Q * translation w * (moebius Q)⁻¹) * (moebius M)⁻¹ := by
      simp only [hh, map_mul, map_inv, moebius_translationMatrix]
      group
    rw [e]
    exact Γ.mul_mem (Γ.mul_mem hM hQw) (Γ.inv_mem hM)
  rcases lower_left_eq_zero_or_one_le_norm_mul (finite_comap_conj hpd (moebius P)) hv
    (show translation v ∈ _ from hPv) hmem with h0 | h1
  · rw [(conj_translationMatrix_apply h w).2.2.1, neg_eq_zero] at h0
    exact Or.inl (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h0).resolve_right hw))
  · rw [(conj_translationMatrix_apply h w).2.2.1, neg_mul, norm_neg, norm_mul, norm_mul,
      norm_pow] at h1
    exact Or.inr (by linarith [mul_right_comm (‖h 1 0‖ ^ 2) ‖w‖ ‖v‖])

include hpd in
/-- **High horoballs meet only with one centre.** If an element carries a point above the height
`T` in the coordinate `Q` to one above `T` in the coordinate `P`, with `T` at least the lengths
of translations in both, then it carries the centre of `Q` to that of `P`. -/
theorem lowerLeft_eq_zero_of_horoballs_meet {P Q M : SL(2, ℂ)} {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hPv : moebius P * translation v * (moebius P)⁻¹ ∈ Γ)
    (hQw : moebius Q * translation w * (moebius Q)⁻¹ ∈ Γ) (hM : moebius M ∈ Γ) {T : ℝ}
    (hvT : ‖v‖ ≤ T) (hwT : ‖w‖ ≤ T) {p q : UpperHalfSpace} (hq : T < q.t) (hp : T < p.t)
    (hMq : M • Q • q = P • p) : (P⁻¹ * M * Q) 1 0 = 0 := by
  by_contra hne
  have hT : 0 < T := (norm_pos_iff.2 hv).trans_le hvT
  have h1 := (lowerLeft_eq_zero_or_one_le hpd hv hw hPv hQw hM).resolve_left hne
  set h := P⁻¹ * M * Q with hh
  have hhq : h • q = p := by rw [hh, mul_smul, mul_smul, hMq, inv_smul_smul]
  have hn : 0 < ‖h 1 0‖ ^ 2 * q.t ^ 2 := by
    have := norm_pos_iff.2 hne
    have := q.t_pos
    positivity
  have ht : p.t * (‖h 1 0‖ ^ 2 * q.t ^ 2) ≤ q.t := by
    have hnn := Complex.normSq_nonneg (h 1 0 * q.z + h 1 1)
    rw [← hhq, smul_t_eq, Complex.normSq_eq_norm_sq (h 1 0), div_mul_eq_mul_div,
      div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hnn) q.t_pos.le
  have h2 : p.t * (‖h 1 0‖ ^ 2 * q.t) ≤ 1 := by
    have := q.t_pos
    nlinarith
  have h3 : ‖h 1 0‖ ^ 2 * ‖v‖ * ‖w‖ < p.t * (‖h 1 0‖ ^ 2 * q.t) := by
    have hc : 0 < ‖h 1 0‖ ^ 2 := by
      have := norm_pos_iff.2 hne
      positivity
    have : ‖v‖ * ‖w‖ < p.t * q.t :=
      (mul_le_mul hvT hwT (norm_nonneg _) hT.le).trans_lt (mul_lt_mul'' hp hq hT.le hT.le)
    nlinarith
  linarith

variable (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)

include hpd hfree in
/-- **What keeps a centre is a translation.** An element of `Γ` whose matrix in the coordinate `P`
is upper triangular is a translation there, if `Γ` has a nonzero translation there. -/
theorem exists_eq_translation_of_lowerLeft_eq_zero {P h : SL(2, ℂ)} {v : ℂ} (hv : v ≠ 0)
    (hPv : moebius P * translation v * (moebius P)⁻¹ ∈ Γ) (h0 : h 1 0 = 0)
    (hmem : moebius P * moebius h * (moebius P)⁻¹ ∈ Γ) :
    ∃ u, moebius h = translation u := by
  set Δ := Γ.comap (MulAut.conj (moebius P)).toMonoidHom
  have hdp := finite_comap_conj hpd (moebius P)
  have hfr : ∀ g ∈ Δ, ∀ p : UpperHalfSpace, g p = p → g = 1 := fun g hg p hgp => by
    have h1 := hfree _ hg (moebius P p) (by
      show moebius P (g ((moebius P)⁻¹ (moebius P p))) = _
      rw [IsometryEquiv.inv_apply_self, hgp])
    exact (MulAut.conj (moebius P)).map_eq_one_iff.1 h1
  have hhΔ : moebius h ∈ Δ := hmem
  obtain ⟨w₀, hw₀, hw₀Δ, hmin⟩ := exists_shortest_translation hdp hv (show translation v ∈ Δ from hPv)
  have hα0 : h 0 0 ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 fun ha => ?_
    have h1 := diag_mul_eq_one_of_lower_left_eq_zero h h0
    rw [ha, zero_mul] at h1
    exact zero_ne_one h1
  have hz : ∀ p, (moebius h p).z =
      h 0 0 ^ 2 * (LinearIsometryEquiv.refl ℝ ℂ) p.z + h 0 0 * h 0 1 :=
    fun p => smul_z_of_lower_left_eq_zero h h0 p
  have ht : ∀ p, (moebius h p).t = ‖h 0 0 ^ 2‖ * p.t := fun p => by
    rw [norm_pow, ← Complex.normSq_eq_norm_sq]
    exact smul_t_of_lower_left_eq_zero h h0 p
  have hn := norm_eq_one_of_affine hw₀ hw₀Δ hmin hhΔ hα0 hz ht
  by_cases hα : h 0 0 ^ 2 = 1
  · refine ⟨h 0 0 * h 0 1, IsometryEquiv.ext fun p => UpperHalfSpace.ext ?_ ?_⟩
    · rw [hz, translation_apply_z, hα]
      simp
    · rw [ht, translation_apply_t, hn, one_mul]
  · refine ⟨0, ?_⟩
    have h1 : moebius h = 1 := by
      have hne : (1 : ℂ) - h 0 0 ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hα)
      refine hfr _ hhΔ (UpperHalfSpace.mk (h 0 0 * h 0 1 / (1 - h 0 0 ^ 2)) 1 one_pos)
        (UpperHalfSpace.ext ?_ (by rw [ht, hn, one_mul]))
      rw [hz]
      show h 0 0 ^ 2 * (h 0 0 * h 0 1 / (1 - h 0 0 ^ 2)) + h 0 0 * h 0 1 =
        h 0 0 * h 0 1 / (1 - h 0 0 ^ 2)
      field_simp
      ring
    rw [h1]
    refine IsometryEquiv.ext fun p => UpperHalfSpace.ext ?_ ?_
    · rw [translation_apply_z, add_zero]; rfl
    · rw [translation_apply_t]; rfl

include hpd hfree in
/-- **The coordinate of a cusp.** Two commuting independent Poincaré extensions in `Γ` are
translations by independent vectors in one coordinate. -/
theorem exists_cuspCoordinate {a b : UpperHalfSpace ≃ᵢ UpperHalfSpace} (ha : a ∈ Γ) (hb : b ∈ Γ)
    (hΓ : Γ ≤ orientationPreserving) (hab : a * b = b * a)
    (hind : ∀ m n : ℤ, a ^ m * b ^ n = 1 → m = 0 ∧ n = 0) :
    ∃ (P : SL(2, ℂ)) (u v : ℂ), LinearIndependent ℝ ![u, v] ∧
      a = moebius P * translation u * (moebius P)⁻¹ ∧
      b = moebius P * translation v * (moebius P)⁻¹ := by
  obtain ⟨A, rfl⟩ := hΓ ha
  obtain ⟨B, rfl⟩ := hΓ hb
  obtain ⟨P, hP⟩ := exists_moebius_eq_conj_translation_of_commute hfree hpd ha hb hab hind
  obtain ⟨v, hv⟩ := exists_eq_translation_of_commute_translation (K := P⁻¹ * B * P) one_ne_zero (by
    rw [map_mul, map_mul, map_inv]
    have h1 : translation 1 = (moebius P)⁻¹ * moebius A * moebius P := by rw [hP]; group
    rw [h1]
    calc (moebius P)⁻¹ * moebius B * moebius P * ((moebius P)⁻¹ * moebius A * moebius P)
        = (moebius P)⁻¹ * (moebius B * moebius A) * moebius P := by group
      _ = (moebius P)⁻¹ * (moebius A * moebius B) * moebius P := by rw [hab]
      _ = _ := by group)
  have hB : moebius B = moebius P * translation v * (moebius P)⁻¹ := by
    rw [← hv, map_mul, map_mul, map_inv]
    group
  refine ⟨P, 1, v, ?_, hP, hB⟩
  have him : ((1 : ℂ) * (starRingEnd ℂ) v).im ≠ 0 := by
    intro h0
    obtain ⟨m, n, hn, hmn⟩ := exists_zsmul_add_zsmul_eq_zero_of_conj_translation_mem hpd
      (moebius P) one_ne_zero (hP ▸ ha) (hB ▸ hb) h0
    refine hn (hind m n ?_).2
    rw [hP, hB, conj_zpow, conj_zpow, translation_zpow, translation_zpow]
    calc moebius P * translation (m * 1) * (moebius P)⁻¹ *
          (moebius P * translation (n * v) * (moebius P)⁻¹)
        = moebius P * (translation (m * 1) * translation (n * v)) * (moebius P)⁻¹ := by group
      _ = 1 := by
        rw [← translation_add, hmn]
        have h00 : translation 0 = 1 := IsometryEquiv.ext fun p => UpperHalfSpace.ext
          (by rw [translation_apply_z, add_zero]; rfl) (by rw [translation_apply_t]; rfl)
        rw [h00]
        group
  rw [LinearIndependent.pair_iff]
  intro s t hst
  rw [Complex.real_smul, Complex.real_smul, mul_one] at hst
  have hi := congrArg Complex.im hst
  simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_im, zero_add] at hi
  simp only [one_mul, conj_im, ne_eq, neg_eq_zero] at him
  have ht0 : t = 0 := (mul_eq_zero.1 hi).resolve_right him
  subst ht0
  simpa using hst

include hpd in
/-- **The lattice of a cusp.** The translations of `Γ` in a coordinate in which it has two
independent ones form a group isomorphic to `ℤ²`. -/
theorem exists_cuspLattice {P : SL(2, ℂ)} {u v : ℂ} (huv : LinearIndependent ℝ ![u, v])
    (hu : moebius P * translation u * (moebius P)⁻¹ ∈ Γ)
    (hv : moebius P * translation v * (moebius P)⁻¹ ∈ Γ) :
    ∃ H : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace), H ≤ Γ ∧
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) ∧
      ∀ w, moebius P * translation w * (moebius P)⁻¹ ∈ Γ →
        moebius P * translation w * (moebius P)⁻¹ ∈ H := by
  have hadd : ∀ x y : ℂ, moebius P * translation (x + y) * (moebius P)⁻¹ =
      moebius P * translation x * (moebius P)⁻¹ * (moebius P * translation y * (moebius P)⁻¹) :=
    fun x y => by rw [translation_add]; group
  let f : Multiplicative ℂ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
    MonoidHom.mk' (fun x => moebius P * translation x.toAdd * (moebius P)⁻¹) fun x y => hadd _ _
  let L : Submodule ℤ ℂ := (Subgroup.toAddSubgroup' (Γ.comap f)).toIntSubmodule
  have hLmem : ∀ x : ℂ, x ∈ L ↔ moebius P * translation x * (moebius P)⁻¹ ∈ Γ := fun x => Iff.rfl
  have hdisc : DiscreteTopology L := by
    refine discreteTopology_iff_isOpen_singleton_zero.2 ?_
    have hfin : ({x : ℂ | x ∈ L ∧ ‖x‖ ≤ 1 ∧ x ≠ 0}).Finite := by
      refine (((finite_comap_conj hpd (moebius P)) basePoint 2).preimage
        translation_injective.injOn).subset ?_
      rintro x ⟨hx, hle, -⟩
      refine ⟨hx, translation x basePoint, ⟨basePoint, mem_closedBall_self two_pos.le, rfl⟩, ?_⟩
      rw [mem_closedBall, dist_comm, ← moebius_translationMatrix]
      refine (dist_basePoint_smul_le (translationMatrix x)).trans ?_
      have e : normSq (translationMatrix x 0 0) + normSq (translationMatrix x 0 1) +
          normSq (translationMatrix x 1 0) + normSq (translationMatrix x 1 1) = 2 + ‖x‖ ^ 2 := by
        simp [translationMatrix, Complex.normSq_eq_norm_sq]
        ring
      rw [e]
      nlinarith [norm_nonneg x]
    have hpre : ({0} : Set L) = Subtype.val ⁻¹'
        (Metric.ball 0 1 \ {x : ℂ | x ∈ L ∧ ‖x‖ ≤ 1 ∧ x ≠ 0}) := by
      ext ⟨x, hx⟩
      simp only [mem_singleton_iff, mem_preimage, mem_sdiff, mem_ball_zero_iff, mem_ofPred_eq,
        not_and, not_not, Submodule.mk_eq_zero]
      exact ⟨by rintro rfl; simp, fun h => h.2 hx h.1.le⟩
    rw [hpre]
    exact (Metric.isOpen_ball.sdiff hfin.isClosed).preimage continuous_subtype_val
  have hspan : Submodule.span ℝ (L : Set ℂ) = ⊤ := by
    have h2 := huv.span_eq_top_of_card_eq_finrank (by simp [Complex.finrank_real_complex])
    refine eq_top_iff.2 (h2 ▸ Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hu
    · exact hv
  have : IsZLattice ℝ L := ⟨hspan⟩
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  have hrank : Module.finrank ℤ L = 2 := by
    rw [ZLattice.rank ℝ L, Complex.finrank_real_complex]
  obtain ⟨e⟩ : Nonempty (L ≃ₗ[ℤ] ℤ × ℤ) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by rw [hrank]; simp)
  have hinj : Function.Injective f := fun x y hxy =>
    Multiplicative.toAdd.injective (translation_injective
      (mul_left_cancel (mul_right_cancel (show moebius P * translation x.toAdd * (moebius P)⁻¹ =
        moebius P * translation y.toAdd * (moebius P)⁻¹ from hxy))))
  refine ⟨(Γ.comap f).map f, Subgroup.map_comap_le _ _,
    ⟨((Subgroup.equivMapOfInjective _ f hinj).symm).trans ?_⟩, fun w hw => ⟨_, hw, rfl⟩⟩
  exact
    { toFun := fun x => Multiplicative.ofAdd (e ⟨x.1.toAdd, x.2⟩)
      invFun := fun y => ⟨Multiplicative.ofAdd (e.symm y.toAdd : ℂ), (e.symm y.toAdd).2⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      map_mul' := fun x y => by
        rw [← ofAdd_add, ← map_add]
        rfl }

omit hpd hfree in
/-- **High closed horoballs have closed images**, if the translates of the horoball of height `T`
that meet it are the horoball itself and `T < T'`. -/
theorem CompleteStructure.isClosed_proj_image_high {X : Type*} [TopologicalSpace X]
    (S : CompleteStructure X) (P : SL(2, ℂ)) {T T' : ℝ} (hT : 0 < T) (hTT : T < T')
    (hinv : ∀ γ ∈ S.Γ, ∀ p q : UpperHalfSpace, T < p.t → T < q.t → γ (P • p) = P • q →
      ∀ x : UpperHalfSpace, (P⁻¹ • γ (P • x)).t = x.t) :
    IsClosed (S.proj '' ((fun p => P • p) '' {p | T' ≤ p.t})) := by
  rw [← S.proj_isQuotientCoveringMap.toIsQuotientMap.isClosed_preimage]
  refine isClosed_of_closure_subset fun x hx => ?_
  set δ := Real.log (T' / T) / 2 with hδ
  have hδ0 : 0 < δ := half_pos (Real.log_pos (by rwa [one_lt_div hT]))
  -- near a point of height at least `T'` the height exceeds `T`
  have hnear : ∀ p q : UpperHalfSpace, T' ≤ p.t → dist p q < 2 * δ → T < q.t := fun p q hp hd => by
    have h1 := t_le_mul_exp_dist p q
    have h2 : q.t * Real.exp (dist p q) < q.t * (T' / T) := by
      refine mul_lt_mul_of_pos_left ?_ q.t_pos
      calc Real.exp (dist p q) < Real.exp (2 * δ) := Real.exp_lt_exp.2 hd
        _ = T' / T := by rw [hδ, mul_div_cancel₀ _ two_ne_zero, Real.exp_log (div_pos (hT.trans hTT) hT)]
    have h3 := (hp.trans h1).trans_lt h2
    rw [mul_div_assoc', lt_div_iff₀ hT] at h3
    nlinarith [hT.trans hTT]
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx δ hδ0
  obtain ⟨_, ⟨p, hp, rfl⟩, hpy⟩ := hy
  obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 hpy
  -- the other translates near `x` have the same heights in the coordinate of this one
  have hh : ∀ z ∈ S.proj ⁻¹' (S.proj '' ((fun p => P • p) '' {p | T' ≤ p.t})), dist x z < δ →
      T' ≤ (P⁻¹ • γ⁻¹ z).t := by
    rintro z ⟨_, ⟨q, hq, rfl⟩, hqz⟩ hxz
    obtain ⟨η, hη, rfl⟩ := S.proj_eq_iff_exists_mem.1 hqz
    set w := P⁻¹ • γ⁻¹ (η (P • q))
    have hw : γ (P • w) = η (P • q) := by rw [smul_inv_smul, IsometryEquiv.apply_inv_self]
    have hd : dist p w < 2 * δ := by
      rw [← dist_smul P p w, ← γ.dist_eq, hw, hγp]
      linarith [dist_triangle y x (η (P • q)), dist_comm x y]
    have hmem : γ⁻¹ * η ∈ S.Γ := S.Γ.mul_mem (S.Γ.inv_mem hγ) hη
    have hTq : T < q.t := hTT.trans_le hq
    have h4 := hinv _ hmem q w hTq (hnear p w hp hd) (by
      show γ⁻¹ (η (P • q)) = _
      rw [smul_inv_smul]) q
    exact le_of_le_of_eq hq h4.symm
  have hcl : IsClosed {z : UpperHalfSpace | T' ≤ (P⁻¹ • γ⁻¹ z).t} := by
    refine isClosed_le continuous_const ?_
    exact ((continuous_snd.comp continuous_subtype_val).comp
      ((moebius P⁻¹).continuous.comp (γ⁻¹).continuous))
  have hx' : T' ≤ (P⁻¹ • γ⁻¹ x).t := by
    have h5 : x ∈ closure (S.proj ⁻¹' (S.proj '' ((fun p => P • p) '' {p | T' ≤ p.t})) ∩
        ball x δ) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨z, hz, hzd⟩ := Metric.mem_closure_iff.1 hx (min ε δ) (lt_min hε hδ0)
      exact ⟨z, ⟨hz, by rw [mem_ball, dist_comm]; exact hzd.trans_le (min_le_right _ _)⟩,
        hzd.trans_le (min_le_left _ _)⟩
    exact (closure_minimal (fun z hz => hh z hz.1 (by rw [dist_comm]; exact hz.2)) hcl) h5
  exact ⟨_, ⟨_, hx', rfl⟩, by
    show S.proj (P • P⁻¹ • γ⁻¹ x) = _
    rw [smul_inv_smul, S.proj_apply_of_mem (S.Γ.inv_mem hγ)]⟩

end Hyperbolic

end
