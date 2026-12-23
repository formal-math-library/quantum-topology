/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.TorusExtension
import Canon.Lemmas.Lie.CompactStrata.CentralizerCharacter
import Canon.Lemmas.Lie.CompactStrata.ProjectiveModule

/-!
# Linear lifts of projective representations

A projective unitary representation `r` of the component of the centraliser of a torus point,
lifted on the torus by a periodic homomorphism `U`, is linear when the determinant of `U` is a
weight that vanishes at the coroots of the centraliser: the elements over `g` with determinant
the character of that weight at `g` form a finite central extension of the component, in which
conjugate elements over the torus are conjugate by normalisers of the torus, so the conjugates of
the lifts of the torus form a section, which is multiplicative as the component is connected.

## Main results

* `LieStrata.IsCompactFrame.exists_componentLift`: the linear lift.
-/

open NormedSpace Module LieAlgebra
open scoped Matrix.Norms.L2Operator Matrix Topology

noncomputable section

namespace LieStrata

variable {δ : Type*} [Fintype δ] [DecidableEq δ]

/-- A matrix whose conjugation is trivial is a scalar. -/
theorem eq_smul_one_of_conj_eq {Q : Matrix δ δ ℂ} (hQ : Q ∈ Matrix.unitaryGroup δ ℂ)
    (h : ∀ M, Q * M * star Q = M) (i : δ) : Q = Q i i • 1 := by
  have hc : ∀ M, Q * M = M * Q := fun M => by
    have h1 := congrArg (· * Q) (h M)
    simp only [mul_assoc, Matrix.mem_unitaryGroup_iff'.1 hQ, mul_one] at h1
    exact h1
  ext a c
  have h1 := congrFun (congrFun (hc (Matrix.single c i 1)) a) i
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single c (fun x _ hx => by simp [Ne.symm hx]) (by simp),
    Finset.sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    at h1
  simp only [Matrix.single_apply, and_true, if_true, mul_one] at h1
  rw [h1, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hac : a = c
  · simp [hac]
  · simp [hac, Ne.symm hac]

omit [DecidableEq δ] in
/-- A continuous map of a preconnected space with values in a finite set is constant. -/
theorem apply_eq_of_finite {Z Y : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    [TopologicalSpace Y] [T1Space Y] {f : Z → Y} (hf : Continuous f)
    (hfin : (Set.range f).Finite) (z z' : Z) : f z = f z' := by
  have := hfin.to_subtype
  exact congrArg Subtype.val (PreconnectedSpace.constant (f := Set.rangeFactorization f)
    inferInstance (hf.subtype_mk _) (x := z) (y := z'))

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {τ : L →ₛₗ[starRingEnd ℂ] L}

namespace IsCompactFrame

variable (hF : IsCompactFrame G φ b τ)
include hF

/-- **The linear lift.** -/
theorem exists_componentLift [Nonempty δ] (x : ι → ℝ)
    (r : Matrix n n ℂ → Matrix δ δ ℂ) (U : (ι → ℝ) → Matrix δ δ ℂ) (y : ι → ℤ)
    (hru : ∀ g ∈ centralizerComponent φ τ (torusPoint b φ x), r g ∈ Matrix.unitaryGroup δ ℂ)
    (hrm : ∀ g ∈ centralizerComponent φ τ (torusPoint b φ x),
      ∀ h ∈ centralizerComponent φ τ (torusPoint b φ x), ∃ z : ℂ, r (g * h) = z • (r g * r h))
    (hrc : ∀ M, ContinuousOn (fun g => r g * M * star (r g))
      (centralizerComponent φ τ (torusPoint b φ x) : Set (Matrix n n ℂ)))
    (hUc : Continuous U) (hUu : ∀ z, U z ∈ Matrix.unitaryGroup δ ℂ)
    (hUa : ∀ z z', U (z + z') = U z * U z') (hUi : ∀ z, IsIntegral z → U z = 1)
    (hrt : ∀ z, ∃ c : ℂ, r (torusPoint b φ z) = c • U z)
    (hUd : ∀ z, (U z).det = weightCharacter y z)
    (hy : ∀ β ∈ integralRoots b x,
      weightForm y (hF.alcoveSystem.coroot (rootForm b β)) = 0) :
    ∃ f : Matrix n n ℂ → Matrix δ δ ℂ,
      ContinuousOn f (centralizerComponent φ τ (torusPoint b φ x) : Set (Matrix n n ℂ)) ∧
      (∀ g ∈ centralizerComponent φ τ (torusPoint b φ x),
        ∀ h ∈ centralizerComponent φ τ (torusPoint b φ x), f (g * h) = f g * f h) ∧
      ∀ k ∈ centralizerComponent φ τ (torusPoint b φ x), ∀ z,
        f (k * torusPoint b φ z * k.adjugate) = r k * U z * star (r k) := by
  classical
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  set K := centralizerComponent φ τ (torusPoint b φ x)
  obtain ⟨d, hdc, hdm, hdt⟩ := hF.exists_componentCharacter x y hy
  have hd1 : d 1 = 1 := by
    rw [← torusPoint_zero (b := b) (φ := φ), hdt, weightCharacter_apply_zero]
  have hKG : ∀ {g}, g ∈ K → g ∈ G := fun h => hF.centralizerComponent_le _ h
  have hnorm : ∀ (c : ℂ) (A B : Matrix δ δ ℂ), A ∈ Matrix.unitaryGroup δ ℂ →
      B ∈ Matrix.unitaryGroup δ ℂ → A = c • B → starRingEnd ℂ c * c = 1 := by
    intro c A B hA hB hAB
    have h := Matrix.mem_unitaryGroup_iff'.1 hA
    rw [hAB, star_smul, smul_mul_smul_comm, Matrix.mem_unitaryGroup_iff'.1 hB] at h
    have h1 := congrFun (congrFun h (Classical.arbitrary δ)) (Classical.arbitrary δ)
    simpa using h1
  have hconj : ∀ (c : ℂ) (A B : Matrix δ δ ℂ), A ∈ Matrix.unitaryGroup δ ℂ →
      B ∈ Matrix.unitaryGroup δ ℂ → A = c • B → ∀ M, A * M * star A = B * M * star B := by
    intro c A B hA hB hAB M
    rw [hAB, star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_comm c (star c), Complex.star_def, hnorm c A B hA hB hAB, one_smul]
  -- the extension
  let E : Submonoid (Matrix n n ℂ × Matrix δ δ ℂ) :=
    { carrier := {p | (p.1 ∈ K ∧ p.2 ∈ Matrix.unitaryGroup δ ℂ) ∧ p.2.det = d p.1 ∧
        ∀ M, p.2 * M * star p.2 = r p.1 * M * star (r p.1)}
      one_mem' := by
        obtain ⟨c, hc⟩ := hrt 0
        rw [torusPoint_zero, hUi 0 IsIntegral.zero] at hc
        refine ⟨⟨one_mem K, one_mem _⟩, by rw [Prod.snd_one, Prod.fst_one, Matrix.det_one, hd1],
          fun M => ?_⟩
        exact (hconj c _ _ (hru 1 (one_mem K)) (one_mem _) hc M).symm
      mul_mem' := by
        rintro ⟨g, Q⟩ ⟨g', Q'⟩ ⟨⟨hg, hQ⟩, hd, hM⟩ ⟨⟨hg', hQ'⟩, hd', hM'⟩
        refine ⟨⟨mul_mem hg hg', mul_mem hQ hQ'⟩, ?_, fun M => ?_⟩
        · show (Q * Q').det = d (g * g')
          rw [Matrix.det_mul, hd, hd', hdm g hg g' hg']
        · obtain ⟨c, hc⟩ := hrm g hg g' hg'
          show Q * Q' * M * star (Q * Q') = r (g * g') * M * star (r (g * g'))
          rw [hconj c _ _ (hru _ (mul_mem hg hg')) (mul_mem (hru g hg) (hru g' hg')) hc,
            star_mul, star_mul, show Q * Q' * M * (star Q' * star Q) =
              Q * (Q' * M * star Q') * star Q by simp only [mul_assoc], hM', hM]
          simp only [mul_assoc] }
  have hEinv : ∀ p ∈ E, (p.1.adjugate, star p.2) ∈ E := by
    rintro ⟨g, Q⟩ ⟨⟨hg, hQ⟩, hd, hM⟩
    have hg' := hF.adjugate_mem_centralizerComponent hg
    refine ⟨⟨hg', Unitary.star_mem hQ⟩, ?_, fun M => ?_⟩
    · show (star Q).det = d g.adjugate
      have h1 : d g.adjugate * d g = 1 := by
        rw [← hdm _ hg' g hg, hF.adjugate_mul (hKG hg), hd1]
      have h2 : (star Q).det * Q.det = 1 := by
        rw [← Matrix.det_mul, Matrix.mem_unitaryGroup_iff'.1 hQ, Matrix.det_one]
      rw [← hd] at h1
      exact left_inv_eq_right_inv h2 (by rw [mul_comm]; exact h1)
    · obtain ⟨c, hc⟩ := hrm g hg _ hg'
      obtain ⟨c₀, hc₀⟩ := hrt 0
      rw [torusPoint_zero, hUi 0 IsIntegral.zero] at hc₀
      rw [hF.mul_adjugate (hKG hg)] at hc
      have key : ∀ M, r g * (r g.adjugate * M * star (r g.adjugate)) * star (r g) = M := fun M => by
        have h := hconj c _ _ (hru 1 (one_mem K)) (mul_mem (hru g hg) (hru _ hg')) hc M
        rw [hconj c₀ _ _ (hru 1 (one_mem K)) (one_mem _) hc₀ M, star_one, mul_one, one_mul,
          star_mul] at h
        simp only [mul_assoc] at h ⊢
        exact h.symm
      have h3 := congrArg (fun Y => star Q * Y * Q) (key M)
      simp only [← hM, star_star] at h3 ⊢
      rw [← h3]
      simp only [← mul_assoc, Matrix.mem_unitaryGroup_iff'.1 hQ, one_mul]
      rw [mul_assoc _ (star Q) Q, Matrix.mem_unitaryGroup_iff'.1 hQ, mul_one]
  let : Group E :=
    { (inferInstance : Monoid E) with
      inv := fun p => ⟨((p : Matrix n n ℂ × Matrix δ δ ℂ).1.adjugate,
        star (p : Matrix n n ℂ × Matrix δ δ ℂ).2), hEinv p p.2⟩
      inv_mul_cancel := fun p => Subtype.ext (Prod.ext (hF.adjugate_mul (hKG p.2.1.1))
        (Matrix.mem_unitaryGroup_iff'.1 p.2.1.2)) }
  have : IsTopologicalGroup E :=
    { continuous_mul := continuous_mul
      continuous_inv := Topology.IsInducing.subtypeVal.continuous_iff.2
        (show Continuous fun p : E => ((p : Matrix n n ℂ × Matrix δ δ ℂ).1.adjugate,
            star (p : Matrix n n ℂ × Matrix δ δ ℂ).2) from
          (continuous_fst.comp continuous_subtype_val).matrix_adjugate.prodMk
            (continuous_snd.comp continuous_subtype_val).star) }
  have hKu : IsCompact
      ((K : Set (Matrix n n ℂ)) ×ˢ (Matrix.unitaryGroup δ ℂ : Set (Matrix δ δ ℂ))) :=
    (hF.isCompact_centralizerComponent _).prod Gauge.isCompact_unitaryGroup
  have hEc : IsCompact (E : Set (Matrix n n ℂ × Matrix δ δ ℂ)) := by
    refine hKu.of_isClosed_subset ?_ fun p hp => hp.1
    set S := (K : Set (Matrix n n ℂ)) ×ˢ (Matrix.unitaryGroup δ ℂ : Set (Matrix δ δ ℂ))
    have hmaps : Set.MapsTo Prod.fst S (K : Set (Matrix n n ℂ)) := fun p hp => hp.1
    have h1 : IsClosed {p ∈ S | p.2.det = d p.1} :=
      hKu.isClosed.isClosed_eq continuous_snd.matrix_det.continuousOn
        (hdc.comp continuous_fst.continuousOn hmaps)
    have h2 : ∀ M, IsClosed {p ∈ S | p.2 * M * star p.2 = r p.1 * M * star (r p.1)} := fun M =>
      hKu.isClosed.isClosed_eq
        ((continuous_snd.mul continuous_const).mul continuous_snd.star).continuousOn
        ((hrc M).comp continuous_fst.continuousOn hmaps)
    have heq : (E : Set (Matrix n n ℂ × Matrix δ δ ℂ)) = {p ∈ S | p.2.det = d p.1} ∩
        ⋂ M, {p ∈ S | p.2 * M * star p.2 = r p.1 * M * star (r p.1)} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_sep_iff]
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun M => ⟨h.1, h.2.2 M⟩⟩,
        fun h => ⟨h.1.1, h.1.2, fun M => (h.2 M).2⟩⟩
    rw [heq]
    exact h1.inter (isClosed_iInter h2)
  have : CompactSpace E := isCompact_iff_compactSpace.1 hEc
  let p : E →* Matrix n n ℂ := (MonoidHom.fst _ _).comp E.subtype
  let W : E →* Matrix δ δ ℂ := (MonoidHom.snd _ _).comp E.subtype
  have hlift : ∀ g ∈ K, ∃ e : E, p e = g ∧ ∃ c : ℂ, W e = c • r g := by
    intro g hg
    have hu := hru g hg
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (d g / (r g).det)
      (Fintype.card_pos (α := δ))
    have hdet1 : ∀ A ∈ Matrix.unitaryGroup δ ℂ, ‖A.det‖ = 1 := fun A hA => by
      have h := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff'.1 hA)
      rw [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
        Complex.star_def, Complex.conj_mul'] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h)
    obtain ⟨k, hk, z, hkz⟩ := hF.exists_conj_torusPoint_centralizerComponent
      (c := torusPoint b φ x) (fun v => (hF.commute_torusDir x v).exp_left) hg
    have hdn : ‖d g‖ = 1 := by
      have hk' := hF.adjugate_mem_centralizerComponent hk
      have ht := hF.torusPoint_mem_centralizerComponent x z
      rw [← hkz, hdm _ (mul_mem hk ht) _ hk', hdm _ hk _ ht, mul_right_comm, ← hdm _ hk _ hk',
        hF.mul_adjugate (hKG hk), hd1, one_mul, hdt, ← hUd]
      exact hdet1 _ (hUu z)
    have hc1 : ‖c‖ = 1 := by
      have h := congrArg (fun a => ‖a‖) hc
      simp only [norm_pow, norm_div, hdet1 _ hu, hdn, div_one] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).1 h
    have hcu : c • r g ∈ Matrix.unitaryGroup δ ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', star_smul, smul_mul_smul_comm,
        Matrix.mem_unitaryGroup_iff'.1 hu, Complex.star_def, Complex.conj_mul', hc1]
      simp
    refine ⟨⟨(g, c • r g), ⟨hg, hcu⟩, ?_, hconj c _ _ hcu hu rfl⟩, rfl, c, rfl⟩
    show (c • r g).det = d g
    rw [Matrix.det_smul, hc, div_mul_cancel₀ _ fun h => by
      have := hdet1 _ hu
      rw [h, norm_zero] at this
      exact zero_ne_one this]
  have hker : ∀ k : E, p k = 1 → ∀ i, W k = (W k i i) • 1 := by
    intro k hk i
    obtain ⟨c₀, hc₀⟩ := hrt 0
    rw [torusPoint_zero, hUi 0 IsIntegral.zero] at hc₀
    refine eq_smul_one_of_conj_eq k.2.1.2 (fun M => ?_) i
    have h := k.2.2.2 M
    rw [show (k : Matrix n n ℂ × Matrix δ δ ℂ).1 = 1 from hk,
      hconj c₀ _ _ (hru 1 (one_mem K)) (one_mem _) hc₀ M, star_one, mul_one, one_mul] at h
    exact h
  set i₀ := Classical.arbitrary δ
  have hE : IsComponentExtension b φ τ x p (fun k => W k i₀ i₀) W :=
    { continuous_proj := continuous_fst.comp continuous_subtype_val
      range_proj := by
        ext g
        exact ⟨fun ⟨e, he⟩ => he ▸ e.2.1.1, fun hg => (hlift g hg).imp fun e he => he.1⟩
      continuous_rep := continuous_snd.comp continuous_subtype_val
      twisted_rep := fun k hk => hker k hk i₀
      faithful := fun k hk hW => Subtype.ext (Prod.ext hk hW) }
  -- the kernel is finite, so a continuous family in it is constant
  have hfin : {k : E | p k = 1}.Finite := by
    refine Set.Finite.of_finite_image (f := fun k : E => W k i₀ i₀) ?_ ?_
    · refine (Polynomial.nthRoots (Fintype.card δ) (1 : ℂ)).toFinset.finite_toSet.subset ?_
      rintro _ ⟨k, hk, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_nthRoots Fintype.card_pos]
      have h := k.2.2.1
      rw [show (k : Matrix n n ℂ × Matrix δ δ ℂ).1 = 1 from hk, hd1,
        show (k : Matrix n n ℂ × Matrix δ δ ℂ).2 = _ from hker _ hk i₀,
        Matrix.det_smul, Matrix.det_one, mul_one] at h
      exact h
    · intro k hk k' hk' h
      refine Subtype.ext (Prod.ext (hk.trans hk'.symm) ?_)
      show W k = W k'
      rw [hker _ hk i₀, hker _ hk' i₀]
      exact congrArg (· • (1 : Matrix δ δ ℂ)) h
  have hcmem := hF.torusPoint_mem_centralizerComponent x
  let T : (ι → ℝ) → E := fun z => ⟨(torusPoint b φ z, U z), ⟨hcmem z, hUu z⟩,
    (hUd z).trans (hdt z).symm, by
      obtain ⟨c, hc⟩ := hrt z
      exact fun M => (hconj c _ _ (hru _ (hcmem z)) (hUu z) hc M).symm⟩
  have hTc : Continuous T := (continuous_torusPoint.prodMk hUc).subtype_mk _
  have hU0 : U 0 = 1 := hUi 0 IsIntegral.zero
  -- conjugate lifts of torus points agree
  have hfun : ∀ k ∈ K, ∀ z z', k * torusPoint b φ z * k.adjugate = torusPoint b φ z' →
      r k * U z * star (r k) = U z' := by
    intro k hk z z' hkz
    obtain ⟨e, he, -⟩ := hlift k hk
    have hpe : ∀ e' : E, p e'⁻¹ = (p e').adjugate := fun _ => rfl
    have ht' : e * T z * e⁻¹ ∈ hF.torusLifts p := ⟨z', by rw [map_mul, map_mul, hpe, he]; exact hkz⟩
    obtain ⟨m, A, hA, hm⟩ :=
      hF.exists_conj_normalizer hE (t := T z) ⟨z, rfl⟩ ht' rfl
    have hmG := hKG m.2.1.1
    have hpm : ∀ v, p m * torusPoint b φ v * (p m).adjugate = torusPoint b φ (A v) :=
      fun v => hF.conj_torusPoint hmG hA v
    let D : ℝ → E := fun s => m * T (s • z) * m⁻¹ * (T (s • A z))⁻¹
    have hD : Continuous D := by
      refine ((continuous_const.mul ?_).mul continuous_const).mul ?_
      · exact hTc.comp (continuous_id.smul continuous_const)
      · exact continuous_inv.comp (hTc.comp (continuous_id.smul continuous_const))
    have hDp : ∀ s, p (D s) = 1 := fun s => by
      simp only [D, map_mul, hpe]
      show p m * torusPoint b φ (s • z) * (p m).adjugate * (torusPoint b φ (s • A z)).adjugate = 1
      rw [hpm, map_smul]
      exact hF.mul_adjugate (hF.torusPoint_mem _)
    have hD1 : D 1 = 1 := by
      rw [apply_eq_of_finite hD (hfin.subset (Set.range_subset_iff.2 hDp)) 1 0]
      have h0 : T 0 = 1 := Subtype.ext (Prod.ext torusPoint_zero hU0)
      simp [D, h0]
    have h1 : m * T z * m⁻¹ = T (A z) := by
      have := eq_of_mul_inv_eq_one hD1
      simpa using this
    have hint : IsIntegral (A z - z') := by
      refine (hF.torusPoint_eq_one_iff _).1 ?_
      have h2 : torusPoint b φ (A z) = torusPoint b φ z' := by
        have h3 := congrArg p (h1.symm.trans hm)
        simp only [map_mul, hpe, he] at h3
        exact h3.trans hkz
      have h4 : torusPoint b φ (A z - z') * torusPoint b φ z' = torusPoint b φ z' := by
        rw [← hF.torusPoint_add, sub_add_cancel, h2]
      have h5 := congrArg (fun M => M * (torusPoint b φ z').adjugate) h4
      simpa only [mul_assoc, hF.mul_adjugate (hF.torusPoint_mem z'), mul_one] using h5
    have hUeq : U (A z) = U z' := by
      rw [show A z = (A z - z') + z' by abel, hUa, hUi _ hint, one_mul]
    have hQ : W (e * T z * e⁻¹) = U z' := by
      rw [← hm, h1]
      exact hUeq
    have hMe := e.2.2.2 (U z)
    rw [show ((e : E) : Matrix n n ℂ × Matrix δ δ ℂ).1 = k from he] at hMe
    rw [← hMe]
    exact hQ
  -- the section
  choose! kf hkf zf hzf using fun g (hg : g ∈ K) =>
    hF.exists_conj_torusPoint_centralizerComponent (c := torusPoint b φ x)
      (fun v => (hF.commute_torusDir x v).exp_left) hg
  let f : Matrix n n ℂ → Matrix δ δ ℂ := fun g => r (kf g) * U (zf g) * star (r (kf g))
  have hformula : ∀ k ∈ K, ∀ z, f (k * torusPoint b φ z * k.adjugate) = r k * U z * star (r k) := by
    intro k hk z
    set g := k * torusPoint b φ z * k.adjugate with hg
    have hgK : g ∈ K :=
      mul_mem (mul_mem hk (hcmem z)) (hF.adjugate_mem_centralizerComponent hk)
    set k' := kf g
    have hk' : k' ∈ K := hkf g hgK
    have hk'a := hF.adjugate_mem_centralizerComponent hk'
    have h3 : (k'.adjugate * k) * torusPoint b φ z * (k'.adjugate * k).adjugate =
        torusPoint b φ (zf g) := by
      have hadj : k'.adjugate.adjugate = k' := left_inv_eq_right_inv
        (hF.adjugate_mul (hF.adjugate_mem (hKG hk'))) (hF.adjugate_mul (hKG hk'))
      rw [Matrix.adjugate_mul_distrib, hadj]
      calc k'.adjugate * k * torusPoint b φ z * (k.adjugate * k')
          = k'.adjugate * g * k' := by simp only [hg, mul_assoc]
        _ = k'.adjugate * (k' * torusPoint b φ (zf g) * k'.adjugate) * k' := by rw [hzf g hgK]
        _ = _ := by
          simp only [← mul_assoc, hF.adjugate_mul (hKG hk'), one_mul]
          rw [mul_assoc, hF.adjugate_mul (hKG hk'), mul_one]
    have h4 := hfun _ (mul_mem hk'a hk) z (zf g) h3
    obtain ⟨e, he, c, hc⟩ := hlift k' hk'
    have hu' := hru k' hk'
    obtain ⟨c₂, hc₂⟩ := hrm k' hk' _ (mul_mem hk'a hk)
    rw [show k' * (k'.adjugate * k) = k by
      rw [← mul_assoc, hF.mul_adjugate (hKG hk'), one_mul]] at hc₂
    show r k' * U (zf g) * star (r k') = _
    rw [hconj c₂ _ _ (hru k hk) (mul_mem hu' (hru _ (mul_mem hk'a hk))) hc₂, ← h4, star_mul]
    simp only [mul_assoc]
  have hfE : ∀ g ∈ K, (g, f g) ∈ E := by
    intro g hg
    obtain ⟨e, he, c, hc⟩ := hlift _ (hkf g hg)
    have hmem := (e * T (zf g) * e⁻¹).2
    have hM := e.2.2.2 (U (zf g))
    rw [show ((e : E) : Matrix n n ℂ × Matrix δ δ ℂ).1 = kf g from he] at hM
    convert hmem using 1
    refine Prod.ext ?_ hM.symm
    show g = p e * torusPoint b φ (zf g) * (p e).adjugate
    rw [he, hzf g hg]
  have hfc : ContinuousOn f (K : Set (Matrix n n ℂ)) := by
    refine continuousOn_of_isCompact_graph ?_
    have himg : (fun g => (g, f g)) '' (K : Set (Matrix n n ℂ)) =
        (fun q : Matrix n n ℂ × (ι → ℝ) => (q.1 * torusPoint b φ q.2 * q.1.adjugate,
          r q.1 * U q.2 * star (r q.1))) ''
          ((K : Set (Matrix n n ℂ)) ×ˢ Set.univ.pi fun _ => Set.Icc 0 1) := by
      ext q
      constructor
      · rintro ⟨g, hg, rfl⟩
        refine ⟨(kf g, fun j => Int.fract (zf g j)),
          ⟨hkf g hg, fun j _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, ?_⟩
        have hUf : U (fun j => Int.fract (zf g j)) = U (zf g) := by
          conv_rhs => rw [show zf g = (fun j => Int.fract (zf g j)) + fun j => (⌊zf g j⌋ : ℝ) from
            funext fun j => by simp [Int.fract_add_floor], hUa, hUi _ fun j => ⟨_, rfl⟩, mul_one]
        simp only [hF.torusPoint_fract, hUf]
        exact Prod.ext (hzf g hg) rfl
      · rintro ⟨⟨k, z⟩, ⟨hk, -⟩, rfl⟩
        exact ⟨_, mul_mem (mul_mem hk (hcmem z)) (hF.adjugate_mem_centralizerComponent hk),
          Prod.ext rfl (hformula k hk z)⟩
    rw [himg]
    refine ((hF.isCompact_centralizerComponent _).prod
      (isCompact_univ_pi fun _ => isCompact_Icc)).image_of_continuousOn ?_
    refine ContinuousOn.prodMk (((continuous_fst.mul
      (continuous_torusPoint.comp continuous_snd)).mul
      continuous_fst.matrix_adjugate).continuousOn) ?_
    have hexp : ∀ q : Matrix n n ℂ × (ι → ℝ), r q.1 * U q.2 * star (r q.1) =
        ∑ a, ∑ c, U q.2 a c • (r q.1 * Matrix.single a c 1 * star (r q.1)) := fun q => by
      conv_lhs => rw [Matrix.matrix_eq_sum_single (U q.2)]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      rw [← smul_mul_assoc, ← mul_smul_comm, Matrix.smul_single, smul_eq_mul, mul_one]
    simp_rw [hexp]
    refine continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun c _ => ?_
    exact (((continuous_apply c).comp ((continuous_apply a).comp
      (hUc.comp continuous_snd))).continuousOn).smul
        ((hrc _).comp continuous_fst.continuousOn fun q hq => hq.1)
  refine ⟨f, hfc, fun g hg h hh => ?_, hformula⟩
  have : PreconnectedSpace K :=
    Subtype.preconnectedSpace (isConnected_centralizerComponent (φ := φ) (τ := τ) _).isPreconnected
  let F : K → E := fun g => ⟨(g, f g), hfE g g.2⟩
  have hFc : Continuous F := Continuous.subtype_mk (continuous_subtype_val.prodMk
    (continuousOn_iff_continuous_domRestrict.1 hfc)) _
  let D : K × K → E := fun q => F q.1 * F q.2 * (F (q.1 * q.2))⁻¹
  have hDp : ∀ q, p (D q) = 1 := fun q =>
    hF.mul_adjugate (hKG (mul_mem q.1.2 q.2.2))
  have hFc2 : Continuous D :=
    ((hFc.comp continuous_fst).mul (hFc.comp continuous_snd)).mul
      (continuous_inv.comp (hFc.comp (continuous_fst.mul continuous_snd)))
  have hF1 : F 1 = 1 := by
    refine Subtype.ext (Prod.ext rfl ?_)
    show f 1 = 1
    have h := hformula 1 (one_mem K) 0
    rw [torusPoint_zero, Matrix.adjugate_one, one_mul, one_mul, hU0, mul_one,
      Matrix.mem_unitaryGroup_iff.1 (hru 1 (one_mem K))] at h
    exact h
  have h1 := apply_eq_of_finite hFc2 (hfin.subset (Set.range_subset_iff.2 hDp))
    ((⟨g, hg⟩ : K), (⟨h, hh⟩ : K)) (1, 1)
  have h2 : D ((1, 1) : K × K) = 1 := by simp [D, hF1]
  rw [h2] at h1
  exact (congrArg (fun e : E => (e : Matrix n n ℂ × Matrix δ δ ℂ).2) (eq_of_mul_inv_eq_one h1)).symm

end IsCompactFrame

end LieStrata
