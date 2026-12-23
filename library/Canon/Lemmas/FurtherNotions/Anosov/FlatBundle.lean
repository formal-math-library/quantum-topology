/-
The flat bundle of a projective representation over a space with a flow.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.Assembly
import Canon.Lemmas.FurtherNotions.Anosov.LimitFlag

/-!
# Flat bundles of projective representations

A homomorphism to `PGL_m(ℝ)` has lifts to matrices of determinant `1` or `-1`, two for each element.
They form a group, and over a space with a cocompact flow they give a flat bundle.

## Main definitions

* `FurtherNotions.Anosov.liftGroup ρ`: the group of the lifts.
* `FurtherNotions.Anosov.CocompactFlow.bundle`: the flat bundle.

## Main results

* `FurtherNotions.Anosov.CocompactFlow.exists_gappedFlow`
* `FurtherNotions.Anosov.CocompactFlow.exists_gappedFlow_of_isBorelAnosov`
-/

open Matrix FockGoncharov GarsideBaxter.Anosov
open scoped MatrixGroups

namespace FurtherNotions.Anosov

variable {Γ : Type*} [Group Γ] {m : ℕ} (ρ : Γ →* RealPGL m)

/-! ### Normalised lifts -/

/-- The pairs of an element and a matrix of determinant `1` or `-1` over its image. -/
def liftGroup : Subgroup (Γ × GL (Fin m) ℝ) where
  carrier := {g | (g.2 : RealPGL m) = ρ g.1 ∧ |g.2.val.det| = 1}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨by rw [Prod.snd_mul, Prod.fst_mul, QuotientGroup.mk_mul, map_mul, ha, hb],
      by rw [Prod.snd_mul, Units.val_mul, det_mul, abs_mul, ha', hb', mul_one]⟩
  one_mem' := ⟨by simp, by simp⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨by rw [Prod.snd_inv, Prod.fst_inv, QuotientGroup.mk_inv, map_inv, ha], ?_⟩
    have h : |a.2⁻¹.val.det| * |a.2.val.det| = 1 := by
      rw [← abs_mul, ← det_mul, Units.inv_mul, det_one, abs_one]
    rwa [ha', mul_one] at h

/-- Every element has a normalised lift. -/
theorem exists_mem_liftGroup (γ : Γ) : ∃ A, (γ, A) ∈ liftGroup ρ := by
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (ρ γ)
  rcases m with _ | m
  · exact ⟨A, hA, by simp⟩
  have hd : 0 < |A.val.det| := abs_pos.2 ((isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero
  set r := |A.val.det| ^ (-(1 : ℝ) / (m + 1)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hd _
  refine ⟨GeneralLinearGroup.scalar (Fin (m + 1)) (Units.mk0 r hr0.ne') * A, ?_, ?_⟩
  · have h : ((GeneralLinearGroup.scalar (Fin (m + 1)) (Units.mk0 r hr0.ne') :
        GL (Fin (m + 1)) ℝ) : RealPGL (m + 1)) = 1 := by
      rw [QuotientGroup.eq_one_iff, GeneralLinearGroup.center_eq_range_scalar]
      exact ⟨_, rfl⟩
    rw [QuotientGroup.mk_mul, h, one_mul, hA]
  · have h : (GeneralLinearGroup.scalar (Fin (m + 1)) (Units.mk0 r hr0.ne')).val =
        r • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
      rw [smul_one_eq_diagonal]
      rfl
    have h' : r ^ (m + 1) = |A.val.det|⁻¹ := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hd.le]
      push_cast
      rw [div_mul_cancel₀ _ (by positivity), Real.rpow_neg_one]
    rw [Units.val_mul, det_mul, h, det_smul, det_one, mul_one, Fintype.card_fin, abs_mul, h',
      abs_inv, abs_abs, inv_mul_cancel₀ hd.ne']

/-- An element has finitely many normalised lifts. -/
theorem finite_setOf_fst_mem {s : Set Γ} (hs : s.Finite) :
    {g : liftGroup ρ | g.1.1 ∈ s}.Finite := by
  have h : ∀ γ, {g : liftGroup ρ | g.1.1 = γ}.Finite := fun γ => by
    obtain ⟨A, hA, hA'⟩ := exists_mem_liftGroup ρ γ
    refine Set.Finite.of_finite_image (f := fun g : liftGroup ρ => g.1.2.val)
      (((Set.finite_singleton (-A.val)).insert A.val).subset ?_) ?_
    · rintro _ ⟨⟨⟨δ, B⟩, hB, hB'⟩, rfl, rfl⟩
      obtain ⟨r, -, hr⟩ := exists_smul_eq_of_mk_eq (hB.trans hA.symm)
      simp only at hB' hr ⊢
      rcases m with _ | m
      · exact Or.inl (Subsingleton.elim _ _)
      have h4 : |r| = 1 := by
        rw [hr, det_smul, abs_mul, hA', mul_one, Fintype.card_fin, abs_pow] at hB'
        exact (pow_eq_one_iff_of_nonneg (abs_nonneg r) m.succ_ne_zero).1 hB'
      rcases (abs_eq zero_le_one).1 h4 with rfl | rfl
      · exact Or.inl (by rw [hr, one_smul])
      · exact Or.inr (by rw [hr, neg_one_smul]; rfl)
    · rintro ⟨⟨δ, B⟩, hB⟩ hδ ⟨⟨δ', B'⟩, hB'⟩ hδ' h
      exact Subtype.ext (Prod.ext (hδ.trans hδ'.symm) (Units.ext h))
  exact (hs.biUnion fun γ _ => h γ).subset fun g hg => Set.mem_biUnion hg rfl

/-! ### The flat bundle -/

namespace CocompactFlow

variable {X : Type*} [TopologicalSpace X] (F : CocompactFlow Γ X)

/-- The flat bundle of `ρ` over a space with a flow. -/
noncomputable def bundle : CodedFlow (liftGroup ρ) X m where
  hol := F.hol.comp ((MonoidHom.fst Γ (GL (Fin m) ℝ)).comp (liftGroup ρ).subtype)
  mat := (MonoidHom.snd Γ (GL (Fin m) ℝ)).comp (liftGroup ρ).subtype
  flow := F.flow
  core := F.core
  flow_hol := fun t γ => F.flow_hol t γ.1.1
  isCompact_core := F.isCompact_core
  exists_mem_interior := fun x => by
    obtain ⟨γ, hγ⟩ := F.exists_mem_interior x
    obtain ⟨A, hA⟩ := exists_mem_liftGroup ρ γ
    exact ⟨⟨(γ, A), hA⟩, hγ⟩
  finite_return := finite_setOf_fst_mem ρ F.finite_return

/-- When the singular values of the lifts of `ρ` separate exponentially along the flow, the flat
bundle is gapped. -/
theorem exists_gappedFlow {c C : ℝ} (hc : 0 < c) (h : ∀ x ∈ F.core, ∀ t, 0 ≤ t → ∀ γ,
    F.flow t x ∈ F.tile γ → ∀ A : GL (Fin m) ℝ, (A : RealPGL m) = ρ γ → ∀ p, p + 1 < m →
      ratio A p ≤ C * Real.exp (-c * t)) :
    ∃ D : GappedFlow (liftGroup ρ) X m, D.toCodedFlow = F.bundle ρ ∧ D.rate = c :=
  ⟨{ F.bundle ρ with
    rate := c
    rate_pos := hc
    exists_ratio_core_le :=
      ⟨C, fun x hx t ht γ hγ p hp => h x hx t ht γ.1.1 hγ γ.1.2 γ.2.1 p hp⟩ }, rfl, rfl⟩

/-- When the time is bounded in the word length, the flat bundle of a Borel–Anosov representation is
gapped. -/
theorem exists_gappedFlow_of_isBorelAnosov {ρ} {S : Set Γ} (h : IsBorelAnosov S ρ) {L M : ℝ}
    (hL : 0 < L) (hLM : ∀ x ∈ F.core, ∀ t, 0 ≤ t → ∀ γ, F.flow t x ∈ F.tile γ →
      t ≤ L * wordLength S γ + M) :
    ∃ D : GappedFlow (liftGroup ρ) X m, D.toCodedFlow = F.bundle ρ := by
  obtain ⟨-, -, c, C, hc, -, h⟩ := h
  obtain ⟨D, hD, -⟩ := F.exists_gappedFlow ρ (c := c / L) (C := Real.exp (C + c / L * M))
    (div_pos hc hL) fun x hx t ht γ hγ A hA p hp => by
      have h2 := h γ A hA p hp
      have hpos : 0 < singularValue A.val p / singularValue A.val (p + 1) :=
        div_pos (singularValue_pos _ (by omega)) (singularValue_pos _ hp)
      have h3 : ratio A p =
          Real.exp (-Real.log (singularValue A.val p / singularValue A.val (p + 1))) := by
        rw [Real.exp_neg, Real.exp_log hpos, inv_div]
        rfl
      rw [h3, ← Real.exp_add, Real.exp_le_exp]
      have h4 : c / L * t ≤ c / L * (L * wordLength S γ + M) :=
        mul_le_mul_of_nonneg_left (hLM x hx t ht γ hγ) (by positivity)
      have h5 : c / L * (L * wordLength S γ + M) = c * wordLength S γ + c / L * M := by
        field_simp
      linarith
  exact ⟨D, hD⟩

end CocompactFlow

end FurtherNotions.Anosov
