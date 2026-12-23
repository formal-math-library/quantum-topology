/-
Invariance under isotopies that cross folds of the chords.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Invariance

/-!
# Invariance under isotopy, with folds

At finitely many times of a generic isotopy two chords of the link are born or die.  There the data
are degenerate, and small changes of the data are not to be compared; one pair of objects, one
before and one after the fold, is enough.

## Main results

* `KnotContact.rel_of_isGenericIsotopy_of_fold`: invariance under isotopy, with folds.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- A smooth isotopy is bounded on the unit interval. -/
theorem IsGenericIsotopy.exists_bound {F : ℝ → SpaceKnot} {P : ℝ → Space}
    (hF : IsGenericIsotopy F P) :
    ∃ R : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, (∀ s, ‖F t 0 s‖ < R) ∧ ‖P t‖ < R := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hF.continuous_point.continuousOn
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
    hF.contDiff.continuous.continuousOn
  refine ⟨max B C + 1, fun t ht => ⟨fun s => ?_, ?_⟩⟩
  · have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 s
    rw [zero_add] at h1
    have h2 : F t 0 s = F t 0 (toIcoMod Real.two_pi_pos 0 s) :=
      (((F t).periodic 0).sub_zsmul_eq _).symm
    rw [h2]
    exact (hC (t, toIcoMod Real.two_pi_pos 0 s) ⟨ht, h1.1, h1.2.le⟩).trans_lt
      ((le_max_right _ _).trans_lt (lt_add_one _))
  · exact (hB t ht).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _))

/-- A part of a generic isotopy, run through in the unit time. -/
theorem IsGenericIsotopy.part {F : ℝ → SpaceKnot} {P : ℝ → Space} (hF : IsGenericIsotopy F P)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsGenericIsotopy (fun t => F (a + (b - a) * t)) fun t => P (a + (b - a) * t) where
  contDiff := hF.contDiff.comp (f := fun x : ℝ × ℝ => (a + (b - a) * x.1, x.2)) (by fun_prop)
  continuous_point := hF.continuous_point.comp (by fun_prop)
  generic := by
    have hinj : Function.Injective fun t : ℝ => a + (b - a) * t := fun t t' h => by
      have h1 : (b - a) * t = (b - a) * t' := by simpa using h
      exact mul_left_cancel₀ (sub_ne_zero.2 hab.ne') h1
    refine (hF.generic.preimage hinj.injOn).subset fun t ht => ⟨⟨?_, ?_⟩, ht.2⟩
    · have := mul_nonneg (sub_nonneg.2 hab.le) ht.1.1
      linarith
    · have := mul_le_mul_of_nonneg_left ht.1.2 (sub_nonneg.2 hab.le)
      linarith

section

variable {D : Type*} {rel : D → D → Prop}
  {IsDatum : D → SpaceKnot → Space → (Phase → Phase →L[ℝ] Phase) → Prop}

/-- In each part of a generic isotopy there is a time with objects. -/
theorem IsGenericIsotopy.exists_datum {F : ℝ → SpaceKnot} {P : ℝ → Space}
    (hF : IsGenericIsotopy F P)
    (hdense : ∀ (R : ℝ) (K : SpaceKnot) (p : Space) (J : Phase → Phase →L[ℝ] Phase),
      HasMorseLinkChords K p → HasSimpleLines (unitConormal K ∪ unitFibre p) →
      IsAdmissible J → (∀ s, ‖K 0 s‖ < R) → ‖p‖ < R → ∃ J' : ℕ → Phase → Phase →L[ℝ] Phase,
        (∀ n, ∃ x, IsDatum x K p (J' n)) ∧ StructureTendsto R J' J)
    {J₀ : Phase → Phase →L[ℝ] Phase} (hJ₀ : IsAdmissible J₀) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : ∃ t ∈ Ioo a b, HasMorseLinkChords (F t) (P t) ∧
      ∃ x J, IsDatum x (F t) (P t) J := by
  obtain ⟨R, hR⟩ := hF.exists_bound
  obtain ⟨t, ht, hg⟩ := (Ioo_infinite hab).exists_notMem_finite hF.generic
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
  have hg' : HasMorseLinkChords (F t) (P t) ∧
      HasSimpleLines (unitConormal (F t) ∪ unitFibre (P t)) := by
    by_contra hc
    exact hg ⟨htI, hc⟩
  obtain ⟨J', hJ', -⟩ := hdense R (F t) (P t) J₀ hg'.1 hg'.2 hJ₀ (hR t htI).1 (hR t htI).2
  obtain ⟨x, hx⟩ := hJ' 0
  exact ⟨t, ht, hg'.1, x, J' 0, hx⟩

/-- Objects at times of an interval in which all chords are nondegenerate are equivalent. -/
theorem IsGenericIsotopy.rel_of_nondegenerate {F : ℝ → SpaceKnot} {P : ℝ → Space}
    (hF : IsGenericIsotopy F P)
    (symm : ∀ {x y}, rel x y → rel y x) (trans : ∀ {x y z}, rel x y → rel y z → rel x z)
    (hadm : ∀ {x K p J}, IsDatum x K p J → IsAdmissible J)
    (hpath : ∀ {J J' : Phase → Phase →L[ℝ] Phase}, IsAdmissible J → IsAdmissible J' → ∃ (R : ℝ)
      (S : ℝ → Phase → Phase →L[ℝ] Phase), IsStructurePath R S ∧ EqOn J (S 0) {x | x.2 ≠ 0} ∧
        EqOn J' (S 1) {x | x.2 ≠ 0})
    (hdense : ∀ (R : ℝ) (K : SpaceKnot) (p : Space) (J : Phase → Phase →L[ℝ] Phase),
      HasMorseLinkChords K p → HasSimpleLines (unitConormal K ∪ unitFibre p) →
      IsAdmissible J → (∀ s, ‖K 0 s‖ < R) → ‖p‖ < R → ∃ J' : ℕ → Phase → Phase →L[ℝ] Phase,
        (∀ n, ∃ x, IsDatum x K p (J' n)) ∧ StructureTendsto R J' J)
    (hlocal : ∀ (R : ℝ), ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ J₀ : Phase → Phase →L[ℝ] Phase,
      HasMorseLinkChords (F t₀) (P t₀) → IsAdmissible J₀ →
      ∀ (K K' : ℕ → SpaceKnot) (p p' : ℕ → Space) (J J' : ℕ → Phase → Phase →L[ℝ] Phase)
        (x x' : ℕ → D), KnotTendsto K (F t₀) → KnotTendsto K' (F t₀) →
        Tendsto p atTop (𝓝 (P t₀)) → Tendsto p' atTop (𝓝 (P t₀)) → StructureTendsto R J J₀ →
        StructureTendsto R J' J₀ → (∀ n, IsDatum (x n) (K n) (p n) (J n)) →
        (∀ n, IsDatum (x' n) (K' n) (p' n) (J' n)) → ∃ n, rel (x n) (x' n))
    {I : Set ℝ} (hI : I.OrdConnected) (hI₁ : I ⊆ Icc 0 1) (hne : I.Nontrivial)
    (hgood : ∀ t ∈ I, HasMorseLinkChords (F t) (P t)) {t t' : ℝ} (ht : t ∈ I)
    (ht' : t' ∈ I) {x x' : D} {J J' : Phase → Phase →L[ℝ] Phase}
    (hx : IsDatum x (F t) (P t) J) (hx' : IsDatum x' (F t') (P t') J') : rel x x' := by
  have key : ∀ {t t' : ℝ} {x x' : D} {J J' : Phase → Phase →L[ℝ] Phase}, t ∈ I → t' ∈ I →
      t < t' → IsDatum x (F t) (P t) J → IsDatum x' (F t') (P t') J' → rel x x' := by
    intro t t' x x' J J' ht ht' hlt hx hx'
    have hG := hF.part (hI₁ ht).1 hlt (hI₁ ht').2
    obtain ⟨R, hR⟩ := hG.exists_bound
    obtain ⟨R', S, hS, hS0, hS1⟩ := hpath (hadm hx) (hadm hx')
    have hu (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : t + (t' - t) * u ∈ I := hI.out ht ht'
      ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hlt.le) hu.1), by
        linarith [mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.2 hlt.le)]⟩
    refine rel_of_isGenericIsotopy (rel := rel) (R := max R R') symm trans (hdense _) hG
      (fun u h J₀ hJ₀ => hlocal _ _ (hI₁ (hu u h)) J₀ (hgood _ (hu u h)) hJ₀)
      (fun u hu => ⟨fun s => ((hR u hu).1 s).trans_le (le_max_left _ _),
        (hR u hu).2.trans_le (le_max_left _ _)⟩) (hS.mono (le_max_right _ _)) hS0 hS1
      (x := x) (x' := x') (by simpa using hx) (by simpa using hx')
  rcases lt_trichotomy t t' with h | rfl | h
  · exact key ht ht' h hx hx'
  · obtain ⟨u, hu, hut⟩ := hne.exists_ne t
    rcases hut.lt_or_gt with h | h
    · obtain ⟨s, hs, -, z, Jz, hz⟩ := hF.exists_datum hdense (hadm hx) (hI₁ hu).1 h (hI₁ ht).2
      have hs' := hI.out hu ht ⟨hs.1.le, hs.2.le⟩
      exact trans (symm (key hs' ht hs.2 hz hx)) (key hs' ht hs.2 hz hx')
    · obtain ⟨s, hs, -, z, Jz, hz⟩ := hF.exists_datum hdense (hadm hx) (hI₁ ht).1 h (hI₁ hu).2
      have hs' := hI.out ht hu ⟨hs.1.le, hs.2.le⟩
      exact trans (key ht hs' hs.1 hx hz) (symm (key ht hs' hs.1 hx' hz))
  · exact symm (key ht' ht h hx' hx)

end

/-- **Invariance under isotopy, with folds.** As in `rel_of_isGenericIsotopy`, but small changes
matter only at data with nondegenerate chords; at the other times, finitely many, one object before
and one after it, as near as one likes, are equivalent. -/
theorem rel_of_isGenericIsotopy_of_fold {D : Type*} {rel : D → D → Prop} {F : ℝ → SpaceKnot}
    {P : ℝ → Space} (symm : ∀ {x y}, rel x y → rel y x)
    (trans : ∀ {x y z}, rel x y → rel y z → rel x z)
    {IsDatum : D → SpaceKnot → Space → (Phase → Phase →L[ℝ] Phase) → Prop}
    (hadm : ∀ {x K p J}, IsDatum x K p J → IsAdmissible J)
    (hpath : ∀ {J J' : Phase → Phase →L[ℝ] Phase}, IsAdmissible J → IsAdmissible J' → ∃ (R : ℝ)
      (S : ℝ → Phase → Phase →L[ℝ] Phase), IsStructurePath R S ∧ EqOn J (S 0) {x | x.2 ≠ 0} ∧
        EqOn J' (S 1) {x | x.2 ≠ 0})
    (hdense : ∀ (R : ℝ) (K : SpaceKnot) (p : Space) (J : Phase → Phase →L[ℝ] Phase),
      HasMorseLinkChords K p → HasSimpleLines (unitConormal K ∪ unitFibre p) →
      IsAdmissible J → (∀ s, ‖K 0 s‖ < R) → ‖p‖ < R → ∃ J' : ℕ → Phase → Phase →L[ℝ] Phase,
        (∀ n, ∃ x, IsDatum x K p (J' n)) ∧ StructureTendsto R J' J)
    (hlocal : ∀ (R : ℝ), ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ J₀ : Phase → Phase →L[ℝ] Phase,
      HasMorseLinkChords (F t₀) (P t₀) → IsAdmissible J₀ →
      ∀ (K K' : ℕ → SpaceKnot) (p p' : ℕ → Space) (J J' : ℕ → Phase → Phase →L[ℝ] Phase)
        (x x' : ℕ → D), KnotTendsto K (F t₀) → KnotTendsto K' (F t₀) →
        Tendsto p atTop (𝓝 (P t₀)) → Tendsto p' atTop (𝓝 (P t₀)) → StructureTendsto R J J₀ →
        StructureTendsto R J' J₀ → (∀ n, IsDatum (x n) (K n) (p n) (J n)) →
        (∀ n, IsDatum (x' n) (K' n) (p' n) (J' n)) → ∃ n, rel (x n) (x' n))
    (hF : IsGenericIsotopy F P) (h0 : HasMorseLinkChords (F 0) (P 0))
    (h1 : HasMorseLinkChords (F 1) (P 1))
    (hfold : ∀ t₀ ∈ Ioo (0 : ℝ) 1, ¬ HasMorseLinkChords (F t₀) (P t₀) → ∀ ε > 0,
      ∃ t ∈ Ioo (t₀ - ε) t₀, ∃ t' ∈ Ioo t₀ (t₀ + ε), ∃ (x x' : D)
        (J J' : Phase → Phase →L[ℝ] Phase), IsDatum x (F t) (P t) J ∧
          IsDatum x' (F t') (P t') J' ∧ rel x x')
    {x x' : D} {J J' : Phase → Phase →L[ℝ] Phase} (hx : IsDatum x (F 0) (P 0) J)
    (hx' : IsDatum x' (F 1) (P 1) J') : rel x x' := by
  have hrel : ∀ {I : Set ℝ}, I.OrdConnected → I ⊆ Icc 0 1 → I.Nontrivial →
      (∀ t ∈ I, HasMorseLinkChords (F t) (P t)) → ∀ {t t' : ℝ}, t ∈ I → t' ∈ I →
      ∀ {x x' : D} {J J' : Phase → Phase →L[ℝ] Phase}, IsDatum x (F t) (P t) J →
        IsDatum x' (F t') (P t') J' → rel x x' := fun hI hI₁ hne hgood _ _ ht ht' _ _ _ _ hy hy' =>
    hF.rel_of_nondegenerate (rel := rel) symm trans hadm hpath hdense hlocal hI hI₁ hne hgood ht
      ht' hy hy'
  let Q (a b : ℝ) : Prop := ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, |t - a| < ε →
    |t' - b| < ε → HasMorseLinkChords (F t) (P t) →
    HasMorseLinkChords (F t') (P t') → ∀ (x x' : D) (J J' : Phase → Phase →L[ℝ] Phase),
      IsDatum x (F t) (P t) J → IsDatum x' (F t') (P t') J' → rel x x'
  have key : ∀ a ∈ Icc (0 : ℝ) 1, Q a a := by
    intro a ha
    have hfin : {t ∈ Icc (0 : ℝ) 1 | ¬ HasMorseLinkChords (F t) (P t)}.Finite :=
      hF.generic.subset fun t ht => ⟨ht.1, fun h => ht.2 h.1⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      ((hfin.sdiff (t := {a})).isClosed.isOpen_compl.mem_nhds (x := a) fun h => h.2 rfl)
    have hgood : ∀ t ∈ Icc (0 : ℝ) 1, |t - a| < ε → t ≠ a →
        HasMorseLinkChords (F t) (P t) := fun t ht hta hne => by
      by_contra hc
      exact hball (mem_ball_iff_norm.2 hta) ⟨⟨ht, hc⟩, hne⟩
    by_cases hga : HasMorseLinkChords (F a) (P a)
    · refine ⟨ε, hε, fun t ht t' ht' hta hta' _ _ y y' J J' hy hy' => ?_⟩
      refine hrel (I := Ioo (a - ε) (a + ε) ∩ Icc 0 1) (ordConnected_Ioo.inter ordConnected_Icc)
        inter_subset_right ?_ (fun s hs => ?_) ⟨?_, ht⟩ ⟨?_, ht'⟩ hy hy'
      · have h2 : max 0 (a - ε) < min 1 (a + ε) := by
          rw [lt_min_iff, max_lt_iff, max_lt_iff]
          exact ⟨⟨one_pos, by linarith [ha.2]⟩, by linarith [ha.1], by linarith⟩
        refine (Ioo_infinite h2).nontrivial.mono fun s hs => ?_
        rw [mem_Ioo, max_lt_iff, lt_min_iff] at hs
        exact ⟨⟨hs.1.2, hs.2.2⟩, hs.1.1.le, hs.2.1.le⟩
      · by_cases hsa : s = a
        · rwa [hsa]
        · exact hgood s hs.2 (abs_lt.2 ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩) hsa
      · rw [abs_lt] at hta
        exact ⟨by linarith, by linarith⟩
      · rw [abs_lt] at hta'
        exact ⟨by linarith, by linarith⟩
    · have ha0 : 0 < a := ha.1.lt_of_ne fun h => hga (h ▸ h0)
      have ha1 : a < 1 := ha.2.lt_of_ne fun h => hga (h ▸ h1)
      obtain ⟨δ, hδ, hδε, hδ0, hδ1⟩ : ∃ δ > 0, δ ≤ ε ∧ δ ≤ a ∧ δ ≤ 1 - a :=
        ⟨min ε (min a (1 - a)), lt_min hε (lt_min ha0 (sub_pos.2 ha1)), min_le_left _ _,
          (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
      have hleft : ∀ {t t' : ℝ}, t ∈ Ioo (a - δ) a → t' ∈ Ioo (a - δ) a →
          ∀ {x x' : D} {J J' : Phase → Phase →L[ℝ] Phase}, IsDatum x (F t) (P t) J →
            IsDatum x' (F t') (P t') J' → rel x x' :=
        hrel ordConnected_Ioo (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          (Ioo_infinite (by linarith)).nontrivial fun s hs => hgood s
            ⟨by linarith [hs.1], by linarith [hs.2]⟩ (abs_lt.2 ⟨by linarith [hs.1],
              by linarith [hs.2]⟩) hs.2.ne
      have hright : ∀ {t t' : ℝ}, t ∈ Ioo a (a + δ) → t' ∈ Ioo a (a + δ) →
          ∀ {x x' : D} {J J' : Phase → Phase →L[ℝ] Phase}, IsDatum x (F t) (P t) J →
            IsDatum x' (F t') (P t') J' → rel x x' :=
        hrel ordConnected_Ioo (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          (Ioo_infinite (by linarith)).nontrivial fun s hs => hgood s
            ⟨by linarith [hs.1], by linarith [hs.2]⟩ (abs_lt.2 ⟨by linarith [hs.1],
              by linarith [hs.2]⟩) hs.1.ne'
      obtain ⟨s, hs, s', hs', z, z', Jz, Jz', hz, hz', hzz⟩ := hfold a ⟨ha0, ha1⟩ hga δ hδ
      have hside : ∀ t, |t - a| < δ → HasMorseLinkChords (F t) (P t) →
          t ∈ Ioo (a - δ) a ∨ t ∈ Ioo a (a + δ) := fun t ht hgt => by
        rw [abs_lt] at ht
        rcases lt_trichotomy t a with h | rfl | h
        · exact Or.inl ⟨by linarith, h⟩
        · exact absurd hgt hga
        · exact Or.inr ⟨h, by linarith⟩
      refine ⟨δ, hδ, fun t _ t' _ hta hta' hgt hgt' y y' J J' hy hy' => ?_⟩
      rcases hside t hta hgt with h | h <;> rcases hside t' hta' hgt' with h' | h'
      · exact hleft h h' hy hy'
      · exact trans (hleft h hs hy hz) (trans hzz (hright hs' h' hz' hy'))
      · exact trans (hright h hs' hy hz') (trans (symm hzz) (hleft hs h' hz hy'))
      · exact hright h h' hy hy'
  have hP : Q 0 1 := by
    refine isPreconnected_Icc.induction₂ Q (fun a ha => ?_) (fun a b c ha hb hc => ?_)
      (fun a b ha hb => ?_) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    · obtain ⟨ε, hε, h⟩ := key a ha
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds a (half_pos hε))] with b hb
      rw [mem_ball_iff_norm, Real.norm_eq_abs] at hb
      exact ⟨ε / 2, half_pos hε, fun t ht t' ht' hta htb => h t ht t' ht' (by linarith)
        ((abs_sub_le t' b a).trans_lt (by linarith))⟩
    · rintro ⟨ε, hε, h⟩ ⟨δ, hδ, h'⟩
      have h2 : max 0 (b - min ε δ) < min 1 (b + min ε δ) := by
        have := lt_min hε hδ
        rw [lt_min_iff, max_lt_iff, max_lt_iff]
        exact ⟨⟨one_pos, by linarith [hb.2]⟩, by linarith [hb.1], by linarith⟩
      obtain ⟨s, hs, hgs, z, Jz, hz⟩ := hF.exists_datum hdense (hadm hx) (le_max_left _ _) h2
        (min_le_left _ _)
      rw [mem_Ioo, max_lt_iff, lt_min_iff] at hs
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.1.le, hs.2.1.le⟩
      have hsb : |s - b| < min ε δ := abs_lt.2 ⟨by linarith, by linarith⟩
      exact ⟨min ε δ, lt_min hε hδ, fun t ht t' ht' hta htc hgt hgt' y y' J J' hy hy' => trans
        (h t ht s hsI (hta.trans_le (min_le_left _ _)) (hsb.trans_le (min_le_left _ _)) hgt hgs y z
          J Jz hy hz)
        (h' s hsI t' ht' (hsb.trans_le (min_le_right _ _)) (htc.trans_le (min_le_right _ _)) hgs
          hgt' z y' Jz J' hz hy')⟩
    · rintro ⟨ε, hε, h⟩
      exact ⟨ε, hε, fun t ht t' ht' hta htb hgt hgt' y y' J J' hy hy' =>
        symm (h t' ht' t ht htb hta hgt' hgt y' y J' J hy' hy)⟩
  obtain ⟨ε, hε, hQ⟩ := hP
  exact hQ 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one) (by simpa using hε)
    (by simpa using hε) h0 h1 x x' J J' hx hx'

end KnotContact

end
