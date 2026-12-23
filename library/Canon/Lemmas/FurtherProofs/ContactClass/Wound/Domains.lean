/-
Lemmas only: multi-periodic domains of the triple of a wound family.
-/
import Canon.Lemmas.FloerAnalysis.SURG.SegmentJumps
import Canon.Lemmas.FloerAnalysis.SURG.WindingAdmissible
import Canon.Lemmas.FloerAnalysis.SURG.WindingTheta
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.NoJump
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Triple

/-!
# Domains of the triple of a wound family

A multi-periodic domain of the lower circles, a wound family and the cores that does not jump across
the shifted longitude is a periodic domain of the lower circles and the cores, up to multiples of
the two lenses between each translate and its core.  So if it is non-negative outside a set that
leaves room in every lens, and the pair is admissible, it vanishes.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_lensDomain`: combinations of lenses.
* `FloerAnalysis.Surgery.WindingFrame.IsWoundProfile.eq_zero_of_hasJump_zero`: the vanishing.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {δ : ℝ} {f : ℝ → ℝ}

/-- **Combinations of lenses.**  There are functions that are constant on the regions of a wound
family and the cores, jump by given numbers across the translates and not across the shifted
longitude, and vanish outside the inner halves of the bands of the translates. -/
theorem exists_lensDomain (hf : IsShift δ f) {n : Fin d → ℤ} (hμ : n F.μ = 0) :
    ∃ g : S → ℤ, ContinuousOn g (circleSet (F.wound f) ∪ circleSet F.core)ᶜ ∧
      (∀ k θ, F.wound f k (Circle.exp θ) ∉ circleSet F.core →
        HasJump g (F.wound f k) θ (n k)) ∧
      ∀ x ∉ circleSet (F.wound f) ∪ circleSet F.core,
        (∀ j (p : ℝ × ℝ), j ≠ F.μ → |p.2| < 1 / 2 → F.band j p ≠ x) → g x = 0 := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set G : {j : Fin d // j ≠ F.μ} → ℝ × ℝ → S := fun i p => F.band i.1 (p.1, 1 / 2 * p.2) with hGdef
  have hhalf : ∀ {u : ℝ}, |u| < 1 → |1 / 2 * u| < 1 / 2 := fun {u} hu => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_lt_of_lt_one_right (by norm_num) hu
  have hG : Isotopy.IsBandFamily (∅ : Set S) G :=
    ⟨fun i => isBand_scale (F.isBand i.1) (by norm_num) (by norm_num),
      fun i j p q hp hq e => Subtype.ext (F.band_disjoint i.1 j.1 _ _
        ((hhalf hp).trans (by norm_num)) ((hhalf hq).trans (by norm_num)) e),
      fun _ _ _ => notMem_empty _⟩
  have hv : |((1 / 2 : ℝ), (0 : ℝ)).1| + |((1 / 2 : ℝ), (0 : ℝ)).2| < 1 := by norm_num
  have hv0 : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have hwave : ∀ s, 1 / 2 * Isotopy.wave (1 / 2, 0) s = translateHeight s := fun s => by
    simp [Isotopy.wave, translateHeight]
    ring
  have hb := F.isCurveFamily_wound hf
  obtain ⟨φ, g, hg, -, hout, hjump, -⟩ := hG.exists_periodicClass_of_bands hv hv0 hb
    F.isCurveFamily_core (crosses_wound_core hf) (e := Subtype.val) Subtype.val_injective
    (fun i => funext fun u => by
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [F.wound_exp f i.2, hG.bandCurve_exp hv]
      simp only [hGdef, hwave])
    (fun i => funext fun u => by
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [F.core_exp, hG.bandCurve_exp hv0]
      simp [hGdef, Isotopy.wave])
    (fun k hk i q hq => by
      obtain rfl : k = F.μ := not_not.1 fun h => hk ⟨⟨k, h⟩, rfl⟩
      have hq' := (hhalf hq).trans (by norm_num : (1 / 2 : ℝ) < 1)
      rintro (⟨u, hu⟩ | ⟨u, hu⟩)
      · rcases F.wound_cases hf F.μ u with ⟨h, -⟩ | ⟨-, θ, hθ, -, hs⟩ | ⟨-, -, hs⟩
        · exact h rfl
        · exact i.2 (F.band_disjoint F.μ i.1 _ _ hθ hq' (hs.symm.trans hu)).symm
        · exact F.long_notMem_band i.1 _ u i.2 hq' (hs.symm.trans hu)
      · obtain ⟨s, -, hs⟩ := F.exists_core_eq F.μ u
        exact i.2 (F.band_disjoint i.1 F.μ _ (s, 0) hq' (by simp) (hu.symm.trans hs)))
    (F.woundTheta_mem f).1 (F.woundTheta_mem f).2 n fun k hk => by
      obtain rfl : k = F.μ := not_not.1 fun h => hk ⟨⟨k, h⟩, rfl⟩
      exact hμ
  have hoff : ∀ x, x ∉ circleSet (F.wound f) ∪ circleSet F.core →
      x ∈ offCurves (range ∘ F.wound f) (range ∘ F.core) := fun x hx => by
    simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
    exact ⟨fun k h => hx (Or.inl (mem_iUnion.2 ⟨k, h⟩)),
      fun k h => hx (Or.inr (mem_iUnion.2 ⟨k, h⟩))⟩
  refine ⟨g, ?_, fun k θ hk => hjump k θ fun j hj => hk (mem_iUnion.2 ⟨j, hj⟩),
    fun x hx h => hout x (hoff x hx) fun i q hq => h i.1 _ i.2 (hhalf hq)⟩
  have hcb : IsClosed (circleSet (F.wound f)) := isClosed_iUnion_of_finite hb.isClosed_range
  have hcc : IsClosed (circleSet F.core) :=
    isClosed_iUnion_of_finite F.isCurveFamily_core.isClosed_range
  exact continuousOn_of_forall_connectedComponentIn (hcb.union hcc).isOpen_compl
    fun x hx y hy => hg.eq_of_mem_connectedComponentIn hb.isClosed_range
      F.isCurveFamily_core.isClosed_range hx hy

omit [RiemannSurface S] [Nonempty S] in
/-- The points of the strip of another band on the wound family are those of the translate. -/
theorem band_mem_wound_iff_of_ne (hf : IsShift δ f) {k : Fin d} (hk : k ≠ F.μ) {p : ℝ × ℝ}
    (hp : |p.2| < 1) : F.band k p ∈ circleSet (F.wound f) ↔ p.2 = translateHeight p.1 := by
  constructor
  · intro h
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    rcases F.wound_cases hf j u with ⟨-, s, -, hs⟩ | ⟨-, θ, hθ, -, hs⟩ | ⟨-, -, hs⟩ <;>
      rw [hs] at hu
    · have hsm := (translateHeight_spec.2.2 s).trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
      obtain rfl := F.band_disjoint j k (s, translateHeight s) p hsm hp hu
      obtain ⟨h2, m, hm⟩ := (F.isBand j).injective (s, translateHeight s) p hsm hp hu
      rw [← h2, show p.1 = s - m * (2 * π) by simp only at hm; linarith]
      exact (translateHeight_spec.2.1.sub_int_mul_eq m).symm
    · exact absurd (F.band_disjoint F.μ k _ p hθ hp hu).symm hk
    · exact absurd hu (F.long_notMem_band k p u hk hp)
  · intro h
    refine mem_iUnion.2 ⟨k, Circle.exp p.1, ?_⟩
    rw [F.wound_exp f hk, ← h]

variable {F} (hf : F.IsWoundProfile δ f) {w : S}
  (hw : w ∉ circleSet F.lower ∪ circleSet (F.wound f) ∪ circleSet F.core)

/-- The circles of the triple. -/
theorem IsWoundProfile.iUnion_curve_triple :
    (⋃ i, ⋃ c, range ((hf.triple hw).curve i c)) =
      circleSet F.lower ∪ circleSet (F.wound f) ∪ circleSet F.core := by
  refine Subset.antisymm (iUnion_subset fun i => ?_) (union_subset (union_subset
    (subset_iUnion (fun i => ⋃ m, range ((hf.triple hw).curve i m)) 0)
    (subset_iUnion (fun i => ⋃ m, range ((hf.triple hw).curve i m)) 1))
    (subset_iUnion (fun i => ⋃ m, range ((hf.triple hw).curve i m)) 2))
  fin_cases i
  exacts [subset_union_left.trans subset_union_left, subset_union_right.trans subset_union_left,
    subset_union_right]

/-- A multi-periodic domain has one jump along each member of the wound family. -/
theorem IsWoundProfile.exists_hasJump {φ : S → ℤ} (hφ : (hf.triple hw).IsMultiPeriodicDomain φ)
    (k : Fin d) : ∃ N : ℤ, ∀ θ, F.wound f k (Circle.exp θ) ∉
      circleSet F.lower ∪ circleSet F.core → HasJump φ (F.wound f k) θ N := by
  have hoth : (⋃ m ∈ {m : Fin 3 | m ≠ 1}, ⋃ c, range ((hf.triple hw).curve m c)) ⊆
      circleSet F.lower ∪ circleSet F.core := iUnion₂_subset fun m hm => by
    fin_cases m
    exacts [subset_union_left, absurd rfl hm, subset_union_right]
  have hfin : ((⋃ c, range ((hf.triple hw).curve 1 c)) ∩
      ⋃ m ∈ {m : Fin 3 | m ≠ 1}, ⋃ c, range ((hf.triple hw).curve m c)).Finite := by
    rw [inter_iUnion₂]
    exact (Set.toFinite _).biUnion fun m hm => (hf.triple hw).finite_inter (Ne.symm hm)
  obtain ⟨N, hN⟩ := exists_hasJump_of_isSplit (F.isCurveFamily_wound hf.isShift)
    ((Set.toFinite _).isClosed_biUnion fun m _ =>
      isClosed_familySet (hf.triple hw).isCurveFamily_curve m) hfin (hφ.isSplit 1) k
  exact ⟨N, fun θ hθ => hN θ fun h => hθ (hoth h)⟩

/-- **Vanishing.**  Let a multi-periodic domain not jump across the shifted longitude and be
non-negative outside a set that leaves room in every lens.  If the lower circles and the cores are
admissible, it vanishes. -/
theorem IsWoundProfile.eq_zero_of_hasJump_zero
    (hwb : ∀ j (p : ℝ × ℝ), j ≠ F.μ → |p.2| < 1 → F.band j p ≠ w)
    (hadm : IsAdmissibleDiagram univ F.lower F.core {w}) {Z : Fin d → Set (ℝ × ℝ)}
    (hZ : ∀ j, ∀ p ∈ Z j, |p.2| ≤ 1 / 2)
    (hZl : ∀ j, j ≠ F.μ → ∃ l ∈ Ioo 0 (2 * π), ∀ p ∈ Z j, p.1 ∈ uIcc π l)
    {φ : S → ℤ} (hφ : (hf.triple hw).IsMultiPeriodicDomain φ)
    (hφμ : ∀ θ, F.wound f F.μ (Circle.exp θ) ∉ circleSet F.lower ∪ circleSet F.core →
      HasJump φ (F.wound f F.μ) θ 0)
    (hpos : ∀ p ∉ circleSet F.lower ∪ circleSet (F.wound f) ∪ circleSet F.core,
      (∀ j, p ∉ F.band j '' Z j) → 0 ≤ φ p) :
    ∀ p ∉ circleSet F.lower ∪ circleSet (F.wound f) ∪ circleSet F.core, φ p = 0 := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have : T2Space S := F.isOfType.t2Space
  set A := circleSet F.lower
  set C := circleSet (F.wound f)
  set B := circleSet F.core
  have hbc := F.isCurveFamily_wound hf.isShift
  have hAc : IsClosed A := isClosed_iUnion_of_finite F.isCurveFamily_lower.isClosed_range
  have hCc : IsClosed C := isClosed_iUnion_of_finite hbc.isClosed_range
  have hBc : IsClosed B := isClosed_iUnion_of_finite F.isCurveFamily_core.isClosed_range
  have hcurves := hf.iUnion_curve_triple hw
  have hdense : Dense (A ∪ C ∪ B)ᶜ := hcurves ▸ (hf.triple hw).dense_compl_curves
  -- the jumps
  obtain ⟨N, hNμ, hN⟩ : ∃ N : Fin d → ℤ, N F.μ = 0 ∧ ∀ k θ,
      F.wound f k (Circle.exp θ) ∉ A ∪ B → HasJump φ (F.wound f k) θ (N k) := by
    choose N hN using hf.exists_hasJump hw hφ
    refine ⟨fun k => if k = F.μ then 0 else N k, if_pos rfl, fun k θ hθ => ?_⟩
    dsimp only
    split_ifs with hk
    · subst hk
      exact hφμ θ hθ
    · exact hN k θ hθ
  -- the inner halves of the bands
  set K : Set S := ⋃ j, F.band j '' (Icc 0 (2 * π) ×ˢ Icc (-(1 / 2)) (1 / 2)) with hKdef
  have hKc : IsClosed K := isClosed_iUnion_of_finite fun j =>
    ((isCompact_Icc.prod isCompact_Icc).image (F.isBand j).contMDiff.continuous).isClosed
  have hKmem : ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∈ K := fun j p hp => by
    have hper : Periodic (fun θ => F.band j (θ, p.2)) (2 * π) :=
      fun θ => (F.isBand j).periodic θ p.2
    obtain ⟨θ, hθ, he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos p.1
    exact mem_iUnion.2 ⟨j, (θ, p.2), ⟨Ico_subset_Icc_self hθ, abs_le.1 hp⟩, he.symm⟩
  have hKnot : ∀ j (p : ℝ × ℝ), 1 / 2 < |p.2| → |p.2| < 1 → F.band j p ∉ K := by
    intro j p hp hp1 h
    obtain ⟨i, q, ⟨-, hq⟩, he⟩ := mem_iUnion.1 h
    have hq' : |q.2| ≤ 1 / 2 := abs_le.2 hq
    obtain rfl := F.band_disjoint i j q p (hq'.trans_lt (by norm_num)) hp1 he
    have := ((F.isBand i).injective q p (hq'.trans_lt (by norm_num)) hp1 he).1
    rw [this] at hq'
    exact hp.not_ge hq'
  have hZK : ∀ x ∉ K, ∀ j, x ∉ F.band j '' Z j := by
    rintro _ hx j ⟨p, hp, rfl⟩
    exact hx (hKmem j p (hZ j p hp))
  have hnear : ∀ {g : S → ℤ} {D : Set S}, IsClosed D → ContinuousOn g Dᶜ → ∀ x ∉ D, ∀ O : Set S,
      IsOpen O → x ∈ O → ∃ y ∈ O, y ∉ A ∪ C ∪ B ∧ g y = g x := by
    intro g D hD hg x hx O hO hxO
    obtain ⟨y, ⟨hy, hyO⟩, hyc⟩ := mem_closure_iff_nhds.1 (hdense x) _ (inter_mem
      (eventually_eq_of_continuousOn hD.isOpen_compl hg hx) (hO.mem_nhds hxO))
    exact ⟨y, hyO, hyc, hy⟩
  -- taking away lenses with the same jumps leaves nothing
  have key : ∀ g₁ : S → ℤ, ContinuousOn g₁ (C ∪ B)ᶜ →
      (∀ k θ, F.wound f k (Circle.exp θ) ∉ B → HasJump g₁ (F.wound f k) θ (N k)) →
      (∀ x ∉ C ∪ B, x ∉ K → g₁ x = 0) → g₁ w = 0 → ∀ x ∉ A ∪ C ∪ B, φ x = g₁ x := by
    intro g₁ hg₁ hjump hout hg₁w
    have hoth : (⋃ m ∈ {m : Fin 3 | m ≠ 0}, ⋃ c, range ((hf.triple hw).curve m c)) ⊆ B ∪ C :=
      iUnion₂_subset fun m hm => by
        fin_cases m
        exacts [absurd rfl hm, subset_union_right, subset_union_left]
    have hsp : IsSplit (X := S) A
        (⋃ m ∈ {m : Fin 3 | m ≠ 0}, ⋃ c, range ((hf.triple hw).curve m c)) φ := hφ.isSplit 0
    have hsplit : IsSplit A (B ∪ C) (φ - g₁) := fun p => by
      obtain ⟨U, hU, hpU, u, v, hu, hv, huv⟩ := hsp p
      refine ⟨U, hU, hpU, u, v - g₁, hu, (hv.mono fun x hx => ⟨hx.1, fun h => hx.2 (hoth h)⟩).sub
        (hg₁.mono fun x hx h => hx.2 (h.elim Or.inr Or.inl)), fun x hx => ?_⟩
      rw [Pi.sub_apply, huv x ⟨hx.1, fun h => hx.2 (h.elim Or.inl fun h => Or.inr (hoth h))⟩,
        Pi.sub_apply]
      exact add_sub_assoc _ _ _
    obtain ⟨g, hg, hgC⟩ := exists_isSplit_of_hasJump_zero hAc hBc hbc (fun p hpA hpB hpC => by
      obtain ⟨l, t, hl⟩ := mem_iUnion.1 hpA
      obtain ⟨j, v, hj⟩ := mem_iUnion.1 hpB
      obtain ⟨i, u, hi⟩ := mem_iUnion.1 hpC
      exact hf.lower_ne (hi.trans hj.symm) (hl.trans hj.symm)) hsplit fun l θ hθ => by
        simpa using (hN l θ hθ).sub (hjump l θ fun h => hθ (Or.inr h))
    have hgC' : ∀ x ∉ A ∪ C ∪ B, g x = φ x - g₁ x := fun x hx => hgC x fun h => hx (by
      rcases h with (h | h) | h
      exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)])
    have hgc := hg.continuousOn
    have hφw : φ w = 0 := (hφ 0).2.1 w ⟨(0 : Fin 1), rfl⟩
    have hper : IsPeriodicDomain univ A B {w} g := isPeriodicDomain_of_isSplit hg fun y hy => by
      rw [mem_singleton_iff.1 hy, hgC' w hw, hφw, hg₁w, sub_zero]
    have hfar : ∀ x ∉ A ∪ B, x ∉ K → 0 ≤ g x := fun x hx hxK => by
      obtain ⟨y, hyK, hyc, hy⟩ := hnear (hAc.union hBc) hgc x hx Kᶜ hKc.isOpen_compl hxK
      rw [← hy, hgC' y hyc, hout y (fun h => hyc (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)) hyK,
        sub_zero]
      exact hpos y hyc (hZK y hyK)
    have hg0 := hadm g hper fun x hx => by
      by_cases hxK : x ∈ K
      swap
      · exact hfar x hx.2 hxK
      obtain ⟨j, ⟨s, y⟩, ⟨-, hy⟩, rfl⟩ := mem_iUnion.1 hxK
      have hy' : |y| ≤ 1 / 2 := abs_le.2 hy
      have hy0 : y ≠ 0 := fun h => hx.2 (Or.inr (by
        rw [h, ← F.core_exp]
        exact mem_iUnion.2 ⟨j, mem_range_self _⟩))
      set y' : ℝ := if 0 < y then 3 / 4 else -(3 / 4) with hy'def
      have hside : ∀ z ∈ uIcc y y', |z| < 1 ∧ z ≠ 0 := fun z hz => by
        obtain ⟨h1, h2⟩ := abs_le.1 hy'
        rcases hy0.lt_or_gt with h | h
        · rw [hy'def, if_neg h.not_gt, mem_uIcc] at hz
          have hz1 : -(3 / 4) ≤ z ∧ z < 0 := by rcases hz with hz | hz <;> constructor <;> linarith
          exact ⟨abs_lt.2 ⟨lt_of_lt_of_le (by norm_num) hz1.1, hz1.2.trans_le zero_le_one⟩,
              hz1.2.ne⟩
        · rw [hy'def, if_pos h, mem_uIcc] at hz
          have hz1 : 0 < z ∧ z ≤ 3 / 4 := by rcases hz with hz | hz <;> constructor <;> linarith
          exact ⟨abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) hz1.1, hz1.2.trans_lt (by norm_num)⟩,
              hz1.1.ne'⟩
      have hseg : (fun z => F.band j (s, z)) '' uIcc y y' ⊆ (A ∪ B)ᶜ := by
        rintro _ ⟨z, hz, rfl⟩ (h | h)
        · obtain ⟨i, hi⟩ := mem_iUnion.1 h
          exact hx.2 (Or.inl (mem_iUnion.2 ⟨i, ((F.isRadial j).mem_iff i (s, y)
            (hy'.trans_lt (by norm_num))).2
              (((F.isRadial j).mem_iff i (s, z) (hside z hz).1).1 hi)⟩))
        · exact F.band_notMem_core (p := (s, z)) (hside z hz).1 (hside z hz).2 h
      rw [eq_of_continuousOn_of_isPreconnected hgc (isPreconnected_uIcc.image _
        (((F.isBand j).contMDiff.continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn)) hseg
        (x := F.band j (s, y)) (y := F.band j (s, y')) ⟨y, left_mem_uIcc, rfl⟩
        ⟨y', right_mem_uIcc, rfl⟩]
      have hy'1 : 1 / 2 < |y'| := by
        rw [hy'def]
        split_ifs <;> norm_num [abs_of_pos, abs_neg]
      exact hfar _ (hseg ⟨y', right_mem_uIcc, rfl⟩)
        (hKnot j (s, y') hy'1 (hside y' right_mem_uIcc).1)
    intro x hx
    linarith [hgC' x hx,
      hg0 x ⟨mem_univ _, fun h => hx (h.elim (fun h => Or.inl (Or.inl h)) Or.inr)⟩]
  obtain ⟨g₁, hg₁, hjump, hout⟩ := F.exists_lensDomain hf.isShift hNμ
  have hg₁K : ∀ x ∉ C ∪ B, x ∉ K → g₁ x = 0 := fun x hx hxK =>
    hout x hx fun j p _ hp he => hxK (he ▸ hKmem j p hp.le)
  have hφg := key g₁ hg₁ hjump hg₁K (hout w
    (fun h => hw (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)) fun j p hj hp he =>
      hwb j p hj (hp.trans (by norm_num)) he)
  -- both lenses of each translate
  have hN0 : ∀ k, N k = 0 := by
    intro k
    rcases eq_or_ne k F.μ with rfl | hk
    · exact hNμ
    obtain ⟨l, hl, hlZ⟩ := hZl k hk
    have hlπ : uIcc π l ⊆ Ioo 0 (2 * π) := by
      have hπ := Real.pi_pos
      exact ordConnected_Ioo.uIcc_subset ⟨hπ, lt_mul_of_one_lt_left hπ one_lt_two⟩ hl
    have hlens : ∀ s y : ℝ, s ∈ Ioo 0 (2 * π) → s ∉ uIcc π l → |y| < 1 →
        F.band k (s, y) ∉ C ∪ B → 0 ≤ g₁ (F.band k (s, y)) := by
      intro s y hs hsl hy hyc
      have hO := (Isotopy.isBandSystem F.isBand F.band_disjoint).isOpen_image k
        ((Ioo 0 (2 * π) \ uIcc π l) ×ˢ Ioo (-1) 1)
        ((isOpen_Ioo.sdiff isCompact_uIcc.isClosed).prod isOpen_Ioo)
        (prod_mono_left (subset_univ _))
      obtain ⟨_, ⟨q, hq, rfl⟩, hqc, hqe⟩ := hnear (hCc.union hBc) hg₁ _ hyc _ hO
        ⟨(s, y), ⟨⟨hs, hsl⟩, abs_lt.1 hy⟩, rfl⟩
      rw [← hqe, ← hφg _ hqc]
      refine hpos _ hqc ?_
      rintro j ⟨p, hp, he⟩
      have hp2 := (hZ j p hp).trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
      obtain rfl := F.band_disjoint j k p q hp2 (abs_lt.2 hq.2) he
      obtain ⟨-, m, hm⟩ := (F.isBand j).injective p q hp2 (abs_lt.2 hq.2) he
      have hp1 := hlπ (hlZ p hp)
      have hπ := Real.two_pi_pos
      obtain rfl : m = 0 := by
        have h1 : (m : ℝ) < 1 := by by_contra! h; nlinarith [hp1.2, hq.1.1.1]
        have h2 : (-1 : ℝ) < m := by by_contra! h; nlinarith [hp1.1, hq.1.1.2]
        have h1' : m < 1 := by exact_mod_cast h1
        have h2' : -1 < m := by exact_mod_cast h2
        omega
      refine hq.1.2 ?_
      rw [show q.1 = p.1 by simp at hm; exact le_antisymm (sub_nonneg.1 hm.ge) (sub_nonpos.1 hm.le)]
      exact hlZ p hp
    have hseg : ∀ s r₁ r₂ : ℝ, -1 < r₁ → r₁ < translateHeight s → translateHeight s < r₂ → r₂ < 1 →
        (0 : ℝ) ∉ Icc r₁ r₂ → g₁ (F.band k (s, r₂)) - g₁ (F.band k (s, r₁)) = N k := by
      intro s r₁ r₂ h₁ h₁' h₂' h₂ h0
      have hs1 := (translateHeight_spec.2.2 s).trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
      have hs0 : translateHeight s ≠ 0 := fun h => h0 (h ▸ ⟨h₁'.le, h₂'.le⟩)
      have hmem : F.wound f k (Circle.exp s) = F.band k (s, translateHeight s) := F.wound_exp f hk s
      have hoffB : F.band k (s, translateHeight s) ∉ B := F.band_notMem_core (p := (s, _)) hs1 hs0
      refine (F.isBand k).sub_eq_of_segment (F.isPositiveAt_band k) (hCc.union hBc)
        (fun u hu v hv => eq_of_continuousOn_of_isPreconnected hg₁
          isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hv
          (mem_connectedComponentIn hu)) hbc
        (translateHeight_spec.1.differentiable (by simp) s)
        (Eventually.of_forall fun s => F.wound_exp f hk s)
        (hjump k s (by rwa [hmem])) (C' := (⋃ j ∈ {j | j ≠ k}, range (F.wound f j)) ∪ B)
        (((Set.toFinite _).isClosed_biUnion fun j _ => hbc.isClosed_range j).union hBc) ?_ ?_
        h₁ h₁' h₂' h₂ fun r hr hrs => ?_
      · rintro x (hx | hx)
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
          rcases eq_or_ne j k with rfl | hjk
          exacts [Or.inl hj, Or.inr (Or.inl (mem_biUnion hjk hj))]
        · exact Or.inr (Or.inr hx)
      · rintro (h | h)
        · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
          exact disjoint_left.1 (hbc.disjoint hj) h ⟨_, hmem⟩
        · exact hoffB h
      · have hr1 : |r| < 1 := abs_lt.2 ⟨h₁.trans_le hr.1, hr.2.trans_lt h₂⟩
        rintro (h | h)
        · exact hrs ((F.band_mem_wound_iff_of_ne hf.isShift hk (p := (s, r)) hr1).1 h)
        · exact F.band_notMem_core (p := (s, r)) hr1 (fun h => h0 (h ▸ hr)) h
    have hoffc : ∀ s y : ℝ, |y| < 1 → y ≠ translateHeight s → y ≠ 0 → F.band k (s, y) ∉ C ∪ B := by
      rintro s y hy h h0 (h' | h')
      · exact h ((F.band_mem_wound_iff_of_ne hf.isShift hk (p := (s, y)) hy).1 h')
      · exact F.band_notMem_core (p := (s, y)) hy h0 h'
    have hπ := Real.pi_pos
    refine le_antisymm ?_ ?_
    · set s := min π l / 2 with hs
      have hm : 0 < min π l := lt_min hπ hl.1
      have hs0 : 0 < s ∧ s < min π l := ⟨div_pos hm zero_lt_two, half_lt_self hm⟩
      have hsπ := hs0.2.trans_le (min_le_left _ _)
      have hh : 0 < translateHeight s :=
        div_pos (Real.sin_pos_of_pos_of_lt_pi hs0.1 hsπ) (by norm_num)
      have hh4 := (abs_le.1 (translateHeight_spec.2.2 s)).2
      have h1 := hseg s (translateHeight s / 2) (3 / 4)
          ((lt_div_iff₀ zero_lt_two).2 (lt_of_le_of_lt (by norm_num) hh)) (half_lt_self hh)
          (hh4.trans_lt (by norm_num))
        (by norm_num) fun h => h.1.not_gt (div_pos hh zero_lt_two)
      have h2 := hg₁K _ (hoffc s (3 / 4) (by norm_num) ((hh4.trans_lt (by norm_num)).ne')
          (by norm_num))
        (hKnot k (s, 3 / 4) (by norm_num) (by norm_num))
      have h3 := hlens s (translateHeight s / 2) ⟨hs0.1, by linarith⟩ (fun h => h.1.not_gt hs0.2)
        (abs_lt.2 ⟨by linarith, (div_lt_iff₀ zero_lt_two).2 (hh4.trans_lt (by norm_num))⟩)
            (hoffc s _ (abs_lt.2
            ⟨(lt_div_iff₀ zero_lt_two).2 (lt_of_le_of_lt (by norm_num) hh),
            (div_lt_iff₀ zero_lt_two).2 (hh4.trans_lt (by norm_num))⟩)
          ((half_lt_self hh).ne) ((div_pos hh zero_lt_two).ne'))
      exact h1.symm.trans_le (sub_nonpos.2 (h2.trans_le h3))
    · set s := (max π l + 2 * π) / 2 with hs
      have hm : max π l < 2 * π := max_lt (lt_mul_of_one_lt_left hπ one_lt_two) hl.2
      have hs0 : max π l < s ∧ s < 2 * π := ⟨left_lt_add_div_two.2 hm, add_div_two_lt_right.2 hm⟩
      have hsπ := (le_max_left π l).trans_lt hs0.1
      have hh : translateHeight s < 0 := by
        refine div_neg_of_neg_of_pos ?_ (by norm_num)
        have := Real.sin_pos_of_pos_of_lt_pi (x := s - π) (sub_pos.2 hsπ)
            (sub_lt_iff_lt_add.2 (hs0.2.trans_eq (two_mul _)))
        rw [Real.sin_sub_pi] at this
        exact sub_pos.1 (sub_pos.1 (this.trans_le (le_sub_iff_add_le'.2 le_rfl)))
      have hh4 := (abs_le.1 (translateHeight_spec.2.2 s)).1
      have h1 := hseg s (-(3 / 4)) (translateHeight s / 2) (by norm_num)
          (lt_of_lt_of_le (by norm_num) hh4) (by linarith)
        (by linarith) fun h => h.2.not_gt ((div_lt_iff₀ zero_lt_two).2 (hh.trans_le (by norm_num)))
      have h2 := hg₁K _ (hoffc s (-(3 / 4)) (by norm_num [abs_neg])
          ((lt_of_lt_of_le (by norm_num) hh4).ne) (by norm_num))
        (hKnot k (s, -(3 / 4)) (by norm_num [abs_neg]) (by norm_num [abs_neg]))
      have h3 := hlens s (translateHeight s / 2) ⟨by linarith, hs0.2⟩ (fun h => h.2.not_gt hs0.1)
        (abs_lt.2 ⟨(lt_div_iff₀ zero_lt_two).2 (lt_of_lt_of_le (by norm_num) hh4), by linarith⟩)
            (hoffc s _ (abs_lt.2
            ⟨(lt_div_iff₀ zero_lt_two).2 (lt_of_lt_of_le (by norm_num) hh4), by linarith⟩)
          (by linarith) (((div_lt_iff₀ zero_lt_two).2 (hh.trans_le (by norm_num))).ne))
      exact (sub_nonneg.2 (h2.trans_le h3)).trans_eq h1
  exact key (fun _ => 0) continuousOn_const (fun k θ _ => by rw [hN0]; exact hasJump_const 0)
    (fun _ _ _ => rfl) rfl

end FloerAnalysis.Surgery.WindingFrame

end
