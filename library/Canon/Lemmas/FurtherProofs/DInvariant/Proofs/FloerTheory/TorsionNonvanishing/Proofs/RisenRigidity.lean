import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.StraightHeights
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SideTests
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.Admissibility

/-!
# Rigidity of the rising generators

On a winding there are finitely many points, off the circles and off the heights between the
middle of the rising piece and each crossing there, with these properties.  A periodic domain
without negative values at them vanishes, as they include the two last tips in each direction.  A
class between two generators with crossings on the rising piece of the index `j` whose domain
vanishes at them joins equal crossings off `j` and equal angles at `j`: they lie beside the ends
of a window about each crossing and of the part of a lower radius in the rising piece.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsWinding.exists_testPoints`:
  the points. -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

/-- The two last levels are at the ends of the rising piece. -/
theorem WindFrame.riseHeight_self {n : ℤ} (hn : n ≠ 0) :
    WindFrame.riseHeight n (-n) = -17 / 20 ∧ WindFrame.riseHeight n n = -13 / 20 := by
  constructor <;> refine Piece.injOn_turns .rise hn (WindFrame.turns_riseHeight (by simp)).1
    (by norm_num [Piece.lo, Piece.hi]) ((WindFrame.turns_riseHeight (by simp)).2.trans ?_)
  · rw [turns_turn]; simp
  · rw [turns_middle le_rfl (by norm_num)]

namespace WindFrame

open _root_.FloerTheory.TorsionNonvanishing.WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k} {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ}

variable (F) in
omit [RiemannSurface X] in
/-- The part of a dual band at a closed interval of heights is closed. -/
theorem isClosed_dual_heights (i : Fin k) (a b : ℝ) :
    IsClosed (F.dual i '' {p | p.2 ∈ uIcc a b}) := by
  have := F.isOfType.t2Space
  have hG := F.isBand_dual i
  have e : F.dual i '' {p | p.2 ∈ uIcc a b} = F.dual i '' (Icc 0 (2 * π) ×ˢ uIcc a b) :=
    Subset.antisymm (by
      rintro _ ⟨⟨s, t⟩, ht, rfl⟩
      obtain ⟨m, hm⟩ := exists_add_mem_Ico s
      exact ⟨(s + m * (2 * π), t), ⟨Ico_subset_Icc_self hm, ht⟩, hG.periodic_int m s t⟩)
      (image_mono fun p hp => hp.2)
  rw [e]
  exact ((isCompact_Icc.prod isCompact_uIcc).image hG.contMDiff.continuous).isClosed

/-- A crossing has a window of angles without other crossings. -/
theorem IsSmallTranslate.exists_isolatedWindow (hh : F.IsSmallTranslate n h) (A : Finset (Fin k))
    (q : Fin d) (u : Circle) : ∃ s δ : ℝ, Circle.exp s = u ∧ 0 < δ ∧ δ < 1 ∧
      ∀ r ∈ Icc (s - δ) (s + δ),
        F.family A n h q (Circle.exp r) ∈ circleSet F.lower → r = s := by
  have := F.isOfType.t2Space
  set T : Set Circle := {w | F.family A n h q w ∈ circleSet F.lower} with hT
  have hfin : T.Finite := (finite_iUnion fun a => (finite_crossings F.isCurveFamily_lower
    (hh.isCurveFamily A) (hh.crosses_lower_family A) a q).image Prod.snd).subset
      fun w hw => by
        obtain ⟨a, v, hv⟩ := mem_iUnion.1 hw
        exact mem_iUnion.2 ⟨a, (v, w), hv, rfl⟩
  set s := Complex.arg (u : ℂ) with hs
  have hnhds : ∀ᶠ r in 𝓝 s, Circle.exp r ∉ T \ {u} :=
    (Circle.exp.continuous.continuousAt).preimage_mem_nhds
      ((hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 (Circle.exp_arg u))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnhds
  refine ⟨s, min (δ / 2) (1 / 2), Circle.exp_arg u, lt_min (by linarith) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun r hr hmem => ?_⟩
  have habs : |r - s| ≤ min (δ / 2) (1 / 2) := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hne := hball (show dist r s < δ by
    rw [Real.dist_eq]; exact habs.trans_lt ((min_le_left _ _).trans_lt (by linarith)))
  have he : Circle.exp r = Circle.exp s := by
    rw [Circle.exp_arg u]
    by_contra h'
    exact hne ⟨hmem, h'⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  have h1 : |(m : ℝ) * (2 * π)| < 2 * π := by
    rw [show (m : ℝ) * (2 * π) = r - s by linarith]
    exact habs.trans_lt ((min_le_right _ _).trans_lt (by linarith [Real.two_le_pi]))
  rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at h1
  obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  simpa using hm

variable (F) in
/-- The part of a lower radius in the rising piece is an arc of its circle. -/
theorem exists_radiusWindow {j : Fin k} {a : Fin d} {x : ℝ} (hx : x ∈ F.nearLevel j a) :
    ∃ θ₁ θ₂ : ℝ, θ₁ ≤ θ₂ ∧ θ₂ < θ₁ + 2 * π ∧
      (∀ θ, θ = θ₁ ∨ θ = θ₂ → ∃ t, (t = -17 / 20 ∨ t = -13 / 20) ∧
        F.lower a (Circle.exp θ) = F.dual j (x, t)) ∧
      (∀ r ∈ Icc θ₁ θ₂, ∃ t ∈ Icc (-17 / 20 : ℝ) (-13 / 20),
        F.lower a (Circle.exp r) = F.dual j (x, t)) ∧
      ∀ t ∈ Ioo (-17 / 20 : ℝ) (-13 / 20),
        ∃ r ∈ Ico θ₁ θ₂, F.lower a (Circle.exp r) = F.dual j (x, t) := by
  have := F.isOfType.t2Space
  have ha := F.isCurveFamily_lower
  set I := Icc (-17 / 20 : ℝ) (-13 / 20) with hI
  set w : ℝ → Circle := fun t => invFun (F.lower a) (F.dual j (x, t)) with hw'
  have hw : ∀ t ∈ I, F.lower a (w t) = F.dual j (x, t) := fun t ht => invFun_eq <| by
    have hu : |4 * t + 3| < 1 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have := ((F.isRadial_near j).mem_iff a (x, 4 * t + 3) hu).2 hx
    rwa [subBand, show (1 / 4 : ℝ) * (4 * t + 3) + -3 / 4 = t by ring] at this
  have hwc : ContinuousOn w I :=
    ((ha.continuous a).isClosedEmbedding (ha.injective a)).isInducing.continuousOn_iff.2
      (((F.isBand_dual j).contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn.congr fun t ht => hw t ht)
  obtain ⟨θ, hθc, hθ⟩ := ModelDisk.exists_continuousOn_exp_eq (t₀ := -17 / 20) (t₁ := -13 / 20)
    (continuous_subtype_val.comp_continuousOn hwc) fun t _ => Circle.norm_coe _
  have hexp : ∀ t ∈ I, Circle.exp (θ t) = w t := fun t ht =>
    Subtype.ext ((Circle.coe_exp _).trans (hθ t ht).symm)
  have hpt : ∀ t ∈ I, F.lower a (Circle.exp (θ t)) = F.dual j (x, t) := fun t ht => by
    rw [hexp t ht, hw t ht]
  have hinj : ∀ t ∈ I, ∀ t' ∈ I, Circle.exp (θ t) = Circle.exp (θ t') → t = t' :=
    fun t ht t' ht' e => ((F.isBand_dual j).injective (x, t) (x, t')
      (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (abs_lt.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)
      (by rw [← hpt t ht, ← hpt t' ht', e])).1
  have hlo : (-17 / 20 : ℝ) ∈ I := left_mem_Icc.2 (by norm_num)
  have hhi : (-13 / 20 : ℝ) ∈ I := right_mem_Icc.2 (by norm_num)
  -- every angle between those of the ends is reached
  have hsurj : ∀ r ∈ uIcc (θ (-17 / 20)) (θ (-13 / 20)), ∃ t ∈ I, θ t = r := fun r hr => by
    have h' := intermediate_value_uIcc (a := (-17 / 20 : ℝ)) (b := -13 / 20)
      (by rwa [uIcc_of_le (by norm_num)]) hr
    rwa [uIcc_of_le (by norm_num)] at h'
  refine ⟨min (θ (-17 / 20)) (θ (-13 / 20)), max (θ (-17 / 20)) (θ (-13 / 20)), min_le_max,
    ?_, ?_, fun r hr => ?_, fun t ht => ?_⟩
  · by_contra! hle
    set θ₁ := min (θ (-17 / 20)) (θ (-13 / 20))
    obtain ⟨t, ht, e⟩ := hsurj (θ₁ + 2 * π)
      ⟨le_add_of_nonneg_right Real.two_pi_pos.le, hle⟩
    obtain ⟨t₁, ht₁, e₁⟩ := hsurj θ₁ ⟨le_rfl, min_le_max⟩
    have := hinj t ht t₁ ht₁ (by rw [e, e₁, Circle.periodic_exp])
    rw [this, e₁] at e
    linarith [Real.two_pi_pos]
  · intro r hr
    rcases hr with rfl | rfl
    · rcases min_choice (θ (-17 / 20)) (θ (-13 / 20)) with e | e <;> rw [e]
      exacts [⟨_, Or.inl rfl, hpt _ hlo⟩, ⟨_, Or.inr rfl, hpt _ hhi⟩]
    · rcases max_choice (θ (-17 / 20)) (θ (-13 / 20)) with e | e <;> rw [e]
      exacts [⟨_, Or.inl rfl, hpt _ hlo⟩, ⟨_, Or.inr rfl, hpt _ hhi⟩]
  · obtain ⟨t, ht, e⟩ := hsurj r hr
    exact ⟨t, ht, e ▸ hpt t ht⟩
  · have hθI : InjOn θ I := fun t ht t' ht' e => hinj t ht t' ht' (congrArg _ e)
    refine ⟨θ t, ?_, hpt t (Ioo_subset_Icc_self ht)⟩
    have htI := Ioo_subset_Icc_self ht
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by norm_num) hθc hθI with hm | hm
    · exact ⟨(min_le_left _ _).trans (hm hlo htI ht.1).le,
        (hm htI hhi ht.2).trans_le (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (hm htI hhi ht.2).le,
        (hm hlo htI ht.1).trans_le (le_max_left _ _)⟩

namespace IsWinding

variable [Nonempty X]

/-- Points beside the ends of a window about a crossing off the index. -/
theorem exists_upperTest (hw : F.IsWinding n h) {c' : F.GeneratorIndex A n} {q : Fin d}
    {K : Set X} (hK : IsClosed K) (hKq : Disjoint K (range (F.family A n h q))) :
    ∃ S : Set X, S.Finite ∧ Disjoint S (circleSet F.lower ∪ circleSet (F.family A n h)) ∧
      Disjoint S K ∧ ∀ (c : F.GeneratorIndex A n)
        (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
          (SymmetricProductSpace.mk fun l => F.crossingPoint A n h l (c.1.2 l))
          (SymmetricProductSpace.mk fun l => F.crossingPoint A n h l (c'.1.2 l))) (f : X → ℤ),
        IsDomain (range ∘ F.lower) (range ∘ F.family A n h) φ f → (∀ p ∈ S, f p = 0) →
        F.crossingPoint A n h q (c.1.2 q) = F.crossingPoint A n h q (c'.1.2 q) := by
  have hh := hw.isSmallTranslate
  have ha := F.isCurveFamily_lower
  have hb := hh.isCurveFamily A
  have hmem : ∀ (c : F.GeneratorIndex A n) l, F.crossingPoint A n h l (c.1.2 l) ∈
      range (F.family A n h l) ∩ range (F.lower (c.1.1 l)) := fun c l =>
    (hh.bijOn_crossingPoint A l (c.1.1 l)).mapsTo (c.2 l)
  choose v hv using fun l => (hmem c' l).1
  obtain ⟨s, δ, hs, hδ, hδ1, hiso⟩ := hh.exists_isolatedWindow A q (v q)
  have hend : ∀ θ, θ = s - δ ∨ θ = s + δ →
      ∀ a, F.family A n h q (Circle.exp θ) ∉ range (F.lower a) := fun θ hθ a ha' => by
    have := hiso θ (by rcases hθ with rfl | rfl <;> constructor <;> linarith)
      (mem_iUnion.2 ⟨a, ha'⟩)
    rcases hθ with rfl | rfl <;> linarith
  have htest : ∀ θ, θ = s - δ ∨ θ = s + δ → ∃ p p' : X,
      p ∉ circleSet F.lower ∪ circleSet (F.family A n h) ∧
      p' ∉ circleSet F.lower ∪ circleSet (F.family A n h) ∧ p ∉ K ∧ p' ∉ K ∧ ∀ g : X → ℤ,
      (∀ u ∈ (circleSet F.lower ∪ circleSet (F.family A n h))ᶜ, ∀ w ∈ connectedComponentIn
        (circleSet F.lower ∪ circleSet (F.family A n h))ᶜ u, g w = g u) →
      ∀ m, HasJump g (F.family A n h q) θ m → g p - g p' = m := fun θ hθ =>
    exists_sideTest ((Stab.eventually_sidePoint_mem_offCurves hb ha (hend θ hθ)).mono fun ε hε =>
      ⟨fun hm => hε.1 (Or.symm hm), fun hm => hε.2 (Or.symm hm)⟩) hK
      (disjoint_right.1 hKq (mem_range_self _))
  obtain ⟨p₁, p₁', h1, h1', hK1, hK1', hj1⟩ := htest _ (Or.inl rfl)
  obtain ⟨p₂, p₂', h2, h2', hK2, hK2', hj2⟩ := htest _ (Or.inr rfl)
  refine ⟨{p₁, p₁', p₂, p₂'}, by simp,
    by simp only [disjoint_insert_left, disjoint_singleton_left]; exact ⟨h1, h1', h2, h2'⟩,
    by simp only [disjoint_insert_left, disjoint_singleton_left]; exact ⟨hK1, hK1', hK2, hK2'⟩,
    fun c φ f hf hS => ?_⟩
  choose u hu using fun l => (hmem c l).1
  have hconst := fun p hp w hw => hf.eq_of_mem_connectedComponentIn (p := p) (s := w)
    (fun l => ha.isClosed_range l) (fun l => hb.isClosed_range l) hp hw
  obtain ⟨r, hr, hru⟩ := exists_upper_corner ha hb hf (k := q) (u := u) (v := v)
    (congrArg _ (funext hu)) (congrArg _ (funext hv)) (θ₁ := s - δ) (θ₂ := s + δ) (by linarith)
    (by linarith [Real.two_le_pi]) (hend _ (Or.inl rfl)) (hend _ (Or.inr rfl))
    (fun m hm => by rw [← hj1 f hconst m hm, hS p₁ (by simp), hS p₁' (by simp), sub_self])
    (fun m hm => by rw [← hj2 f hconst m hm, hS p₂ (by simp), hS p₂' (by simp), sub_self])
    ⟨s, ⟨by linarith, by linarith⟩, hs⟩
  have : r = s := hiso r (Ico_subset_Icc_self hr) (by
    rw [hru, hu q]
    exact mem_iUnion.2 ⟨_, (hmem c q).2⟩)
  rw [← hu q, ← hv q, ← hru, this, hs]

/-- Points beside the ends of a lower radius in the rising piece. -/
theorem exists_lowerTest (hw : F.IsWinding n h) {j : Fin k} (hj : j ∈ A)
    {c' : F.GeneratorIndex A n} {x' : ℝ} {l' : ℤ}
    (hc' : c'.1.2 (F.idx j) = Crossing.wound j Piece.rise x' l') {K : Set X} (hK : IsClosed K)
    (hKj : ∀ x t, (t = -17 / 20 ∨ t = -13 / 20) → F.dual j (x, t) ∉ K) :
    ∃ S : Set X, S.Finite ∧ Disjoint S (circleSet F.lower ∪ circleSet (F.family A n h)) ∧
      Disjoint S K ∧ ∀ (c : F.GeneratorIndex A n) (x : ℝ) (l : ℤ),
        c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l → c.1.1 = c'.1.1 →
        ∀ (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
          (SymmetricProductSpace.mk fun l => F.crossingPoint A n h l (c.1.2 l))
          (SymmetricProductSpace.mk fun l => F.crossingPoint A n h l (c'.1.2 l))) (f : X → ℤ),
        IsDomain (range ∘ F.lower) (range ∘ F.family A n h) φ f → (∀ p ∈ S, f p = 0) →
        x = x' := by
  have hh := hw.isSmallTranslate
  have ha := F.isCurveFamily_lower
  have hb := hh.isCurveFamily A
  have hmem : ∀ (c : F.GeneratorIndex A n) l, F.crossingPoint A n h l (c.1.2 l) ∈
      range (F.family A n h l) ∩ range (F.lower (c.1.1 l)) := fun c l =>
    (hh.bijOn_crossingPoint A l (c.1.1 l)).mapsTo (c.2 l)
  set a := c'.1.1 (F.idx j) with ha'
  obtain ⟨-, -, hx'I, hx'P, hl'⟩ := hc' ▸ c'.2 (F.idx j)
  have hx' : x' ∈ F.nearLevel j a := by simpa [pieceLevel] using hx'P
  obtain ⟨θ₁, θ₂, h12, h2π, hends, hpt, hint⟩ := F.exists_radiusWindow hx'
  have hend : ∀ θ, θ = θ₁ ∨ θ = θ₂ →
      (∀ q, F.lower a (Circle.exp θ) ∉ range (F.family A n h q)) ∧
        F.lower a (Circle.exp θ) ∉ K := fun θ hθ => by
    obtain ⟨t, ht, e⟩ := hends θ hθ
    rw [e]
    refine ⟨fun q hq => hh.dual_notMem_family (i := j)
      (by rcases ht with rfl | rfl <;> norm_num) (fun _ m hm => ?_) (fun h' => absurd hj h')
      (mem_iUnion.2 ⟨q, hq⟩), hKj x' t ht⟩
    have hlt := hh.abs_windAngle_sub_lt (i := j) (t := t)
      (by rcases ht with rfl | rfl <;> norm_num)
    obtain ⟨z, hz⟩ : ∃ z : ℤ, FloerTheory.TorsionNonvanishing.turns n t = z := by
      rcases ht with rfl | rfl
      exacts [⟨-n, by rw [turns_turn]; push_cast; ring⟩,
        ⟨n, turns_middle le_rfl (by norm_num)⟩]
    have := F.gap_lt_of_mem_pieceLevel hx'P (z + m)
    rw [hm] at this
    rw [turnShift, hz] at hlt
    push_cast at this
    rw [show F.windAngle n h j t + (m : ℝ) * (2 * π) - (z + m) * (2 * π) =
      F.windAngle n h j t - 2 * π * z by ring] at this
    linarith
  have htest : ∀ θ, θ = θ₁ ∨ θ = θ₂ → ∃ p p' : X,
      p ∉ circleSet F.lower ∪ circleSet (F.family A n h) ∧
      p' ∉ circleSet F.lower ∪ circleSet (F.family A n h) ∧ p ∉ K ∧ p' ∉ K ∧ ∀ g : X → ℤ,
      (∀ u ∈ (circleSet F.lower ∪ circleSet (F.family A n h))ᶜ, ∀ w ∈ connectedComponentIn
        (circleSet F.lower ∪ circleSet (F.family A n h))ᶜ u, g w = g u) →
      ∀ m, HasJump g (F.lower a) θ m → g p - g p' = m := fun θ hθ =>
    exists_sideTest (Stab.eventually_sidePoint_mem_offCurves ha hb (hend θ hθ).1) hK (hend θ hθ).2
  obtain ⟨p₁, p₁', h1, h1', hK1, hK1', hj1⟩ := htest _ (Or.inl rfl)
  obtain ⟨p₂, p₂', h2, h2', hK2, hK2', hj2⟩ := htest _ (Or.inr rfl)
  refine ⟨{p₁, p₁', p₂, p₂'}, by simp,
    by simp only [disjoint_insert_left, disjoint_singleton_left]; exact ⟨h1, h1', h2, h2'⟩,
    by simp only [disjoint_insert_left, disjoint_singleton_left]; exact ⟨hK1, hK1', hK2, hK2'⟩,
    fun c x l hc hσ φ f hf hS => ?_⟩
  choose u hu using fun a => (hmem c (c.1.1.symm a)).2
  choose v hv using fun a => (hmem c' (c'.1.1.symm a)).2
  simp only [Equiv.apply_symm_apply] at hu hv
  have hconst := fun p hp w hw => hf.eq_of_mem_connectedComponentIn (p := p) (s := w)
    (fun l => ha.isClosed_range l) (fun l => hb.isClosed_range l) hp hw
  obtain ⟨ht', -⟩ := hh.crossingHeight_spec hx'I hx'P hl'
  obtain ⟨r', hr', hr'e⟩ := hint _ ht'
  obtain ⟨r, hr, hru⟩ := exists_lower_corner ha hb hf (k := a) (u := u) (v := v)
    ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨c.1.1, funext fun q => by simp [hu]⟩)
    ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨c'.1.1, funext fun q => by simp [hv]⟩)
    (θ₁ := θ₁) (θ₂ := θ₂) h12 h2π (hend _ (Or.inl rfl)).1 (hend _ (Or.inr rfl)).1
    (fun m hm => by rw [← hj1 f hconst m hm, hS p₁ (by simp), hS p₁' (by simp), sub_self])
    (fun m hm => by rw [← hj2 f hconst m hm, hS p₂ (by simp), hS p₂' (by simp), sub_self])
    ⟨r', hr', ha.injective a (by
      rw [hr'e, hv a, ha', Equiv.symm_apply_apply, hc', crossingPoint])⟩
  obtain ⟨t, ht, hte⟩ := hpt r (Ico_subset_Icc_self hr)
  obtain ⟨-, -, hxI, hxP, hl⟩ := hc ▸ c.2 (F.idx j)
  obtain ⟨htx, -⟩ := hh.crossingHeight_spec hxI hxP hl
  rw [hru, hu a, ha', ← hσ, Equiv.symm_apply_apply, hc, crossingPoint] at hte
  obtain ⟨-, m, hm⟩ := (F.isBand_dual j).injective (x, _) (x', t)
    ((Piece.abs_lt_of_mem_Icc (Ioo_subset_Icc_self htx)).trans (by norm_num))
    (_root_.abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) hte
  exact eq_of_mem_Ico hxI hx'I hm

/-- **The test points.** -/
theorem exists_testPoints (hw : F.IsWinding n h) (hn : n ≠ 0) {j : Fin k} (hj : j ∈ A) :
    ∃ Z : Set X, Z.Finite ∧ Disjoint Z (circleSet F.lower ∪ circleSet (F.family A n h)) ∧
      (∀ (c : F.GeneratorIndex A n) (x : ℝ) (l : ℤ),
        c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l → Disjoint Z
          (F.dual j '' {p | p.2 ∈ uIcc (-3 / 4) (F.crossingHeight n h j Piece.rise x l)})) ∧
      (∀ f : X → ℤ,
        IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} f →
        (∀ p ∈ Z, 0 ≤ f p) →
        ∀ p ∉ circleSet F.lower ∪ circleSet (F.family A n h), f p = 0) ∧
      ∀ (c c' : F.GeneratorIndex A n) (x x' : ℝ) (l l' : ℤ),
        c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l →
        c'.1.2 (F.idx j) = Crossing.wound j Piece.rise x' l' →
        ∀ (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
          (SymmetricProductSpace.mk fun l => F.crossingPoint A n h l (c.1.2 l))
          (SymmetricProductSpace.mk fun l => F.crossingPoint A n h l (c'.1.2 l))) (f : X → ℤ),
        IsDomain (range ∘ F.lower) (range ∘ F.family A n h) φ f → (∀ p ∈ Z, f p = 0) →
        c.1.1 = c'.1.1 ∧ (∀ q, q ≠ F.idx j → c.1.2 q = c'.1.2 q) ∧ x = x' := by
  classical
  have hh := hw.isSmallTranslate
  have : Finite (F.GeneratorIndex A n) :=
    have := (hh.diagram (F.idx j).pos A (hw.isPreconnected A) F.z (hw.z_notMem A)).finite_generator
    Finite.of_equiv _ (hh.generatorEquiv (F.idx j).pos A (hw.isPreconnected A) F.z
      (hw.z_notMem A)).symm
  -- the heights between the middle and the crossings
  have hT : ∀ c : F.GeneratorIndex A n, ∃ t ∈ Ioo (-17 / 20 : ℝ) (-13 / 20),
      ∀ x l, c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l →
        t = F.crossingHeight n h j Piece.rise x l := fun c => by
    by_cases hc : ∃ x l, c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l
    · obtain ⟨x, l, hc⟩ := hc
      obtain ⟨-, -, hxI, hxP, hl⟩ := hc ▸ c.2 (F.idx j)
      refine ⟨_, (hh.crossingHeight_spec hxI hxP hl).1, fun x' l' hc' => ?_⟩
      obtain ⟨-, -, rfl, rfl⟩ := Crossing.wound.inj (hc.symm.trans hc')
      rfl
    · exact ⟨-3 / 4, by norm_num, fun x l h' => absurd ⟨x, l, h'⟩ hc⟩
  choose t htI htc using hT
  set K := ⋃ c, F.dual j '' {p | p.2 ∈ uIcc (-3 / 4) (t c)} with hK'
  have hK : IsClosed K := isClosed_iUnion_of_finite fun c => F.isClosed_dual_heights j _ _
  have hKin : ∀ p ∈ K, ∃ r : ℝ × ℝ, r.2 ∈ Ioo (-17 / 20 : ℝ) (-13 / 20) ∧ F.dual j r = p := by
    intro p hp
    obtain ⟨c, r, hr, rfl⟩ := mem_iUnion.1 hp
    exact ⟨r, ⟨(lt_min (by norm_num) (htI c).1).trans_le hr.1,
      hr.2.trans_lt (max_lt (by norm_num) (htI c).2)⟩, rfl⟩
  have hKends : ∀ x t', (t' = -17 / 20 ∨ t' = -13 / 20) → F.dual j (x, t') ∉ K :=
    fun x t' ht' hm => by
      obtain ⟨r, hr, e⟩ := hKin _ hm
      have := ((F.isBand_dual j).injective r (x, t')
        (_root_.abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
        (by rcases ht' with rfl | rfl <;> norm_num) e).1
      simp only at this
      rcases ht' with rfl | rfl <;> linarith [hr.1, hr.2]
  have hKq : ∀ q, q ≠ F.idx j → Disjoint K (range (F.family A n h q)) := fun q hq => by
    refine disjoint_left.2 fun p hp hm => ?_
    obtain ⟨r, hr, rfl⟩ := hKin p hp
    obtain ⟨u, hu⟩ := hm
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [F.family_exp A n (hh.periodic q)] at hu
    exact hq (F.eq_idx_of_windBand_eq_dual (hh.abs_lt q s)
      (_root_.abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩) hu)
  -- the points
  have hU : ∀ (c' : F.GeneratorIndex A n) (q : Fin d), ∃ S : Set X, S.Finite ∧
      Disjoint S (circleSet F.lower ∪ circleSet (F.family A n h)) ∧ Disjoint S K ∧
      (q ≠ F.idx j → ∀ (c : F.GeneratorIndex A n)
        (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
          (SymmetricProductSpace.mk fun l => F.crossingPoint A n h l (c.1.2 l))
          (SymmetricProductSpace.mk fun l => F.crossingPoint A n h l (c'.1.2 l))) (f : X → ℤ),
        IsDomain (range ∘ F.lower) (range ∘ F.family A n h) φ f → (∀ p ∈ S, f p = 0) →
        F.crossingPoint A n h q (c.1.2 q) = F.crossingPoint A n h q (c'.1.2 q)) := fun c' q => by
    by_cases hq : q = F.idx j
    · exact ⟨∅, finite_empty, empty_disjoint _, empty_disjoint _, fun h' => absurd hq h'⟩
    · obtain ⟨S, hS⟩ := hw.exists_upperTest (c' := c') hK (hKq q hq)
      exact ⟨S, hS.1, hS.2.1, hS.2.2.1, fun _ => hS.2.2.2⟩
  choose U hUf hUo hUK hU using hU
  have hR : ∀ c' : F.GeneratorIndex A n, ∃ S : Set X, S.Finite ∧
      Disjoint S (circleSet F.lower ∪ circleSet (F.family A n h)) ∧ Disjoint S K ∧
      ∀ x' l', c'.1.2 (F.idx j) = Crossing.wound j Piece.rise x' l' →
      ∀ (c : F.GeneratorIndex A n) (x : ℝ) (l : ℤ),
        c.1.2 (F.idx j) = Crossing.wound j Piece.rise x l → c.1.1 = c'.1.1 →
        ∀ (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
          (SymmetricProductSpace.mk fun l => F.crossingPoint A n h l (c.1.2 l))
          (SymmetricProductSpace.mk fun l => F.crossingPoint A n h l (c'.1.2 l))) (f : X → ℤ),
        IsDomain (range ∘ F.lower) (range ∘ F.family A n h) φ f → (∀ p ∈ S, f p = 0) →
        x = x' := fun c' => by
    by_cases hc : ∃ x l, c'.1.2 (F.idx j) = Crossing.wound j Piece.rise x l
    · obtain ⟨x', l', hc'⟩ := hc
      obtain ⟨S, hSf, hSo, hSK, hS⟩ := hw.exists_lowerTest hj hc' hK hKends
      refine ⟨S, hSf, hSo, hSK, fun x'' l'' hc'' => ?_⟩
      obtain ⟨-, -, rfl, rfl⟩ := Crossing.wound.inj (hc'.symm.trans hc'')
      exact hS
    · exact ⟨∅, finite_empty, empty_disjoint _, empty_disjoint _,
        fun x' l' h' => absurd ⟨x', l', h'⟩ hc⟩
  choose R hRf hRo hRK hR using hR
  set T : Set X := ⋃ i ∈ A, {F.tipPoint n n i, F.tipPoint n (-n) i} with hT
  refine ⟨T ∪ (⋃ c', (⋃ q, U c' q) ∪ R c'), ?_, ?_, fun c x l hc => ?_,
    fun f hf hpos => ?_, fun c c' x x' l l' hc hc' φ f hf hzero => ?_⟩
  · exact ((A.finite_toSet.biUnion fun i _ => toFinite _)).union
      (finite_iUnion fun c' => (finite_iUnion (hUf c')).union (hRf c'))
  · simp only [hT, disjoint_union_left, disjoint_iUnion_left, disjoint_insert_left,
      disjoint_singleton_left]
    exact ⟨fun i hi => ⟨hw.tipPoint_notMem A i n le_rfl (Or.inl hi),
      hw.tipPoint_notMem A i (-n) (abs_neg n).le (Or.inl hi)⟩, fun c' => ⟨hUo c', hRo c'⟩⟩
  · have hsub : F.dual j '' {p | p.2 ∈ uIcc (-3 / 4) (F.crossingHeight n h j Piece.rise x l)} ⊆
        K := by
      rw [← htc c x l hc]
      exact subset_iUnion (fun c => F.dual j '' {p | p.2 ∈ uIcc (-3 / 4) (t c)}) c
    refine Disjoint.mono_right hsub ?_
    simp only [hT, disjoint_union_left, disjoint_iUnion_left, disjoint_insert_left,
      disjoint_singleton_left]
    refine ⟨fun i _ => ?_, fun c' => ⟨hUK c', hRK c'⟩⟩
    obtain ⟨hlo, hhi⟩ := riseHeight_self hn
    rcases eq_or_ne i j with rfl | hij
    · exact ⟨hKends _ _ (Or.inr hhi), hKends _ _ (Or.inl hlo)⟩
    · constructor <;> intro hm <;> obtain ⟨r, hr, e⟩ := hKin _ hm <;>
        refine hij (F.dual_disjoint j i r (F.tip i, _)
          (_root_.abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
          (by simp only [hlo, hhi]; norm_num) e).symm
  · obtain ⟨P, xs, ys, -, -, hspan, -⟩ := hw.exists_periodicBasis A
    intro p hp
    rw [hspan f hf p hp, Finset.sum_eq_zero fun b hb => ?_]
    have h₁ := hpos (F.tipPoint n n b) (Or.inl (mem_iUnion₂.2 ⟨b, hb, Or.inl rfl⟩))
    have h₂ := hpos (F.tipPoint n (-n) b) (Or.inl (mem_iUnion₂.2 ⟨b, hb, Or.inr rfl⟩))
    rw [hw.apply_tipPoint hf hb le_rfl] at h₁
    rw [hw.apply_tipPoint hf hb (abs_neg n).le, neg_mul, neg_neg] at h₂
    rw [mul_eq_zero.1 (le_antisymm (by linarith) h₂ : n * F.exponent f b = 0) |>.resolve_left hn,
      zero_mul]
  · have hq : ∀ q, q ≠ F.idx j →
        F.crossingPoint A n h q (c.1.2 q) = F.crossingPoint A n h q (c'.1.2 q) := fun q hq =>
      hU c' q hq c φ f hf fun p hp =>
        hzero p (Or.inr (mem_iUnion.2 ⟨c', Or.inl (mem_iUnion.2 ⟨q, hp⟩)⟩))
    have hσ' : ∀ q, q ≠ F.idx j → c.1.1 q = c'.1.1 q := fun q hq' => by
      by_contra hne
      exact disjoint_left.1 (F.lower_disjoint hne)
        ((hh.bijOn_crossingPoint A q _).mapsTo (c.2 q)).2
        (hq q hq' ▸ ((hh.bijOn_crossingPoint A q _).mapsTo (c'.2 q)).2)
    have hσ : c.1.1 = c'.1.1 := Equiv.ext fun q => by
      rcases eq_or_ne q (F.idx j) with rfl | hq'
      · obtain ⟨q, hq''⟩ := c.1.1.surjective (c'.1.1 (F.idx j))
        rcases eq_or_ne q (F.idx j) with rfl | hne
        · exact hq''
        · exact absurd (c'.1.1.injective ((hσ' q hne).symm.trans hq'')) hne
      · exact hσ' q hq'
    refine ⟨hσ, fun q hq' => (hh.bijOn_crossingPoint A q (c.1.1 q)).injOn (c.2 q)
      (by rw [hσ]; exact c'.2 q) (hq q hq'), hR c' x' l' hc' c x l hc hσ φ f hf fun p hp =>
        hzero p (Or.inr (mem_iUnion.2 ⟨c', Or.inr hp⟩))⟩

end IsWinding

end WindFrame

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
