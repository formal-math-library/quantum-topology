/-
The slices of the chords at the ends of discs with two positive chords.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.MixedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedFrames
import Canon.Lemmas.FurtherProofs.KnotContact.Point.NearTrails
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ProductPlaces
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FamilyLocal

/-!
# The slices of discs with two positive chords

The product of a chord from the origin to a thin knot and one back to the origin counts discs.  For
structures near the model their chords lie near the positive ones, if these are next to each other,
and long chords occur next to the opposite slice only.

## Main results

* `KnotContact.Thin.AxisKnot.eventually_product_slices`: for discs with a wide slice on top.
* `KnotContact.Thin.AxisKnot.eventually_near_words`: for all discs that the product counts.
-/

open Filter Set Topology Braid
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

open LinkCoordinates

/-- The ends of a disc that the product counts. -/
theorem IsProductDisc.exists_isDisc {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    {a c : LinkChord K p} {E : LinkDisc K p J} (h : IsProductDisc a c E) (hp : ∀ s, K 0 s ≠ p) :
    ∃ (l : ℕ) (x : Fin (l + 1) → ℝ) (e : Fin (l + 1) → LinkChord K p) (b : Fin (l + 1) → Bool),
      IsDisc (conormalCone K ∪ fibreCone p) J x E.toFun (a.cylinder false)
        (fun i => (e i).cylinder (b i)) ∧
      (∀ i : Fin l, (e i.castSucc).IsPure ∧ b i.castSucc = false) ∧ e (Fin.last l) = c ∧
      b (Fin.last l) = true ∧ ∀ i, (E.chord i).IsPure → ∃ j : Fin l, E.chord i = e j.castSucc := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, rfl, h6, h7, -⟩ := h
  have hu := E.isDisc
  obtain ⟨k, x, hx, b, u, d, e, _⟩ := E
  obtain _ | l := k
  · exact absurd h2 (lt_irrefl 0)
  refine ⟨l, x, e, b, hu, fun i => ⟨h7 i.castSucc (by simp), h5 i.castSucc (by simp)⟩,
    h6 (Fin.last l) rfl, h3, fun i hi => ?_⟩
  obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
  · exact ⟨i, rfl⟩
  · obtain ⟨s, hs, -⟩ := hi.2
    exact absurd (hs.trans h4.2.1) (hp s)

namespace Thin

variable {n m M q : ℕ}

/-- The distances of the slices. -/
private theorem coe_wideAngle_eq_iff (hm : 0 < m) {s t : ZMod (2 * m)} {x : ℝ} :
    (wideAngle t : Real.Angle) = wideAngle s + (x : ℝ) ↔
      ∃ d : ℤ, t = s + d ∧ x = d * (Real.pi / m) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨t.val - s.val - 2 * m * k, ?_, ?_⟩
    · have h1 : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self _
      push_cast at h1 ⊢
      rw [h1]
      simp
    · rw [wideAngle, wideAngle] at hk
      push_cast
      field_simp at hk ⊢
      linarith
  · rintro ⟨d, rfl, rfl⟩
    obtain ⟨k, hk⟩ : ((2 * m : ℕ) : ℤ) ∣ (s + d).val - (s.val + d) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    refine ⟨k, ?_⟩
    have h1 : ((s + d).val : ℝ) = s.val + d + 2 * m * k := by
      have h2 : (((s + d).val : ℤ) : ℝ) - (s.val + d) = 2 * m * k := by exact_mod_cast hk
      push_cast at h2
      linarith
    rw [wideAngle, wideAngle, h1]
    field_simp
    ring

/-- The lengths tell the short chords from the long ones. -/
theorem AxisKnot.eventually_one_le_length_iff (n : ℕ) {M : ℕ} (hM : 0 < M) (δ b c : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ β : Blocks n, β.length = M →
      ∀ A : AxisKnot n (M * q), A.IsThin β q δ b c ε → ∀ y, 1 ≤ (A.name y).length ↔ y.IsLong := by
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hfin : {β : Blocks n | β.length = M}.Finite := List.finite_length_eq _ M
  refine (eventually_all_finite hfin).2 fun β hβ => ?_
  by_cases h : IsSliced (M * q) (β.slot β.length) (ripple (M * q) b (b ^ 2) (β.radius δ))
    (ripple (M * q) b 0 fun i θ => β.height δ i θ + c)
  · filter_upwards [Thin.eventually_one_le_length_iff (Nat.mul_pos hM hq) h.toIsConfLoop]
      with ε hε A hA using hε hA.isNaming
  · exact .of_forall fun ε A hA => absurd hA.isSliced h

/-- **The slices of the letters of discs with two positive chords**, for structures near the
model. -/
theorem AxisKnot.eventually_product_slices (n : ℕ) {M : ℕ} (hM : 0 < M) (δ b₀ c : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ β : Blocks n, β.IsClosed M →
      ∀ A : AxisKnot n (M * q), A.IsThin β q δ b₀ c ε →
      HasMorseLinkChords A.knot 0 → (∀ s, ‖A.knot 0 s‖ < 2) →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      (∀ j, IsCylindrical (J j)) → ∀ᶠ j in atTop, ∀ (l : ℕ) (x : Fin (l + 1) → ℝ) (u : ℂ → Phase)
        (e : Fin (l + 1) → LinkChord A.knot 0) (b : Fin (l + 1) → Bool) s i t k,
      IsDisc (conormalCone A.knot ∪ fibreCone 0) (J j) x u
        ((A.axisName (.toWide s i)).cylinder false) (fun i => (e i).cylinder (b i)) →
      (∀ i : Fin l, (e i.castSucc).IsPure ∧ b i.castSucc = false) →
      e (Fin.last l) = A.axisName (.fromNarrow t k) → b (Fin.last l) = true → ∀ i : Fin l,
      (1 ≤ (e i.castSucc).length →
        (s = opposite t ∨ s + 1 = opposite t) ∧ t ≠ s ∧ t ≠ s + 1) ∧
      ∀ s' p, (t = s ∨ t = s + 1) → e i.castSucc = (A.name (.b s' p)).toLinkChord 0 →
        ∃ d : ℤ, |d| ≤ 3 ∧ s' = s + d := by
  filter_upwards [eventually_gt_atTop 1] with q hq1
  have hfin : {β : Blocks n | β.length = M}.Finite := List.finite_length_eq _ M
  suffices h : ∀ β : Blocks n, β.length = M → ∀ᶠ ε : ℝ in 𝓝[>] 0, _ from
    ((eventually_all_finite hfin).2 h).mono fun ε h β hβ => h β hβ.length_eq
  intro β hβM
  by_cases hsl : IsSliced (M * q) (β.slot M) (ripple (M * q) b₀ (b₀ ^ 2) (β.radius δ))
    (ripple (M * q) b₀ 0 fun i θ => β.height δ i θ + c) ∧
      ∀ i, IsWave (M * q) (ripple (M * q) b₀ (b₀ ^ 2) (β.radius δ) i)
  swap
  · exact .of_forall fun ε A hA => absurd ⟨hβM ▸ hA.isSliced, hA.isWave⟩ hsl
  obtain ⟨hsl, hwave⟩ := hsl
  have hm1 : 1 < M * q := by nlinarith
  have hm0 : 0 < M * q := by omega
  obtain ⟨C, htame, hsteep⟩ := hsl.exists_isTame_of_isWave hm0 hwave
  filter_upwards [self_mem_nhdsWithin, IsTame.eventually_product_angles (n := n) hm1 C,
    eventually_all.2 fun i => hsl.eventually_slice_axis hm0 (hwave i)] with ε (hε : 0 < ε) hang
      hcrit A hA hnd hK2 J hJ hJn
  have hF (c : LinkChord A.knot 0) : (A.framing c).IsOver (c.cylinder false) :=
    (hA.isChordFraming c).2.1
  have hR : ∀ x ∈ conormalCone A.knot ∪ fibreCone 0, ‖x.1‖ ≤ 3 := by
    rintro x (⟨-, s, hs, -⟩ | hx)
    · exact hs ▸ (hK2 s).le.trans (by norm_num)
    · rw [hx.1, norm_zero]
      norm_num
  filter_upwards [hJ.eventually_isModelTrail hJn hnd (fun s => (hK2 s).le.trans (by norm_num))
    hA.continuous_angle hA.hasAngle hF] with j hj l x u e b s i t k hu he hlast hb
  have hfrom := hA.isAxisNaming.isFromKnot (.fromNarrow t k) id
  have hto := hA.isAxisNaming.isToKnot (.toWide s i) trivial
  have hlast' : (e (Fin.last l)).IsFromKnot := hlast ▸ hfrom.1
  set e' : Fin (l + 1) → LinkChord A.knot 0 × Bool := fun i => (e i, b i) with he'
  set c₀ := A.axisName (.toWide s i) with hc₀
  have hu' : IsDisc (conormalCone A.knot ∪ fibreCone 0) (J j) x u (c₀.cylinder false)
    fun i => (e' i).1.cylinder (e' i).2 := hu
  obtain ⟨a, ha⟩ := (hu'.isFramedDisc (hF _) fun i => isOver_endFraming hF (e' i)).exists_hasClasses
    hu'.strictMono
  have hhead : HasLastHead e' := fun i hi => by
    obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · exact absurd ((he i).2.symm.trans hi) (by decide)
    · refine ⟨hlast', fun j hj => ?_⟩
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
      exact ⟨Fin.castSucc_lt_last j, (he j).2, (he j).1⟩
  have h1 := hj (c₀, false) (l + 1) e' a hhead ⟨x, u, hu', ha⟩
  have hact := hu'.sum_action_le (c := (c₀, false)) (hJn j) (fun y hy hyR v => by
    rw [hJ.far j y hy hyR.le, modelStructure_apply hy hyR.le]) hR hnd
  have hcos (a) (ha : A.knot 0 a = (e (Fin.last l)).start.1) :
      Real.cos (2 * (M * q : ℕ) * (n * a)) < 0 := by
    obtain ⟨-, k', hk'⟩ := eq_of_point_eq hA.isSliced.toIsConfLoop hε
      ((hA.knot_eq a).symm.trans (ha.trans ((congrArg (fun x => x.start.1) hlast).trans hfrom.2)))
    obtain h2 := (sin_narrowAngle hm0 t).2.1
    rw [sub_eq_iff_eq_add'.1 hk', AxisChord.foot, mul_add, show 2 * (M * q : ℕ) *
      (k' * (2 * Real.pi)) = (2 * (M * q : ℕ) * k' : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, h2]
    norm_num
  obtain ⟨h2, h3⟩ := hang htame hwave hsteep hcrit A.knot ⟨0, hA.pos⟩ hA.knot_eq hnd hK2
    A.coordinates A.angle hA.continuous_angle hA.hasAngle A.framing hF c₀ l e' a _ hto.1 he hlast'
    hb hcos hact h1 _ rfl _ _ rfl rfl
  -- the angles of the feet
  have hfoot (x : LinkChord A.knot 0 × Bool) {i' : Fin n} {θ : ℝ}
      (h4 : (bif x.2 then x.1.start else x.1.finish).1 =
        point (ripple (M * q) b₀ (b₀ ^ 2) (β.radius δ))
          (ripple (M * q) b₀ 0 fun i θ => β.height δ i θ + c) ε i' θ)
      (h5 : (bif x.2 then x.1.start else x.1.finish) ∈ unitConormal A.knot) :
      ((n * (endFraming A.framing x).left 0 : ℝ) : Real.Angle) = (θ : ℝ) := by
    have h6 := (isOver_endFraming hF x).curve_ends.1
    have h7 := (endFraming A.framing x).torusPoint_left (by
      obtain ⟨a, ha, -⟩ := h5
      rw [h6]
      exact ha ▸ A.coordinates.ne a) 0
    rw [turns_zero, add_zero, h6] at h7
    obtain ⟨-, k', hk'⟩ := eq_of_point_eq hA.isSliced.toIsConfLoop hε
      ((hA.knot_eq _).symm.trans ((congrArg Prod.fst h7).trans h4))
    exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨k', by rw [hk']; ring⟩
  set w := Real.pi / (2 * (M * q : ℕ)) with hw
  have hw0 : 0 < w := by positivity
  have hw2 : Real.pi / (M * q : ℕ) = 2 * w := by
    rw [hw]
    field_simp
  have hnarrow (t : ZMod (2 * (M * q))) : (narrowAngle t : Real.Angle) = wideAngle t - (w : ℝ) := by
    rw [← Real.Angle.coe_sub, narrowAngle, wideAngle, ← hw]
    congr 1
    ring
  have h4 : ((n * (A.framing c₀).left 0 : ℝ) : Real.Angle) = wideAngle s :=
    hfoot (c₀, false) hto.2 hto.1.2
  have h5 : ((n * (endFraming A.framing (e' (Fin.last l))).left 0 : ℝ) : Real.Angle) =
      narrowAngle t := hfoot _ (i' := β.strandAt q t k) (by
    rw [show (e' (Fin.last l)).2 = true from hb]
    exact (congrArg (fun x => x.start.1) hlast).trans hfrom.2) (by
    rw [show (e' (Fin.last l)).2 = true from hb]
    exact hlast'.1)
  rw [h4] at h2 h3
  simp only [h5, hnarrow] at h2 h3
  intro i
  have hnear (ht : t = s ∨ t = s + 1) : (e i.castSucc).length < 1 ∧ ∃ x : ℝ, |x| ≤ 4 * w ∧
      ((n * (endFraming A.framing (e' i.castSucc)).left 0 : ℝ) : Real.Angle) =
        wideAngle s + (x : ℝ) := by
    obtain rfl | rfl := ht
    · exact h3 (-w) (by rw [abs_neg, abs_of_pos hw0]) (by simp [sub_eq_add_neg]) i
    · refine h3 w (abs_of_pos hw0).le ?_ i
      have h6 : (wideAngle (s + 1) : Real.Angle) = wideAngle s + (2 * w : ℝ) :=
        (coe_wideAngle_eq_iff hm0).2 ⟨1, by simp, by rw [hw2, Int.cast_one, one_mul]⟩
      rw [h6, two_mul, Real.Angle.coe_add]
      abel
  refine ⟨fun h6 => ?_, fun s' p ht hc => ?_⟩
  · refine ⟨?_, fun ht => h6.not_gt (hnear (.inl ht)).1, fun ht => h6.not_gt (hnear (.inr ht)).1⟩
    obtain ⟨x, hx, hx'⟩ := h2 ⟨i, h6⟩
    obtain ⟨d, rfl, hd⟩ := (coe_wideAngle_eq_iff (x := x + Real.pi + w) hm0).1
      ((sub_eq_iff_eq_add.1 hx').trans (by rw [Real.Angle.coe_add _ w, add_assoc]))
    have h7 : Real.pi = 2 * (M * q : ℕ) * w := by
      rw [hw]
      field_simp
    have h8 : x = (2 * (d - (M * q : ℕ)) - 1 : ℤ) * w := by
      rw [hw2] at hd
      push_cast at h7 ⊢
      linarith
    rw [h8, abs_mul, abs_of_pos hw0, mul_le_mul_iff_left₀ hw0, ← Int.cast_abs] at hx
    have h9 : |2 * (d - (M * q : ℕ)) - 1| ≤ 2 := by exact_mod_cast hx
    have h10 : ((2 * (M * q) : ℕ) : ZMod (2 * (M * q))) = 0 := ZMod.natCast_self _
    push_cast at h10
    obtain h11 | h11 : d = (M * q : ℕ) ∨ d = (M * q : ℕ) + 1 := by
      rw [abs_le] at h9
      omega
    · left
      rw [h11, opposite]
      push_cast
      linear_combination -h10
    · right
      rw [h11, opposite]
      push_cast
      linear_combination -h10
  · obtain ⟨-, x, hx, hx'⟩ := hnear ht
    have h6 := hfoot (e' i.castSucc) (i' := β.strandAt q s' p.1.1) (θ := wideAngle s') (by
      rw [show (e' i.castSucc).2 = false from (he i).2]
      exact (congrArg (fun x => x.finish.1) hc).trans (hA.isNaming.finish (.b s' p))) (by
      rw [show (e' i.castSucc).2 = false from (he i).2]
      exact (he i).1.2)
    obtain ⟨d, hd, rfl⟩ := (coe_wideAngle_eq_iff hm0).1 (h6.symm.trans hx')
    refine ⟨d, ?_, hd⟩
    rw [hw2, ← mul_assoc, abs_mul, abs_of_pos hw0, mul_le_mul_iff_left₀ hw0] at hx
    have h7 : |d * 2| ≤ 4 := by exact_mod_cast hx
    rw [abs_le] at h7 ⊢
    omega

/-- **The long and the wide chords of the discs that the product counts**, for structures near the
model: where the two positive chords are next to each other, and where they are not. -/
theorem AxisKnot.eventually_near_words (n : ℕ) {M : ℕ} (hM : 0 < M) (δ b c : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ β : Blocks n, β.IsClosed M →
      ∀ A : AxisKnot n (M * q), A.IsThin β q δ b c ε →
      HasMorseLinkChords A.knot 0 → (∀ s, ‖A.knot 0 s‖ < 2) →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      (∀ j, IsCylindrical (J j)) → ∀ᶠ j in atTop, ∀ E : LinkDisc A.knot 0 (J j),
      (∀ s t i k, IsProductDisc (A.axisName (.toWide s i)) (A.axisName (.fromNarrow t k)) E →
        ∀ a s' x y, E.chord a = (A.name (.c s' x y)).toLinkChord 0 →
          s = opposite t ∨ s + 1 = opposite t) ∧
      (∀ s i k, IsProductDisc (A.axisName (.toWide s i)) (A.axisName (.fromNarrow s k)) E →
        ∀ a s' p, E.chord a = (A.name (.b s' p)).toLinkChord 0 → ∃ d : ℤ, |d| ≤ 3 ∧ s' = s + d) ∧
      ∀ s i k, IsProductDisc (A.axisName (.toNarrow (s + 1) i)) (A.axisName (.fromWide s k)) E →
        ∀ a, (∀ s' x y, E.chord a ≠ (A.name (.c s' x y)).toLinkChord 0) ∧
          ∀ s' p, E.chord a = (A.name (.b s' p)).toLinkChord 0 → ∃ d : ℤ, |d| ≤ 3 ∧ s' = s + d := by
  filter_upwards [AxisKnot.eventually_one_le_length_iff n hM δ b c,
    AxisKnot.eventually_product_slices n hM δ b c] with q hlen hslice
  filter_upwards [hlen, hslice] with ε hlen hslice β hβ A hA hnd hK2 J hJ hJn
  replace hlen := hlen β hβ.length_eq A hA
  have hmodel : reverseStructure modelStructure = modelStructure :=
    reverseStructure_quadricStructure _
  filter_upwards [hslice β hβ A hA hnd hK2 J hJ hJn,
    hslice β hβ A hA hnd hK2 _ (hmodel ▸ hJ.reverse) fun j => (hJn j).reverse] with j hj hj' E
  have hpure (x) : ((A.name x).toLinkChord 0).IsPure := ReebChord.isPure_toLinkChord _
  refine ⟨fun s t i k h a s' x y ha => ?_, fun s i k h a s' p ha => ?_, fun s i k h a => ?_⟩
  · obtain ⟨l, x', e, b', hu, h1, h2, h3, h4⟩ := h.exists_isDisc A.coordinates.ne
    obtain ⟨i', hi'⟩ := h4 a (ha ▸ hpure _)
    exact ((hj l x' _ e b' s i t k hu h1 h2 h3 i').1 (hi' ▸ ha ▸ (hlen (.c s' x y)).2 trivial)).1
  · obtain ⟨l, x', e, b', hu, h1, h2, h3, h4⟩ := h.exists_isDisc A.coordinates.ne
    obtain ⟨i', hi'⟩ := h4 a (ha ▸ hpure _)
    exact (hj l x' _ e b' s i s k hu h1 h2 h3 i').2 s' p (.inl rfl) (hi' ▸ ha)
  · obtain ⟨l, x', e, b', hu, h1, h2, h3, h4⟩ := h.exists_isDisc A.coordinates.ne
    -- the disc backwards
    have hv := hu.reverse.turn_cylinder (hJn j).reverse.apply_apply
    rw [Fin.rev_zero, h2, h3, hA.reverse_axisName, hA.reverse_axisName, Bool.not_true,
      Bool.not_false] at hv
    have h5 (i' : Fin l) : i'.rev.succ.rev = i'.castSucc := by rw [Fin.rev_succ, Fin.rev_rev]
    have h6 := hj' l _ _ _ _ s k (s + 1) i hv (fun i' => by
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.rev_succ]
      exact ⟨(h1 _).1.reverse, (h1 _).2⟩) (Fin.snoc_last _ _) (Fin.snoc_last _ _)
    refine ⟨fun s' x y ha => ?_, fun s' p ha => ?_⟩
    · obtain ⟨i', hi'⟩ := h4 a (ha ▸ hpure _)
      have h7 := (h6 i'.rev).1
      rw [Fin.snoc_castSucc, h5, ← hi', ha] at h7
      exact (h7 ((hlen (.c s' x y)).2 trivial)).2.2 rfl
    · obtain ⟨i', hi'⟩ := h4 a (ha ▸ hpure _)
      exact (h6 i'.rev).2 s' _ (.inr rfl) (Eq.trans (by
        rw [Fin.snoc_castSucc, h5, ← hi', ha]) (hA.reverse_name (x := .b s' p) id))

end Thin

end KnotContact

end
