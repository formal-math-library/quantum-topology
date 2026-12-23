/-
Walks along arcs between marked points of a circle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Arcs between marked points of a circle

Finitely many ends sit at marked points of a circle, two opposite ones at a point, each with a
germ on its side, and each end has a path to its partner through no marked point.  Seen from its
first point such a path fills a whole open interval of angles, so it is open; the two germs at a
point lie on the two sides of it.  Hence the paths met by a walk that leaves each point opposite to
where it came fill the circle.

## Main statements

* `FloerTheory.BorderedUniqueness.CodeSquare.exists_iterate_base`: the walk meets every point.
-/

namespace FloerTheory.BorderedUniqueness.CodeSquare

open Set Filter Topology Function

/-- The angles strictly between zero and a full turn at which `X` is met, seen from `p`. -/
def angles (p : Circle) (X : Set Circle) : Set ℝ :=
  Ioo 0 (2 * Real.pi) ∩ (fun s => Circle.exp s * p) ⁻¹' X

variable {p : Circle} {X Y : Set Circle}

/-- Turning is open. -/
theorem isOpenMap_turn (p : Circle) : IsOpenMap fun s => Circle.exp s * p :=
  (isOpenMap_mul_right p).comp isLocalHomeomorph_circleExp.isOpenMap

/-- Turning is continuous. -/
theorem continuous_turn (p : Circle) : Continuous fun s => Circle.exp s * p :=
  Circle.exp.continuous.mul continuous_const

/-- A turn by an angle strictly between zero and a full one moves `p`, and differs from others. -/
theorem turn_injOn (p : Circle) :
    InjOn (fun s => Circle.exp s * p) (Ico 0 (2 * Real.pi)) := by
  intro s hs t ht e
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (mul_right_cancel e)
  have hπ := Real.two_pi_pos
  have : n = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with h' | h'
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h'
      nlinarith [hs.1, ht.2]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h'
      nlinarith [hs.2, ht.1]
  simpa [this] using hn

/-- Every other point is at one such angle. -/
theorem exists_angle {u : Circle} (hu : u ≠ p) :
    ∃ s ∈ Ioo 0 (2 * Real.pi), Circle.exp s * p = u := by
  obtain ⟨s, hs⟩ := Circle.exp_surjective (u * p⁻¹)
  obtain ⟨t, ht, he⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos s
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun e => hu ?_, ht.2⟩, ?_⟩
  · rw [hs, ← e, Circle.exp_zero] at he
    exact (mul_inv_eq_one.1 he)
  · rw [← he, hs, inv_mul_cancel_right]

/-- The angles of a connected set form an interval. -/
theorem ordConnected_angles (hX : IsPreconnected X) (hp : p ∉ X) :
    (angles p X).OrdConnected := by
  have hopen : IsOpenMap ((Ioo 0 (2 * Real.pi)).domRestrict fun s => Circle.exp s * p) :=
    (isOpenMap_turn p).domRestrict isOpen_Ioo
  have hpre := hX.preimage_of_isOpenMap (injOn_iff_injective.1 ((turn_injOn p).mono Ioo_subset_Ico_self))
    hopen fun u hu => by
      obtain ⟨s, hs, e⟩ := exists_angle (show u ≠ p from fun e => hp (e ▸ hu))
      exact ⟨⟨s, hs⟩, e⟩
  have := hpre.image Subtype.val continuous_subtype_val.continuousOn
  rw [Set.domRestrict_eq, Set.preimage_comp, Subtype.image_preimage_coe] at this
  exact this.ordConnected

/-- The angles give the set back. -/
theorem image_angles (hp : p ∉ X) : (fun s => Circle.exp s * p) '' angles p X = X := by
  refine Subset.antisymm (image_subset_iff.2 inter_subset_right) fun u hu => ?_
  obtain ⟨s, hs, e⟩ := exists_angle (show u ≠ p from fun e => hp (e ▸ hu))
  exact ⟨s, ⟨hs, show Circle.exp s * p ∈ X by rwa [e]⟩, e⟩

/-- A set that comes close to `p` does so from the left or from the right. -/
theorem zero_or_turn_mem_closure (hp : p ∉ X) (hc : p ∈ closure X) :
    0 ∈ closure (angles p X) ∨ 2 * Real.pi ∈ closure (angles p X) := by
  have hsub : closure (angles p X) ⊆ Icc 0 (2 * Real.pi) :=
    closure_minimal (inter_subset_left.trans Ioo_subset_Icc_self) isClosed_Icc
  have hK : IsCompact (closure (angles p X)) := isCompact_Icc.of_isClosed_subset isClosed_closure hsub
  obtain ⟨s, hs, e⟩ : p ∈ (fun s => Circle.exp s * p) '' closure (angles p X) :=
    closure_minimal ((image_angles hp).symm.subset.trans (image_mono subset_closure))
      (hK.image (continuous_turn p)).isClosed hc
  rcases eq_or_lt_of_le (hsub hs).2 with rfl | h
  · exact Or.inr hs
  · have : s = 0 := turn_injOn p ⟨(hsub hs).1, h⟩ ⟨le_rfl, Real.two_pi_pos⟩ (by simpa using e)
    exact Or.inl (this ▸ hs)

/-- Two disjoint intervals inside do not both reach one end. -/
theorem notMem_closure_of_disjoint {I J : Set ℝ} (hJ : J.OrdConnected)
    (hd : Disjoint I J) (hIs : I ⊆ Ioo 0 (2 * Real.pi)) (hJs : J ⊆ Ioo 0 (2 * Real.pi)) {a : ℝ}
    (ha : a = 0 ∨ a = 2 * Real.pi) (haI : a ∈ closure I) : a ∉ closure J := by
  intro haJ
  obtain ⟨x, hx⟩ := closure_nonempty_iff.1 ⟨a, haI⟩
  obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨a, haJ⟩
  rcases ha with rfl | rfl
  · obtain ⟨z, hz, hzI⟩ := mem_closure_iff.1 haI (Iio (min x y)) isOpen_Iio
      (lt_min (hIs hx).1 (hJs hy).1)
    obtain ⟨w, hw, hwJ⟩ := mem_closure_iff.1 haJ (Iio z) isOpen_Iio (hIs hzI).1
    exact disjoint_left.1 hd hzI
      (hJ.out hwJ hy ⟨le_of_lt hw, (le_of_lt hz).trans (min_le_right _ _)⟩)
  · obtain ⟨z, hz, hzI⟩ := mem_closure_iff.1 haI (Ioi (max x y)) isOpen_Ioi
      (max_lt (hIs hx).2 (hJs hy).2)
    obtain ⟨w, hw, hwJ⟩ := mem_closure_iff.1 haJ (Ioi z) isOpen_Ioi (hIs hzI).2
    exact disjoint_left.1 hd hzI
      (hJ.out hy hwJ ⟨(le_max_right _ _).trans (le_of_lt hz), le_of_lt hw⟩)

/-- An interval without the two points that it reaches is the open interval between them. -/
theorem eq_Ioo_of_mem_closure {I : Set ℝ} (hI : I.OrdConnected) {a b : ℝ} (hab : a < b)
    (ha : a ∈ closure I) (hb : b ∈ closure I) (ha' : a ∉ I) (hb' : b ∉ I) : I = Ioo a b := by
  refine Subset.antisymm (fun x hx => ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩)
    fun x hx => ?_
  · obtain ⟨z, hz, hzI⟩ := mem_closure_iff.1 hb (Ioi a) isOpen_Ioi hab
    exact ha' (hI.out hx hzI ⟨h, le_of_lt hz⟩)
  · obtain ⟨z, hz, hzI⟩ := mem_closure_iff.1 ha (Iio b) isOpen_Iio hab
    exact hb' (hI.out hzI hx ⟨le_of_lt hz, h⟩)
  · obtain ⟨z, hz, hzI⟩ := mem_closure_iff.1 ha (Iio x) isOpen_Iio hx.1
    obtain ⟨w, hw, hwI⟩ := mem_closure_iff.1 hb (Ioi x) isOpen_Ioi hx.2
    exact hI.out hzI hwI ⟨le_of_lt hz, le_of_lt hw⟩

variable {D V : Type*} {x : V → Circle} {base : D → V} {other opp : D → D}
  {γ : D → ℝ → Circle} {R : D → Set Circle}

/-- The data of the walk: marked points, ends, paths and germs. -/
structure IsArcSystem (x : V → Circle) (base : D → V) (other opp : D → D) (γ : D → ℝ → Circle)
    (R : D → Set Circle) : Prop where
  /-- The points are marked once. -/
  injective : Injective x
  /-- A path has two ends. -/
  other_other : Involutive other
  /-- The ends of a path differ. -/
  other_ne : ∀ d, other d ≠ d
  /-- Opposite ends go in pairs. -/
  opp_opp : Involutive opp
  /-- Opposite ends differ. -/
  opp_ne : ∀ d, opp d ≠ d
  /-- Opposite ends are at one point. -/
  base_opp : ∀ d, base (opp d) = base d
  /-- The paths are continuous. -/
  continuousOn : ∀ d, ContinuousOn (γ d) (Icc 0 1)
  /-- A path starts at its end. -/
  start_eq : ∀ d, γ d 0 = x (base d)
  /-- It stops at the other end. -/
  stop_eq : ∀ d, γ d 1 = x (base (other d))
  /-- It passes no marked point. -/
  notMem : ∀ d, ∀ t ∈ Ioo (0 : ℝ) 1, γ d t ∉ range x
  /-- A germ is connected and misses its point. -/
  germ : ∀ d, IsPreconnected (R d) ∧ x (base d) ∉ R d
  /-- Germs at one point are disjoint. -/
  disjoint : ∀ d e, base d = base e → d ≠ e → Disjoint (R d) (R e)
  /-- A path leaves in the germ of its end. -/
  start_mem : ∀ d, ∀ᶠ t in 𝓝[>] (0 : ℝ), γ d t ∈ R d
  /-- It arrives in the germ of the other end. -/
  stop_mem : ∀ d, ∀ᶠ t in 𝓝[<] (1 : ℝ), γ d t ∈ R (other d)

namespace IsArcSystem

variable (h : IsArcSystem x base other opp γ R)

include h in
/-- The inner part of a path is connected and misses the marked points. -/
theorem inner (d : D) :
    IsPreconnected (γ d '' Ioo 0 1) ∧ ∀ v, x v ∉ γ d '' Ioo 0 1 :=
  ⟨isPreconnected_Ioo.image _ ((h.continuousOn d).mono Ioo_subset_Icc_self),
    fun v ⟨t, ht, e⟩ => h.notMem d t ht ⟨v, e.symm⟩⟩

include h in
/-- Both ends of a path are in the closure of its inner part, through their germs. -/
theorem mem_closure_inner (d : D) :
    x (base d) ∈ closure (γ d '' Ioo 0 1 ∩ R d) ∧
      x (base (other d)) ∈ closure (γ d '' Ioo 0 1 ∩ R (other d)) := by
  refine ⟨mem_closure_of_tendsto ((h.start_eq d) ▸ ((h.continuousOn d) 0
      (left_mem_Icc.2 zero_le_one)).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))) ?_,
    mem_closure_of_tendsto ((h.stop_eq d) ▸ ((h.continuousOn d) 1
      (right_mem_Icc.2 zero_le_one)).mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT zero_lt_one))) ?_⟩
  · filter_upwards [h.start_mem d, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht hI
    exact ⟨mem_image_of_mem _ hI, ht⟩
  · filter_upwards [h.stop_mem d, Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht hI
    exact ⟨mem_image_of_mem _ hI, ht⟩

include h in
/-- A germ reaches its point from one side, and its path from the same. -/
theorem exists_side (d : D) : ∃ a, (a = 0 ∨ a = 2 * Real.pi) ∧
    a ∈ closure (angles (x (base d)) (R d)) ∧
      a ∈ closure (angles (x (base d)) (γ d '' Ioo 0 1)) := by
  have hsub : ∀ {A B : Set Circle}, A ⊆ B → closure (angles (x (base d)) A) ⊆
      closure (angles (x (base d)) B) := fun hAB =>
    closure_mono (inter_subset_inter_right _ (preimage_mono hAB))
  rcases zero_or_turn_mem_closure (fun w => (h.germ d).2 w.2) (h.mem_closure_inner d).1 with w | w
  · exact ⟨0, Or.inl rfl, hsub inter_subset_right w, hsub inter_subset_left w⟩
  · exact ⟨_, Or.inr rfl, hsub inter_subset_right w, hsub inter_subset_left w⟩

include h in
/-- Two ends at one point reach it from the two sides. -/
theorem both_sides {d e : D} (hde : base d = base e) (hne : d ≠ e) {a : ℝ}
    (ha : a = 0 ∨ a = 2 * Real.pi) (hd : a ∈ closure (angles (x (base d)) (R d))) :
    a ∉ closure (angles (x (base d)) (R e)) :=
  notMem_closure_of_disjoint (ordConnected_angles (h.germ e).1 (hde ▸ (h.germ e).2))
    (disjoint_left.2 fun _ w w' => disjoint_left.1 (h.disjoint d e hde hne) w.2 w'.2)
    inter_subset_left inter_subset_left ha hd

include h in
/-- **The inner part of a path is open.** -/
theorem isOpen_inner (d : D) : IsOpen (γ d '' Ioo 0 1) := by
  obtain ⟨hX, hXm⟩ := h.inner d
  set X := γ d '' Ioo 0 1
  set p := x (base d)
  have hI := ordConnected_angles hX (hXm (base d))
  have hend : ∀ c ∈ ({0, 2 * Real.pi} : Set ℝ), c ∉ angles p X := fun c hc w => by
    rcases hc with rfl | rfl
    exacts [lt_irrefl _ w.1.1, lt_irrefl _ w.1.2]
  suffices ∃ c e : ℝ, angles p X = Ioo c e by
    obtain ⟨c, e, hce⟩ := this
    rw [← image_angles (hXm (base d)), hce]
    exact isOpenMap_turn p _ isOpen_Ioo
  obtain ⟨a, ha, haR, haX⟩ := h.exists_side d
  obtain ⟨b, hab, hb, hbX⟩ : ∃ b, a ≠ b ∧ b ∈ closure (angles p X) ∧ b ∉ angles p X := by
    by_cases hpq : x (base (other d)) = p
    · -- a path back to its point comes from the other side
      have hbase : base d = base (other d) := h.injective hpq.symm
      obtain ⟨b, hb, hbR, -⟩ := h.exists_side (other d)
      rw [← hbase] at hbR
      rcases zero_or_turn_mem_closure (fun w => (h.germ (other d)).2 w.2)
        (h.mem_closure_inner d).2 with w | w
      all_goals rw [hpq] at w
      · exact ⟨0, fun e => h.both_sides hbase (h.other_ne d).symm (Or.inl rfl) (e ▸ haR)
          (closure_mono (inter_subset_inter_right _ (preimage_mono inter_subset_right)) w),
          closure_mono (inter_subset_inter_right _ (preimage_mono inter_subset_left)) w,
          hend 0 (Or.inl rfl)⟩
      · exact ⟨_, fun e => h.both_sides hbase (h.other_ne d).symm (Or.inr rfl) (by rwa [e] at haR)
          (closure_mono (inter_subset_inter_right _ (preimage_mono inter_subset_right)) w),
          closure_mono (inter_subset_inter_right _ (preimage_mono inter_subset_left)) w,
          hend _ (Or.inr rfl)⟩
    · obtain ⟨s, hs, hsq⟩ := exists_angle hpq
      refine ⟨s, fun e => ?_, ?_, fun w => hXm (base (other d)) ?_⟩
      · rcases ha with rfl | rfl
        exacts [hs.1.ne e, hs.2.ne e.symm]
      · rw [mem_closure_iff]
        intro O hO hsO
        obtain ⟨_, ⟨t, ⟨htO, ht⟩, rfl⟩, hu⟩ := mem_closure_iff.1
          (closure_mono inter_subset_left (h.mem_closure_inner d).2) _
          (isOpenMap_turn p _ (hO.inter isOpen_Ioo)) ⟨s, ⟨hsO, hs⟩, hsq⟩
        exact ⟨t, htO, ht, hu⟩
      · rw [← hsq]
        exact w.2
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact ⟨_, _, eq_Ioo_of_mem_closure hI hlt haX hb (hend a (ha.imp id id)) hbX⟩
  · exact ⟨_, _, eq_Ioo_of_mem_closure hI hlt hb haX hbX (hend a (ha.imp id id))⟩

include h in
/-- The two paths at opposite ends cover a neighbourhood of their point. -/
theorem mem_nhds_base (d : D) :
    γ d '' Icc 0 1 ∪ γ (opp d) '' Icc 0 1 ∈ 𝓝 (x (base d)) := by
  -- order the two ends by their sides
  have main : ∀ e e', base e = base e' → 0 ∈ closure (angles (x (base e)) (γ e '' Ioo 0 1)) →
      2 * Real.pi ∈ closure (angles (x (base e)) (γ e' '' Ioo 0 1)) →
        γ e '' Icc 0 1 ∪ γ e' '' Icc 0 1 ∈ 𝓝 (x (base e)) := by
    intro e e' hb h0 h1
    set p := x (base e)
    obtain ⟨s, hs⟩ := closure_nonempty_iff.1 ⟨_, h0⟩
    obtain ⟨s', hs'⟩ := closure_nonempty_iff.1 ⟨_, h1⟩
    refine mem_of_superset ((isOpenMap_turn p _ isOpen_Ioo).mem_nhds
      ⟨0, ⟨(by linarith [hs'.1.2] : s' - 2 * Real.pi < 0), hs.1.1⟩, by simp⟩) ?_
    rintro _ ⟨r, ⟨hr, hr'⟩, rfl⟩
    rcases lt_trichotomy r 0 with h0r | rfl | h0r
    · refine Or.inr (image_mono Ioo_subset_Icc_self ?_)
      obtain ⟨w, hw, hwI⟩ := mem_closure_iff.1 h1 (Ioi (r + 2 * Real.pi)) isOpen_Ioi (mem_Ioi.2
        (by linarith))
      have := ((ordConnected_angles (h.inner e').1 ((h.inner e').2 _)).out hs' hwI
        ⟨(by linarith : s' ≤ r + 2 * Real.pi), le_of_lt hw⟩).2
      simp only [mem_preimage, Circle.exp_add, Circle.exp_two_pi, mul_one] at this
      exact this
    · exact Or.inl ⟨0, left_mem_Icc.2 zero_le_one, by simp [p, h.start_eq]⟩
    · refine Or.inl (image_mono Ioo_subset_Icc_self ?_)
      obtain ⟨w, hw, hwI⟩ := mem_closure_iff.1 h0 (Iio r) isOpen_Iio h0r
      exact ((ordConnected_angles (h.inner e).1 ((h.inner e).2 _)).out hwI hs
        ⟨le_of_lt hw, le_of_lt hr'⟩).2
  obtain ⟨a, ha, haR, haX⟩ := h.exists_side d
  obtain ⟨a', ha', haR', haX'⟩ := h.exists_side (opp d)
  rw [h.base_opp] at haR' haX'
  have hne : a' ≠ a := fun e =>
    h.both_sides (h.base_opp d).symm (h.opp_ne d).symm ha haR (e ▸ haR')
  rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
  · exact absurd rfl hne
  · exact main d (opp d) (h.base_opp d).symm haX haX'
  · have := main (opp d) d (h.base_opp d) (by rwa [h.base_opp]) (by rwa [h.base_opp])
    rwa [h.base_opp, union_comm] at this
  · exact absurd rfl hne

include h in
/-- **The walk meets every marked point.** -/
theorem exists_iterate_base [Finite D] (d : D) (v : V) :
    ∃ k, base ((opp ∘ other)^[k] d) = v := by
  set f := opp ∘ other
  have hf : Injective f := h.opp_opp.injective.comp h.other_other.injective
  set O : Set D := {e | ∃ k, f^[k] d = e}
  have hpred : ∀ e ∈ O, ∃ e' ∈ O, f e' = e := by
    rintro e ⟨k, rfl⟩
    obtain ⟨n, hn, hper⟩ : ∃ n, 0 < n ∧ IsPeriodicPt f n d := ⟨_,
      minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts d),
      isPeriodicPt_minimalPeriod f d⟩
    refine ⟨f^[k + (n - 1)] d, ⟨_, rfl⟩, ?_⟩
    rw [← iterate_succ_apply' f (k + (n - 1)) d, show (k + (n - 1)).succ = k + n by omega, iterate_add_apply,
      hper.eq]
  have hsucc : ∀ e ∈ O, f e ∈ O := by
    rintro e ⟨k, rfl⟩
    exact ⟨k + 1, iterate_succ_apply' _ _ _⟩
  set A : Set D := O ∪ other '' O
  have hends : ∀ e ∈ A, (∃ o ∈ O, base o = base e) ∧ ∃ o ∈ O, base o = base (other e) := by
    rintro e (he | ⟨e, he, rfl⟩)
    · exact ⟨⟨e, he, rfl⟩, f e, hsucc e he, h.base_opp _⟩
    · exact ⟨⟨f e, hsucc e he, h.base_opp _⟩, e, he, by rw [h.other_other]⟩
  set U : Set Circle := ⋃ e ∈ A, γ e '' Icc 0 1
  have hcl : IsClosed U := A.toFinite.isClosed_biUnion fun e _ =>
    (isCompact_Icc.image_of_continuousOn (h.continuousOn e)).isClosed
  have hat : ∀ e ∈ A, ∀ t ∈ Icc (0 : ℝ) 1,
      t ∈ Ioo (0 : ℝ) 1 ∨ ∃ o ∈ O, γ e t = x (base o) := by
    intro e he t ht
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · obtain ⟨o, ho, hb⟩ := (hends e he).1
      exact Or.inr ⟨o, ho, by rw [h.start_eq, hb]⟩
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · obtain ⟨o, ho, hb⟩ := (hends e he).2
      exact Or.inr ⟨o, ho, by rw [h.stop_eq, hb]⟩
    exact Or.inl ⟨h0, h1⟩
  have hopen : IsOpen U := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    obtain ⟨e, he, t, ht, rfl⟩ := mem_iUnion₂.1 hy
    rcases hat e he t ht with ht' | ⟨o, ho, hot⟩
    · exact mem_of_superset ((h.isOpen_inner e).mem_nhds (mem_image_of_mem _ ht'))
        ((image_mono Ioo_subset_Icc_self).trans
          (subset_biUnion_of_mem (u := fun e => γ e '' Icc 0 1) he))
    · obtain ⟨o', ho', rfl⟩ := hpred o ho
      rw [hot]
      refine mem_of_superset (h.mem_nhds_base (f o')) (union_subset
        (subset_biUnion_of_mem (u := fun e => γ e '' Icc 0 1) (Or.inl ho))
        (subset_biUnion_of_mem (u := fun e => γ e '' Icc 0 1) (Or.inr ⟨o', ho', ?_⟩)))
      exact (h.opp_opp (other o')).symm
  have huniv : U = univ := IsClopen.eq_univ ⟨hcl, hopen⟩
    ⟨γ d 0, mem_iUnion₂.2 ⟨d, Or.inl ⟨0, rfl⟩, 0, left_mem_Icc.2 zero_le_one, rfl⟩⟩
  obtain ⟨e, he, t, ht, hv⟩ := mem_iUnion₂.1 (huniv ▸ mem_univ (x v) : x v ∈ U)
  rcases hat e he t ht with ht' | ⟨o, ⟨k, rfl⟩, hot⟩
  · exact absurd ⟨v, hv.symm⟩ (h.notMem e t ht')
  · exact ⟨k, h.injective (hot.symm.trans hv)⟩

end IsArcSystem

end FloerTheory.BorderedUniqueness.CodeSquare
