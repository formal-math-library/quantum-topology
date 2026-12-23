/-
The arcs of a link inside and outside the ball of a mutation.
-/
import Canon.Knot.ConwayMutation
import Canon.Lemmas.Khovanov.Mutation.MutationAlong
import Canon.Lemmas.TopManifold.DomainImage

/-!
# The two arcs at one of the four points

At each of the four points of a mutation an arc of the link starts into the ball and an arc starts
out of it; each ends at another of the four points.  If the two arcs end at the same point they
make up a whole component, which then passes through no third point.

* `FurtherTheory.MutationArcs.IsArc`: a connected piece of the link in a set, with two given ends.
* `FurtherTheory.MutationArcs.exists_arcs`: the two arcs at a point.
* `FurtherTheory.MutationArcs.range_subset_of_arcs`: two arcs with equal ends close up.
-/

open scoped Manifold
open Metric Set Knot

noncomputable section

namespace FurtherTheory.MutationArcs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- A connected part `T` of the link inside `S` that meets the four points exactly in those at
`p` and `q`. -/
def IsArc (L : Link (𝓡 3) M n) (φ : EuclideanSpace ℝ (Fin 3) → M) (S : Set M)
    (p q : EuclideanSpace ℝ (Fin 3)) (T : Set M) : Prop :=
  IsPreconnected T ∧ T ⊆ L.carrier ∩ S ∧ T ∩ φ '' mutationPoints = {φ p, φ q}

variable {L L' : Link (𝓡 3) M n} {φ : EuclideanSpace ℝ (Fin 3) → M} {a : Fin 3}

/-- The four points have norm one. -/
theorem norm_eq_one {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ mutationPoints) : ‖p‖ = 1 := by
  obtain ⟨h0, h1, h2⟩ := hp
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, h0, h1, h2]
  simp [inv_pow]
  norm_num

/-- The four points are finitely many. -/
theorem finite_points : (mutationPoints).Finite := by
  rw [← Link.range_wallPoint]
  exact finite_range _

/-- A point of the link in the closed ball and not in the open one is one of the four. -/
theorem mem_points (h : L.IsMutationAlong L' φ a) {w : M} (hw : w ∈ L.carrier)
    (hc : w ∈ φ '' closedBall 0 1) (ho : w ∉ φ '' ball 0 1) : w ∈ φ '' mutationPoints := by
  obtain ⟨δ, hδ, hrad⟩ := h.radial
  obtain ⟨x, hx, rfl⟩ := hc
  have hx1 : ‖x‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hx)
    (not_lt.1 fun hlt => ho ⟨x, mem_ball_zero_iff.2 hlt, rfl⟩)
  obtain ⟨q, hq, hxq⟩ := (hrad x (by simp [hx1, hδ])).1 hw
  exact ⟨q, hq, by rw [hxq, hx1, one_smul]⟩

/-- **The two arcs at a point.** -/
theorem exists_arcs (h : L.IsMutationAlong L' φ a) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ mutationPoints) :
    ∃ q ∈ mutationPoints, ∃ q' ∈ mutationPoints, q ≠ p ∧ q' ≠ p ∧
      (∃ T, IsArc L φ (φ '' ball 0 1)ᶜ p q T) ∧
      ∃ T, IsArc L φ (φ '' closedBall 0 1) p q' T := by
  have := L.t2Space
  have hopen : IsOpen (φ '' ball 0 1) :=
    TopManifold.isOpenMap_of_injective_of_euclidean_charts (n := 3)
      (fun x => ⟨OpenPartialHomeomorph.refl _, Set.mem_univ x⟩)
      (fun y => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) y, mem_chart_source _ y⟩)
      h.contMDiff.continuous h.injective _ isOpen_ball
  have hclosed : IsClosed (φ '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image h.contMDiff.continuous).isClosed
  obtain ⟨δ, hδ, hrad⟩ := h.radial
  have hn := norm_eq_one hp
  obtain ⟨i, t₀, ht₀⟩ : ∃ i t, L i t = φ p :=
    Link.mem_carrier.1 ((hrad p (by simp [hn, hδ])).2 ⟨p, hp, by simp [hn]⟩)
  set e : ℝ → M := fun s => L i (t₀ + s) with he
  have hec : Continuous e := (L.contMDiff i).continuous.comp (by fun_prop)
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have he0 : e 0 = φ p := by simp [he, ht₀]
  have he2 : e (2 * Real.pi) = φ p := by rw [he]; simp [L.periodic i t₀, ht₀]
  have einj : ∀ s ∈ Ico 0 (2 * Real.pi), ∀ u ∈ Ico 0 (2 * Real.pi), e s = e u → s = u := by
    intro s hs u hu hsu
    obtain ⟨k, hk⟩ := (L.injective hsu).2
    have h1 : -(1 : ℝ) < k := by
      by_contra hh
      nlinarith [hs.1, hu.2]
    have h2 : (k : ℝ) < 1 := by
      by_contra hh
      nlinarith [hs.2, hu.1]
    have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    obtain rfl : k = 0 := by omega
    simp at hk
    linarith
  set H : Set ℝ := {s | s ∈ Ioo 0 (2 * Real.pi) ∧ e s ∈ φ '' mutationPoints} with hH
  have hHfin : H.Finite :=
    Finite.of_finite_image ((finite_points.image φ).subset (by rintro _ ⟨s, hs, rfl⟩; exact hs.2))
      fun s hs u hu => einj s ⟨hs.1.1.le, hs.1.2⟩ u ⟨hu.1.1.le, hu.1.2⟩
  -- an interval without the four points lies on one side
  have hside : ∀ lo hi : ℝ, (∀ s ∈ Ioo lo hi, e s ∉ φ '' mutationPoints) →
      (∀ s ∈ Ioo lo hi, e s ∈ φ '' ball 0 1) ∨
        ∀ s ∈ Ioo lo hi, e s ∉ φ '' closedBall 0 1 := by
    intro lo hi hno
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨s, hs, hs'⟩, u, hu, hu'⟩ := hcon
    have hcar : ∀ v, e v ∈ L.carrier := fun v => Link.mem_carrier.2 ⟨i, _, rfl⟩
    obtain ⟨w, hw, hw1, hw2⟩ := (isPreconnected_Ioo.image e hec.continuousOn)
      (φ '' ball 0 1) (φ '' closedBall 0 1)ᶜ hopen hclosed.isOpen_compl
      (by
        rintro _ ⟨v, hv, rfl⟩
        by_contra hv'
        simp only [mem_union, mem_compl_iff, not_or, not_not] at hv'
        exact hno v hv (mem_points h (hcar v) hv'.2 hv'.1))
      ⟨e u, ⟨u, hu, rfl⟩, by
        by_contra hu''
        exact hno u hu (mem_points h (hcar u) hu' hu'')⟩
      ⟨e s, ⟨s, hs, rfl⟩, fun hc => hno s hs (mem_points h (hcar s) hc hs')⟩
    exact hw2 (image_mono ball_subset_closedBall hw1)
  -- the first and the last of the points after `p`
  obtain ⟨t₁, ht₁, t₂, ht₂, hb₁, hb₂, h12⟩ : ∃ t₁ ∈ Ioc 0 (2 * Real.pi),
      ∃ t₂ ∈ Ico 0 (2 * Real.pi), (∀ s ∈ H, t₁ ≤ s) ∧ (∀ s ∈ H, s ≤ t₂) ∧
        (H.Nonempty → t₁ ∈ H ∧ t₂ ∈ H) := by
    rcases H.eq_empty_or_nonempty with hE | hne
    · exact ⟨2 * Real.pi, ⟨h2π, le_rfl⟩, 0, ⟨le_rfl, h2π⟩, by simp [hE], by simp [hE],
        fun h => absurd h (by simp [hE])⟩
    · obtain ⟨t₁, h1, h1'⟩ := hHfin.exists_minimalFor id H hne
      obtain ⟨t₂, h2, h2'⟩ := hHfin.exists_maximalFor id H hne
      exact ⟨t₁, ⟨h1.1.1, h1.1.2.le⟩, t₂, ⟨h2.1.1.le, h2.1.2⟩,
        fun s hs => (le_total t₁ s).elim id fun hle => h1' hs hle,
        fun s hs => (le_total s t₂).elim id fun hle => h2' hs hle, fun _ => ⟨h1, h2⟩⟩
  have hfree₁ : ∀ s ∈ Ioo 0 t₁, e s ∉ φ '' mutationPoints := fun s hs hm =>
    absurd (hb₁ s ⟨⟨hs.1, hs.2.trans_le ht₁.2⟩, hm⟩) (not_le.2 hs.2)
  have hfree₂ : ∀ s ∈ Ioo t₂ (2 * Real.pi), e s ∉ φ '' mutationPoints := fun s hs hm =>
    absurd (hb₂ s ⟨⟨ht₂.1.trans_lt hs.1, hs.2⟩, hm⟩) (not_le.2 hs.1)
  -- close to `p` both sides of the sphere occur there
  set C : Set M := e '' Icc t₁ t₂ ∪ ⋃ j ∈ {j | j ≠ i}, range (L j) with hC
  have hCc : IsClosed C := ((isCompact_Icc.image hec).isClosed).union
    ((toFinite _).isClosed_biUnion fun j _ => (L.isCompact_range_component j).isClosed)
  have hpC : φ p ∉ C := by
    rintro (⟨s, hs, hse⟩ | hj)
    · have := einj s ⟨ht₁.1.le.trans hs.1, hs.2.trans_lt ht₂.2⟩ 0 ⟨le_rfl, h2π⟩ (hse.trans he0.symm)
      linarith [ht₁.1, hs.1]
    · obtain ⟨j, hji, s, hs⟩ := mem_iUnion₂.1 hj
      exact hji (L.injective (hs.trans ht₀.symm)).1
  have hev : ∀ᶠ r in nhds (1 : ℝ), φ (r • p) ∉ C ∧ |r - 1| < min δ 1 := by
    refine Filter.Eventually.and ?_ (Metric.ball_mem_nhds _ (lt_min hδ one_pos))
    refine (h.contMDiff.continuous.comp (continuous_id.smul continuous_const)).continuousAt
      |>.preimage_mem_nhds (hCc.isOpen_compl.mem_nhds ?_)
    simpa using hpC
  obtain ⟨η, hη, hηC⟩ := Metric.eventually_nhds_iff.1 hev
  have hray : ∀ r : ℝ, r ≠ 1 → |r - 1| < η →
      (φ (r • p) ∈ e '' Ioo 0 t₁ ∪ e '' Ioo t₂ (2 * Real.pi)) ∧ ‖r • p‖ = r := by
    intro r hr1 hr
    obtain ⟨hnC, hd⟩ := hηC (by rwa [Real.dist_eq])
    have hr0 : 0 < r := by linarith [(abs_lt.1 (hd.trans_le (min_le_right _ _))).1]
    have hnr : ‖r • p‖ = r := by rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr0.le]
    refine ⟨?_, hnr⟩
    obtain ⟨j, s, hjs⟩ := Link.mem_carrier.1
      ((hrad (r • p) (by rw [hnr]; exact hd.trans_le (min_le_left _ _))).2 ⟨p, hp, by rw [hnr]⟩)
    obtain rfl : j = i := by
      by_contra hji
      exact hnC (Or.inr (mem_biUnion (x := j) hji ⟨s, hjs⟩))
    obtain ⟨u, hu, hue⟩ := (L.periodic j).exists_mem_Ico h2π s t₀
    have hu' : e (u - t₀) = φ (r • p) := by rw [he]; simp [← hue, hjs]
    rcases lt_or_ge 0 (u - t₀) with hpos | hnp
    · rcases lt_or_ge (u - t₀) t₁ with hlt | hge
      · exact Or.inl ⟨_, ⟨hpos, hlt⟩, hu'⟩
      · rcases lt_or_ge t₂ (u - t₀) with hlt | hle
        · exact Or.inr ⟨_, ⟨hlt, by linarith [hu.2]⟩, hu'⟩
        · exact absurd (Or.inl ⟨_, ⟨hge, hle⟩, hu'⟩) hnC
    · exfalso
      have hzero : u - t₀ = 0 := le_antisymm hnp (by linarith [hu.1])
      rw [hzero, he0] at hu'
      have := congrArg norm (h.injective hu')
      rw [hn, hnr] at this
      exact hr1 this.symm
  obtain ⟨hin, hnin⟩ := hray (1 - η / 2) (by linarith) (by rw [abs_lt]; constructor <;> linarith)
  obtain ⟨hout, hnout⟩ := hray (1 + η / 2) (by linarith) (by rw [abs_lt]; constructor <;> linarith)
  have hin' : φ ((1 - η / 2) • p) ∈ φ '' ball 0 1 :=
    ⟨_, mem_ball_zero_iff.2 (by rw [hnin]; linarith), rfl⟩
  have hout' : φ ((1 + η / 2) • p) ∉ φ '' closedBall 0 1 := by
    rw [h.injective.mem_set_image, mem_closedBall_zero_iff, hnout]
    linarith
  -- if no point followed, the one interval would lie on both sides
  have hne : H.Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    have hfree : ∀ s ∈ Ioo 0 (2 * Real.pi), e s ∉ φ '' mutationPoints := fun s hs hm => by
      have : s ∈ H := ⟨hs, hm⟩
      simp [hE] at this
    have hm : ∀ {r : ℝ}, φ (r • p) ∈ e '' Ioo 0 t₁ ∪ e '' Ioo t₂ (2 * Real.pi) →
        φ (r • p) ∈ e '' Ioo 0 (2 * Real.pi) := fun hr => hr.elim
      (fun hr => image_mono (Ioo_subset_Ioo le_rfl ht₁.2) hr)
      (fun hr => image_mono (Ioo_subset_Ioo ht₂.1 le_rfl) hr)
    obtain ⟨s, hs, hse⟩ := hm hin
    obtain ⟨u, hu, hue⟩ := hm hout
    rcases hside 0 _ hfree with hb | hb
    · exact hout' (hue ▸ image_mono ball_subset_closedBall (hb u hu))
    · exact hb s hs (hse ▸ image_mono ball_subset_closedBall hin')
  obtain ⟨hH₁, hH₂⟩ := h12 hne
  -- a closed interval between two of the points is an arc
  have harc : ∀ (S : Set M) (lo hi : ℝ), lo < hi → (∀ s ∈ Ioo lo hi, e s ∈ S) →
      (∀ s ∈ Ioo lo hi, e s ∉ φ '' mutationPoints) → IsClosed S →
      ∀ q q', e lo = φ q → e hi = φ q' → q ∈ mutationPoints → q' ∈ mutationPoints →
      IsArc L φ S q q' (e '' Icc lo hi) := by
    intro S lo hi hlt hS hfree hSc q q' hq hq' hqm hqm'
    refine ⟨isPreconnected_Icc.image e hec.continuousOn, ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨Link.mem_carrier.2 ⟨i, _, rfl⟩, ?_⟩
      have : e '' closure (Ioo lo hi) ⊆ closure S :=
        (image_closure_subset_closure_image hec).trans
          (closure_mono (by rintro _ ⟨v, hv, rfl⟩; exact hS v hv))
      rw [closure_Ioo hlt.ne, hSc.closure_eq] at this
      exact this ⟨s, hs, rfl⟩
    · ext w
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, hm⟩
        rcases hs.1.eq_or_lt with rfl | h1
        · exact Or.inl hq
        · rcases hs.2.eq_or_lt with rfl | h2
          · exact Or.inr hq'
          · exact absurd hm (hfree s ⟨h1, h2⟩)
      · rintro (rfl | rfl)
        · exact ⟨⟨lo, ⟨le_rfl, hlt.le⟩, hq⟩, q, hqm, rfl⟩
        · exact ⟨⟨hi, ⟨hlt.le, le_rfl⟩, hq'⟩, q', hqm', rfl⟩
  obtain ⟨⟨ht₁0, ht₁2⟩, q₁, hq₁, hq₁e⟩ := hH₁
  obtain ⟨⟨ht₂0, ht₂2⟩, q₂, hq₂, hq₂e⟩ := hH₂
  have hne₁ : q₁ ≠ p := fun hqp => ht₁0.ne' (einj t₁ ⟨ht₁0.le, ht₁2⟩ 0 ⟨le_rfl, h2π⟩
    (by rw [he0, ← hqp, hq₁e]))
  have hne₂ : q₂ ≠ p := fun hqp => ht₂0.ne' (einj t₂ ⟨ht₂0.le, ht₂2⟩ 0 ⟨le_rfl, h2π⟩
    (by rw [he0, ← hqp, hq₂e]))
  have hswap : ∀ {S T : Set M} {q q' : EuclideanSpace ℝ (Fin 3)}, IsArc L φ S q q' T →
      IsArc L φ S q' q T := fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by rw [h3, Set.pair_comm]⟩
  have hcomp : IsClosed (φ '' ball 0 1)ᶜ := hopen.isClosed_compl
  rcases hside _ _ hfree₁ with hb | hb <;> rcases hside _ _ hfree₂ with hb' | hb'
  · rcases hout with ⟨s, hs, hse⟩ | ⟨s, hs, hse⟩
    · exact absurd (hse ▸ image_mono ball_subset_closedBall (hb s hs)) hout'
    · exact absurd (hse ▸ image_mono ball_subset_closedBall (hb' s hs)) hout'
  · exact ⟨q₂, hq₂, q₁, hq₁, hne₂, hne₁,
      ⟨_, hswap (harc (φ '' ball 0 1)ᶜ t₂ _ ht₂2 (fun s hs hm => hb' s hs
        (image_mono ball_subset_closedBall hm))
        hfree₂ hcomp q₂ p hq₂e.symm he2 hq₂ hp)⟩,
      ⟨_, harc _ 0 t₁ ht₁0 (fun s hs => image_mono ball_subset_closedBall (hb s hs))
        hfree₁ hclosed p q₁ he0 hq₁e.symm hp hq₁⟩⟩
  · exact ⟨q₁, hq₁, q₂, hq₂, hne₁, hne₂,
      ⟨_, harc (φ '' ball 0 1)ᶜ 0 t₁ ht₁0 (fun s hs hm => hb s hs
        (image_mono ball_subset_closedBall hm))
        hfree₁ hcomp p q₁ he0 hq₁e.symm hp hq₁⟩,
      ⟨_, hswap (harc _ t₂ _ ht₂2 (fun s hs => image_mono ball_subset_closedBall (hb' s hs))
        hfree₂ hclosed q₂ p hq₂e.symm he2 hq₂ hp)⟩⟩
  · rcases hin with ⟨s, hs, hse⟩ | ⟨s, hs, hse⟩
    · exact absurd (hse ▸ image_mono ball_subset_closedBall hin') (hb s hs)
    · exact absurd (hse ▸ image_mono ball_subset_closedBall hin') (hb' s hs)

/-- **Two arcs with the same ends close up**: the component through them passes through no other
of the four points. -/
theorem range_subset_of_arcs (h : L.IsMutationAlong L' φ a) {p q : EuclideanSpace ℝ (Fin 3)}
    (hpq : φ p ≠ φ q) {To Ti : Set M} (ho : IsArc L φ (φ '' ball 0 1)ᶜ p q To)
    (hi : IsArc L φ (φ '' closedBall 0 1) p q Ti) {i : Fin n} (hp : φ p ∈ range (L i)) :
    φ q ∈ range (L i) ∧ range (L i) ∩ φ '' mutationPoints = {φ p, φ q} := by
  have := L.t2Space
  obtain ⟨hoc, hos, hoe⟩ := ho
  obtain ⟨hic, his, hie⟩ := hi
  have hpo : φ p ∈ To ∧ φ p ∈ φ '' mutationPoints :=
    (hoe.ge (mem_insert (φ p) {φ q}) : φ p ∈ To ∩ φ '' mutationPoints)
  have hqo : φ q ∈ To ∧ φ q ∈ φ '' mutationPoints :=
    (hoe.ge (mem_insert_of_mem (φ p) rfl) : φ q ∈ To ∩ φ '' mutationPoints)
  have hpi : φ p ∈ Ti := (hie.ge (mem_insert (φ p) {φ q})).1
  have hqi : φ q ∈ Ti := (hie.ge (mem_insert_of_mem (φ p) rfl)).1
  have hsub : ∀ {T : Set M}, IsPreconnected T → T ⊆ L.carrier → φ p ∈ T → T ⊆ range (L i) := by
    intro T hT hTs hpT
    obtain ⟨k, hk⟩ := L.exists_subset_range_of_subset_carrier hT ⟨_, hpT⟩ hTs
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hk hpT
    obtain rfl := (L.injective (ht.trans hs.symm)).1
    exact hk
  have hoR := hsub hoc (fun w hw => (hos hw).1) hpo.1
  have hiR := hsub hic (fun w hw => (his hw).1) hpi
  refine ⟨hoR hqo.1, Subset.antisymm ?_ ?_⟩
  rotate_left
  · rintro w (rfl | rfl)
    · exact ⟨hp, hpo.2⟩
    · exact ⟨hoR hqo.1, hqo.2⟩
  obtain ⟨t₀, ht₀⟩ := hp
  obtain ⟨v, hvq⟩ := hoR hqo.1
  obtain ⟨u, hu, hue⟩ := (L.periodic i).exists_mem_Ico (by positivity : 0 < 2 * Real.pi) v t₀
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  set b := u - t₀ with hb
  set e : ℝ → M := fun s => L i (t₀ + s) with he
  have hec : Continuous e := (L.contMDiff i).continuous.comp (by fun_prop)
  have he0 : e 0 = φ p := by simp [he, ht₀]
  have heb : e b = φ q := by simp [he, hb, ← hue, hvq]
  have he2 : e (2 * Real.pi) = φ p := by rw [he]; simp [L.periodic i t₀, ht₀]
  have hb0 : 0 < b := by
    rcases (show 0 ≤ b by linarith [hu.1]).eq_or_lt with hb' | hb'
    · exact absurd (by rw [← he0, hb', heb]) hpq
    · exact hb'
  have hb2 : b < 2 * Real.pi := by linarith [hu.2]
  have einj : ∀ s ∈ Ico 0 (2 * Real.pi), ∀ w ∈ Ico 0 (2 * Real.pi), e s = e w → s = w := by
    intro s hs w hw hsw
    obtain ⟨k, hk⟩ := (L.injective hsw).2
    have h1 : -(1 : ℝ) < k := by
      by_contra hh
      nlinarith [hs.1, hw.2]
    have h2 : (k : ℝ) < 1 := by
      by_contra hh
      nlinarith [hs.2, hw.1]
    have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    obtain rfl : k = 0 := by omega
    simp at hk
    linarith
  have hper : ∀ w ∈ range (L i), ∃ s ∈ Ico 0 (2 * Real.pi), e s = w := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨w, hw, hwe⟩ := (L.periodic i).exists_mem_Ico h2π t t₀
    exact ⟨w - t₀, ⟨by linarith [hw.1], by linarith [hw.2]⟩, by simp [he, ← hwe]⟩
  -- an arc from `p` to `q` covers one of the two intervals between them
  have hcov : ∀ T : Set M, IsPreconnected T → T ⊆ range (L i) → φ p ∈ T → φ q ∈ T →
      e '' Ioo 0 b ⊆ T ∨ e '' Ioo b (2 * Real.pi) ⊆ T := by
    intro T hT hTs hpT hqT
    by_contra hcon
    push Not at hcon
    simp only [not_subset] at hcon
    obtain ⟨⟨_, ⟨x, hx, rfl⟩, hxT⟩, _, ⟨y, hy, rfl⟩, hyT⟩ := hcon
    obtain ⟨w, hwT, hw1, hw2⟩ := isPreconnected_closed_iff.1 hT (e '' Icc x y)
      (e '' Icc 0 x ∪ e '' Icc y (2 * Real.pi)) (isCompact_Icc.image hec).isClosed
      ((isCompact_Icc.image hec).isClosed.union (isCompact_Icc.image hec).isClosed)
      (fun w hw => by
        obtain ⟨s, hs, rfl⟩ := hper w (hTs hw)
        rcases le_total s x with hsx | hsx
        · exact Or.inr (Or.inl ⟨s, ⟨hs.1, hsx⟩, rfl⟩)
        · rcases le_total s y with hsy | hsy
          · exact Or.inl ⟨s, ⟨hsx, hsy⟩, rfl⟩
          · exact Or.inr (Or.inr ⟨s, ⟨hsy, hs.2.le⟩, rfl⟩))
      ⟨φ q, hqT, b, ⟨hx.2.le, hy.1.le⟩, heb⟩
      ⟨φ p, hpT, Or.inl ⟨0, ⟨le_rfl, hx.1.le⟩, he0⟩⟩
    obtain ⟨s, hs, rfl⟩ := hw1
    have hs2 : s ∈ Ico 0 (2 * Real.pi) := ⟨by linarith [hx.1, hs.1], by linarith [hy.2, hs.2]⟩
    rcases hw2 with ⟨w, hw, hwe⟩ | ⟨w, hw, hwe⟩
    · have := einj w ⟨hw.1, by linarith [hx.2, hw.2]⟩ s hs2 hwe
      exact hxT ((show s = x by linarith [hs.1, hw.2]) ▸ hwT)
    · rcases hw.2.eq_or_lt with hw' | hw'
      · rw [hw', he2, ← he0] at hwe
        have := einj 0 ⟨le_rfl, h2π⟩ s hs2 hwe
        linarith [hx.1, hs.1]
      · have := einj w ⟨by linarith [hy.1, hw.1], hw'⟩ s hs2 hwe
        exact hyT ((show s = y by linarith [hs.2, hw.1]) ▸ hwT)
  have hboth : ∀ w ∈ L.carrier, w ∈ To → w ∈ Ti → w = φ p ∨ w = φ q := fun w hw h1 h2 =>
    hoe.le ⟨h1, mem_points h hw (his h2).2 (hos h1).2⟩
  -- no interval lies in both arcs
  have hnot : ∀ lo hi : ℝ, lo < hi → 0 ≤ lo → hi ≤ 2 * Real.pi → e '' Ioo lo hi ⊆ To →
      e '' Ioo lo hi ⊆ Ti → b ∉ Ioo lo hi → False := by
    intro lo hi hlt h0 h2 h1 h1' hbn
    obtain ⟨s, hs⟩ : (Ioo lo hi).Nonempty := nonempty_Ioo.2 hlt
    have hs' : s ∈ Ico 0 (2 * Real.pi) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rcases hboth (e s) (Link.mem_carrier.2 ⟨i, _, rfl⟩) (h1 ⟨s, hs, rfl⟩) (h1' ⟨s, hs, rfl⟩)
      with hse | hse
    · have := einj s hs' 0 ⟨le_rfl, h2π⟩ (hse.trans he0.symm)
      linarith [hs.1]
    · exact hbn (einj s hs' b ⟨hb0.le, hb2⟩ (hse.trans heb.symm) ▸ hs)
  have hall : range (L i) ⊆ To ∪ Ti := by
    intro w hw
    obtain ⟨s, hs, rfl⟩ := hper w hw
    rcases lt_trichotomy s b with hsb | rfl | hsb
    · rcases hs.1.eq_or_lt with rfl | h0
      · exact Or.inl (he0 ▸ hpo.1)
      · rcases hcov To hoc hoR hpo.1 hqo.1 with h1 | h1
        · exact Or.inl (h1 ⟨s, ⟨h0, hsb⟩, rfl⟩)
        · rcases hcov Ti hic hiR hpi hqi with h1' | h1'
          · exact Or.inr (h1' ⟨s, ⟨h0, hsb⟩, rfl⟩)
          · exact (hnot b _ hb2 hb0.le le_rfl h1 h1' fun hh => lt_irrefl _ hh.1).elim
    · exact Or.inl (heb ▸ hqo.1)
    · rcases hcov To hoc hoR hpo.1 hqo.1 with h1 | h1
      · rcases hcov Ti hic hiR hpi hqi with h1' | h1'
        · exact (hnot 0 b hb0 le_rfl hb2.le h1 h1' fun hh => lt_irrefl _ hh.2).elim
        · exact Or.inr (h1' ⟨s, ⟨hsb, hs.2⟩, rfl⟩)
      · exact Or.inl (h1 ⟨s, ⟨hsb, hs.2⟩, rfl⟩)
  rintro w ⟨hw, hwm⟩
  rcases hall hw with h1 | h1
  · exact hoe.le ⟨h1, hwm⟩
  · exact hie.le ⟨h1, hwm⟩

end FurtherTheory.MutationArcs
