/-
Components of a surface with a tube.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Tubed
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Components of a surface with a tube

A tube joins the components of its two ends off a closed set, and nothing else changes.  So if each
component contains one basepoint and one of the ends is a basepoint, each component of the surface
with the tube contains one of the other basepoints.

## Main results

* `FurtherNotions.KnotFloer.IsTube.existsUnique_component`: the basepoint in each component.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherNotions.KnotFloer

open FloerAnalysis

/-- The complement of a component is open. -/
private theorem isOpen_compl_diff_component {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {A : Set X} (hA : IsClosed A) (x : X) :
    IsOpen (Aᶜ \ connectedComponentIn Aᶜ x) :=
  isOpen_iff_mem_nhds.2 fun _ hy => mem_of_superset
    ((hA.isOpen_compl.connectedComponentIn).mem_nhds (mem_connectedComponentIn hy.1))
    fun _ hz => ⟨connectedComponentIn_subset _ _ hz, fun hzx => hy.2 <|
      (connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hz).symm ▸
        mem_connectedComponentIn hy.1⟩

/-- Off a closed set which misses two points, their components are joined when the points are
replaced by a set that is next to both, and the others stay. -/
private theorem existsUnique_component_of_joined {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [LocallyConnectedSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : OpenPartialHomeomorph X Y) {p : Bool → X} (hsrc : f.source = (range p)ᶜ)
    {A : Set X} (hA : IsClosed A) (hpA : ∀ c, p c ∉ A)
    (hconn : ∀ C : Set X, IsOpen C → IsPreconnected C → IsPreconnected (C \ range p))
    {y₀ : Y} (hy₀ : y₀ ∉ f.target)
    (hT : ∀ y ∉ f.target, ∀ c, ∃ x ∈ connectedComponentIn Aᶜ (p c) \ range p,
      f x ∈ connectedComponentIn (f '' A)ᶜ y)
    {k : ℕ} {w : Fin (k + 1) → X} {a b : Fin (k + 1)} (hw : Injective w) (ha : w a = p true)
    (hwp : ∀ m, w m ≠ p false) (hb : b ≠ a)
    (hbp : w b ∈ connectedComponentIn Aᶜ (p false))
    (h : ∀ x ∉ A, ∃! m, w m ∈ connectedComponentIn Aᶜ x) :
    ∀ y ∉ f '' A, ∃! m, f (w (a.succAbove m)) ∈ connectedComponentIn (f '' A)ᶜ y := by
  set C : X → Set X := fun x => connectedComponentIn Aᶜ x
  have hCo : ∀ x, IsOpen (C x) := fun x => hA.isOpen_compl.connectedComponentIn
  have hAs : A ⊆ f.source := fun x hx => hsrc ▸ fun ⟨c, hc⟩ => hpA c (hc ▸ hx)
  have hws : ∀ m, w (a.succAbove m) ∈ f.source := fun m => hsrc ▸ by
    rintro ⟨c, hc⟩
    cases c
    · exact hwp _ hc.symm
    · exact a.succAbove_ne m (hw (hc.symm.trans ha.symm))
  set K : Y → Set Y := fun y => connectedComponentIn (f '' A)ᶜ y
  have hAf : ∀ x ∈ f.source, x ∉ A → f x ∈ (f '' A)ᶜ := fun x hx hxA ⟨z, hz, he⟩ =>
    hxA (f.injOn (hAs hz) hx he ▸ hz)
  have hCs : ∀ x, C x \ range p ⊆ f.source := fun x z hz => hsrc ▸ hz.2
  have hCA : ∀ x, f '' (C x \ range p) ⊆ (f '' A)ᶜ := fun x => image_subset_iff.2 fun z hz =>
    hAf z (hCs x hz) (connectedComponentIn_subset _ _ hz.1)
  have hCp : ∀ x, IsPreconnected (f '' (C x \ range p)) := fun x =>
    (hconn _ (hCo x) isPreconnected_connectedComponentIn).image f (f.continuousOn.mono (hCs x))
  set Q : Set X := C (p true) ∪ C (p false) with hQ
  have hpC : ∀ c, p c ∈ C (p c) := fun c => mem_connectedComponentIn (hpA c)
  have hCQ : ∀ c, C (p c) ⊆ Q := fun c => by
    cases c
    exacts [subset_union_right, subset_union_left]
  have hQs : Qᶜ ⊆ f.source := fun x hx => hsrc ▸ fun ⟨c, hc⟩ => hx (hc ▸ hCQ c (hpC c))
  set T : Set Y := (f '' Qᶜ)ᶜ
  have hTo : IsOpen T := (((((hCo _).union (hCo _)).isClosed_compl.isCompact).image_of_continuousOn
    (f.continuousOn.mono hQs)).isClosed).isOpen_compl
  have hTf : ∀ x ∈ f.source, f x ∈ T ↔ x ∈ Q := fun x hx =>
    ⟨fun h => by_contra fun hn => h ⟨x, hn, rfl⟩,
      fun h ⟨z, hz, he⟩ => hz (f.injOn (hQs hz) hx he ▸ h)⟩
  -- the joined components
  have hjoin : ∀ c, ∀ x ∈ C (p c), x ∈ f.source → ∀ y ∉ f.target, f x ∈ K y := by
    intro c x hx hxs y hy
    obtain ⟨x', hx', hxy⟩ := hT y hy c
    rw [show K y = K (f x') from connectedComponentIn_eq hxy]
    exact (hCp (p c)).subset_connectedComponentIn ⟨x', hx', rfl⟩ (hCA _)
      ⟨x, ⟨hx, fun hxp => (hsrc ▸ hxs : x ∈ (range p)ᶜ) hxp⟩, rfl⟩
  have hK : ∀ y ∈ T, y ∉ f '' A → K y = K y₀ := fun y hy hyA => by
    by_cases ht : y ∈ f.target
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ f.source, f x = y := ⟨_, f.map_target ht, f.right_inv ht⟩
      refine (connectedComponentIn_eq ?_).symm
      rcases (hTf x hx).1 hy with h' | h'
      exacts [hjoin _ x h' hx y₀ hy₀, hjoin _ x h' hx y₀ hy₀]
    · obtain ⟨x, hx, hxy⟩ := hT y ht true
      exact (connectedComponentIn_eq hxy).trans
        (connectedComponentIn_eq (hjoin true x hx.1 (hCs _ hx) y₀ hy₀)).symm
  have hy₀A : y₀ ∉ f '' A := fun ⟨x, hx, he⟩ => hy₀ (he ▸ f.map_source (hAs hx))
  have hKT : K y₀ ⊆ T := by
    have hV : IsOpen (f '' (Aᶜ \ Q)) := by
      refine f.isOpen_image_of_subset_source ?_ fun x hx => hQs hx.2
      rw [hQ, ← sdiff_inter_sdiff]
      exact (isOpen_compl_diff_component hA _).inter (isOpen_compl_diff_component hA _)
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hTo hV ?_
      (fun y hy => ?_) ⟨y₀, mem_connectedComponentIn hy₀A,
        fun ⟨x, hx, he⟩ => hy₀ (he ▸ f.map_source (hQs hx))⟩
    · refine disjoint_right.2 ?_
      rintro _ ⟨x, hx, rfl⟩ hxT
      exact hx.2 ((hTf x (hQs hx.2)).1 hxT)
    · by_cases hyT : y ∈ T
      · exact .inl hyT
      · obtain ⟨x, hxQ, rfl⟩ := not_not.1 hyT
        exact .inr ⟨x, ⟨fun hxA => connectedComponentIn_subset _ _ hy ⟨x, hxA, rfl⟩, hxQ⟩, rfl⟩
  intro y hy
  by_cases hyT : y ∈ T
  · obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hb
    rw [show connectedComponentIn (f '' A)ᶜ y = K y₀ from hK y hyT hy]
    refine ⟨m, ?_, fun m' hm' => ?_⟩
    · exact hjoin false _ (hm ▸ hbp) (hws m) y₀ hy₀
    · rcases (hTf _ (hws m')).1 (hKT hm') with h' | h'
      · exact absurd ((h _ (hpA true)).unique h' (ha ▸ hpC true)) (a.succAbove_ne m')
      · exact a.succAbove_right_injective
          (((h _ (hpA false)).unique h' hbp).trans hm.symm)
  · obtain ⟨x, hxQ, rfl⟩ := not_not.1 hyT
    have hxA : x ∉ A := fun h => hy ⟨x, h, rfl⟩
    have hpx : ∀ c, p c ∉ C x := fun c hc => hxQ (hCQ c (by
      rw [show C (p c) = C x from (connectedComponentIn_eq hc).symm]
      exact mem_connectedComponentIn hxA))
    have hCxs : C x ⊆ f.source := fun z hz => hsrc ▸ fun ⟨c, hc⟩ => hpx c (hc ▸ hz)
    have hsub : K (f x) ⊆ f '' C x := by
      have hV : IsClosed (A ∪ C x) := by
        rw [← isOpen_compl_iff, compl_union, ← sdiff_eq]
        exact isOpen_compl_diff_component hA x
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
        (f.isOpen_image_of_subset_source (hCo x) hCxs)
        (hV.isCompact.image_of_continuousOn (f.continuousOn.mono
          (union_subset hAs hCxs))).isClosed.isOpen_compl
        (disjoint_left.2 fun y hy hy' => hy' (image_mono subset_union_right hy)) (fun y hy => ?_)
        ⟨f x, mem_connectedComponentIn hy, mem_image_of_mem f (mem_connectedComponentIn hxA)⟩
      by_cases hyC : y ∈ f '' C x
      · exact .inl hyC
      · refine .inr fun hy' => ?_
        rw [image_union] at hy'
        exact hy'.elim (connectedComponentIn_subset _ _ hy) hyC
    obtain ⟨m₀, hm₀, hu⟩ := h x hxA
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (show m₀ ≠ a from fun he => hpx true (ha ▸ he ▸ hm₀))
    refine ⟨m, ?_, fun m' hm' => ?_⟩
    · have hxp : ∀ z ∈ f.source, z ∉ range p := fun z hz => (hsrc ▸ hz : z ∈ (range p)ᶜ)
      exact (hCp x).subset_connectedComponentIn
        ⟨x, ⟨mem_connectedComponentIn hxA, hxp x (hQs hxQ)⟩, rfl⟩ (hCA x)
        ⟨_, ⟨hm₀, hxp _ (hws m)⟩, rfl⟩
    · obtain ⟨z, hz, he⟩ := hsub hm'
      exact a.succAbove_right_injective (hu _ (show w (a.succAbove m') ∈ C x from
        f.injOn (hCxs hz) (hws m') he ▸ hz))

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] {f : OpenPartialHomeomorph S S'} {d : Bool → ℂ → S} {ν : ℝ × Circle → S'}

/-- **Components of a surface with a tube.**  If each component off a closed set contains one
basepoint, the tube starts at one basepoint and ends in the component of another one, then each
component of the surface with the tube contains one of the other basepoints. -/
theorem IsTube.existsUnique_component [CompactSpace S] [T2Space S] [T2Space S'] (h : IsTube f d ν)
    {A : Set S} (hA : IsClosed A) (hdA : ∀ c, d c 0 ∉ A) {k : ℕ} {w : Fin (k + 1) → S}
    {a b : Fin (k + 1)} (hw : Injective w) (ha : w a = d true 0) (hwd : ∀ m, w m ≠ d false 0)
    (hb : b ≠ a) (hbd : w b ∈ connectedComponentIn Aᶜ (d false 0))
    (hcomp : ∀ x ∉ A, ∃! m, w m ∈ connectedComponentIn Aᶜ x) :
    ∀ y ∉ f '' A, ∃! m, f (w (a.succAbove m)) ∈ connectedComponentIn (f '' A)ᶜ y := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hmid : ∀ u, ν (0, u) ∉ f.target := fun u => by
    rw [h.target_eq]
    exact fun hn => hn ⟨u, rfl⟩
  have hAs : A ⊆ f.source := fun x hx => by
    rw [h.source_eq]
    rintro ⟨c, rfl⟩
    exact hdA c hx
  refine existsUnique_component_of_joined f h.source_eq hA hdA (fun C hC hCc => ?_) (hmid 1)
    (fun y hy c => ?_) hw ha hwd hb hbd hcomp
  · exact Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by simp) hC hCc
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_range _)
  · obtain ⟨u, rfl⟩ : y ∈ range fun u => ν (0, u) := by
      rw [h.target_eq] at hy
      exact not_not.1 hy
    have hd : ContinuousOn (d c) (ball 0 1) := (h.contMDiffOn_disc c).continuousOn
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (((hd.continuousAt (ball_mem_nhds 0 one_pos)).eventually
        (hA.isOpen_compl.mem_nhds (hdA c))).and (ball_mem_nhds (0 : ℂ) one_pos))
    have hsu : ∀ s ∈ Icc 0 (ε / 2), (s * u : ℂ) ∈ ball (0 : ℂ) ε := fun s hs => by
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs.1]
      linarith [hs.2]
    have hr : ε / 2 ∈ Icc 0 (ε / 2) := ⟨by positivity, le_rfl⟩
    have hr0 : ((ε / 2 : ℝ) * u : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (Circle.coe_ne_zero u)
    have hs1 : ∀ s ∈ Icc 0 (ε / 2), s < 1 := fun s hs => by
      have h1 : ‖(s * u : ℂ)‖ < 1 := mem_ball_zero_iff.1 (hball _ (hsu s hs)).2
      rwa [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs.1] at h1
    obtain ⟨σ, hσ, hval⟩ : ∃ σ : ℝ, |σ| = 1 ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, f (d c (s * u)) = ν (σ * s, u) := by
      cases c
      · exact ⟨-1, by simp, fun s hs => by rw [(h.apply_disc s hs u).2, neg_one_mul]⟩
      · exact ⟨1, abs_one, fun s hs => by rw [(h.apply_disc s hs u).1, one_mul]⟩
    have hσs : ∀ s ∈ Icc 0 (ε / 2), σ * s ∈ Ioo (-1 : ℝ) 1 := fun s hs => abs_lt.1 (by
      rw [abs_mul, hσ, one_mul, abs_of_nonneg hs.1]
      exact hs1 s hs)
    have hsrc := h.disc_mem_source c (hball _ (hsu _ hr)).2 hr0
    have hdA' : d c '' ball 0 ε ⊆ Aᶜ := image_subset_iff.2 fun z hz => (hball z hz).1
    refine ⟨_, ⟨((convex_ball _ _).isPreconnected.image _
      (hd.mono fun z hz => (hball z hz).2)).subset_connectedComponentIn ⟨0, mem_ball_self hε, rfl⟩
        hdA' ⟨_, hsu _ hr, rfl⟩, (h.source_eq ▸ hsrc : _ ∈ (range fun c => d c 0)ᶜ)⟩, ?_⟩
    have hνσ : ContinuousOn (fun s : ℝ => ν (σ * s, u)) (Icc 0 (ε / 2)) :=
      h.contMDiffOn_tube.continuousOn.comp (by fun_prop) fun s hs => ⟨hσs s hs, trivial⟩
    refine (isPreconnected_Icc.image _ hνσ).subset_connectedComponentIn
      ⟨0, ⟨le_rfl, hr.1⟩, by simp only [mul_zero]⟩ ?_
      ⟨_, hr, (hval _ ⟨by positivity, hs1 _ hr⟩).symm⟩
    rintro _ ⟨s, hs, rfl⟩ ⟨x, hx, he⟩
    rcases hs.1.eq_or_lt with rfl | hs0
    · simp only [mul_zero] at he
      exact hmid u (he ▸ f.map_source (hAs hx))
    · refine (hball _ (hsu s hs)).1 ?_
      have h2 := h.disc_mem_source c (hball _ (hsu s hs)).2
        (mul_ne_zero (Complex.ofReal_ne_zero.2 hs0.ne') (Circle.coe_ne_zero u))
      rwa [← f.injOn (hAs hx) h2 (he.trans (hval s ⟨hs0, hs1 s hs⟩).symm)]

end FurtherNotions.KnotFloer
