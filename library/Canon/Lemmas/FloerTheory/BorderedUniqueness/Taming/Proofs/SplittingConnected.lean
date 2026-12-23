/-
The α-curves of a tame bordered diagram do not separate its surface.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingSetup
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.Recognition
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.TameProduct

/-!
# The surface off the α-curves

A connected space stays connected when finitely many disjoint discs are cut out along connected
rims.  The open top square of the product is such a space, the discs being the faces of the
slabs; what the square leaves of the surface takes in the half rims of the slabs.

## Main results

* `FloerTheory.BorderedUniqueness.isPreconnected_inter_of_discs`: cutting out the discs.
* `FloerTheory.BorderedUniqueness.IsTameCompressionBody.isConnected_sdiff`: the surface of a tame
  compression body off its circles and loops.
* `FloerTheory.BorderedUniqueness.SplittingSetup.isConnected_sdiff`: **the α-circles and loops do
  not separate the surface.**
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function Topology BorderedFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- A connected set less disjoint closed discs with connected rims is connected. -/
theorem isPreconnected_inter_of_discs {X : Type*} [TopologicalSpace X] {κ : Type*} [Finite κ]
    {Y P : Set X} {D : κ → Set X} (hY : IsPreconnected Y) (hP : IsClosed P)
    (hD : ∀ p, IsClosed (D p)) (hdisj : Pairwise (Disjoint on D)) (hcov : Y ⊆ P ∪ ⋃ p, D p)
    (hrim : ∀ p, IsPreconnected (P ∩ D p) ∧ (P ∩ D p).Nonempty ∧ P ∩ D p ⊆ Y) :
    IsPreconnected (P ∩ Y) := by
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hsub hnt hnt'
  by_contra hempty
  have hno : ∀ x ∈ P ∩ Y, x ∈ t → x ∈ t' → False := fun x hx h1 h2 => hempty ⟨x, hx, h1, h2⟩
  have hside : ∀ p, P ∩ D p ⊆ t ∨ P ∩ D p ⊆ t' := fun p =>
    isPreconnected_iff_subset_of_disjoint_closed.1 (hrim p).1 t t' ht ht'
      (fun x hx => hsub ⟨hx.1, (hrim p).2.2 hx⟩)
      (eq_empty_of_forall_notMem fun x hx => hno x ⟨hx.1.1, (hrim p).2.2 hx.1⟩ hx.2.1 hx.2.2)
  set T : Set X → Set X := fun s => s ∩ P ∪ ⋃ p ∈ {p | P ∩ D p ⊆ s}, D p
  have hT : ∀ s, IsClosed s → IsClosed (T s) := fun s hs =>
    (hs.inter hP).union ((Set.toFinite _).isClosed_biUnion fun p _ => hD p)
  obtain ⟨y, hyY, hyt, hyt'⟩ := isPreconnected_closed_iff.1 hY (T t) (T t') (hT t ht) (hT t' ht')
    (fun x hx => by
      by_cases hxP : x ∈ P
      · exact (hsub ⟨hxP, hx⟩).imp (fun h => .inl ⟨h, hxP⟩) fun h => .inl ⟨h, hxP⟩
      · obtain ⟨p, hp⟩ := mem_iUnion.1 ((hcov hx).resolve_left hxP)
        exact (hside p).imp (fun h => .inr (mem_biUnion h hp)) fun h => .inr (mem_biUnion h hp))
    (hnt.elim fun x hx => ⟨x, hx.1.2, .inl ⟨hx.2, hx.1.1⟩⟩)
    (hnt'.elim fun x hx => ⟨x, hx.1.2, .inl ⟨hx.2, hx.1.1⟩⟩)
  have hin : ∀ s, y ∈ T s → y ∈ P ∧ y ∈ s ∨ y ∉ P ∧ ∃ p, P ∩ D p ⊆ s ∧ y ∈ D p := fun s hs => by
    by_cases hyP : y ∈ P
    · rcases hs with hs | hs
      · exact .inl ⟨hyP, hs.1⟩
      · obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hs
        exact .inl ⟨hyP, hp ⟨hyP, hyp⟩⟩
    · rcases hs with hs | hs
      · exact absurd hs.2 hyP
      · obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hs
        exact .inr ⟨hyP, p, hp, hyp⟩
  rcases hin t hyt with ⟨hP1, h1⟩ | ⟨hP1, p, hp, hyp⟩ <;>
    rcases hin t' hyt' with ⟨hP2, h2⟩ | ⟨hP2, q, hq, hyq⟩
  · exact hno y ⟨hP1, hyY⟩ h1 h2
  · exact hP2 hP1
  · exact hP1 hP2
  obtain rfl : p = q := by_contra fun h => disjoint_left.1 (hdisj h) hyp hyq
  obtain ⟨x, hx⟩ := (hrim p).2.1
  exact hno x ⟨hx.1, (hrim p).2.2 hx⟩ (hp hx) (hq hx)

/-- A connected set takes in connected sets that meet it. -/
theorem isPreconnected_union_iUnion {X : Type*} [TopologicalSpace X] {κ : Type*} {A : Set X}
    {R : κ → Set X} (hA : IsPreconnected A) (hR : ∀ p, IsPreconnected (R p))
    (hAR : ∀ p, (A ∩ R p).Nonempty) : IsPreconnected (A ∪ ⋃ p, R p) := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have key : ∀ z ∈ A ∪ ⋃ p, R p, ∃ s ⊆ A ∪ ⋃ p, R p, z ∈ s ∧ A ⊆ s ∧ IsPreconnected s := by
    rintro z (hz | hz)
    · exact ⟨A, subset_union_left, hz, Subset.rfl, hA⟩
    · obtain ⟨p, hp⟩ := mem_iUnion.1 hz
      exact ⟨A ∪ R p, union_subset_union_right _ (subset_iUnion R p), .inr hp, subset_union_left,
        hA.union' (hAR p) (hR p)⟩
  obtain ⟨s, hs, hxs, hAs, hsc⟩ := key x hx
  obtain ⟨s', hs', hys, hAs', hsc'⟩ := key y hy
  rcases hx with hxA | hxR
  · exact ⟨s', hs', hAs' hxA, hys, hsc'⟩
  obtain ⟨p, -⟩ := mem_iUnion.1 hxR
  obtain ⟨w, hw, -⟩ := hAR p
  exact ⟨s ∪ s', union_subset hs hs', .inl hxs, .inr hys, hsc.union' ⟨w, hAs hw, hAs' hw⟩ hsc'⟩

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The half of the rim of a slab on one side of the middle. -/
def halfRim (e : closedBall (0 : E) 1 × Icc (-1 : ℝ) 1 → X) (b : Bool) : Set X :=
  e '' {w | ‖(w.1 : E)‖ = 1 ∧ 0 < (Canon.faceLevel b : ℝ) * w.2}

theorem isPreconnected_halfRim {e : closedBall (0 : E) 1 × Icc (-1 : ℝ) 1 → X} (he : Continuous e)
    (hE : 1 < Module.rank ℝ E) (b : Bool) : IsPreconnected (halfRim e b) := by
  have : PreconnectedSpace (sphere (0 : E) 1) :=
    Subtype.preconnectedSpace (isConnected_sphere hE 0 zero_le_one).isPreconnected
  have : PreconnectedSpace (Ioc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioc
  have hm : ∀ s : Ioc (0 : ℝ) 1, (Canon.faceLevel b : ℝ) * s ∈ Icc (-1 : ℝ) 1 := fun s => by
    have := s.2
    cases b <;> simp [Canon.faceLevel] <;> constructor <;> linarith [this.1, this.2]
  convert isPreconnected_range (f := fun u : sphere (0 : E) 1 × Ioc (0 : ℝ) 1 =>
    e (⟨u.1, sphere_subset_closedBall u.1.2⟩, ⟨_, hm u.2⟩)) (he.comp (by fun_prop)) using 1
  ext x
  constructor
  · rintro ⟨w, ⟨hn, hs⟩, rfl⟩
    refine ⟨(⟨w.1, mem_sphere_zero_iff_norm.2 hn⟩, ⟨_, hs, ?_⟩), ?_⟩
    · have := w.2.2
      cases b <;> simp [Canon.faceLevel] <;> linarith [this.1, this.2]
    · refine congrArg e (Prod.ext rfl (Subtype.ext ?_))
      show (Canon.faceLevel b : ℝ) * ((Canon.faceLevel b : ℝ) * (w.2 : ℝ)) = w.2
      rw [← mul_assoc, Canon.faceLevel_mul_self, one_mul]
  · rintro ⟨u, rfl⟩
    refine ⟨_, ⟨mem_sphere_zero_iff_norm.1 u.1.2, ?_⟩, rfl⟩
    show 0 < (Canon.faceLevel b : ℝ) * ((Canon.faceLevel b : ℝ) * (u.2 : ℝ))
    rw [← mul_assoc, Canon.faceLevel_mul_self, one_mul]
    exact u.2.2.1

/-- The centre of the square between the axes. -/
def squareCentre : ℝ × ℝ := (1 / 2, 1 / 2)

section TameBody

variable {M : Type*} [TopologicalSpace M] [T2Space M] {bd : Set M} {φ : ℝ × ℝ → M} {g : ℕ}
  {C U : Set M} {a : Fin g → Circle → M} {l : Fin 2 → Circle → M}
  {e : Fin g → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → M} {P : (ℝ × ℝ) × ℝ → M}

/-- **The circles and loops of a tame compression body do not separate its surface.** -/
theorem IsTameCompressionBody.isConnected_sdiff
    (hB : IsTameCompressionBody bd φ C U a l e P) (hφ : IsBorderedStructure bd φ)
    (hC : IsClosed C) (hU : IsClosed U) :
    IsConnected ((C ∩ U) \ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s))) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set Y : Set M := (fun y => P (y, 1)) '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
  have hY : IsPreconnected Y := (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    (hB.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ _ => ⟨mem_univ _, h1⟩)
  have hloop : ∀ y ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ∀ s, P (y, 1) ∉ range (l s) := by
    rintro y hy s ⟨u, hu⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    rw [show θ = 2 * π * (θ / (2 * π)) by field_simp, ← hB.apply_axis] at hu
    obtain ⟨-, i, j, h⟩ := (hB.prod_eq_iff hφ h1 h1).1 hu.symm
    exact ne_axisPoint_add hy s _ i j h
  -- a point of the top off the loops is over the open square
  have htop : ∀ x ∈ C, (∀ i w, |(w.2 : ℝ)| < 1 → e i w ≠ x) →
      (x ∈ U ∨ ∃ i w, |(w.2 : ℝ)| = 1 ∧ e i w = x) → (∀ s, x ∉ range (l s)) → x ∈ Y :=
    fun x hx hs hxt hxl => by
    obtain ⟨⟨x', r⟩, ⟨-, hr⟩, rfl⟩ := hB.image_eq.ge
      (show x ∈ C \ ⋃ i, e i '' {w | |(w.2 : ℝ)| < 1} from ⟨hx, fun hm => by
        obtain ⟨i, w, hw, he⟩ := mem_iUnion.1 hm
        exact hs i w hw he⟩)
    obtain rfl : r = 1 := (hB.top_iff x' r hr).1 hxt
    obtain ⟨y, hy, hye⟩ := hB.exists_prod_fract hφ x' h1
    refine ⟨y, mem_square_of_notMem_axis hy fun s ⟨t, ht⟩ => hxl s ?_, hye⟩
    rw [← hye, ← ht, hB.apply_axis]
    exact mem_range_self _
  set D : Fin g × Bool → Set M := fun p =>
    range fun z : closedBall (0 : ℂ) 1 => e p.1 (z, Canon.faceLevel p.2)
  have hmid : ∀ i j w, e i w ∈ range (a j) → j = i ∧ (w.2 : ℝ) = 0 := fun i j w hw => by
    rw [← hB.slab_rim j] at hw
    obtain ⟨w', ⟨-, hw'⟩, he⟩ := hw
    obtain rfl : j = i :=
      by_contra fun hne => disjoint_left.1 (hB.slab_disjoint hne) ⟨w', he⟩ (mem_range_self w)
    exact ⟨rfl, (hB.slab_isEmbedding j).1.injective he ▸ hw'⟩
  have hface : ∀ (p : Fin g × Bool) (z : closedBall (0 : ℂ) 1),
      e p.1 (z, Canon.faceLevel p.2) ∈ Y := fun p z => by
    refine htop _ ((hB.slab_isEmbedding p.1).2 (mem_range_self _)).1 (fun j w hw he => ?_)
      (.inr ⟨p.1, _, Canon.abs_faceLevel _, rfl⟩) fun s hs =>
        disjoint_left.1 (hB.slab_loop p.1 s) (mem_range_self _) hs
    obtain rfl : j = p.1 := by_contra fun hne =>
      disjoint_left.1 (hB.slab_disjoint hne) ⟨w, he⟩ (mem_range_self _)
    rw [(hB.slab_isEmbedding p.1).1.injective he, Canon.abs_faceLevel] at hw
    exact lt_irrefl _ hw
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  have hA : IsPreconnected ((C ∩ U) ∩ Y) := by
    refine isPreconnected_inter_of_discs (D := D) hY (hC.inter hU) (fun p =>
      (isCompact_range ((hB.slab_isEmbedding p.1).1.continuous.comp
        (continuous_id.prodMk continuous_const))).isClosed) ?_ ?_ fun p => ?_
    · rintro ⟨i, b⟩ ⟨j, b'⟩ hne
      refine disjoint_left.2 ?_
      rintro _ ⟨z, rfl⟩ ⟨w, he⟩
      obtain rfl : j = i := by_contra fun h =>
        disjoint_left.1 (hB.slab_disjoint h) ⟨_, he⟩ (mem_range_self _)
      exact hne (Prod.ext rfl (Canon.faceLevel_injective
        (Prod.ext_iff.1 ((hB.slab_isEmbedding j).1.injective he)).2).symm)
    · rintro _ ⟨y, -, rfl⟩
      rcases (hB.top_iff y 1 h1).2 rfl with h | ⟨i, w, hw, he⟩
      · exact .inl ⟨hB.prod_mem _ h1, h⟩
      · obtain ⟨b, hb⟩ := Canon.exists_eq_faceLevel hw
        exact .inr (mem_iUnion.2 ⟨(i, b), w.1, by rw [← hb]; exact he⟩)
    · have hr : (C ∩ U) ∩ D p = range fun u : sphere (0 : ℂ) 1 =>
          e p.1 (⟨u, sphere_subset_closedBall u.2⟩, Canon.faceLevel p.2) := by
        ext x
        constructor
        · rintro ⟨hx, z, rfl⟩
          exact ⟨⟨z, mem_sphere_zero_iff_norm.2 ((hB.slab_mem_iff _ _).1 hx.2)⟩, rfl⟩
        · rintro ⟨u, rfl⟩
          exact ⟨⟨((hB.slab_isEmbedding p.1).2 (mem_range_self _)).1,
            (hB.slab_mem_iff _ _).2 (mem_sphere_zero_iff_norm.1 u.2)⟩, _, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hr]
        have : PreconnectedSpace (sphere (0 : ℂ) 1) :=
          Subtype.preconnectedSpace (isConnected_sphere hrank 0 zero_le_one).isPreconnected
        exact isPreconnected_range ((hB.slab_isEmbedding p.1).1.continuous.comp (by fun_prop))
      · rw [hr]
        exact ⟨_, ⟨1, by simp⟩, rfl⟩
      · rintro x ⟨-, z, rfl⟩
        exact hface p z
  have heq : (C ∩ U) \ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) =
      (C ∩ U) ∩ Y ∪ ⋃ p : Fin g × Bool, halfRim (e p.1) p.2 := by
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      by_cases h : ∃ i w, |(w.2 : ℝ)| < 1 ∧ e i w = x
      · obtain ⟨i, w, -, rfl⟩ := h
        have hw0 : (w.2 : ℝ) ≠ 0 := fun h0 => hn (.inl (mem_iUnion.2 ⟨i, hB.slab_rim i ▸
          ⟨w, ⟨(hB.slab_mem_iff i w).1 hx.2, h0⟩, rfl⟩⟩))
        obtain ⟨b, hb⟩ : ∃ b, 0 < (Canon.faceLevel b : ℝ) * w.2 := by
          rcases hw0.lt_or_gt with h0 | h0
          exacts [⟨false, by simpa [Canon.faceLevel] using h0⟩,
            ⟨true, by simpa [Canon.faceLevel] using h0⟩]
        exact .inr (mem_iUnion.2 ⟨(i, b), w, ⟨(hB.slab_mem_iff i w).1 hx.2, hb⟩, rfl⟩)
      · push Not at h
        exact .inl ⟨hx, htop x hx.1 h (.inl hx.2) fun s hs => hn (.inr (mem_iUnion.2 ⟨s, hs⟩))⟩
    · rintro (⟨hx, y, hy, rfl⟩ | hx)
      · refine ⟨hx, ?_⟩
        rintro (h | h)
        · obtain ⟨i, hi⟩ := mem_iUnion.1 h
          rw [← hB.slab_rim i] at hi
          obtain ⟨w, ⟨-, hw⟩, he⟩ := hi
          have := (hB.face_of_prod_eq h1 he).1
          rw [hw, abs_zero] at this
          exact zero_ne_one this
        · obtain ⟨s, hs⟩ := mem_iUnion.1 h
          exact hloop y hy s hs
      · obtain ⟨⟨i, b⟩, w, ⟨hn, hb⟩, rfl⟩ := mem_iUnion.1 hx
        refine ⟨⟨((hB.slab_isEmbedding i).2 (mem_range_self w)).1, (hB.slab_mem_iff i w).2 hn⟩, ?_⟩
        rintro (h | h)
        · obtain ⟨j, hj⟩ := mem_iUnion.1 h
          rw [(hmid i j w hj).2, mul_zero] at hb
          exact lt_irrefl _ hb
        · obtain ⟨s, hs⟩ := mem_iUnion.1 h
          exact disjoint_left.1 (hB.slab_loop i s) (mem_range_self w) hs
  rw [heq]
  refine ⟨?_, isPreconnected_union_iUnion hA (fun p =>
    isPreconnected_halfRim (hB.slab_isEmbedding p.1).1.continuous hrank p.2) fun p => ?_⟩
  · rcases (hB.top_iff squareCentre 1 h1).2 rfl with h | ⟨i, w, hw, -⟩
    · exact ⟨_, .inl ⟨⟨hB.prod_mem _ h1, h⟩, squareCentre, by norm_num [squareCentre], rfl⟩⟩
    · exact ⟨_, .inr (mem_iUnion.2 ⟨(i, true), ((⟨1, by simp⟩, Canon.faceLevel true)),
        ⟨by simp, by simp [Canon.faceLevel]⟩, rfl⟩)⟩
  · obtain ⟨i, b⟩ := p
    have hn : ‖(((⟨1, by simp⟩ : closedBall (0 : ℂ) 1)) : ℂ)‖ = 1 := by simp
    refine ⟨e i (⟨1, by simp⟩, Canon.faceLevel b), ⟨⟨((hB.slab_isEmbedding i).2
      (mem_range_self _)).1, (hB.slab_mem_iff i _).2 hn⟩, hface (i, b) _⟩, _, ⟨hn, ?_⟩, rfl⟩
    show 0 < (Canon.faceLevel b : ℝ) * (Canon.faceLevel b : ℝ)
    rw [Canon.faceLevel_mul_self]
    exact one_pos

end TameBody

namespace SplittingSetup

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {φ : ℝ × ℝ → M} {g : ℕ} {C U : Set M} {a : Fin g → Circle → M}
  {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} (d : SplittingSetup φ C U a b l)

/-- Every point of the product is over the closed square about the centre. -/
theorem exists_prod_centre {x : ℝ × ℝ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ y : ℝ × ℝ, ‖y‖ ≤ 1 / 2 ∧ d.prod (y + squareCentre, r) = d.prod (x, r) := by
  obtain ⟨y, hy, e⟩ := d.exists_prod_eq (x := x - squareCentre) hr
  obtain ⟨-, i, j, hij⟩ := (d.prod_eq_iff hr hr).1 e
  refine ⟨y, hy, (d.prod_eq_iff hr hr).2 ⟨rfl, i, j, ?_⟩⟩
  rw [hij]
  abel

section Hausdorff

variable [T2Space M]

include d in
/-- **The α-circles and the loops do not separate the surface.** -/
theorem isConnected_sdiff :
    IsConnected ((C ∩ U) \ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s))) :=
  d.isCompressionBody.isConnected_sdiff d.isBorderedStructure d.isTameDiagram.isClosed.1
    d.isTameDiagram.isClosed.2

end Hausdorff

end SplittingSetup

end FloerTheory.BorderedUniqueness

end
