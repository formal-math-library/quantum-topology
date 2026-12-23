/-
The Jordan curve theorem.
-/
import Canon.Lemmas.Jordan.TwoPieces
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Jordan curve theorem

Let `γ : Circle → ℂ` be continuous and injective, and let `J` be its range.  Then the complement
of `J` has exactly two connected components: the bounded set `Jordan.inside J` and the unbounded
set `Jordan.outside J`.  Both are open and connected, and `J` is the frontier of each.

## Main statements

* `Jordan.isConnected_inside_range`, `Jordan.isConnected_outside_range`
* `Jordan.frontier_inside_range`, `Jordan.frontier_outside_range`
* `Jordan.jordan_curve_theorem`: the summary.
* `Jordan.not_isPreconnected_compl_range`: a Jordan curve separates the plane.
-/

open Set Metric ContinuousLog

namespace Jordan

section Arcs

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The range of an injective path is an arc. -/
theorem IsArc.of_path {x y : X} (p : Path x y) (hinj : Function.Injective p) :
    IsArc (range p) x y := by
  refine ⟨p.extend, p.extend.continuous.continuousOn, ?_, ?_, p.extend_zero, p.extend_one⟩
  · intro s hs t ht hst
    have h1 : p.extend s = p ⟨s, hs⟩ := p.extend_extends' ⟨s, hs⟩
    have h2 : p.extend t = p ⟨t, ht⟩ := p.extend_extends' ⟨t, ht⟩
    rw [h1, h2] at hst
    exact congrArg Subtype.val (hinj hst)
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, (p.extend_extends' ⟨t, ht⟩).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, u.2, p.extend_extends' u⟩

/-- The image of an arc under a map that is continuous and injective on it is an arc. -/
theorem IsArc.image {A : Set X} {p q : X} (h : IsArc A p q) {f : X → Y} (hf : ContinuousOn f A)
    (hinj : InjOn f A) : IsArc (f '' A) (f p) (f q) := by
  obtain ⟨γ, hγ, hγinj, rfl, rfl, rfl⟩ := h
  refine ⟨f ∘ γ, hf.comp hγ (mapsTo_image γ _), ?_, (image_comp f γ _), rfl, rfl⟩
  intro s hs t ht hst
  exact hγinj hs ht (hinj (mem_image_of_mem γ hs) (mem_image_of_mem γ ht) hst)

/-- The anticlockwise arc of the circle between two distinct points is an arc. -/
theorem isArc_range_circle_path {x y : Circle} (hxy : x ≠ y) :
    IsArc (range (Circle.path x y)) x y :=
  IsArc.of_path _ (Circle.path_injective_of_ne hxy)

end Arcs

/-- A point `x` lies in the closure of an open set `U` whose frontier is contained in `J`, as
soon as `J` minus any disc about `x` lies in a compact logarithmically trivial subset of `J`,
and the complement of `J` contains a nonempty set disjoint from `U`. -/
theorem mem_closure_of_forall_exists_isLogTrivial {J U V : Set ℂ} (hU : IsOpen U)
    (hUne : U.Nonempty) (hfr : frontier U ⊆ J) (hUJ : Disjoint U J) (hV : V.Nonempty)
    (hVJ : Disjoint V J) (hUV : Disjoint U V) {x : ℂ}
    (hx : ∀ ε > 0, ∃ A, IsCompact A ∧ IsLogTrivial A ∧ A ⊆ J ∧ J ⊆ A ∪ ball x ε) :
    x ∈ closure U := by
  by_contra hxU
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ball x ε ⊆ (closure U)ᶜ :=
    Metric.isOpen_iff.1 isClosed_closure.isOpen_compl x hxU
  obtain ⟨A, hAc, hAlog, hAJ, hJA⟩ := hx ε hε
  have hconn : IsPreconnected Aᶜ := hAlog.isPreconnected_compl hAc
  have hsub : Aᶜ ⊆ U := by
    refine hconn.subset_of_closure_inter_subset hU ?_ ?_
    · obtain ⟨u, hu⟩ := hUne
      exact ⟨u, fun huA => hUJ.le_bot ⟨hu, hAJ huA⟩, hu⟩
    · rintro z ⟨hzcl, hzA⟩
      by_contra hzU
      have hzfr : z ∈ frontier U := ⟨hzcl, by rwa [hU.interior_eq]⟩
      rcases hJA (hfr hzfr) with h | h
      · exact hzA h
      · exact hball h hzcl
  obtain ⟨v, hv⟩ := hV
  have : v ∈ U := hsub fun hvA => hVJ.le_bot ⟨hv, hAJ hvA⟩
  exact hUV.le_bot ⟨this, hv⟩

section Curve

variable {γ : Circle → ℂ}

/-- A Jordan curve is the union of two arcs with the same end points, disjoint otherwise. -/
theorem exists_isArc_union_eq_range (hγ : Continuous γ) (hinj : Function.Injective γ)
    {x y : Circle} (hxy : x ≠ y) :
    ∃ A₁ A₂ : Set ℂ, IsArc A₁ (γ x) (γ y) ∧ IsArc A₂ (γ y) (γ x) ∧ A₁ ∪ A₂ = range γ ∧
      A₁ ∩ A₂ = {γ x, γ y} := by
  refine ⟨γ '' range (Circle.path x y), γ '' range (Circle.path y x),
    (isArc_range_circle_path hxy).image hγ.continuousOn hinj.injOn,
    (isArc_range_circle_path hxy.symm).image hγ.continuousOn hinj.injOn, ?_, ?_⟩
  · rw [← image_union, Circle.range_path_union_range_path hxy, image_univ]
  · rw [← image_inter hinj, Circle.range_path_inter_range_path hxy, image_pair]

/-- **Jordan curve theorem, connectedness of the inside.** The bounded part of the complement
of a Jordan curve is nonempty and connected. -/
theorem isConnected_inside_range (hγ : Continuous γ) (hinj : Function.Injective γ) :
    IsConnected (inside (range γ)) := by
  have hne : (1 : Circle) ≠ Circle.exp Real.pi := fun h => Circle.exp_pi_ne_one h.symm
  obtain ⟨A₁, A₂, h₁, h₂, hun, hint⟩ := exists_isArc_union_eq_range hγ hinj hne
  rw [← hun]
  exact isConnected_inside_union h₁.isLogTrivial h₂.isLogTrivial h₁.isCompact h₂.isCompact
    h₁.isPreconnected h₂.isPreconnected (hinj.ne hne) hint

/-- **Jordan curve theorem, connectedness of the outside.** -/
theorem isConnected_outside_range (hγ : Continuous γ) : IsConnected (outside (range γ)) :=
  ⟨outside_nonempty (isCompact_range hγ), isPreconnected_outside (isCompact_range hγ)⟩

/-- A Jordan curve separates the plane. -/
theorem not_isPreconnected_compl_range (hγ : Continuous γ) (hinj : Function.Injective γ) :
    ¬ IsPreconnected (range γ)ᶜ := by
  intro h
  obtain ⟨a, ha⟩ := (isConnected_inside_range hγ hinj).nonempty
  obtain ⟨b, hb⟩ := outside_nonempty (isCompact_range hγ)
  have hsub : (range γ)ᶜ ⊆ connectedComponentIn (range γ)ᶜ a :=
    h.subset_connectedComponentIn ha.1 Subset.rfl
  exact (connectedComponentIn_subset_inside ha (hsub hb.1)).2 |> hb.2

/-- Around each point of a Jordan curve, the rest of the curve lies on an arc of the curve. -/
theorem exists_isArc_subset_range (hγ : Continuous γ) (hinj : Function.Injective γ) (ζ : Circle)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A, IsCompact A ∧ IsLogTrivial A ∧ A ⊆ range γ ∧ range γ ⊆ A ∪ ball (γ ζ) ε := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
  have hcont : Continuous fun t : ℝ => γ (Circle.exp t) := hγ.comp Circle.exp.continuous
  obtain ⟨w, hw, hwball⟩ := Metric.continuous_iff.1 hcont θ ε hε
  set w' : ℝ := min w 1 with hw'
  have hw'pos : 0 < w' := lt_min hw one_pos
  have hw'le : w' ≤ 1 := min_le_right _ _
  have hw'w : w' ≤ w := min_le_left _ _
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hab : θ + w' / 2 < θ + 2 * Real.pi - w' / 2 := by linarith
  have hinjOn : InjOn (fun t : ℝ => γ (Circle.exp t)) (Icc (θ + w' / 2) (θ + 2 * Real.pi - w' / 2)) :=
    hinj.comp_injOn (Circle.exp_injOn_Icc (by linarith))
  have harc := IsArc.of_Icc hab hcont.continuousOn hinjOn
  refine ⟨_, harc.isCompact, harc.isLogTrivial, ?_, ?_⟩
  · rintro _ ⟨t, -, rfl⟩
    exact mem_range_self _
  · rintro _ ⟨ζ, rfl⟩
    have hζ : ζ ∈ Circle.exp '' Icc (θ - w' / 2) (θ - w' / 2 + 2 * Real.pi) := by
      rw [Circle.periodic_exp.image_Icc Real.two_pi_pos]
      exact Circle.exp_surjective ζ
    obtain ⟨t, ht, rfl⟩ := hζ
    rcases lt_or_ge t (θ + w' / 2) with hlt | hge
    · right
      rw [mem_ball]
      refine hwball t ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1]
    · left
      exact ⟨t, ⟨hge, by linarith [ht.2]⟩, rfl⟩

/-- **Jordan curve theorem, frontier of the inside.** -/
theorem frontier_inside_range (hγ : Continuous γ) (hinj : Function.Injective γ) :
    frontier (inside (range γ)) = range γ := by
  have hK := isCompact_range hγ
  refine Subset.antisymm (frontier_inside_subset hK.isClosed) ?_
  rintro _ ⟨ζ, rfl⟩
  refine ⟨?_, ?_⟩
  · exact mem_closure_of_forall_exists_isLogTrivial (isOpen_inside hK.isClosed)
      (isConnected_inside_range hγ hinj).nonempty (frontier_inside_subset hK.isClosed)
      (disjoint_inside _) (outside_nonempty hK) (disjoint_outside _) (disjoint_inside_outside _)
      fun ε hε => exists_isArc_subset_range hγ hinj ζ hε
  · rw [(isOpen_inside hK.isClosed).interior_eq]
    exact fun h => h.1 (mem_range_self ζ)

/-- **Jordan curve theorem, frontier of the outside.** -/
theorem frontier_outside_range (hγ : Continuous γ) (hinj : Function.Injective γ) :
    frontier (outside (range γ)) = range γ := by
  have hK := isCompact_range hγ
  refine Subset.antisymm (frontier_outside_subset hK) ?_
  rintro _ ⟨ζ, rfl⟩
  refine ⟨?_, ?_⟩
  · exact mem_closure_of_forall_exists_isLogTrivial (isOpen_outside hK.isClosed)
      (outside_nonempty hK) (frontier_outside_subset hK)
      (disjoint_outside _) (isConnected_inside_range hγ hinj).nonempty (disjoint_inside _)
      (disjoint_inside_outside _).symm fun ε hε => exists_isArc_subset_range hγ hinj ζ hε
  · rw [(isOpen_outside hK.isClosed).interior_eq]
    exact fun h => h.1 (mem_range_self ζ)

/-- **The Jordan curve theorem.** The complement of the range `J` of a continuous injective map
from the circle to the plane is the disjoint union of two nonempty connected open sets, the
bounded `inside J` and the unbounded `outside J`, and `J` is the frontier of each of them. -/
theorem jordan_curve_theorem (hγ : Continuous γ) (hinj : Function.Injective γ) :
    IsOpen (inside (range γ)) ∧ IsConnected (inside (range γ)) ∧
    Bornology.IsBounded (inside (range γ)) ∧
    IsOpen (outside (range γ)) ∧ IsConnected (outside (range γ)) ∧
    ¬ Bornology.IsBounded (outside (range γ)) ∧
    Disjoint (inside (range γ)) (outside (range γ)) ∧
    inside (range γ) ∪ outside (range γ) = (range γ)ᶜ ∧
    frontier (inside (range γ)) = range γ ∧ frontier (outside (range γ)) = range γ :=
  ⟨isOpen_inside (isCompact_range hγ).isClosed, isConnected_inside_range hγ hinj,
    isBounded_inside (isCompact_range hγ), isOpen_outside (isCompact_range hγ).isClosed,
    isConnected_outside_range hγ, not_isBounded_outside (isCompact_range hγ),
    disjoint_inside_outside _, inside_union_outside _, frontier_inside_range hγ hinj,
    frontier_outside_range hγ hinj⟩

/-- Every connected component of the complement of a Jordan curve is its inside or its
outside. -/
theorem connectedComponentIn_compl_range (hγ : Continuous γ) (hinj : Function.Injective γ)
    {a : ℂ} (ha : a ∉ range γ) :
    connectedComponentIn (range γ)ᶜ a = inside (range γ) ∨
      connectedComponentIn (range γ)ᶜ a = outside (range γ) := by
  rcases mem_inside_or_mem_outside ha with h | h
  · left
    refine Subset.antisymm (connectedComponentIn_subset_inside h) ?_
    exact (isConnected_inside_range hγ hinj).isPreconnected.subset_connectedComponentIn h
      inside_subset_compl
  · right
    exact (outside_eq_connectedComponentIn (isCompact_range hγ) h).symm

end Curve

end Jordan
