import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Formal series with finitely many terms below each level

A formal series on a type `α` with coefficients in `R` is a function `f : α → R`. For a level
function `φ : α → ℤ` it is *finite below* if only finitely many of its non-zero terms have level
at most `k`, for every `k`.  Such series are closed under sums, and can be pushed forward along
every map `π : α → β` through which the level factors.

These are the series in which the Seiberg-Witten series of a three-manifold and the expansions
of its torsion take their values: `α` is a torsor over first homology and the levels come from
the cohomology classes of a cone.

## Main definitions

* `GroupRing.IsFiniteBelow φ f`: finitely many terms of `f` below each level of `φ`.
* `GroupRing.mapSeries π f`: the push-forward of `f`, summing over the fibres of `π`.
-/

namespace GroupRing

variable {α β γ R : Type*}

section Zero

variable [Zero R]

/-- A series `f` is finite below for the level function `φ` if, for every `k`, only finitely
many elements of level at most `k` have a non-zero coefficient. -/
def IsFiniteBelow (φ : α → ℤ) (f : α → R) : Prop :=
  ∀ k : ℤ, {a | f a ≠ 0 ∧ φ a ≤ k}.Finite

theorem isFiniteBelow_zero (φ : α → ℤ) : IsFiniteBelow φ (0 : α → R) := fun k => by
  simp

/-- A series with finite support is finite below for every level function. -/
theorem isFiniteBelow_of_finite {φ : α → ℤ} {f : α → R} (hf : (Function.support f).Finite) :
    IsFiniteBelow φ f := fun _ => hf.subset fun _ h => h.1

namespace IsFiniteBelow

variable {φ φ' : α → ℤ} {f f' : α → R}

/-- The levels of the terms of a series which is finite below are bounded below. -/
theorem exists_lower_bound (hf : IsFiniteBelow φ f) : ∃ B, ∀ a, f a ≠ 0 → B ≤ φ a := by
  classical
  rcases ((hf 0).image φ).bddBelow with ⟨B, hB⟩
  refine ⟨min B 0, fun a ha => ?_⟩
  rcases le_or_gt (φ a) 0 with h | h
  · exact (min_le_left B 0).trans (hB ⟨a, ⟨ha, h⟩, rfl⟩)
  · exact (min_le_right B 0).trans h.le

/-- A non-zero series which is finite below has a term of least level. -/
theorem exists_min (hf : IsFiniteBelow φ f) {a₀ : α} (ha₀ : f a₀ ≠ 0) :
    ∃ a, f a ≠ 0 ∧ ∀ b, f b ≠ 0 → φ a ≤ φ b := by
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image _ φ (hf (φ a₀)) ⟨a₀, ha₀, le_rfl⟩
  refine ⟨a, ha.1, fun b hb => ?_⟩
  rcases le_or_gt (φ b) (φ a₀) with h | h
  · exact hmin b ⟨hb, h⟩
  · exact ha.2.trans h.le

/-- A level function which on the terms of the series is bounded below by another one, up to a
constant, has finitely many terms below each level as soon as the other one has. -/
theorem of_le_add (hf : IsFiniteBelow φ f) (C : ℤ) (h : ∀ a, f a ≠ 0 → φ a ≤ φ' a + C) :
    IsFiniteBelow φ' f := fun k =>
  (hf (k + C)).subset fun a ha => ⟨ha.1, (h a ha.1).trans (by linarith [ha.2])⟩

/-- Below each level of the sum of two level functions there are finitely many terms if the
series is finite below for both. -/
theorem add_level (h : IsFiniteBelow φ f) (h' : IsFiniteBelow φ' f) :
    IsFiniteBelow (fun a => φ a + φ' a) f := fun k =>
  ((h k).union (h' 0)).subset fun a ha => by
    rcases le_or_gt (φ' a) 0 with hle | hlt
    · exact Or.inr ⟨ha.1, hle⟩
    · exact Or.inl ⟨ha.1, by linarith [ha.2]⟩

/-- If a series is finite below for two level functions whose sum factors through `π`, then it
has finitely many terms in every fibre of `π`. -/
theorem finite_fibre (h : IsFiniteBelow φ f) (h' : IsFiniteBelow φ' f) {π : α → β} {ψ : β → ℤ}
    (hπ : ∀ a, φ a + φ' a = ψ (π a)) (b : β) :
    (Function.support f ∩ π ⁻¹' {b}).Finite :=
  (h.add_level h' (ψ b)).subset fun a ha => by
    have hb : π a = b := ha.2
    exact ⟨ha.1, (hπ a).trans_le (by rw [hb])⟩

/-- A series which is finite below for a level factoring through `π` has finitely many terms in
every fibre of `π`. -/
theorem finite_fibre_of_factor {π : α → β} {ψ : β → ℤ} (h : IsFiniteBelow (fun a => ψ (π a)) f)
    (b : β) : (Function.support f ∩ π ⁻¹' {b}).Finite :=
  (h (ψ b)).subset fun a ha => by
    have hb : π a = b := ha.2
    exact ⟨ha.1, by simp [hb]⟩

/-- The restriction of a series along an injective map is finite below. -/
theorem comp_injective (hf : IsFiniteBelow φ f) {π : β → α} (hπ : Function.Injective π) :
    IsFiniteBelow (fun b => φ (π b)) (fun b => f (π b)) := fun k =>
  (hf k).preimage hπ.injOn

end IsFiniteBelow

end Zero

section AddCommMonoid

variable [AddCommMonoid R] {φ : α → ℤ} {f f' : α → R}

theorem IsFiniteBelow.add (hf : IsFiniteBelow φ f) (hf' : IsFiniteBelow φ f') :
    IsFiniteBelow φ (f + f') := fun k =>
  ((hf k).union (hf' k)).subset fun a ha => by
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, ha.2, not_true_eq_false,
      imp_false, not_not] at hn
    exact ha.1 (by simp [hn.1, hn.2])

/-- The push-forward of a series along `π`: the coefficient at `b` is the sum of the
coefficients over the fibre of `b`.  It is zero where the fibre has infinitely many terms. -/
noncomputable def mapSeries (π : α → β) (f : α → R) : β → R :=
  fun b => ∑ᶠ a ∈ π ⁻¹' {b}, f a

/-- The push-forward is computed by any finite set containing the terms of the fibre and
contained in the fibre. -/
theorem mapSeries_eq_sum {π : α → β} {f : α → R} {b : β} (s : Finset α)
    (hs : ∀ a, f a ≠ 0 → π a = b → a ∈ s) (hsb : ∀ a ∈ s, π a = b) :
    mapSeries π f b = ∑ a ∈ s, f a := by
  refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
  ext a
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Function.mem_support,
    Finset.mem_coe]
  exact ⟨fun h => ⟨hs a h.2 h.1, h.2⟩, fun h => ⟨hsb a h.1, h.2⟩⟩

/-- A fibre with a single term pushes forward to that term. -/
theorem mapSeries_eq_apply {π : α → β} {f : α → R} {a₀ : α}
    (h : ∀ a, f a ≠ 0 → π a = π a₀ → a = a₀) : mapSeries π f (π a₀) = f a₀ := by
  rw [mapSeries_eq_sum {a₀} (fun a ha ha' => Finset.mem_singleton.2 (h a ha ha'))
    (fun a ha => by rw [Finset.mem_singleton.1 ha]), Finset.sum_singleton]

theorem exists_of_mapSeries_ne_zero {π : α → β} {f : α → R} {b : β}
    (h : mapSeries π f b ≠ 0) : ∃ a, f a ≠ 0 ∧ π a = b := by
  by_contra hn
  push Not at hn
  exact h (finsum_mem_eq_zero_of_forall_eq_zero fun a ha => by
    by_contra hfa
    exact hn a hfa ha)

theorem mapSeries_id (f : α → R) : mapSeries id f = f := by
  funext a
  exact mapSeries_eq_apply (π := id) fun b _ hb => hb

theorem mapSeries_zero (π : α → β) : mapSeries π (0 : α → R) = 0 := by
  funext b
  simp [mapSeries]

theorem mapSeries_add {π : α → β} {f f' : α → R}
    (hf : ∀ b, (Function.support f ∩ π ⁻¹' {b}).Finite)
    (hf' : ∀ b, (Function.support f' ∩ π ⁻¹' {b}).Finite) :
    mapSeries π (f + f') = mapSeries π f + mapSeries π f' := by
  funext b
  exact finsum_mem_add_distrib' ((hf b).subset fun a ha => ⟨ha.2, ha.1⟩)
    ((hf' b).subset fun a ha => ⟨ha.2, ha.1⟩)

/-- Push-forward is functorial on series with finitely many terms in each fibre. -/
theorem mapSeries_comp {π : α → β} {ρ : β → γ} {f : α → R}
    (hf : ∀ c, (Function.support f ∩ (fun a => ρ (π a)) ⁻¹' {c}).Finite) :
    mapSeries ρ (mapSeries π f) = mapSeries (fun a => ρ (π a)) f := by
  classical
  funext c
  set s := (hf c).toFinset with hs
  rw [mapSeries_eq_sum (π := fun a => ρ (π a)) s
      (fun a ha hc => (hf c).mem_toFinset.2 ⟨ha, hc⟩)
      (fun a ha => ((hf c).mem_toFinset.1 ha).2)]
  rw [mapSeries_eq_sum (s.image π) ?_ ?_]
  · rw [← Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem π ha)]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    have hc := ((hf c).mem_toFinset.1 ha).2
    refine mapSeries_eq_sum _ (fun a' ha' hb' => ?_) fun a' ha' => (Finset.mem_filter.1 ha').2
    refine Finset.mem_filter.2 ⟨(hf c).mem_toFinset.2 ⟨ha', ?_⟩, hb'⟩
    simpa [hb'] using hc
  · intro b hb hc
    obtain ⟨a, ha, rfl⟩ := exists_of_mapSeries_ne_zero hb
    exact Finset.mem_image_of_mem π ((hf c).mem_toFinset.2 ⟨ha, hc⟩)
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ((hf c).mem_toFinset.1 ha).2

/-- The push-forward of a series which is finite below for a level factoring through `π` is
finite below. -/
theorem IsFiniteBelow.mapSeries {π : α → β} {ψ : β → ℤ} {f : α → R}
    (hf : IsFiniteBelow (fun a => ψ (π a)) f) : IsFiniteBelow ψ (mapSeries π f) := fun k =>
  ((hf k).image π).subset fun b hb => by
    obtain ⟨a, ha, rfl⟩ := exists_of_mapSeries_ne_zero hb.1
    exact ⟨a, ⟨ha, hb.2⟩, rfl⟩

end AddCommMonoid

section AddCommGroup

variable [AddCommGroup R] {φ : α → ℤ} {f f' : α → R}

theorem IsFiniteBelow.neg (hf : IsFiniteBelow φ f) : IsFiniteBelow φ (-f) := fun k =>
  (hf k).subset fun a ha => ⟨by simpa using ha.1, ha.2⟩

theorem IsFiniteBelow.sub (hf : IsFiniteBelow φ f) (hf' : IsFiniteBelow φ f') :
    IsFiniteBelow φ (f - f') := by
  rw [sub_eq_add_neg]
  exact hf.add hf'.neg

theorem mapSeries_sub {π : α → β} {f f' : α → R}
    (hf : ∀ b, (Function.support f ∩ π ⁻¹' {b}).Finite)
    (hf' : ∀ b, (Function.support f' ∩ π ⁻¹' {b}).Finite) :
    mapSeries π (f - f') = mapSeries π f - mapSeries π f' := by
  have hd : ∀ b, (Function.support (f - f') ∩ π ⁻¹' {b}).Finite := fun b =>
    ((hf b).union (hf' b)).subset fun a ha => by
      rcases Function.support_sub f f' ha.1 with h | h
      · exact Or.inl ⟨h, ha.2⟩
      · exact Or.inr ⟨h, ha.2⟩
  rw [eq_sub_iff_add_eq, ← mapSeries_add hd hf', sub_add_cancel]

end AddCommGroup

end GroupRing
