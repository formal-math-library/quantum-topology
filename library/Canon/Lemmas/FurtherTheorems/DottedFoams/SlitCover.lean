/-
Lifts of a bundle over a set that two slit sets cover.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.FiniteClasses
import Canon.Lemmas.GaugeAnalysis.Marking.SimplyConnected

/-!
# Lifts over an annulus

A set like an annulus is covered by two simply connected sets that meet in two connected parts.
Two lifts of a bundle over it compare on both sets, and the comparisons differ by signs on the two
parts; the product of the signs is the monodromy of the two lifts.  They are isomorphic exactly if
it is one.  So there are at most two lifts up to isomorphism, and whether two are isomorphic is seen
on each subset that goes round.

## Main definitions

* `FurtherTheorems.DottedFoams.SlitCover`: the cover.
* `FurtherTheorems.DottedFoams.SlitCover.IsMonodromy`: the monodromy of two lifts.

## Main results

* `FurtherTheorems.DottedFoams.SlitCover.isCompatible_of_subset`: isomorphisms on a subset extend.
* `FurtherTheorems.DottedFoams.SlitCover.isCompatible_or`: of three lifts two are isomorphic.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis.Marking

noncomputable section

namespace FurtherTheorems.DottedFoams

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- Two simply connected open sets that cover `R` and meet in two connected parts. -/
structure SlitCover (R : Set M) where
  /-- The two sets. -/
  slit : Bool → Set M
  /-- The two parts of their intersection. -/
  part : Bool → Set M
  /-- The sets are open. -/
  isOpen_slit : ∀ a, IsOpen (slit a)
  /-- They are simply connected. -/
  simplyConnected_slit : ∀ a, SimplyConnectedSpace (slit a)
  /-- They are locally path connected. -/
  locallyPathConnected_slit : ∀ a, LocallyPathConnectedSpace (slit a)
  /-- They cover. -/
  union_slit : slit true ∪ slit false = R
  /-- They meet in the parts. -/
  inter_slit : slit true ∩ slit false = part true ∪ part false
  /-- The parts are connected. -/
  isPreconnected_part : ∀ a, IsPreconnected (part a)

namespace SlitCover

variable {A : BifoldAtlas n I M (∅ : Set M)} {P : BifoldBundle A} {R X : Set M} (K : SlitCover R)
  {L L' L'' : SpinLift P R} {σ τ : ℝ}

/-- The two sets lie in `R`. -/
theorem slit_subset (a : Bool) : K.slit a ⊆ R := by
  cases a
  · exact subset_union_right.trans K.union_slit.subset
  · exact subset_union_left.trans K.union_slit.subset

/-- The parts lie in both sets. -/
theorem part_subset (a b : Bool) : K.part a ⊆ K.slit b := by
  have h : K.part a ⊆ K.slit true ∩ K.slit false := by
    cases a
    · exact subset_union_right.trans K.inter_slit.superset
    · exact subset_union_left.trans K.inter_slit.superset
  cases b
  · exact h.trans inter_subset_right
  · exact h.trans inter_subset_left

/-- The lifts compare on both sets, by quaternions that are equal on the first part of the
intersection and differ by the factor `σ` on the second. -/
def IsMonodromy (L L' : SpinLift P R) (σ : ℝ) : Prop :=
  ∃ u : Bool → A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ],
    (∀ a, IsComparison L L' (K.slit a) (u a)) ∧
      ∀ a, ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, A.chart p.1 x = A.chart q.1 y →
        A.chart p.1 x ∈ K.part a → u false p q x y = cond a 1 σ • u true p q x y

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- The two lifts have a monodromy. -/
theorem exists_isMonodromy (L L' : SpinLift P R) :
    ∃ σ, (σ = 1 ∨ σ = -1) ∧ K.IsMonodromy L L' σ := by
  have := K.simplyConnected_slit
  have := K.locallyPathConnected_slit
  choose u hu using fun a => exists_isComparison_of_simplyConnected L L' (K.isOpen_slit a)
    (K.slit_subset a) (K.slit_subset a)
  obtain ⟨ε, hε, hε', h⟩ := ((hu true).mono (inter_subset_left :
    K.slit true ∩ K.slit false ⊆ _)).exists_relSign ((hu false).mono inter_subset_right)
      (inter_subset_left.trans (K.slit_subset _)) (inter_subset_left.trans (K.slit_subset _))
  have hp : ∀ a, K.part a ⊆ K.slit true ∩ K.slit false := fun a =>
    subset_inter (K.part_subset a true) (K.part_subset a false)
  have hc : ∀ a, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ m ∈ K.part a, ε m = s := fun a => by
    rcases (K.part a).eq_empty_or_nonempty with e | ⟨m, hm⟩
    · exact ⟨1, Or.inl rfl, by simp [e]⟩
    · exact ⟨ε m, hε' m (hp a hm), fun m' hm' => sign_eq_of_isPreconnected
        (K.isPreconnected_part a) (hε.mono (hp a)) (fun x hx => hε' x (hp a hx)) hm' hm⟩
  choose s hs hs' using hc
  refine ⟨s true * s false, ?_, fun a => cond a (u true)
    fun p q x y => s true • u false p q x y, ?_, ?_⟩
  · rcases hs true with e | e <;> rcases hs false with e' | e' <;> simp [e, e']
  · rintro (_ | _)
    · exact (hu false).smul (ε := fun _ => s true) continuousOn_const fun _ _ => hs true
    · exact hu true
  · intro a p hp' q hq x hx y hy e hm
    have h1 : s true * s true = 1 := by rcases hs true with e | e <;> simp [e]
    simp only [cond_true, cond_false]
    rw [h p hp' q hq x hx y hy e (hp a hm), hs' a _ hm, smul_smul]
    cases a
    · rfl
    · rw [h1, cond_true]

/-- Lifts without monodromy are isomorphic. -/
theorem isCompatible_of_isMonodromy (h : K.IsMonodromy L L' 1) :
    L.IsCompatible L' R fun _ _ => 1 := by
  obtain ⟨u, hu, h⟩ := h
  have key : ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2,
      A.chart p.1 x = A.chart q.1 y → A.chart p.1 x ∈ K.slit true ∩ K.slit false →
        u false p q x y = u true p q x y := fun p hp q hq x hx y hy e hm => by
    rw [K.inter_slit] at hm
    rcases hm with hm | hm
    · simpa using h true p hp q hq x hx y hy e hm
    · simpa using h false p hp q hq x hx y hy e hm
  refine isCompatible_one_iff.2 (exists_isComparison_glue K.isOpen_slit (v := u) ?_
    (fun a => (hu a).mono inter_subset_right) ?_)
  · exact K.union_slit.superset.trans
      (union_subset (subset_iUnion K.slit true) (subset_iUnion K.slit false))
  · rintro (_ | _) (_ | _) p hp q hq x hx y hy e hm
    · rfl
    · exact key p hp q hq x hx y hy e ⟨hm.2, hm.1.2⟩
    · exact (key p hp q hq x hx y hy e ⟨hm.1.2, hm.2⟩).symm
    · rfl

/-- There is no monodromy if the lifts are isomorphic on a subset that is connected in each of the
two sets and meets both parts. -/
theorem IsMonodromy.eq_one (hX : ∀ a, IsPreconnected (X ∩ K.slit a))
    (hX' : ∀ a, (X ∩ K.part a).Nonempty) (h : K.IsMonodromy L L' σ)
    (hc : L.IsCompatible L' (X ∩ R) fun _ _ => 1) : σ = 1 := by
  obtain ⟨w, hw⟩ := isCompatible_one_iff.1 hc
  obtain ⟨u, hu, h⟩ := h
  have hR : ∀ a, X ∩ K.slit a ⊆ R := fun a => inter_subset_right.trans (K.slit_subset a)
  choose ε hε hε' h' using fun a => ((hu a).mono (inter_subset_right :
    X ∩ K.slit a ⊆ _)).exists_relSign (hw.mono (inter_subset_inter_right X (K.slit_subset a)))
      (hR a) (hR a)
  obtain ⟨m₁, hm₁, hp₁⟩ := hX' true
  obtain ⟨m₂, hm₂, hp₂⟩ := hX' false
  have hs : ∀ a, ε a m₁ = ε a m₂ := fun a => sign_eq_of_isPreconnected (hX a) (hε a) (hε' a)
    ⟨hm₁, K.part_subset true a hp₁⟩ ⟨hm₂, K.part_subset false a hp₂⟩
  have key : ∀ a, ∀ m ∈ X, m ∈ K.part a → ε true m = ε false m * cond a 1 σ := fun a m hm hp => by
    obtain ⟨p, hp', x, hx, rfl⟩ := L.exists_piece m (K.slit_subset _ (K.part_subset a true hp))
    obtain ⟨q, hq, y, hy, e⟩ := L'.exists_piece _ (K.slit_subset _ (K.part_subset a true hp))
    have h1 := h' true p hp' q hq x hx y hy e.symm ⟨hm, K.part_subset a true hp⟩
    have h2 := h' false p hp' q hq x hx y hy e.symm ⟨hm, K.part_subset a false hp⟩
    rw [h1, h a p hp' q hq x hx y hy e.symm hp, smul_smul] at h2
    have h0 : u true p q x y ≠ 0 := fun h0 => by
      have := ((hu true).liftsRotation p hp' q hq x hx y hy e.symm (K.part_subset a true hp)).1
      simp [h0] at this
    exact smul_left_injective ℝ h0 h2
  have h1 := key true m₁ hm₁ hp₁
  have h2 := key false m₂ hm₂ hp₂
  rw [cond_true, mul_one] at h1
  rw [cond_false, ← hs true, ← hs false, h1] at h2
  rcases hε' false m₁ ⟨hm₁, K.part_subset true false hp₁⟩ with e | e <;> rw [e] at h2 <;> linarith

/-- **Isomorphisms extend** from a subset that is connected in each of the two sets and meets both
parts. -/
theorem isCompatible_of_subset (hX : ∀ a, IsPreconnected (X ∩ K.slit a))
    (hX' : ∀ a, (X ∩ K.part a).Nonempty)
    (h : L.IsCompatible L' (X ∩ R) fun _ _ => 1) : L.IsCompatible L' R fun _ _ => 1 := by
  obtain ⟨σ, -, hσ⟩ := K.exists_isMonodromy L L'
  obtain rfl := hσ.eq_one K hX hX' h
  exact K.isCompatible_of_isMonodromy hσ

/-- Monodromies multiply. -/
theorem IsMonodromy.trans (h : K.IsMonodromy L L' σ) (h' : K.IsMonodromy L' L'' τ) :
    K.IsMonodromy L L'' (τ * σ) := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨v, hv, h'⟩ := h'
  choose w hw hw' using fun a => (hu a).exists_comp (hv a) (K.slit_subset a)
  refine ⟨w, hw, fun a p hp o ho x hx z hz e hm => ?_⟩
  obtain ⟨q, hq, y, hy, e'⟩ := L'.exists_piece _ (K.slit_subset _ (K.part_subset a true hm))
  rw [hw' false p hp q hq o ho x hx y hy z hz e'.symm e (K.part_subset a false hm),
    hw' true p hp q hq o ho x hx y hy z hz e'.symm e (K.part_subset a true hm),
    h a p hp q hq x hx y hy e'.symm hm, h' a q hq o ho y hy z hz (e'.trans e) (e' ▸ hm),
    smul_mul_smul_comm]
  cases a <;> simp

include K in
/-- **At most two lifts.**  Of three lifts two are isomorphic. -/
theorem isCompatible_or (L L' L'' : SpinLift P R) :
    (L.IsCompatible L' R fun _ _ => 1) ∨ (L'.IsCompatible L'' R fun _ _ => 1) ∨
      L.IsCompatible L'' R fun _ _ => 1 := by
  obtain ⟨σ, rfl | rfl, hσ⟩ := K.exists_isMonodromy L L'
  · exact Or.inl (K.isCompatible_of_isMonodromy hσ)
  obtain ⟨τ, rfl | rfl, hτ⟩ := K.exists_isMonodromy L' L''
  · exact Or.inr (Or.inl (K.isCompatible_of_isMonodromy hτ))
  · exact Or.inr (Or.inr (K.isCompatible_of_isMonodromy (by simpa using hσ.trans K hτ)))

end SlitCover

end FurtherTheorems.DottedFoams

end
