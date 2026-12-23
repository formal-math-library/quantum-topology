/-
The strips of the coupons at one side of a coupon.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.Ends
import Canon.Lemmas.FurtherNotions.KirbyValue.SplitBox

/-!
# The strips at the ends of the boxes

The ribbons of the boxes at one side of a coupon are split into two parallel ribbons over disjoint
strips.

## Main results

* `FurtherNotions.KirbyCable.IsSide.exists_isJoined`: the strips in their order.
-/

open CategoryTheory Set RibbonGraphB FurtherNotions.KirbyPlug FurtherNotions.KirbyValue

noncomputable section

namespace FurtherNotions.KirbyCable

/-- Finitely many disjoint intervals are listed in their order. -/
theorem exists_list_intervals {ι : Type*} [Finite ι] {x : ι → ℝ × ℝ} (hx : ∀ i, (x i).1 < (x i).2)
    (h : Pairwise fun i j => Disjoint (Icc (x i).1 (x i).2) (Icc (x j).1 (x j).2)) :
    ∃ L : List (ℝ × ℝ), (L.Pairwise fun x y => x.2 < y.1) ∧ ∀ z, z ∈ L ↔ ∃ i, z = x i := by
  classical
  have := Fintype.ofFinite ι
  have hinj : Function.Injective fun i => (x i).1 := fun i j hij => by
    by_contra hne
    exact disjoint_left.1 (h hne) ⟨le_rfl, (hx i).le⟩
      ⟨hij.ge, (show (x i).1 = _ from hij) ▸ (hx j).le⟩
  let F : Finset ℝ := Finset.univ.image fun i => (x i).1
  let g : ℝ → ℝ × ℝ := Function.extend (fun i => (x i).1) x 0
  have hg : ∀ i, g (x i).1 = x i := hinj.extend_apply x 0
  have hF : ∀ a, a ∈ F ↔ ∃ i, (x i).1 = a := by simp [F]
  refine ⟨F.sort.map g, List.pairwise_map.2 (F.sortedLT_sort.pairwise.imp_of_mem ?_), fun z => ?_⟩
  · intro a b ha hb hab
    obtain ⟨i, rfl⟩ := (hF _).1 ((Finset.mem_sort _).1 ha)
    obtain ⟨j, rfl⟩ := (hF _).1 ((Finset.mem_sort _).1 hb)
    rw [hg, hg]
    by_contra hn
    refine disjoint_left.1 (h fun e => ?_) ⟨hab.le, not_lt.1 hn⟩ ⟨le_rfl, (hx j).le⟩
    subst e
    exact hab.false
  · simp only [List.mem_map, Finset.mem_sort, hF]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, hg i⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, hg i⟩

/-- The two boundaries of a row of joined ribbons may be exchanged. -/
theorem IsJoined.symm {V : Type*} [Category* V] [MonoidalCategory V] [RightRigidCategory V]
    {P Q : Boundary V} {L : List (ℝ × ℝ)} (h : IsJoined P Q L) : IsJoined Q P L :=
  ⟨h.1, h.2.1, fun a ha => (h.2.2.1 a ha).symm, fun top a ha => h.2.2.2.1 (!top) a (by
    cases top <;> exact ha), fun x hx => (h.2.2.2.2 x hx).symm⟩

attribute [local instance] KirbyValue.rightRigidCategory

/-- **The strips at one side of a coupon**, in their order. -/
theorem IsSide.exists_isJoined {N : ℕ} {ι : Type*} [Finite ι] {up : Bool} {e : ι → Bool}
    {y η : ι → ℝ} {P Q : Boundary (KirbyFeet N)} (h : IsSide up e y η P Q) :
    ∃ L : List (ℝ × ℝ), IsJoined P Q L ∧
      ∀ x, x ∈ L ↔ ∃ i, x = endStrip (xor (e i) up) (y i) (η i) := by
  obtain ⟨R, hR, hP, hQ⟩ := h.exists_rest
  have h1 : ∀ (d : Bool) {y η : ℝ}, 0 < η → (endStrip d y η).1 < (endStrip d y η).2 ∧
      Icc (endStrip d y η).1 (endStrip d y η).2 ⊆ endRange d y η := by
    intro d y η hη
    cases d <;> simp only [endStrip, endRange, if_true, if_false, Bool.false_eq_true] <;>
      exact ⟨by linarith, Icc_subset_Icc (by linarith) (by linarith)⟩
  have h2 := fun i => h1 (xor (e i) up) (y := y i) (h.width_pos i)
  have h3 := fun i => mem_endStrip (d := xor (e i) up) (y := y i) (h.width_pos i)
  have h4 : ∀ top : Bool, ∀ a ∈ (if top then Q else P).pts, a ∈ R ∨
      ∃ i, a.1.2 ∈ Ioo (endStrip (xor (e i) up) (y i) (η i)).1
        (endStrip (xor (e i) up) (y i) (η i)).2 := by
    rintro (_ | _) a ha
    · refine (hP.le ha).imp_right fun ha => ?_
      obtain ⟨i, rfl⟩ := mem_iUnion.1 ha
      exact ⟨i, (h3 i).1⟩
    · refine (hQ.le ha).imp_right fun ha => ?_
      obtain ⟨i, rfl | rfl⟩ := mem_iUnion.1 ha
      exacts [⟨i, (h3 i).1⟩, ⟨i, (h3 i).2⟩]
  obtain ⟨L, hL, hL'⟩ := exists_list_intervals
    (x := fun i => endStrip (xor (e i) up) (y i) (η i)) (fun i => (h2 i).1)
    fun i j hij => (h.disjoint hij).mono (h2 i).2 (h2 j).2
  refine ⟨L, ⟨hL, fun x hx => ?_, fun a ha => ⟨fun h5 => ?_, fun h5 => ?_⟩,
    fun top a ha x hx => ?_, fun x hx => ?_⟩, hL'⟩
  · obtain ⟨i, rfl⟩ := (hL' x).1 hx
    exact ⟨(h.range_subset i ((h2 i).2 ⟨le_rfl, (h2 i).1.le⟩)).1, (h2 i).1,
      (h.range_subset i ((h2 i).2 ⟨(h2 i).1.le, le_rfl⟩)).2⟩
  · obtain h6 | ⟨i, h6⟩ := h4 false a h5
    exacts [hQ.ge (Or.inl h6), absurd ⟨_, (hL' _).2 ⟨i, rfl⟩, h6⟩ ha]
  · obtain h6 | ⟨i, h6⟩ := h4 true a h5
    exacts [hP.ge (Or.inl h6), absurd ⟨_, (hL' _).2 ⟨i, rfl⟩, h6⟩ ha]
  · obtain ⟨i, rfl⟩ := (hL' x).1 hx
    have key : ∀ z ∈ Icc (endStrip (xor (e i) up) (y i) (η i)).1
        (endStrip (xor (e i) up) (y i) (η i)).2, a.1.2 = z →
          z ∈ Ioo (endStrip (xor (e i) up) (y i) (η i)).1
            (endStrip (xor (e i) up) (y i) (η i)).2 := by
      rintro z hz rfl
      obtain h6 | ⟨j, h6⟩ := h4 top a ha
      · exact absurd ((h2 i).2 hz) (hR a h6 i)
      · obtain rfl : i = j := by
          by_contra hne
          exact disjoint_left.1 (h.disjoint hne) ((h2 i).2 hz) ((h2 j).2 (Ioo_subset_Icc_self h6))
        exact h6
    exact ⟨fun h6 => (key _ ⟨le_rfl, (h2 i).1.le⟩ h6).1.false,
      fun h6 => (key _ ⟨(h2 i).1.le, le_rfl⟩ h6).2.false⟩
  · obtain ⟨i, rfl⟩ := (hL' x).1 hx
    exact (h.evalObj_eq i).1.trans (h.evalObj_eq i).2.symm

end FurtherNotions.KirbyCable

end
