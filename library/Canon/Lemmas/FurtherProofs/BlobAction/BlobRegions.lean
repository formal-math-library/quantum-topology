import Canon.Lemmas.StatementNotions.PLBlobs.Cuts
import Mathlib.Logic.Relation
import Mathlib.Order.Antichain

/-!
# Regions

A region of a manifold is a configuration of blobs without nesting, together with a field outside
these blobs.  A region lies in another one if each of its blobs lies in one of the other region, and
its field restricts to that of the other region.

## Main definitions

* `PLBlob.SystemOfFields.IsChange V x y`: the fields `x` and `y` agree outside the blobs of `V`.
* `PLBlob.Region S X`: the preorder of regions.
* `PLBlob.Region.IsInside v Q x`: the configuration `Q` and the field `x` lie inside the region `v`.
-/

namespace PLBlob

variable {n k : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)}

/-- The fields agree outside the blobs of the configuration `V`: one arises from the other by
replacing its restrictions to these blobs. -/
def SystemOfFields.IsChange (S : SystemOfFields n) (V : Finset (Blob X)) :
    S.Field X → S.Field X → Prop :=
  Relation.ReflTransGen fun x y => S.IsCut V x ∧ ∃ a ∈ V, ∃ e, y = S.replace a e x

namespace SystemOfFields.IsChange

variable {V W Q : Finset (Blob X)} {x y : S.Field X}

theorem bd_eq (h : S.IsChange V x y) : S.bd x = S.bd y := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨-, a, -, e, rfl⟩ := h
    rw [ih, bd_replace]

/-- Changes in the blobs of `V` respect larger configurations in which these blobs are minimal. -/
theorem isCut (h : S.IsChange V x y) (hV : ∀ a ∈ V, Minimal (· ∈ Q) a) (hx : S.IsCut Q x) :
    S.IsCut Q y := by
  induction h with
  | refl => exact hx
  | tail _ h ih =>
    obtain ⟨-, a, ha, e, rfl⟩ := h
    exact ih.replace (hV a ha) e

theorem symm (hV : IsAntichain (· ≤ ·) (V : Set (Blob X))) (h : S.IsChange V x y) :
    S.IsChange V y x := by
  have hmin : ∀ a ∈ V, Minimal (· ∈ V) a := fun a ha => ⟨ha, fun b hb hab => (hV.eq hb ha hab).ge⟩
  induction h with
  | refl => exact .refl
  | @tail y z _ h ih =>
    obtain ⟨hy, a, ha, e, rfl⟩ := h
    exact .head ⟨hy.replace (hmin a ha) e, a, ha, S.restrict a y, by
      rw [hy.replace_replace (hmin a ha) rfl, hy.replace_restrict_self (hmin a ha)]⟩ ih

/-- Fields that agree outside the blobs of `V` agree outside the blobs of a configuration that
contains them. -/
theorem mono (h : S.IsChange V x y) (hV : ∀ a ∈ V, Minimal (· ∈ Q) a) (hWQ : W ⊆ Q)
    (hVW : ∀ a ∈ V, ∃ d ∈ W, a ≤ d) (hx : S.IsCut Q x) : S.IsChange W x y := by
  induction h with
  | refl => exact .refl
  | @tail y z hy h ih =>
    obtain ⟨-, a, ha, e, rfl⟩ := h
    have hQ : S.IsCut Q y := isCut hy hV hx
    obtain ⟨d, hd, had⟩ := hVW a ha
    exact ih.tail ⟨hQ.mono hWQ, d, hd, _, (hQ.replace_restrict (hV a ha) (hWQ hd) had e).symm⟩

end SystemOfFields.IsChange

variable (S X) in
/-- A **region**: a configuration of blobs without nesting, and a field that splits along it; only
the field outside the blobs matters. -/
structure Region where
  /-- The blobs. -/
  blobs : Finset (Blob X)
  isAntichain : IsAntichain (· ≤ ·) (blobs : Set (Blob X))
  /-- A field with the given restriction to the outside. -/
  field : S.Field X
  isCut : S.IsCut blobs field

namespace Region

/-- Blobs of a region are minimal among those of the region and of a larger one. -/
theorem minimal_of_le {V W Q : Finset (Blob X)} (hV : IsAntichain (· ≤ ·) (V : Set (Blob X)))
    (hW : IsAntichain (· ≤ ·) (W : Set (Blob X))) (hVW : ∀ b ∈ V, ∃ d ∈ W, b ≤ d)
    (hVQ : V ⊆ Q) (hQ : ∀ b ∈ Q, b ∈ V ∨ b ∈ W) : ∀ a ∈ V, Minimal (· ∈ Q) a :=
  fun a ha => ⟨hVQ ha, fun b hb hba => (hQ b hb).elim (fun hb => (hV.eq hb ha hba).ge) fun hb => by
    obtain ⟨d, hd, had⟩ := hVW a ha
    exact had.trans (hW.eq hb hd (hba.trans had)).ge⟩

variable {u v w : Region S X} {Q : Finset (Blob X)} {x : S.Field X}

open scoped Classical in
variable (v Q x) in
/-- The configuration `Q` and the field `x` lie **inside** the region `v`: each blob of `Q` lies in
one of `v`, and `x` splits along all these blobs and restricts to the field outside `v`. -/
def IsInside : Prop :=
  (∀ b ∈ Q, ∃ d ∈ v.blobs, b ≤ d) ∧ S.IsCut (Q ∪ v.blobs) x ∧ S.IsChange v.blobs x v.field

instance : LE (Region S X) where
  le v w := w.IsInside v.blobs v.field

open scoped Classical in
theorem le_def : v ≤ w ↔ (∀ b ∈ v.blobs, ∃ d ∈ w.blobs, b ≤ d) ∧
    S.IsCut (v.blobs ∪ w.blobs) v.field ∧ S.IsChange w.blobs v.field w.field :=
  Iff.rfl

open scoped Classical in
/-- A field inside a region `v` splits along the blobs of a larger region, too. -/
theorem IsInside.isCut_union (h : v.IsInside Q x) (hvw : v ≤ w) :
    S.IsCut (v.blobs ∪ w.blobs ∪ Q) x := by
  have hV := minimal_of_le v.isAntichain w.isAntichain hvw.1 Finset.subset_union_left
    fun b hb => Finset.mem_union.1 hb
  -- the blobs of `Q` are added, one blob of `v` after the other
  have key : ∀ V' ⊆ v.blobs, S.IsCut (v.blobs ∪ w.blobs ∪
      Q.filter fun b => ∃ T ∈ V', b ≤ T) x := fun V' => by
    induction V' using Finset.induction_on with
    | empty => exact fun _ => ((h.2.2.symm v.isAntichain).isCut hV hvw.2.1).mono (by simp)
    | insert T V' hT ih =>
      intro hV'
      have hTV := hV' (Finset.mem_insert_self T V')
      refine (ih fun _ h => hV' (Finset.mem_insert_of_mem h)).union (a := T)
        (h.2.1.mono (P := insert T (Q.filter (· ≤ T))) fun b hb => ?_)
        (Finset.mem_union_left _ (Finset.mem_union_left _ hTV)) (Finset.mem_insert_self _ _) rfl
        (fun b hb => ?_) (fun b hb hbT => ?_) fun b hb => ?_
      · rcases Finset.mem_insert.1 hb with rfl | hb
        · exact Finset.mem_union_right _ hTV
        · exact Finset.mem_union_left _ (Finset.mem_filter.1 hb).1
      · rcases Finset.mem_insert.1 hb with rfl | hb
        exacts [le_rfl, (Finset.mem_filter.1 hb).2]
      · rcases Finset.mem_union.1 hb with hb | hb
        · exact absurd ((hV T hTV).2 hb hbT.le) hbT.not_ge
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hb).1, hbT.le⟩)
      · rcases Finset.mem_union.1 hb with hb | hb
        · exact .inl (Finset.mem_union_left _ hb)
        · obtain ⟨hbu, d, hd, hbd⟩ := Finset.mem_filter.1 hb
          rcases Finset.mem_insert.1 hd with rfl | hd
          · exact .inr (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hbu, hbd⟩))
          · exact .inl (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hbu, d, hd, hbd⟩))
  exact (key v.blobs subset_rfl).mono (Finset.union_subset_union_right fun b hb =>
    Finset.mem_filter.2 ⟨hb, h.1 b hb⟩)

/-- A field inside a region lies inside each larger region. -/
theorem IsInside.trans (h : v.IsInside Q x) (hvw : v ≤ w) : w.IsInside Q x := by
  classical
  have hV := minimal_of_le v.isAntichain w.isAntichain hvw.1 Finset.subset_union_left
    fun b hb => Finset.mem_union.1 hb
  refine ⟨fun b hb => ?_, (h.isCut_union hvw).mono fun b hb => ?_,
    (h.2.2.mono hV Finset.subset_union_right hvw.1
      ((h.2.2.symm v.isAntichain).isCut hV hvw.2.1)).trans hvw.2.2⟩
  · obtain ⟨d, hd, hbd⟩ := h.1 b hb
    obtain ⟨c, hc, hdc⟩ := hvw.1 d hd
    exact ⟨c, hc, hbd.trans hdc⟩
  · rcases Finset.mem_union.1 hb with hb | hb
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb)

namespace IsInside

variable {P : Finset (Blob X)} {a D : Blob X} (h : v.IsInside Q x)
include h

theorem bd_eq : S.bd x = S.bd v.field := h.2.2.bd_eq

theorem mono (hP : P ⊆ Q) : v.IsInside P x := by
  classical
  exact ⟨fun b hb => h.1 b (hP hb), h.2.1.mono (Finset.union_subset_union_left hP), h.2.2⟩

open scoped Classical in
/-- A ball of the region can be added. -/
theorem insert_ball (hD : D ∈ v.blobs) : v.IsInside (insert D Q) x := by
  refine ⟨fun b hb => (Finset.mem_insert.1 hb).elim (fun e => ⟨D, hD, e.le⟩) (h.1 b), ?_, h.2.2⟩
  rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right Q hD)]
  exact h.2.1

open scoped Classical in
theorem isCut_insert (hD : D ∈ v.blobs) : S.IsCut (insert D Q) x :=
  (h.insert_ball hD).2.1.mono Finset.subset_union_left

theorem not_le (hD : D ∈ v.blobs) (hDQ : D ∉ Q) : ∀ b ∈ Q, ¬D ≤ b := fun b hb hDb => by
  obtain ⟨D', hD', hb'⟩ := h.1 b hb
  exact hDQ ((hDb.antisymm ((v.isAntichain.eq hD hD' (hDb.trans hb')) ▸ hb')) ▸ hb)

open scoped Classical in
theorem minimal_union (ha : Minimal (· ∈ Q) a) : Minimal (· ∈ Q ∪ v.blobs) a :=
  ⟨Finset.mem_union_left v.blobs ha.1, fun b hb hba => (Finset.mem_union.1 hb).elim
    (fun hb => ha.2 hb hba) fun hb => by
      obtain ⟨D, hD, haD⟩ := h.1 a ha.1
      exact haD.trans (v.isAntichain.eq hb hD (hba.trans haD)).ge⟩

/-- The field can be changed inside the innermost blobs. -/
theorem replace (ha : Minimal (· ∈ Q) a) (e : S.Field a.ball) :
    v.IsInside Q (S.replace a e x) := by
  classical
  have ha' := h.minimal_union ha
  refine ⟨h.1, h.2.1.replace ha' e, ?_⟩
  obtain ⟨D, hD, haD⟩ := h.1 a ha.1
  have hD' := Finset.mem_union_right Q hD
  have hv := h.2.1.mono (Finset.subset_union_right : v.blobs ⊆ Q ∪ v.blobs)
  have hDv : Minimal (· ∈ v.blobs) D := ⟨hD, fun b hb hbD => (v.isAntichain.eq hb hD hbD).ge⟩
  refine h.2.2.head ⟨(h.2.1.replace ha' e).mono Finset.subset_union_right, D, hD, S.restrict D x,
    ?_⟩
  rw [← h.2.1.replace_restrict ha' hD' haD e, hv.replace_replace hDv rfl,
    hv.replace_restrict_self hDv]

end IsInside

/-- The regions, ordered by inclusion. -/
instance : Preorder (Region S X) where
  le_refl v := ⟨fun b hb => ⟨b, hb, le_rfl⟩, by
    classical exact (Finset.union_self v.blobs).symm ▸ v.isCut, .refl⟩
  le_trans _ _ _ h h' := IsInside.trans h h'

end Region

end PLBlob
