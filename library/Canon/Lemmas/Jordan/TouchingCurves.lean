/-
Jordan curves inside a Jordan curve, each of which touches it in one point.
-/
import Canon.Lemmas.Jordan.CellFilling
import Canon.Lemmas.Jordan.CirclePartition
import Canon.Lemmas.Jordan.Tripods
import Canon.Lemmas.FurtherTheorems.CurveGraphDiameter.FourPunctures
import Mathlib.Topology.Separation.Connected

/-!
# Jordan curves that touch a Jordan curve

Let finitely many disjoint Jordan curves lie inside a Jordan curve `J`, except that each of them
touches `J` in one point.  A homeomorphism of `J` onto a second Jordan curve with such a family
extends to the closed Jordan domains and carries the first family onto the second, if the points of
contact correspond.

* `Jordan.IsTouchingFamily`: the families.
* `Jordan.exists_homeomorph_cell_of_touching`: the extension.
* `Jordan.exists_homeomorph_of_touching`: two families with the same points of contact.
-/

open Set Metric Topology

namespace Jordan

variable {ι : Type*} {J J₁ J₂ L : Set ℂ} {s : Finset ι} {K : ι → Set ℂ} {p : ι → ℂ} {i : ι}
  {m x : ℂ}

/-- The sets `K i`, for `i` in `s`, are disjoint Jordan curves which lie inside the curve `J` except
for one point `p i` of each. -/
structure IsTouchingFamily (J : Set ℂ) (s : Finset ι) (K : ι → Set ℂ) (p : ι → ℂ) : Prop where
  isJordanCurve : ∀ i ∈ s, IsJordanCurve (K i)
  mem : ∀ i ∈ s, p i ∈ K i
  mem_curve : ∀ i ∈ s, p i ∈ J
  subset : ∀ i ∈ s, K i ⊆ inside J ∪ {p i}
  disjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (K i) (K j)

/-- A Jordan curve has a point off a given finite set. -/
theorem IsJordanCurve.exists_notMem_finset (hJ : IsJordanCurve J) (F : Finset ℂ) :
    ∃ x ∈ J, x ∉ F := by
  have : Nontrivial Circle := ⟨1, -1, by norm_num [Circle.ext_iff]⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  obtain ⟨γ, -, hinj, rfl⟩ := hJ
  exact (infinite_range_of_injective hinj).exists_notMem_finset F

namespace IsTouchingFamily

section Basic

variable (h : IsTouchingFamily J s K p)
include h

theorem congr {q : ι → ℂ} (hq : ∀ i ∈ s, q i = p i) : IsTouchingFamily J s K q where
  isJordanCurve := h.isJordanCurve
  mem i hi := hq i hi ▸ h.mem i hi
  mem_curve i hi := hq i hi ▸ h.mem_curve i hi
  subset i hi := hq i hi ▸ h.subset i hi
  disjoint := h.disjoint

theorem subset_cell (hi : i ∈ s) : K i ⊆ cell J := fun z hz =>
  (h.subset i hi hz).imp id fun hz => by rw [mem_singleton_iff.1 hz]; exact h.mem_curve i hi

/-- The curves touch `J` in the points of contact only. -/
theorem inter_eq (hi : i ∈ s) : J ∩ K i = {p i} := by
  refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨h.mem_curve i hi, h.mem i hi⟩)
  exact fun z hz => (h.subset i hi hz.2).resolve_left fun hz' =>
    (disjoint_inside J).le_bot ⟨hz', hz.1⟩

variable (hJ : IsJordanCurve J)
include hJ

theorem inside_subset (hi : i ∈ s) : inside (K i) ⊆ inside J :=
  FurtherTheorems.CurveGraphDiameter.inside_subset_inside (h.isJordanCurve i hi) hJ (h.subset_cell hi)

/-- The closed cells touch the curve `J` in the points of contact only. -/
theorem inter_cell (hi : i ∈ s) : J ∩ cell (K i) = {p i} := by
  rw [cell, inter_union_distrib_left, h.inter_eq hi, union_eq_right]
  exact fun z hz => ((disjoint_inside J).le_bot ⟨h.inside_subset hJ hi hz.2, hz.1⟩).elim

/-- The closed cells are disjoint. -/
theorem disjoint_cell {j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    Disjoint (cell (K i)) (cell (K j)) := by
  have key : ∀ {i j}, i ∈ s → j ∈ s → i ≠ j → Disjoint (K i) (cell (K j)) := by
    intro i j hi hj hij
    have hp : p i ∈ outside (K j) := by
      refine (mem_inside_or_mem_outside fun hp => ?_).resolve_left fun hp => ?_
      · exact (h.disjoint i hi j hj hij).le_bot ⟨h.mem i hi, hp⟩
      · exact (disjoint_inside J).le_bot ⟨h.inside_subset hJ hj hp, h.mem_curve i hi⟩
    exact (disjoint_cell_outside (K j)).symm.mono_left (subset_outside_of_isPreconnected
      (h.isJordanCurve i hi).isPreconnected (h.disjoint i hi j hj hij) (h.mem i hi) hp)
  exact (h.isJordanCurve i hi).disjoint_cell (h.isJordanCurve j hj) (key hi hj hij)
    (key hj hi hij.symm)

/-- The curves do not separate the inside of `J`: off the closed cells it is connected. -/
theorem isPreconnected_diff : IsPreconnected (inside J \ ⋃ i ∈ s, cell (K i)) := by
  classical
  have hsub : ∀ t ⊆ s, ∀ a ∈ inside J \ ⋃ i ∈ s, cell (K i), ∀ b ∈ inside J \ ⋃ i ∈ s, cell (K i),
      b ∈ connectedComponentIn (J ∪ ⋃ i ∈ t, cell (K i))ᶜ a := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ a ha b hb
      simp only [Finset.notMem_empty, iUnion_false, iUnion_empty, union_empty]
      exact hJ.isConnected_inside.isPreconnected.subset_connectedComponentIn ha.1
        inside_subset_compl hb.1
    | insert j t hj ih =>
      intro ht a ha b hb
      have hjs : j ∈ s := ht (Finset.mem_insert_self j t)
      have hts : t ⊆ s := (Finset.subset_insert j t).trans ht
      rw [Finset.set_biUnion_insert, union_comm (cell (K j)), ← union_assoc]
      have hint : (J ∪ ⋃ i ∈ t, cell (K i)) ∩ cell (K j) = {p j} := by
        rw [union_inter_distrib_right, h.inter_cell hJ hjs, iUnion₂_inter, union_eq_left]
        refine iUnion₂_subset fun i hi => ?_
        rw [(h.disjoint_cell hJ (hts hi) hjs fun e => hj (e ▸ hi)).inter_eq]
        exact empty_subset _
      refine mem_connectedComponentIn_union (hJ.isCompact.union (t.isCompact_biUnion fun i hi =>
        (h.isJordanCurve i (hts hi)).isCompact_cell)) (h.isJordanCurve j hjs).isCompact_cell
        (hint ▸ isPreconnected_singleton) (ih hts a ha b hb) ?_
      have hout : ∀ z ∈ inside J \ ⋃ i ∈ s, cell (K i), z ∈ outside (K j) := fun z hz =>
        (mem_inside_or_mem_outside fun hz' => hz.2 (mem_biUnion hjs (Or.inr hz'))).resolve_left
          fun hz' => hz.2 (mem_biUnion hjs (Or.inl hz'))
      exact (isPreconnected_outside (h.isJordanCurve j hjs).isCompact).subset_connectedComponentIn
        (hout a ha) (disjoint_cell_outside (K j)).symm.subset_compl_right (hout b hb)
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  have ha' : a ∈ (J ∪ ⋃ i ∈ s, cell (K i))ᶜ := fun hc =>
    hc.elim (fun hc => (disjoint_inside J).le_bot ⟨ha.1, hc⟩) ha.2
  refine ⟨connectedComponentIn (J ∪ ⋃ i ∈ s, cell (K i))ᶜ a, fun z hz => ?_,
    mem_connectedComponentIn ha', hsub s subset_rfl a ha b hb, isPreconnected_connectedComponentIn⟩
  have hz' := connectedComponentIn_subset _ _ hz
  rw [compl_union] at hz'
  refine ⟨subset_inside_of_isPreconnected isPreconnected_connectedComponentIn ?_
    (mem_connectedComponentIn ha') ha.1 hz, hz'.2⟩
  exact disjoint_left.2 fun w hw hwJ => connectedComponentIn_subset _ _ hw (Or.inl hwJ)

/-- From a point of one of the curves an arc runs to a point of `J` between the curves. -/
theorem exists_isArc (hi : i ∈ s) (hm : m ∈ K i) (hmp : m ≠ p i) (hx : x ∈ J)
    (hxp : ∀ j ∈ s, x ≠ p j) :
    ∃ Λ, IsArc Λ m x ∧ Λ ⊆ (inside J \ ⋃ j ∈ s, cell (K j)) ∪ {m, x} := by
  classical
  have hmJ : m ∈ inside J := (h.subset i hi hm).resolve_right hmp
  have hC : ∀ t ⊆ s, IsClosed (⋃ j ∈ t, cell (K j)) := fun t ht =>
    isClosed_biUnion_finset fun j hj => (h.isJordanCurve j (ht hj)).isCompact_cell.isClosed
  have hne : m ≠ x := fun hmx => (disjoint_inside J).le_bot ⟨hmJ, hmx ▸ hx⟩
  refine exists_isArc_subset_union_pair (hJ.isOpen_inside.sdiff (hC s subset_rfl))
    (h.isPreconnected_diff hJ) hne (fun hmW => hmW.2 (mem_biUnion hi (Or.inr hm))) ?_ ?_
  · -- near `m` the outside of `K i` lies between the curves
    have hU : IsOpen (inside J \ ⋃ j ∈ s.erase i, cell (K j)) :=
      hJ.isOpen_inside.sdiff (hC _ (s.erase_subset i))
    have hmU : m ∈ inside J \ ⋃ j ∈ s.erase i, cell (K j) := ⟨hmJ, fun hmj => by
      obtain ⟨j, hj, hmj⟩ := mem_iUnion₂.1 hmj
      exact (h.disjoint_cell hJ hi (Finset.mem_of_mem_erase hj)
        (Finset.ne_of_mem_erase hj).symm).le_bot ⟨Or.inr hm, hmj⟩⟩
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU m hmU
    obtain ⟨γ, hγ, hinj, hγK⟩ := h.isJordanCurve i hi
    have hW : ∀ z ∈ outside (K i) ∩ ball m ε, z ∈ inside J \ ⋃ j ∈ s, cell (K j) := fun z hz => by
      refine ⟨(hεU hz.2).1, fun hzs => ?_⟩
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hzs
      by_cases hji : j = i
      · exact (disjoint_cell_outside (K i)).le_bot ⟨hji ▸ hzj, hz.1⟩
      · exact (hεU hz.2).2 (mem_biUnion (Finset.mem_erase.2 ⟨hji, hj⟩) hzj)
    obtain ⟨y, hy, A, hA, hAs⟩ := exists_isArc_outside_of_mem_range hγ hinj (hγK ▸ hm) hε
    rw [hγK] at hy hAs
    exact ⟨y, hW y ⟨hy, (hAs hA.left_mem).2⟩, A, hA, fun z hz => (hAs hz).1.imp
      (fun h' => hW z ⟨h', (hAs hz).2⟩) id⟩
  · -- near `x` the inside of `J` lies between the curves
    have hxU : x ∈ (⋃ j ∈ s, cell (K j))ᶜ := fun hxs => by
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hxs
      exact hxp j hj ((h.inter_cell hJ hj).subset ⟨hx, hxj⟩)
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 (hC s subset_rfl).isOpen_compl x hxU
    obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
    obtain ⟨y, hy, A, hA, hAs⟩ := exists_isArc_inside_of_mem_range hγ hinj hx hε
    exact ⟨y, ⟨hy, hεU (hAs hA.left_mem).2⟩, A, hA, fun z hz => (hAs hz).1.imp
      (fun h' => ⟨h', hεU (hAs hz).2⟩) id⟩

/-- An arc `Λ` from one of the curves to a point of `J` opens that curve: it is the union of two
arcs `P` and `Q`, where `P ∪ Λ` is a crosscut of `J` and `Q` is a crosscut of the second cell. -/
theorem exists_isCut {Λ : Set ℂ} (hi : i ∈ s) (h₁ : IsArc J₁ (p i) x) (h₂ : IsArc J₂ (p i) x)
    (hu : J₁ ∪ J₂ = J) (hint : J₁ ∩ J₂ = {p i, x}) (hm : m ∈ K i) (hmp : m ≠ p i)
    (hΛ : IsArc Λ m x) (hΛs : Λ ⊆ (inside J \ ⋃ j ∈ s, cell (K j)) ∪ {m, x}) :
    ∃ P Q, IsArc P (p i) m ∧ IsArc Q (p i) m ∧ P ∪ Q = K i ∧ P ∩ Λ = {m} ∧
      IsCut J J₁ J₂ (P ∪ Λ) (p i) x ∧ IsCut (J₂ ∪ (P ∪ Λ)) P (J₂ ∪ Λ) Q (p i) m := by
  have hx : x ∈ J := hu ▸ Or.inl h₁.right_mem
  have hmJ : m ∈ inside J := (h.subset i hi hm).resolve_right hmp
  have hxK : x ∉ K i := fun hxK => h₁.ne ((h.inter_eq hi).subset ⟨hx, hxK⟩).symm
  have hΛK : Λ ∩ K i = {m} := by
    refine subset_antisymm (fun z hz => ?_) (singleton_subset_iff.2 ⟨hΛ.left_mem, hm⟩)
    rcases hΛs hz.1 with hz' | rfl | rfl
    · exact (hz'.2 (mem_biUnion hi (Or.inr hz.2))).elim
    · rfl
    · exact (hxK hz.2).elim
  have hΛJ : Λ ⊆ inside J ∪ {x} := fun z hz => by
    rcases hΛs hz with hz' | rfl | rfl
    · exact Or.inl hz'.1
    · exact Or.inl hmJ
    · exact Or.inr rfl
  obtain ⟨A, B, hA, hB, hAB, hABi⟩ :=
    (h.isJordanCurve i hi).exists_arcs (h.mem i hi) hm hmp.symm
  -- each of the two arcs gives a cut of `J`
  have cut : ∀ {A : Set ℂ}, IsArc A (p i) m → A ⊆ K i →
      A ∩ Λ = {m} ∧ IsCut J J₁ J₂ (A ∪ Λ) (p i) x := fun {A} hA hAK => by
    have hAΛ : A ∩ Λ = {m} := subset_antisymm
      (fun z hz => hΛK.subset ⟨hz.2, hAK hz.1⟩) (singleton_subset_iff.2 ⟨hA.right_mem, hΛ.left_mem⟩)
    exact ⟨hAΛ, hJ, h₁, h₂, hu, hint, hA.union hΛ hAΛ, union_subset
      (fun z hz => (h.subset i hi (hAK hz)).imp id Or.inl) fun z hz => (hΛJ hz).imp id Or.inr⟩
  -- the other arc lies in one of the two cells
  have side : ∀ {A B : Set ℂ}, IsArc B (p i) m → B ⊆ K i → A ∩ B = {p i, m} →
      IsCut J J₁ J₂ (A ∪ Λ) (p i) x → B ⊆ inside (J₁ ∪ (A ∪ Λ)) ∪ {p i, m} ∨
        B ⊆ inside (J₂ ∪ (A ∪ Λ)) ∪ {p i, m} := fun {A B} hB hBK hAB hc => by
    have hsub : B \ {p i, m} ⊆ inside (J₁ ∪ (A ∪ Λ)) ∪ inside (J₂ ∪ (A ∪ Λ)) := fun z hz => by
      have hzJ := (h.subset i hi (hBK hz.1)).resolve_right fun hz' => hz.2 (Or.inl hz')
      rw [hc.inside_eq] at hzJ
      refine hzJ.resolve_right fun hz' => hz'.1.elim (fun hzA => hz.2 (hAB.subset ⟨hzA, hz.1⟩))
        fun hzΛ => hz.2 (Or.inr (hΛK.subset ⟨hzΛ, hBK hz.1⟩))
    exact (hB.isPreconnected_diff.subset_or_subset hc.isJordanCurve_left.isOpen_inside
      hc.isJordanCurve_right.isOpen_inside hc.disjoint_inside hsub).imp
        (fun hs => (sdiff_subset_iff.1 hs).trans (union_comm _ _).subset)
        fun hs => (sdiff_subset_iff.1 hs).trans (union_comm _ _).subset
  have second : ∀ {J₁ J₂ A B : Set ℂ}, IsArc A (p i) m → A ⊆ K i → IsArc B (p i) m →
      IsCut J J₁ J₂ (A ∪ Λ) (p i) x → B ⊆ inside (J₂ ∪ (A ∪ Λ)) ∪ {p i, m} →
      IsCut (J₂ ∪ (A ∪ Λ)) A (J₂ ∪ Λ) B (p i) m := fun {J₁ J₂ A B} hA hAK hB hc hBs => by
    have hJΛ : J₂ ∩ Λ = {x} := by
      refine subset_antisymm (fun z hz => (hΛJ hz.2).resolve_left fun hz' =>
        (disjoint_inside J).le_bot ⟨hz', hc.right_subset hz.1⟩) (singleton_subset_iff.2
          ⟨hc.right.right_mem, hΛ.right_mem⟩)
    refine ⟨hc.isJordanCurve_right, hA, hc.right.union hΛ.symm hJΛ, by ac_rfl, ?_, hB, hBs⟩
    rw [inter_union_distrib_left, (cut hA hAK).1]
    have : A ∩ J₂ = {p i} := subset_antisymm
      (fun z hz => (h.inter_eq hi).subset ⟨hc.right_subset hz.2, hAK hz.1⟩)
      (singleton_subset_iff.2 ⟨hA.left_mem, hc.right.left_mem⟩)
    rw [this]
    rfl
  have hAK : A ⊆ K i := hAB ▸ subset_union_left
  have hBK : B ⊆ K i := hAB ▸ subset_union_right
  rcases side hB hBK hABi (cut hA hAK).2 with hs | hs
  · have hc := second hA hAK hB (cut hA hAK).2.symm hs
    refine ⟨B, A, hB, hA, (union_comm B A).trans hAB, (cut hB hBK).1, (cut hB hBK).2,
      second hB hBK hA (cut hB hBK).2 ((side hA hAK ((inter_comm B A).trans hABi)
        (cut hB hBK).2).resolve_left fun hs' => ?_)⟩
    obtain ⟨z, hz⟩ := closure_nonempty_iff.1 ⟨_, hA.left_mem_closure_diff⟩
    have hz' := (hs' hz.1).resolve_right hz.2
    rw [union_comm B, ← union_assoc] at hz'
    exact (disjoint_inside _).le_bot ⟨hc.inside_right_subset hz', Or.inr (Or.inl hz.1)⟩
  · exact ⟨A, B, hA, hB, hAB, (cut hA hAK).1, (cut hA hAK).2, second hA hAK hB (cut hA hAK).2 hs⟩

end Basic

/-- The curves that touch one side of a cut lie in the cell on that side. -/
theorem of_isCut {a b : ℂ} {t : Finset ι} (h : IsTouchingFamily J s K p) (hc : IsCut J J₁ J₂ L a b)
    (hts : t ⊆ s) (hL : ∀ i ∈ t, Disjoint L (K i)) (hp : ∀ i ∈ t, p i ∉ J₂) :
    IsTouchingFamily (J₁ ∪ L) t K p where
  isJordanCurve i hi := h.isJordanCurve i (hts hi)
  mem i hi := h.mem i (hts hi)
  mem_curve i hi := by
    have := h.mem_curve i (hts hi)
    rw [← hc.union_eq] at this
    exact Or.inl (this.resolve_right (hp i hi))
  subset i hi := by
    have hi' := hts hi
    obtain ⟨y, hy, hyp⟩ := (h.isJordanCurve i hi').exists_notMem_finset {p i}
    rw [Finset.mem_singleton] at hyp
    have hyJ : y ∈ inside J := (h.subset i hi' hy).resolve_right hyp
    obtain ⟨A, B, hA, hB, hAB, -⟩ := (h.isJordanCurve i hi').exists_arcs hy (h.mem i hi') hyp
    have hAK : A ⊆ K i := hAB ▸ subset_union_left
    have hBK : B ⊆ K i := hAB ▸ subset_union_right
    rw [hc.inside_eq] at hyJ
    rcases hyJ with (hy₁ | hy₂) | hyL
    · have key : ∀ {A}, IsArc A y (p i) → A ⊆ K i → A ⊆ inside (J₁ ∪ L) ∪ {p i} := fun hA hAK =>
        (hc.leg_subset_of_mem hA (hAK.trans (h.subset i hi')) (h.mem_curve i hi')
          ((hL i hi).mono_right hAK) hy₁).1
      exact hAB ▸ union_subset (key hA hAK) (key hB hBK)
    · exact absurd (hc.symm.leg_subset_of_mem hA (hAK.trans (h.subset i hi')) (h.mem_curve i hi')
        ((hL i hi).mono_right hAK) hy₂).2 (hp i hi)
    · exact ((hL i hi).le_bot ⟨hyL.1, hy⟩).elim
  disjoint i hi j hj := h.disjoint i (hts hi) j (hts hj)

/-- An arc between the curves does not meet the other curves. -/
theorem disjoint_arc {Λ : Set ℂ} {j : ι} (h : IsTouchingFamily J s K p) (hi : i ∈ s) (hj : j ∈ s)
    (hij : j ≠ i) (hm : m ∈ K i) (hx : x ∈ J) (hxp : ∀ j ∈ s, x ≠ p j)
    (hΛs : Λ ⊆ (inside J \ ⋃ j ∈ s, cell (K j)) ∪ {m, x}) : Disjoint Λ (K j) :=
  disjoint_left.2 fun z hz hzj => by
    rcases hΛs hz with hz | rfl | rfl
    · exact hz.2 (mem_biUnion hj (Or.inr hzj))
    · exact (h.disjoint j hj i hi hij).le_bot ⟨hzj, hm⟩
    · exact hxp j hj ((h.inter_eq hj).subset ⟨hx, hzj⟩)

/-- The curves on the two sides of an arc that opens one of them. -/
theorem of_isCut_of_isCut {Λ P Q : Set ℂ} {t : Finset ι} (h : IsTouchingFamily J s K p)
    (hi : i ∈ s) (hm : m ∈ K i) (hx : x ∈ J) (hxp : ∀ j ∈ s, x ≠ p j)
    (hΛs : Λ ⊆ (inside J \ ⋃ j ∈ s, cell (K j)) ∪ {m, x}) (hPQ : P ∪ Q = K i)
    (hc : IsCut J J₁ J₂ (P ∪ Λ) (p i) x) (hc' : IsCut (J₂ ∪ (P ∪ Λ)) P (J₂ ∪ Λ) Q (p i) m)
    (ht : ∀ j ∈ t, j ∈ s ∧ j ≠ i) :
    ((∀ j ∈ t, p j ∉ J₂) → IsTouchingFamily (J₁ ∪ (P ∪ Λ)) t K p) ∧
      ((∀ j ∈ t, p j ∈ J₂) → IsTouchingFamily (J₂ ∪ Λ ∪ Q) t K p) := by
  have hPK : ∀ j ∈ t, Disjoint P (K j) := fun j hj =>
    (h.disjoint i hi j (ht j hj).1 (ht j hj).2.symm).mono_left (hPQ ▸ subset_union_left)
  have hQK : ∀ j ∈ t, Disjoint Q (K j) := fun j hj =>
    (h.disjoint i hi j (ht j hj).1 (ht j hj).2.symm).mono_left (hPQ ▸ subset_union_right)
  have hL : ∀ j ∈ t, Disjoint (P ∪ Λ) (K j) := fun j hj =>
    disjoint_union_left.2 ⟨hPK j hj, h.disjoint_arc hi (ht j hj).1 (ht j hj).2 hm hx hxp hΛs⟩
  refine ⟨fun hp => h.of_isCut hc (fun j hj => (ht j hj).1) hL hp, fun hp => ?_⟩
  have hp₁ : ∀ j ∈ t, p j ∉ J₁ := fun j hj hj₁ => by
    rcases hc.inter_eq.subset ⟨hj₁, hp j hj⟩ with he | he
    · exact (hPK j hj).le_bot ⟨he ▸ hc'.left.left_mem, h.mem j (ht j hj).1⟩
    · exact hxp j (ht j hj).1 he.symm
  exact (h.of_isCut hc.symm (fun j hj => (ht j hj).1) hL hp₁).of_isCut hc'.symm subset_rfl hQK
    fun j hj hjP => (hPK j hj).le_bot ⟨hjP, h.mem j (ht j hj).1⟩

end IsTouchingFamily

/-- **The Schoenflies theorem with curves that touch the boundary.**  A homeomorphism from the
Jordan curve `J` onto the Jordan curve `J'` extends to a homeomorphism between the closed Jordan
domains which carries a family of curves that touch `J` onto a family of curves that touch `J'` in
the corresponding points. -/
theorem exists_homeomorph_cell_of_touching (s : Finset ι) :
    ∀ {J J' : Set ℂ} {h₀ : ℂ → ℂ} (_ : IsJordanCurve J) (_ : IsJordanCurve J')
      (_ : ContinuousOn h₀ J) (_ : InjOn h₀ J) (_ : h₀ '' J = J') {K K' : ι → Set ℂ} {p : ι → ℂ}
      (_ : IsTouchingFamily J s K p) (_ : IsTouchingFamily J' s K' (h₀ ∘ p)),
      ∃ H : ℂ → ℂ, ContinuousOn H (cell J) ∧ InjOn H (cell J) ∧ H '' cell J = cell J' ∧
        EqOn H h₀ J ∧ ∀ i ∈ s, H '' K i = K' i := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
  intro J J' h₀ hJ hJ' hc hinj himg K K' p h h'
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · obtain ⟨H, hHc, hHi, hHm, hHe⟩ := exists_homeomorph_cell hJ hJ' hc hinj himg
    exact ⟨H, hHc, hHi, hHm, hHe, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  -- arcs from the curves `K i₀` and `K' i₀` to corresponding points open the two curves
  obtain ⟨x, hx, hxp⟩ := hJ.exists_notMem_finset (s.image p)
  replace hxp : ∀ j ∈ s, x ≠ p j := fun j hj he => hxp (he ▸ Finset.mem_image_of_mem p hj)
  have hx' : h₀ x ∈ J' := himg ▸ mem_image_of_mem h₀ hx
  have hxp' : ∀ j ∈ s, h₀ x ≠ (h₀ ∘ p) j := fun j hj he =>
    hxp j hj (hinj hx (h.mem_curve j hj) he)
  obtain ⟨m, hm, hmp⟩ := (h.isJordanCurve i₀ hi₀).exists_notMem_finset {p i₀}
  obtain ⟨m', hm', hmp'⟩ := (h'.isJordanCurve i₀ hi₀).exists_notMem_finset {h₀ (p i₀)}
  rw [Finset.mem_singleton] at hmp hmp'
  obtain ⟨Λ, hΛ, hΛs⟩ := h.exists_isArc hJ hi₀ hm hmp hx hxp
  obtain ⟨Λ', hΛ', hΛs'⟩ := h'.exists_isArc hJ' hi₀ hm' hmp' hx' hxp'
  obtain ⟨J₁, J₂, h₁, h₂, hu, hint⟩ := hJ.exists_arcs (h.mem_curve i₀ hi₀) hx (hxp i₀ hi₀).symm
  have hJ₁J : J₁ ⊆ J := hu ▸ subset_union_left
  have hJ₂J : J₂ ⊆ J := hu ▸ subset_union_right
  obtain ⟨P, Q, hP, hQ, hPQ, hPΛ, hcut, hcutQ⟩ :=
    h.exists_isCut hJ hi₀ h₁ h₂ hu hint hm hmp hΛ hΛs
  obtain ⟨P', Q', hP', hQ', hPQ', hPΛ', hcut', hcutQ'⟩ :=
    h'.exists_isCut hJ' hi₀ (h₁.image (hc.mono hJ₁J) (hinj.mono hJ₁J))
      (h₂.image (hc.mono hJ₂J) (hinj.mono hJ₂J)) (by rw [← image_union, hu, himg])
      (by rw [← hinj.image_inter hJ₁J hJ₂J, hint, image_pair]; rfl) hm' hmp' hΛ' hΛs'
  -- the maps of the arcs, and of the boundaries of the three cells
  obtain ⟨gP, hgPc, hgPi, hgPm, hgPp, hgPq⟩ := hP.exists_map hP'
  obtain ⟨gQ, hgQc, hgQi, hgQm, hgQp, hgQq⟩ := hQ.exists_map hQ'
  obtain ⟨gΛ, hgΛc, hgΛi, hgΛm, hgΛp, hgΛq⟩ := hΛ.exists_map hΛ'
  obtain ⟨g, hgc, hgi, hgP, hgΛ⟩ := exists_glue_of_isClosed hP.isClosed hΛ.isClosed hgPc hgΛc hgPi
    hgΛi (by rw [hPΛ]; rintro z rfl; rw [hgPq, hgΛp])
    (by rw [hgPm, hgΛm, hPΛ', hPΛ, image_singleton, hgPq])
  have hgm : g '' (P ∪ Λ) = P' ∪ Λ' := by
    rw [image_union, hgP.image_eq, hgΛ.image_eq, hgPm, hgΛm]
  have hgp : g (p i₀) = h₀ (p i₀) := (hgP hP.left_mem).trans hgPp
  have hgx : g x = h₀ x := (hgΛ hΛ.right_mem).trans hgΛq
  obtain ⟨k₁, hk₁c, hk₁i, hk₁m, hk₁, hk₁L⟩ := hcut.exists_glue_left hcut' (hc.mono hJ₁J)
    (hinj.mono hJ₁J) rfl rfl rfl hgc hgi hgm hgp hgx
  obtain ⟨k₂, hk₂c, hk₂i, hk₂m, hk₂, hk₂L⟩ := hcut.symm.exists_glue_left hcut'.symm
    (hc.mono hJ₂J) (hinj.mono hJ₂J) rfl rfl rfl hgc hgi hgm hgp hgx
  have hPs : P ⊆ J₂ ∪ (P ∪ Λ) := hcutQ.left_subset
  have hΛJ : J₂ ∪ Λ ⊆ J₂ ∪ (P ∪ Λ) := hcutQ.right_subset
  have hk₂P : EqOn k₂ g P := hk₂L.mono subset_union_left
  have hk₂Λ : EqOn k₂ g Λ := hk₂L.mono subset_union_right
  have hk₂p : k₂ (p i₀) = h₀ (p i₀) := hk₂ h₂.left_mem
  have hk₂m' : k₂ m = m' := (hk₂P hP.right_mem).trans ((hgP hP.right_mem).trans hgPq)
  obtain ⟨k₃, hk₃c, hk₃i, hk₃m, hk₃, hk₃Q⟩ := hcutQ.symm.exists_glue_left hcutQ'.symm
    (hk₂c.mono hΛJ) (hk₂i.mono hΛJ)
    (by rw [image_union, hk₂.image_eq, hk₂Λ.image_eq, hgΛ.image_eq, hgΛm]) hk₂p hk₂m' hgQc hgQi
    hgQm hgQp hgQq
  obtain ⟨k₄, hk₄c, hk₄i, hk₄m, hk₄, hk₄Q⟩ := hcutQ.exists_glue_left hcutQ' (hk₂c.mono hPs)
    (hk₂i.mono hPs) (by rw [hk₂P.image_eq, hgP.image_eq, hgPm]) hk₂p hk₂m' hgQc hgQi hgQm hgQp hgQq
  -- the three cells
  have ht : ∀ {P : ι → Prop} [DecidablePred P], ∀ j ∈ (s.erase i₀).filter P,
      (j ∈ s ∧ j ≠ i₀) ∧ P j := fun {P _} j hj => by
    simp only [Finset.mem_filter, Finset.mem_erase] at hj
    exact ⟨⟨hj.1.2, hj.1.1⟩, hj.2⟩
  have hss : ∀ (P : ι → Prop) [DecidablePred P], (s.erase i₀).filter P ⊂ s := fun P _ =>
    Finset.ssubset_of_subset_of_ssubset (Finset.filter_subset _ _) (Finset.erase_ssubset hi₀)
  have hiff : ∀ j ∈ s, (h₀ ∘ p) j ∈ h₀ '' J₂ ↔ p j ∈ J₂ := fun j hj =>
    hinj.mem_image_iff hJ₂J (h.mem_curve j hj)
  have hF₁ := (h.of_isCut_of_isCut hi₀ hm hx hxp hΛs hPQ hcut hcutQ
    (t := (s.erase i₀).filter fun j => p j ∉ J₂) fun j hj => (ht j hj).1).1 fun j hj => (ht j hj).2
  have hF₂ := (h.of_isCut_of_isCut hi₀ hm hx hxp hΛs hPQ hcut hcutQ
    (t := (s.erase i₀).filter fun j => p j ∈ J₂) fun j hj => (ht j hj).1).2 fun j hj => (ht j hj).2
  have hF₁' := (h'.of_isCut_of_isCut hi₀ hm' hx' hxp' hΛs' hPQ' hcut' hcutQ'
    (t := (s.erase i₀).filter fun j => p j ∉ J₂) fun j hj => (ht j hj).1).1 fun j hj =>
      fun hj' => (ht j hj).2 ((hiff j (ht j hj).1.1).1 hj')
  have hF₂' := (h'.of_isCut_of_isCut hi₀ hm' hx' hxp' hΛs' hPQ' hcut' hcutQ'
    (t := (s.erase i₀).filter fun j => p j ∈ J₂) fun j hj => (ht j hj).1).2 fun j hj =>
      (hiff j (ht j hj).1.1).2 (ht j hj).2
  obtain ⟨H₁, hH₁c, hH₁i, hH₁m, hH₁e, hH₁K⟩ := ih _ (hss _) hcut.isJordanCurve_left
    hcut'.isJordanCurve_left hk₁c hk₁i hk₁m hF₁ (hF₁'.congr fun j hj => hk₁ (by
      have := h.mem_curve j (ht j hj).1.1
      rw [← hu] at this
      exact this.resolve_right (ht j hj).2))
  obtain ⟨H₃, hH₃c, hH₃i, hH₃m, hH₃e, hH₃K⟩ := ih _ (hss _) hcutQ.isJordanCurve_right
    hcutQ'.isJordanCurve_right hk₃c hk₃i hk₃m hF₂ (hF₂'.congr fun j hj =>
      (hk₃ (Or.inl (ht j hj).2)).trans (hk₂ (ht j hj).2))
  obtain ⟨H₄, hH₄c, hH₄i, hH₄m, hH₄e⟩ := exists_homeomorph_cell hcutQ.isJordanCurve_left
    hcutQ'.isJordanCurve_left hk₄c hk₄i hk₄m
  -- glue along the two crosscuts
  have hQ₄ : EqOn H₄ gQ Q := fun z hz => (hH₄e (Or.inr hz)).trans (hk₄Q hz)
  have hQ₃ : EqOn H₃ gQ Q := fun z hz => (hH₃e (Or.inr hz)).trans (hk₃Q hz)
  obtain ⟨H₂, hH₂c, hH₂i, hH₂m, hE₄, hE₃⟩ := hcutQ.exists_glue hcutQ' hH₄c hH₄i hH₄m hH₃c hH₃i hH₃m
    (hQ₄.trans hQ₃.symm) (by rw [hQ₄.image_eq, hgQm])
  have hH₂P : EqOn H₂ g P := fun z hz => (hE₄ (Or.inr (Or.inl hz))).trans
    ((hH₄e (Or.inl hz)).trans ((hk₄ hz).trans (hk₂P hz)))
  have hH₂Λ : EqOn H₂ k₂ (J₂ ∪ Λ) := fun z hz => (hE₃ (Or.inr (Or.inl hz))).trans
    ((hH₃e (Or.inl hz)).trans (hk₃ hz))
  have hH₁L : EqOn H₁ g (P ∪ Λ) := fun z hz => (hH₁e (Or.inr hz)).trans (hk₁L hz)
  obtain ⟨H, hHc, hHi, hHm, hE₁, hE₂⟩ := hcut.exists_glue hcut' hH₁c hH₁i hH₁m hH₂c hH₂i hH₂m
    (hH₁L.trans (hH₂P.union fun z hz => (hH₂Λ (Or.inr hz)).trans (hk₂Λ hz)).symm)
    (by rw [hH₁L.image_eq, hgm])
  refine ⟨H, hHc, hHi, hHm, fun z hz => ?_, fun i hi => ?_⟩
  · rw [← hu] at hz
    rcases hz with hz | hz
    · exact (hE₁ (Or.inr (Or.inl hz))).trans ((hH₁e (Or.inl hz)).trans (hk₁ hz))
    · exact (hE₂ (Or.inr (Or.inl hz))).trans ((hH₂Λ (Or.inl hz)).trans (hk₂ hz))
  · by_cases hii : i = i₀
    · have : EqOn H k₄ (P ∪ Q) := fun z hz => (hE₂ (hcutQ.cell_left_subset (Or.inr hz))).trans
        ((hE₄ (Or.inr hz)).trans (hH₄e hz))
      rw [hii, ← hPQ, ← hPQ', this.image_eq, hk₄m]
    by_cases hpi : p i ∈ J₂
    · have hi' : i ∈ (s.erase i₀).filter fun j => p j ∈ J₂ :=
        Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hii, hi⟩, hpi⟩
      have hKi := hF₂.subset_cell hi'
      rw [((hE₂.mono (hKi.trans hcutQ.cell_right_subset)).trans (hE₃.mono hKi)).image_eq,
        hH₃K i hi']
    · have hi' : i ∈ (s.erase i₀).filter fun j => p j ∉ J₂ :=
        Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hii, hi⟩, hpi⟩
      rw [(hE₁.mono (hF₁.subset_cell hi')).image_eq, hH₁K i hi']

/-- Two families of curves that touch the Jordan curve `J` in the same points are carried onto each
other by a homeomorphism of the plane that does not move the points off the inside of `J`. -/
theorem exists_homeomorph_of_touching (hJ : IsJordanCurve J) {K' : ι → Set ℂ}
    (h : IsTouchingFamily J s K p) (h' : IsTouchingFamily J s K' p) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ inside J → g z = z) ∧ ∀ i ∈ s, g '' K i = K' i := by
  obtain ⟨H, hHc, hHi, hHm, hHe, hHK⟩ := exists_homeomorph_cell_of_touching s hJ hJ
    continuousOn_id (injOn_id J) (image_id J) h h'
  obtain ⟨g, hg, hgH⟩ := hJ.exists_homeomorph_of_eqOn hHc hHi hHm hHe
  exact ⟨g, hg, fun i hi => (hgH.mono (h.subset_cell hi)).image_eq.trans (hHK i hi)⟩

end Jordan
