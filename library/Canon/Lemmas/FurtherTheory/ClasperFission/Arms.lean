/-
The leaves that fission makes of the edges of a graph clasper.
-/
import Canon.Lemmas.Clasper.DiskLeafRetract
import Canon.Lemmas.Clasper.LeafPartner
import Canon.Lemmas.Clasper.TreeCount
import Canon.Lemmas.FurtherTheory.ClasperFission.LeafPlace
import Canon.Lemmas.FurtherTheory.ClasperFission.YFamily

/-!
# The leaves after fission

At each slot of a node of a graph clasper hangs a leaf after fission: the old one if the edge at the
slot leads to a leaf or disk-leaf, and a new one in the band of the edge if it leads to a node.  A
half twist of an edge between two nodes stays at its second end.

## Main definitions and results

* `FurtherTheory.ClasperFission.slotTwist`: the half twists of the leaves.
* `FurtherTheory.ClasperFission.slotBox`: the boxes of the bands, turned over at half twists.
* `FurtherTheory.ClasperFission.fissionArm`: the chart of the leaf.
* `FurtherTheory.ClasperFission.isYSurface_fissionArm`: the leaves and nodes form Y-graphs.
-/

open Set Filter Topology Clasper FurtherTheory.ClasperFusion
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ClasperFission

variable {M : Type*} {nl nd nn ne : ℕ}

/-- The place at the other end of the edge at a slot of a node. -/
def partner (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (x : Fin nn × Fin 3) :
    Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 :=
  ends.symm ((ends (.inr (.inr x))).1, !(ends (.inr (.inr x))).2)

/-- Whether the leaf at a slot of a node has a half twist in its edge after fission: an old leaf or
disk-leaf keeps that of its edge, and the one of an edge between nodes stays at the second end. -/
def slotTwist (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (twist : Fin ne → Bool)
    (x : Fin nn × Fin 3) : Bool :=
  Sum.elim (fun _ => true) (Sum.elim (fun _ => true) fun _ => (ends (.inr (.inr x))).2)
    (partner ends x) && twist (ends (.inr (.inr x))).1

/-- The box of the band at a slot of a node, turned over at a half twist. -/
def slotBox (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (twist : Fin ne → Bool)
    (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (x : Fin nn × Fin 3) : ℝ × ℂ → M :=
  χ (.inr (.inr x.1)) ∘ slotRot x.2 ∘ turn (slotTwist ends twist x)

/-- The chart of the leaf at a slot of a node after fission. -/
def fissionArm (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (twist : Fin ne → Bool)
    (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (x : Fin nn × Fin 3) : ℝ × ℂ → M :=
  Sum.elim (fun l => χ (.inl l)) (Sum.elim (fun d => χ (.inr (.inl d)))
    fun _ => slotBox ends twist χ x ∘ leafChart (ends (.inr (.inr x))).2) (partner ends x)

variable {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

theorem partner_eq {x : Fin nn × Fin 3} {y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3}
    (hne : y ≠ .inr (.inr x)) (h : (ends y).1 = (ends (.inr (.inr x))).1) : partner ends x = y := by
  rw [partner, Equiv.symm_apply_eq]
  refine Prod.ext h.symm ?_
  have h2 : (ends y).2 ≠ (ends (.inr (.inr x))).2 := fun h2 => hne (ends.injective (Prod.ext h h2))
  revert h2
  cases (ends y).2 <;> cases (ends (.inr (.inr x))).2 <;> simp

theorem ends_partner (x : Fin nn × Fin 3) :
    (ends (partner ends x)).1 = (ends (.inr (.inr x))).1 := by
  rw [partner, Equiv.apply_symm_apply]

theorem partner_ne (x : Fin nn × Fin 3) : partner ends x ≠ .inr (.inr x) := fun e => by
  have h := congrArg (fun z => (ends z).2) e
  simp [partner] at h

theorem partner_injective : Function.Injective (partner ends) := fun x y e => by
  have h := Prod.ext_iff.1 (ends.symm.injective e)
  exact Sum.inr_injective (Sum.inr_injective (ends.injective (Prod.ext h.1 (Bool.not_inj h.2))))

theorem partner_symm {x y : Fin nn × Fin 3} (h : partner ends x = .inr (.inr y)) :
    partner ends y = .inr (.inr x) :=
  partner_eq (fun e => partner_ne (ends := ends) x (h.trans e.symm)) (by rw [← h, ends_partner])

theorem ends_of_partner {x y : Fin nn × Fin 3} (h : partner ends x = .inr (.inr y)) :
    ends (.inr (.inr y)) = ((ends (.inr (.inr x))).1, !(ends (.inr (.inr x))).2) := by
  rw [← h, partner, Equiv.apply_symm_apply]

theorem slotTwist_of_leaf {x : Fin nn × Fin 3} {l : Fin nl} (h : partner ends x = .inl l) :
    slotTwist ends twist x = twist (ends (.inr (.inr x))).1 := by
  rw [slotTwist, h]
  rfl

theorem slotTwist_of_partner {x y : Fin nn × Fin 3} (h : partner ends x = .inr (.inr y)) :
    slotTwist ends twist x = ((ends (.inr (.inr x))).2 && twist (ends (.inr (.inr x))).1) := by
  rw [slotTwist, h]
  rfl

theorem turn_stdFlip_false (b : Bool) (p : ℝ × ℂ) : turn b (stdFlip false p) = stdFlip b p :=
  (turn_stdFlip false b false p).trans (by cases b <;> rfl)

/-- The box at one end of an edge between nodes is turned over exactly if it has a half twist. -/
theorem turn_slotTwist {x y : Fin nn × Fin 3} (h : partner ends x = .inr (.inr y)) (q : ℝ × ℂ) :
    stdFlip (twist (ends (.inr (.inr x))).1) (turn (slotTwist ends twist x) q) =
      turn (slotTwist ends twist y) (stdFlip false q) := by
  rw [turn_stdFlip (slotTwist ends twist x) (slotTwist ends twist y), slotTwist_of_partner h,
    slotTwist_of_partner (partner_symm h), ends_of_partner h]
  cases (ends (.inr (.inr x))).2 <;> cases twist (ends (.inr (.inr x))).1 <;> rfl

theorem fissionArm_of_leaf {x : Fin nn × Fin 3} {l : Fin nl} (h : partner ends x = .inl l) :
    fissionArm ends twist χ x = χ (.inl l) := by
  rw [fissionArm, h]
  rfl

theorem fissionArm_of_partner {x y : Fin nn × Fin 3} (h : partner ends x = .inr (.inr y)) :
    fissionArm ends twist χ x = slotBox ends twist χ x ∘ leafChart (ends (.inr (.inr x))).2 := by
  rw [fissionArm, h]
  rfl

/-- The two kinds of leaves after fission. -/
theorem partner_cases [IsEmpty (Fin nd)] (x : Fin nn × Fin 3) :
    (∃ l, partner ends x = .inl l) ∨ ∃ y, partner ends x = .inr (.inr y) := by
  rcases partner ends x with l | d | y
  exacts [.inl ⟨l, rfl⟩, isEmptyElim d, .inr ⟨y, rfl⟩]

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}

section

variable (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {x : Fin nn × Fin 3} {q : ℝ × ℂ}
include h

/-- The box at a slot is an oriented chart. -/
theorem posAt_slotBox (hq : q ∈ stdOverlap) : PosAt o (slotBox ends twist χ x) q := by
  have hq' := slotRot_mem_nodeDomain (turn_mem_stdOverlap (slotTwist ends twist x) hq) x.2
  exact ((posAt_of_mem isOpen_nodeDomain (h.1 (.inr (.inr x.1)))
    (fun q hq => (h.2.1 (.inr (.inr x.1)) q hq).2) hq').comp (smoothPosAt_slotRot x.2 _)).comp
      (TreeSurgery.smoothPosAt_turn _ q)

variable (hq : q ∈ stdOverlap)
include hq

/-- The box of the band at a slot meets another chart only in the band, seen from the other end. -/
theorem eq_or_of_slotBox_eq {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {p : ℝ × ℂ} (hp : p ∈ chartDomain c)
    (e : slotBox ends twist χ x q = χ c p) :
    (c = .inr (.inr x.1) ∧ p = slotRot x.2 (turn (slotTwist ends twist x) q)) ∨
      c = endConstituent (partner ends x) ∧ p = slotRot (endSlot (partner ends x))
        (stdFlip (twist (ends (.inr (.inr x))).1) (turn (slotTwist ends twist x) q)) := by
  have hq' := turn_mem_stdOverlap (slotTwist ends twist x) hq
  rcases (h.2.2.2.2.2.2.1 _ _ _ _ (slotRot_mem_nodeDomain hq' x.2) hp).1 e with
    ⟨hc, hpp⟩ | ⟨x', y, hne, hedge, hcx, hcy, r, hr, e1, e2⟩
  · exact .inl ⟨hc.symm, hpp.symm⟩
  · have hk : x.2 = endSlot x' := slot_eq_of_slotRot_eq hq' hr e1
    obtain rfl : x' = .inr (.inr x) := eq_of_endConstituent_eq_of_endSlot_eq hcx hk.symm
    have e3 : turn _ q = r := slotRot_injective _ e1
    rw [partner_eq hne.symm hedge.symm, e3]
    exact .inr ⟨hcy.symm, e2⟩

/-- The boxes at two slots meet only at the ends of an edge. -/
theorem eq_or_of_slotBox_eq_slotBox {y : Fin nn × Fin 3} {p : ℝ × ℂ} (hp : p ∈ stdOverlap)
    (e : slotBox ends twist χ x q = slotBox ends twist χ y p) :
    (y = x ∧ p = q) ∨ partner ends x = .inr (.inr y) ∧ p = stdFlip false q := by
  have hq' := turn_mem_stdOverlap (slotTwist ends twist x) hq
  have hp' := turn_mem_stdOverlap (slotTwist ends twist y) hp
  rcases eq_or_of_slotBox_eq h hq (c := .inr (.inr y.1)) (slotRot_mem_nodeDomain hp' y.2) e with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain rfl : y = x := Prod.ext (Sum.inr_injective (Sum.inr_injective h1))
      (slot_eq_of_slotRot_eq hp' hq' h2)
    exact .inl ⟨rfl, turn_injective _ (slotRot_injective _ h2)⟩
  · have h3 := slot_eq_of_slotRot_eq hp' (stdOverlap_stdFlip_mem _ hq') h2
    have h4 : .inr (.inr y) = partner ends x := eq_of_endConstituent_eq_of_endSlot_eq h1 h3
    rw [← h3, turn_slotTwist h4.symm] at h2
    exact .inr ⟨h4.symm, turn_injective _ (slotRot_injective _ h2)⟩

/-- The box at a slot meets a leaf only if its edge leads there. -/
theorem partner_eq_of_slotBox_eq {l : Fin nl} {p : ℝ × ℂ} (hp : p ∈ leafDomain)
    (e : slotBox ends twist χ x q = χ (.inl l) p) : partner ends x = .inl l := by
  rcases eq_or_of_slotBox_eq h hq (c := .inl l) hp e with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact absurd h1 Sum.inl_ne_inr
  · exact endConstituent_eq_inl_iff.1 h1.symm

/-- The box at a slot meets the discs of the nodes at its ends. -/
theorem eq_or_of_slotBox_eq_node {v : Fin nn} {p : ℝ × ℂ} (hp : p ∈ stdDisc)
    (e : slotBox ends twist χ x q = χ (.inr (.inr v)) p) :
    (v = x.1 ∧ p = slotRot x.2 (turn (slotTwist ends twist x) q) ∧ q.2.re ≤ 2) ∨
      16 / 5 ≤ q.2.re := by
  rcases eq_or_of_slotBox_eq h hq (c := .inr (.inr v)) (stdDisc_subset_nodeDomain hp) e with
    ⟨h1, h2⟩ | ⟨-, h2⟩ <;> have h3 := re_le_two_of_slotRot_mem_stdDisc (h2 ▸ hp)
  · rw [turn_re] at h3
    exact .inl ⟨Sum.inr_injective (Sum.inr_injective h1), h2, h3⟩
  · rw [← turn_stdFlip_false, turn_re, stdFlip_re, turn_re] at h3
    exact .inr (by linarith)

/-- The box of an edge between nodes, seen from its two ends. -/
theorem slotBox_eq {y : Fin nn × Fin 3} (hy : partner ends x = .inr (.inr y)) :
    slotBox ends twist χ x q = slotBox ends twist χ y (stdFlip false q) := by
  have hq' := turn_mem_stdOverlap (slotTwist ends twist x) hq
  refine (h.2.2.2.2.2.2.1 _ _ _ _ (slotRot_mem_nodeDomain hq' x.2) (slotRot_mem_nodeDomain
    (turn_mem_stdOverlap _ (stdOverlap_stdFlip_mem false hq)) y.2)).2 (.inr ⟨.inr (.inr x),
      .inr (.inr y), fun e => partner_ne (ends := ends) x (hy.trans e.symm), ?_, rfl, rfl, _, hq',
      rfl, ?_⟩)
  · rw [← hy, ends_partner]
  · rw [turn_slotTwist hy]
    rfl

/-- The box of an edge to a leaf, seen from there. -/
theorem slotBox_eq_leaf {l : Fin nl} (hl : partner ends x = .inl l) :
    slotBox ends twist χ x q = χ (.inl l) (stdFlip false q) := by
  have hq' := turn_mem_stdOverlap (slotTwist ends twist x) hq
  refine (h.2.2.2.2.2.2.1 _ (.inl l) _ _ (slotRot_mem_nodeDomain hq' x.2)
    (stdOverlap_subset_leafDomain (stdOverlap_stdFlip_mem false hq))).2
      (.inr ⟨.inr (.inr x), .inl l, Sum.inr_ne_inl, ?_, rfl, rfl, _, hq', rfl, ?_⟩)
  · rw [← hl, ends_partner]
  · rw [slotTwist_of_leaf hl, stdFlip_turn]
    exact (slotRot_zero _).symm

end

variable (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
include h

/-- The chart of a leaf meets only the node at the other end of its edge. -/
theorem eq_or_of_leaf_eq {x : Fin nn × Fin 3} {l : Fin nl} (hx : partner ends x = .inl l)
    {p : ℝ × ℂ} (hp : p ∈ leafDomain) {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {q : ℝ × ℂ}
    (hq : q ∈ chartDomain c) (e : χ (.inl l) p = χ c q) : (c = .inl l ∧ q = p) ∨
      c = .inr (.inr x.1) ∧ q = slotRot x.2 (stdFlip (slotTwist ends twist x) p) := by
  have he := ends_partner (ends := ends) x
  rw [hx] at he
  rcases (h.2.2.2.2.2.2.1 _ _ _ _ hp hq).1 e with
    ⟨hc, hpp⟩ | ⟨x', y, hne, hedge, hcx, hcy, r, -, e1, e2⟩
  · exact .inl ⟨hc.symm, hpp.symm⟩
  · obtain rfl := endConstituent_eq_inl_iff.1 hcx
    obtain rfl : p = r := e1.trans (slotRot_zero r)
    obtain rfl := (eq_or_eq_of_ends_fst_eq (ends := ends) (Sum.inl_ne_inr (a := l) (b := .inr x))
      he.symm hedge.symm).resolve_left hne.symm
    rw [slotTwist_of_leaf hx, ← hedge]
    exact .inr ⟨hcy.symm, e2⟩

/-- **The leaves and nodes after fission are those of disjoint Y-graphs.** -/
theorem isYSurface_fissionArm [IsEmpty (Fin nd)] :
    IsYSurface o (slotTwist ends twist) (fissionArm ends twist χ) fun v => χ (.inr (.inr v)) := by
  have hK : stdAnnulus ∪ stdBand ⊆ leafDomain := union_subset stdAnnulus_subset_leafDomain
    (stdBand_subset_stdOverlap.trans stdOverlap_subset_leafDomain)
  have hov : ∀ b, ∀ p ∈ stdAnnulus ∪ stdBand, leafChart b p ∈ stdOverlap := fun b p hp =>
    (leafPlace_subset (leafChart_mem_leafPlace b hp)).1
  refine ⟨fun x p hp => ?_, fun v p hp => posAt_of_mem isOpen_nodeDomain (h.1 (.inr (.inr v)))
    (fun q hq => (h.2.1 (.inr (.inr v)) q hq).2) hp, fun x p hp hre => ?_,
    fun x y p hp q hq e => ?_, fun v w p hp q hq e => ?_, fun x v p hp q hq e => ?_⟩
  · rcases partner_cases (ends := ends) x with ⟨l, hx⟩ | ⟨y, hx⟩
    · rw [fissionArm_of_leaf hx]
      filter_upwards [isOpen_leafDomain.mem_nhds (hK hp)] with q hq
      exact posAt_of_mem isOpen_leafDomain (h.1 (.inl l)) (fun q hq => (h.2.1 (.inl l) q hq).2) hq
    · rw [fissionArm_of_partner hx]
      have hc := (smoothPosAt_leafChart (ends (.inr (.inr x))).2 p).continuousAt
      filter_upwards [hc.eventually (isOpen_stdOverlap.mem_nhds (hov _ p hp))] with q hq
      exact (posAt_slotBox h hq).comp (smoothPosAt_leafChart _ q)
  · have e : fissionArm ends twist χ x p = slotBox ends twist χ x (stdFlip false p) := by
      rcases partner_cases (ends := ends) x with ⟨l, hx⟩ | ⟨y, hx⟩
      · rw [fissionArm_of_leaf hx, slotBox_eq_leaf h (stdOverlap_stdFlip_mem false hp) hx,
          stdFlip_stdFlip]
      · rw [fissionArm_of_partner hx, Function.comp_apply, leafChart_of_ge _ hre]
    exact e.trans (congrArg (fun q => χ (.inr (.inr x.1)) (slotRot x.2 q)) (turn_stdFlip_false _ p))
  · -- the leaves are disjoint and embedded
    have hmix : ∀ {x y l z}, partner ends x = .inl l → partner ends y = .inr (.inr z) →
        ∀ p ∈ stdAnnulus ∪ stdBand, ∀ q ∈ stdAnnulus ∪ stdBand,
          fissionArm ends twist χ x p ≠ fissionArm ends twist χ y q := fun hx hy p hp q hq e => by
      rw [fissionArm_of_leaf hx, fissionArm_of_partner hy] at e
      exact Sum.inr_ne_inl (hy.symm.trans (partner_eq_of_slotBox_eq h (hov _ q hq) (hK hp) e.symm))
    rcases partner_cases (ends := ends) x with ⟨l, hx⟩ | ⟨z, hx⟩ <;>
      rcases partner_cases (ends := ends) y with ⟨l', hy⟩ | ⟨w, hy⟩
    · rw [fissionArm_of_leaf hx, fissionArm_of_leaf hy] at e
      rcases eq_or_of_leaf_eq h hx (hK hp) (c := .inl l') (hK hq) e with ⟨h3, h4⟩ | ⟨h3, -⟩
      · rw [Sum.inl_injective h3] at hy
        exact ⟨partner_injective (hx.trans hy.symm), h4.symm⟩
      · exact absurd h3 Sum.inl_ne_inr
    · exact absurd e (hmix hx hy p hp q hq)
    · exact absurd e.symm (hmix hy hx q hq p hp)
    · rw [fissionArm_of_partner hx, fissionArm_of_partner hy] at e
      rcases eq_or_of_slotBox_eq_slotBox h (hov _ p hp) (hov _ q hq) e with ⟨rfl, h2⟩ | ⟨-, h2⟩
      · exact ⟨rfl, (injective_leafChart _ h2).symm⟩
      · have h4 := leafChart_mem_leafPlace (ends (.inr (.inr y))).2 hq
        rw [h2] at h4
        exact absurd h4 (stdFlip_notMem_leafPlace (leafChart_mem_leafPlace _ hp))
  · -- the nodes are disjoint and embedded
    rcases (h.2.2.2.2.2.2.1 _ _ _ _ (stdDisc_subset_nodeDomain hp)
      (stdDisc_subset_nodeDomain hq)).1 e with ⟨h1, h2⟩ | ⟨x, y, -, -, -, -, r, hr, rfl, rfl⟩
    · exact ⟨Sum.inr_injective (Sum.inr_injective h1), h2⟩
    · have h1 := re_le_two_of_slotRot_mem_stdDisc hp
      have h2 := re_le_two_of_slotRot_mem_stdDisc hq
      rw [← turn_stdFlip_false, turn_re, stdFlip_re] at h2
      linarith
  · -- the leaves meet the nodes in the ends of their bands
    rcases partner_cases (ends := ends) x with ⟨l, hx⟩ | ⟨y, hx⟩
    · rw [fissionArm_of_leaf hx] at e
      rcases eq_or_of_leaf_eq h hx (hK hp) (c := .inr (.inr v)) (stdDisc_subset_nodeDomain hq) e
        with ⟨h3, -⟩ | ⟨h3, h4⟩
      · exact absurd h3 Sum.inr_ne_inl
      · have h5 := re_le_two_of_slotRot_mem_stdDisc (h4 ▸ hq)
        rw [← turn_stdFlip_false, turn_re, stdFlip_re] at h5
        rcases hp with hp | hp
        · have h6 := re_le_two_of_slotRot_mem_stdDisc (k := 0) (by rw [slotRot_zero]; exact hp.1)
          linarith
        · exact ⟨Sum.inr_injective (Sum.inr_injective h3), hp, le_antisymm hp.2.2.1 (by linarith),
            h4⟩
    · rw [fissionArm_of_partner hx] at e
      rcases eq_or_of_slotBox_eq_node h (hov _ p hp) hq e with ⟨h1, h2, h3⟩ | h3
      · obtain ⟨h4, h5⟩ := eq_of_leafChart_le _ hp h3
        refine ⟨h1, h4, h5, h2.trans ?_⟩
        rw [leafChart_of_ge _ (by linarith), turn_stdFlip_false]
      · linarith [(leafPlace_subset (leafChart_mem_leafPlace (ends (.inr (.inr x))).2 hp)).2.2]

end FurtherTheory.ClasperFission

end
