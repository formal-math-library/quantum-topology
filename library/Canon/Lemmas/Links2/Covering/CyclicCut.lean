import Canon.Published2.Covering.CyclicCut
import Mathlib.Topology.Covering.Basic

/-!
# The infinite cyclic cover of a cut space

The space glued together from the copies of the piece and of the collar is a covering space of
`X`, on which the shift generates a free action of the integers that is transitive on the fibres.

## Main results

* `Published2.Covering.CyclicCut.isCoveringMap_proj`: the projection is a covering map.
* `Published2.Covering.CyclicCut.proj_eq_proj_iff`: two points lie over the same point exactly
  when a power of the shift carries one to the other.
* `Published2.Covering.CyclicCut.eq_zero_of_shift_zpow_eq`: no power of the shift but the identity
  has a fixed point.
-/

open Set Topology

namespace Published2.Covering

/-- A subset of a product with a discrete space is open when all its slices are. -/
theorem isOpen_of_forall_slice {Y I : Type*} [TopologicalSpace Y] [TopologicalSpace I]
    [DiscreteTopology I] {W : Set (Y × I)} (h : ∀ i, IsOpen {y | (y, i) ∈ W}) : IsOpen W := by
  have : W = ⋃ i, {y | (y, i) ∈ W} ×ˢ {i} := by
    ext ⟨y, i⟩
    simp
  rw [this]
  exact isOpen_iUnion fun i => (h i).prod (isOpen_discrete _)

/-- The slices of an open subset of a product are open. -/
theorem isOpen_slice {Y I : Type*} [TopologicalSpace Y] [TopologicalSpace I] {W : Set (Y × I)}
    (h : IsOpen W) (i : I) : IsOpen {y | (y, i) ∈ W} :=
  h.preimage (by fun_prop : Continuous fun y : Y => (y, i))

/-- A point of an open set `U` is evenly covered by `p` when the part of the total space over `U`
is the image of an open embedding of the product of `U` with a discrete space, over `U`. -/
theorem isEvenlyCovered_of_isOpenEmbedding {E X I : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [TopologicalSpace I] [DiscreteTopology I] {p : E → X} {U : Set X}
    (hU : IsOpen U) {s : U × I → E} (hs : IsOpenEmbedding s) (hp : ∀ u, p (s u) = u.1)
    (hr : ∀ e, p e ∈ U → e ∈ range s) {x : X} (hx : x ∈ U) : IsEvenlyCovered p x I := by
  have h : p ⁻¹' U = range s := by
    refine Subset.antisymm (fun e he => hr e he) ?_
    rintro _ ⟨u, rfl⟩
    rw [mem_preimage, hp u]
    exact u.1.2
  refine ⟨‹_›, U, hx, hU, h ▸ hs.isOpen_range,
    (Homeomorph.setCongr h).trans hs.isEmbedding.toHomeomorph.symm, fun e => ?_⟩
  obtain ⟨u, hu⟩ := hr e e.2
  have : Homeomorph.setCongr h e = hs.isEmbedding.toHomeomorph u := Subtype.ext hu.symm
  rw [Homeomorph.trans_apply, this, Homeomorph.symm_apply_apply, ← hu, hp]

namespace CyclicCut

variable {X : Type*} [TopologicalSpace X] (c : CyclicCut X)

theorem mem_piece_of_mem_above {x : X} (hx : x ∈ c.above) : x ∈ c.piece :=
  (c.piece_inter_collar.symm ▸ Or.inl hx : x ∈ c.piece ∩ c.collar).1

theorem mem_piece_of_mem_below {x : X} (hx : x ∈ c.below) : x ∈ c.piece :=
  (c.piece_inter_collar.symm ▸ Or.inr hx : x ∈ c.piece ∩ c.collar).1

theorem mem_collar_of_mem_above {x : X} (hx : x ∈ c.above) : x ∈ c.collar :=
  (c.piece_inter_collar.symm ▸ Or.inl hx : x ∈ c.piece ∩ c.collar).2

theorem mem_collar_of_mem_below {x : X} (hx : x ∈ c.below) : x ∈ c.collar :=
  (c.piece_inter_collar.symm ▸ Or.inr hx : x ∈ c.piece ∩ c.collar).2

theorem notMem_below_of_mem_above {x : X} (hx : x ∈ c.above) : x ∉ c.below :=
  c.disjoint_above_below.notMem_of_mem_left hx

/-- The point of the cover given by a point of a copy of the piece. -/
def ofPiece (p : c.piece × ℤ) : c.Cover := Quot.mk _ (Sum.inl p)

/-- The point of the cover given by a point of a copy of the collar. -/
def ofCollar (p : c.collar × ℤ) : c.Cover := Quot.mk _ (Sum.inr p)

theorem exists_rep (e : c.Cover) :
    (∃ p, c.ofPiece p = e) ∨ ∃ x : c.collar, ∃ i, (x : X) ∉ c.piece ∧ c.ofCollar (x, i) = e := by
  rcases e with ⟨p | ⟨x, i⟩⟩
  · exact Or.inl ⟨p, rfl⟩
  · by_cases hx : (x : X) ∈ c.piece
    · left
      rcases (c.piece_inter_collar ▸ ⟨hx, x.2⟩ : (x : X) ∈ c.above ∪ c.below) with h | h
      · exact ⟨(⟨x, hx⟩, i), Quot.sound ⟨⟨x, hx⟩, x, i, rfl, rfl, Or.inl ⟨h, rfl⟩⟩⟩
      · exact ⟨(⟨x, hx⟩, i - 1), Quot.sound ⟨⟨x, hx⟩, x, i - 1, rfl, rfl,
          Or.inr ⟨h, by rw [sub_add_cancel]⟩⟩⟩
    · exact Or.inr ⟨x, i, hx, rfl⟩

open scoped Classical in
/-- A point of the cover is given by its projection and by an integer: the number of its copy of
the piece or, for a point on the hypersurface, of its copy of the collar. -/
noncomputable def label : c.Cover → X × ℤ :=
  Quot.lift (Sum.elim (fun p => (p.1, p.2))
    fun p => (p.1, if (p.1 : X) ∈ c.below then p.2 - 1 else p.2)) fun _ _ h => by
    obtain ⟨x, y, i, hxy, rfl, ⟨hx, rfl⟩ | ⟨hx, rfl⟩⟩ := h
    · have : (y : X) ∉ c.below := hxy ▸ c.notMem_below_of_mem_above hx
      simp [this, hxy]
    · have : (y : X) ∈ c.below := hxy ▸ hx
      simp [this, hxy]

theorem label_ofPiece (p : c.piece × ℤ) : c.label (c.ofPiece p) = (↑p.1, p.2) := rfl

theorem label_ofCollar_of_mem {x : c.collar} (hx : (x : X) ∈ c.below) (i : ℤ) :
    c.label (c.ofCollar (x, i)) = (↑x, i - 1) :=
  Prod.ext rfl (if_pos hx)

theorem label_ofCollar_of_notMem {x : c.collar} (hx : (x : X) ∉ c.below) (i : ℤ) :
    c.label (c.ofCollar (x, i)) = (↑x, i) :=
  Prod.ext rfl (if_neg hx)

theorem label_fst (e : c.Cover) : (c.label e).1 = c.proj e := by
  rcases e with ⟨p | p⟩ <;> rfl

theorem label_injective : Function.Injective c.label := by
  intro d e h
  have h1 : c.proj d = c.proj e := by rw [← label_fst, h, label_fst]
  have h2 := congrArg Prod.snd h
  rcases c.exists_rep d with ⟨p, rfl⟩ | ⟨x, i, hx, rfl⟩ <;>
    rcases c.exists_rep e with ⟨q, rfl⟩ | ⟨y, j, hy, rfl⟩
  · exact congrArg c.ofPiece (Prod.ext (Subtype.ext h1) h2)
  · exact absurd ((show (p.1 : X) = y from h1) ▸ p.1.2) hy
  · exact absurd ((show (q.1 : X) = x from h1.symm) ▸ q.1.2) hx
  · rw [label_ofCollar_of_notMem c (fun h => hx (c.mem_piece_of_mem_below h)),
      label_ofCollar_of_notMem c (fun h => hy (c.mem_piece_of_mem_below h))] at h2
    exact congrArg c.ofCollar (Prod.ext (Subtype.ext h1) h2)

theorem label_surjective : Function.Surjective c.label := by
  rintro ⟨x, i⟩
  by_cases hx : x ∈ c.piece
  · exact ⟨c.ofPiece (⟨x, hx⟩, i), rfl⟩
  · have hc : x ∈ c.collar := (c.piece_union_collar.symm ▸ mem_univ x :
      x ∈ c.piece ∪ c.collar).resolve_left hx
    exact ⟨c.ofCollar (⟨x, hc⟩, i),
      c.label_ofCollar_of_notMem (x := ⟨x, hc⟩) (fun h => hx (c.mem_piece_of_mem_below h)) i⟩

theorem continuous_proj : Continuous c.proj :=
  continuous_quot_lift _ <| Continuous.sumElim (by fun_prop) (by fun_prop)

theorem proj_surjective : Function.Surjective c.proj := fun x => by
  obtain ⟨e, he⟩ := c.label_surjective (x, 0)
  exact ⟨e, by rw [← label_fst, he]⟩

/-- A point of the copy `i` of the piece is a point of the copy `j` of the collar exactly when the
two are glued. -/
theorem ofPiece_eq_ofCollar_iff {x : c.piece} {y : c.collar} {i j : ℤ} :
    c.ofPiece (x, i) = c.ofCollar (y, j) ↔
      (x : X) = y ∧ ((x : X) ∈ c.above ∧ j = i ∨ (x : X) ∈ c.below ∧ j = i + 1) := by
  constructor
  swap
  · rintro ⟨hxy, ⟨hx, rfl⟩ | ⟨hx, rfl⟩⟩
    · exact Quot.sound ⟨x, y, _, hxy, rfl, Or.inl ⟨hx, rfl⟩⟩
    · exact Quot.sound ⟨x, y, i, hxy, rfl, Or.inr ⟨hx, rfl⟩⟩
  intro h
  have h1 : (x : X) = y := congrArg c.proj h
  have h2 := congrArg Prod.snd (congrArg c.label h)
  refine ⟨h1, ?_⟩
  rcases (c.piece_inter_collar ▸ ⟨x.2, h1 ▸ y.2⟩ : (x : X) ∈ c.above ∪ c.below) with hx | hx
  · rw [label_ofPiece, label_ofCollar_of_notMem c (h1 ▸ c.notMem_below_of_mem_above hx)] at h2
    exact Or.inl ⟨hx, h2.symm⟩
  · rw [label_ofPiece, label_ofCollar_of_mem c (h1 ▸ hx)] at h2
    exact Or.inr ⟨hx, by simp only at h2; omega⟩

theorem ofPiece_injective : Function.Injective c.ofPiece := fun p q h => by
  have h := congrArg c.label h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :)

theorem ofCollar_injective : Function.Injective c.ofCollar := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  have h1 : x = y := Subtype.ext (congrArg c.proj h)
  subst h1
  have h2 := congrArg Prod.snd (congrArg c.label h)
  by_cases hx : (x : X) ∈ c.below
  · rw [label_ofCollar_of_mem c hx, label_ofCollar_of_mem c hx] at h2
    exact Prod.ext rfl (by simp only at h2 ⊢; omega)
  · rw [label_ofCollar_of_notMem c hx, label_ofCollar_of_notMem c hx] at h2
    exact Prod.ext rfl h2

theorem isOpenEmbedding_ofPiece : IsOpenEmbedding c.ofPiece := by
  refine .of_continuous_injective_isOpenMap (continuous_quot_mk.comp continuous_inl)
    c.ofPiece_injective fun W hW => isOpen_coinduced.2 (isOpen_sum_iff.2 ⟨?_, ?_⟩)
  · exact (preimage_image_eq W c.ofPiece_injective).symm ▸ hW
  · refine isOpen_of_forall_slice fun j => ?_
    have h : ∀ i, IsOpen (Subtype.val '' {x : c.piece | (x, i) ∈ W}) := fun i =>
      c.isOpen_piece.isOpenMap_subtype_val _ (isOpen_slice hW i)
    convert! (((h j).inter c.isOpen_above).union ((h (j - 1)).inter c.isOpen_below)).preimage
      continuous_subtype_val
    ext y
    constructor
    · rintro ⟨⟨x, i⟩, hx, he⟩
      obtain ⟨hxy, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ := c.ofPiece_eq_ofCollar_iff.1 he
      · exact Or.inl ⟨⟨x, hx, hxy⟩, hxy ▸ h1⟩
      · exact Or.inr ⟨⟨x, by simpa using hx, hxy⟩, hxy ▸ h1⟩
    · rintro (⟨⟨x, hx, hxy⟩, h1⟩ | ⟨⟨x, hx, hxy⟩, h1⟩)
      · exact ⟨(x, j), hx, c.ofPiece_eq_ofCollar_iff.2 ⟨hxy, Or.inl ⟨hxy ▸ h1, rfl⟩⟩⟩
      · exact ⟨(x, j - 1), hx, c.ofPiece_eq_ofCollar_iff.2
          ⟨hxy, Or.inr ⟨hxy ▸ h1, (sub_add_cancel j 1).symm⟩⟩⟩

theorem isOpenEmbedding_ofCollar : IsOpenEmbedding c.ofCollar := by
  refine .of_continuous_injective_isOpenMap (continuous_quot_mk.comp continuous_inr)
    c.ofCollar_injective fun W hW => isOpen_coinduced.2 (isOpen_sum_iff.2 ⟨?_, ?_⟩)
  · refine isOpen_of_forall_slice fun i => ?_
    have h : ∀ j, IsOpen (Subtype.val '' {x : c.collar | (x, j) ∈ W}) := fun j =>
      c.isOpen_collar.isOpenMap_subtype_val _ (isOpen_slice hW j)
    convert! (((h i).inter c.isOpen_above).union ((h (i + 1)).inter c.isOpen_below)).preimage
      continuous_subtype_val
    ext x
    constructor
    · rintro ⟨⟨y, j⟩, hy, he⟩
      obtain ⟨hxy, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ := c.ofPiece_eq_ofCollar_iff.1 he.symm
      · exact Or.inl ⟨⟨y, hy, hxy.symm⟩, h1⟩
      · exact Or.inr ⟨⟨y, hy, hxy.symm⟩, h1⟩
    · rintro (⟨⟨y, hy, hxy⟩, h1⟩ | ⟨⟨y, hy, hxy⟩, h1⟩)
      · exact ⟨(y, i), hy, (c.ofPiece_eq_ofCollar_iff.2 ⟨hxy.symm, Or.inl ⟨h1, rfl⟩⟩).symm⟩
      · exact ⟨(y, i + 1), hy, (c.ofPiece_eq_ofCollar_iff.2 ⟨hxy.symm, Or.inr ⟨h1, rfl⟩⟩).symm⟩
  · exact (preimage_image_eq W c.ofCollar_injective).symm ▸ hW

/-- The projection of the infinite cyclic cover is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap c.proj := by
  intro x
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ℤ) ?_
  by_cases hx : x ∈ c.piece
  · refine isEvenlyCovered_of_isOpenEmbedding c.isOpen_piece c.isOpenEmbedding_ofPiece
      (fun _ => rfl) (fun e he => ?_) hx
    rcases c.exists_rep e with ⟨p, rfl⟩ | ⟨y, i, hy, rfl⟩
    · exact mem_range_self p
    · exact absurd he hy
  · have hc : x ∈ c.collar := (c.piece_union_collar.symm ▸ mem_univ x :
      x ∈ c.piece ∪ c.collar).resolve_left hx
    refine isEvenlyCovered_of_isOpenEmbedding c.isOpen_collar c.isOpenEmbedding_ofCollar
      (fun _ => rfl) (fun e he => ?_) hc
    rcases c.exists_rep e with ⟨⟨y, i⟩, rfl⟩ | ⟨y, i, -, rfl⟩
    · rcases (c.piece_inter_collar ▸ ⟨y.2, he⟩ : (y : X) ∈ c.above ∪ c.below) with h | h
      · exact ⟨(⟨y, he⟩, i), (c.ofPiece_eq_ofCollar_iff.2 ⟨rfl, Or.inl ⟨h, rfl⟩⟩).symm⟩
      · exact ⟨(⟨y, he⟩, i + 1), (c.ofPiece_eq_ofCollar_iff.2 ⟨rfl, Or.inr ⟨h, rfl⟩⟩).symm⟩
    · exact mem_range_self (y, i)

theorem shift_ofPiece (x : c.piece) (i : ℤ) : c.shift (c.ofPiece (x, i)) = c.ofPiece (x, i + 1) :=
  rfl

theorem shift_ofCollar (x : c.collar) (i : ℤ) :
    c.shift (c.ofCollar (x, i)) = c.ofCollar (x, i + 1) :=
  rfl

theorem label_shift (e : c.Cover) : c.label (c.shift e) = ((c.label e).1, (c.label e).2 + 1) := by
  rcases c.exists_rep e with ⟨⟨x, i⟩, rfl⟩ | ⟨x, i, hx, rfl⟩
  · rfl
  · have h : (x : X) ∉ c.below := fun h => hx (c.mem_piece_of_mem_below h)
    rw [shift_ofCollar, label_ofCollar_of_notMem c h, label_ofCollar_of_notMem c h]

theorem label_shift_zpow (n : ℤ) (e : c.Cover) :
    c.label ((c.shift ^ n) e) = ((c.label e).1, (c.label e).2 + n) := by
  induction n using Int.induction_on generalizing e with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one]
    change c.label ((c.shift ^ (n : ℤ)) (c.shift e)) = _
    rw [ih, label_shift]
    exact Prod.ext rfl (by simp only; ring)
  | pred n ih =>
    rw [zpow_sub, zpow_one]
    change c.label ((c.shift ^ (-n : ℤ)) (c.shift.symm e)) = _
    have h := c.label_shift (c.shift.symm e)
    rw [Homeomorph.apply_symm_apply] at h
    rw [ih, h]
    exact Prod.ext rfl (by simp only; ring)

/-- Two points of the cover lie over the same point exactly when a power of the shift carries one
to the other. -/
theorem proj_eq_proj_iff {d e : c.Cover} : c.proj d = c.proj e ↔ ∃ n : ℤ, (c.shift ^ n) d = e := by
  constructor
  · intro h
    refine ⟨(c.label e).2 - (c.label d).2, c.label_injective ?_⟩
    rw [label_shift_zpow]
    exact Prod.ext (by rw [label_fst, h, label_fst]) (by simp)
  · rintro ⟨n, rfl⟩
    rw [← label_fst, ← label_fst, label_shift_zpow]

/-- No power of the shift but the identity has a fixed point. -/
theorem eq_zero_of_shift_zpow_eq {n : ℤ} {e : c.Cover} (h : (c.shift ^ n) e = e) : n = 0 := by
  have := congrArg Prod.snd (congrArg c.label h)
  rw [label_shift_zpow] at this
  simpa using this

end CyclicCut

end Published2.Covering
