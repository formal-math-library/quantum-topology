/-
Collapsing a closed subspace of a compact Hausdorff space.
-/
import Canon.KTheory.RealK
import Mathlib.Topology.Separation.Regular

/-!
# The topology of a collapsed space

For a compact Hausdorff space `X` and a closed subspace `Y` the pointed space `X/Y` is compact
Hausdorff, and continuous functions on it, also with a compact parameter, are those on `X` that
take one value on `Y`.

## Main results

* `KTheory.t2Space_collapse`: the collapsed space is Hausdorff.
* `KTheory.collapseLift`, `KTheory.continuous_collapseLift`: descending maps.
* `KTheory.continuous_collapseLift_prod`: descending maps with a parameter.
-/

open Set Topology

namespace KTheory

variable {X : Type} [TopologicalSpace X] {Y : Set X}

/-- The map from the space to the collapsed space. -/
def collapseIncl (Y : Set X) : C(X, Collapse X Y) :=
  ⟨fun x => Quot.mk _ (Sum.inl x), continuous_quot_mk.comp continuous_inl⟩

/-- The base point of the collapsed space. -/
def collapsePoint (Y : Set X) : Collapse X Y :=
  Quot.mk _ (Sum.inr PUnit.unit)

/-- The points of the subspace go to the base point. -/
theorem collapseIncl_of_mem {x : X} (hx : x ∈ Y) : collapseIncl Y x = collapsePoint Y :=
  Quot.sound ⟨hx, trivial⟩

/-- Every point is the base point or comes from the space. -/
theorem collapse_cases {motive : Collapse X Y → Prop} (hi : ∀ x, motive (collapseIncl Y x))
    (hp : motive (collapsePoint Y)) (z : Collapse X Y) : motive z :=
  Quot.ind (Sum.rec hi fun _ => hp) z

/-- Descending a function that takes the value `b` on the subspace. -/
def collapseLift {α : Type*} (f : X → α) (b : α) (h : ∀ x ∈ Y, f x = b) : Collapse X Y → α :=
  Quot.lift (Sum.elim f fun _ => b) <| by
    rintro (x | u) (x' | u') ⟨hx, hx'⟩
    · exact (h x hx).trans (h x' hx').symm
    · exact h x hx
    · exact (h x' hx').symm
    · rfl

/-- A descended function at a point of the space. -/
@[simp] theorem collapseLift_incl {α : Type*} (f : X → α) (b : α) (h : ∀ x ∈ Y, f x = b) (x : X) :
    collapseLift f b h (collapseIncl Y x) = f x :=
  rfl

/-- A descended function at the base point. -/
@[simp] theorem collapseLift_point {α : Type*} (f : X → α) (b : α) (h : ∀ x ∈ Y, f x = b) :
    collapseLift f b h (collapsePoint Y) = b :=
  rfl

/-- A descended continuous function is continuous. -/
theorem continuous_collapseLift {α : Type*} [TopologicalSpace α] {f : X → α} (b : α)
    (h : ∀ x ∈ Y, f x = b) (hf : Continuous f) : Continuous (collapseLift f b h) :=
  continuous_quot_lift _ (hf.sumElim continuous_const)

instance [CompactSpace X] : CompactSpace (Collapse X Y) :=
  inferInstanceAs (CompactSpace (Quot _))

omit [TopologicalSpace X] in
/-- The class of a point determines it outside the collapsed set. -/
theorem collapse_mk_eq_iff (a b : X ⊕ PUnit.{1}) :
    Quot.mk (collapseRel X Y) a = Quot.mk _ b ↔ a = b ∨ collapseRel X Y a b := by
  refine ⟨fun h => ?_, fun h => h.elim (fun e => e ▸ rfl) Quot.sound⟩
  have hE : Equivalence fun a b : X ⊕ PUnit.{1} => a = b ∨ collapseRel X Y a b :=
    ⟨fun a => Or.inl rfl, fun h => h.imp Eq.symm fun r => ⟨r.2, r.1⟩, fun h k => by
      rcases h with rfl | h
      · exact k
      · rcases k with rfl | k
        · exact Or.inr h
        · exact Or.inr ⟨h.1, k.2⟩⟩
  induction Quot.eqvGen_exact h with
  | rel _ _ r => exact Or.inr r
  | refl c => exact hE.refl c
  | symm x y _ r => exact hE.symm (r (Quot.eqvGen_sound (by assumption)))
  | trans x y z hxy hyz r r' =>
    exact hE.trans (r (Quot.eqvGen_sound hxy)) (r' (Quot.eqvGen_sound hyz))

/-- The collapsed space of a closed subspace of a compact Hausdorff space is Hausdorff. -/
theorem t2Space_collapse [CompactSpace X] [T2Space X] (hY : IsClosed Y) :
    T2Space (Collapse X Y) := by
  let S : Set (X ⊕ PUnit.{1}) := Sum.inl '' Y ∪ range Sum.inr
  have hS : IsClosed S :=
    (IsClosedEmbedding.inl.isClosedMap Y hY).union IsClosedEmbedding.inr.isClosed_range
  have mem_S : ∀ a, a ∈ S ↔ Sum.elim (fun x => x ∈ Y) (fun _ => True) a := by
    rintro (x | u) <;> simp [S]
  let q : X ⊕ PUnit.{1} → Collapse X Y := Quot.mk _
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  have hsat : ∀ C : Set (X ⊕ PUnit.{1}),
      q ⁻¹' (q '' C) = C ∪ {a | a ∈ S ∧ (C ∩ S).Nonempty} := by
    intro C
    ext a
    constructor
    · rintro ⟨b, hb, h⟩
      rcases (collapse_mk_eq_iff b a).1 h with rfl | ⟨r, r'⟩
      · exact Or.inl hb
      · exact Or.inr ⟨(mem_S a).2 r', b, hb, (mem_S b).2 r⟩
    · rintro (h | ⟨ha, b, hb, hbS⟩)
      · exact ⟨a, h, rfl⟩
      · exact ⟨b, hb, Quot.sound ⟨(mem_S b).1 hbS, (mem_S a).1 ha⟩⟩
  have hclosed : IsClosedMap q := fun C hC => hq.isClosed_preimage.1 <| by
    rw [hsat]
    refine hC.union ?_
    by_cases h : (C ∩ S).Nonempty
    · simpa only [h, and_true, ofPred_mem_eq] using hS
    · simp only [h, and_false, Set.ofPred_false, isClosed_empty]
  have hfib : ∀ z, IsClosed (q ⁻¹' {z}) := fun z => by
    obtain ⟨a, rfl⟩ := Quot.exists_rep z
    rw [← image_singleton (f := q), hsat]
    refine isClosed_singleton.union ?_
    by_cases h : (({a} : Set _) ∩ S).Nonempty
    · simpa only [h, and_true, ofPred_mem_eq] using hS
    · simp only [h, and_false, Set.ofPred_false, isClosed_empty]
  refine ⟨fun z w hzw => ?_⟩
  obtain ⟨U, V, hU, hV, hzU, hwV, hUV⟩ :=
    normal_separation (hfib z) (hfib w) ((disjoint_singleton.2 hzw).preimage q)
  refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ, (hclosed _ hU.isClosed_compl).isOpen_compl,
    (hclosed _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact ha (hzU rfl)
  · rintro ⟨a, ha, rfl⟩
    exact ha (hwV rfl)
  · rw [disjoint_left]
    intro y hy hy'
    obtain ⟨a, rfl⟩ := Quot.exists_rep y
    exact disjoint_left.1 hUV (not_not.1 fun h => hy ⟨a, h, rfl⟩)
      (not_not.1 fun h => hy' ⟨a, h, rfl⟩)

/-- A descended continuous family with a compact parameter is continuous. -/
theorem continuous_collapseLift_prod [CompactSpace X] [T2Space X] (hY : IsClosed Y) {P α : Type*}
    [TopologicalSpace P] [CompactSpace P] [T2Space P] [TopologicalSpace α] {f : X × P → α}
    {b : P → α} (h : ∀ p, ∀ x ∈ Y, f (x, p) = b p) (hf : Continuous f) (hb : Continuous b) :
    Continuous fun z : Collapse X Y × P => collapseLift (fun x => f (x, z.2)) (b z.2) (h z.2) z.1 := by
  have := t2Space_collapse hY
  let m : (X ⊕ PUnit.{1}) × P → Collapse X Y × P := Prod.map (Quot.mk _) id
  have hm : Continuous m := continuous_quot_mk.prodMap continuous_id
  have hs : Function.Surjective m :=
    Function.Surjective.prodMap (Quot.exists_rep) Function.surjective_id
  rw [(IsQuotientMap.of_surjective_continuous hs hm).continuous_iff]
  have e : Continuous fun z : (X ⊕ PUnit.{1}) × P =>
      Sum.elim f (fun w => b w.2) (Homeomorph.sumProdDistrib z) :=
    (hf.sumElim (hb.comp continuous_snd)).comp (Homeomorph.continuous _)
  refine e.congr ?_
  rintro ⟨x | u, p⟩ <;> rfl

end KTheory
