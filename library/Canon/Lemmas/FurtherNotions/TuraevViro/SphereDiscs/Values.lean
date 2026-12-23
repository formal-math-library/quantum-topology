import Canon.Lemmas.FurtherNotions.TuraevViro.SphereDiscs.Induction
import Canon.Lemmas.FurtherNotions.TuraevViro.SphereDiscs.Tree
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.AnnularMoves
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeIso
import Canon.Lemmas.StringNet.Mirror

/-!
# The fixed string nets on the sphere with discs

On the sphere with discs of colours `Z j` the string nets that every plaquette fixes form the space
of morphisms of the Drinfeld centre from the unit to the product of the duals of the colours. This
holds for one 2-cell around a plane tree, and the moves do not change the space.

## Main definitions

* `FurtherNotions.SphereDiscs.IsColouring`: first sides and colours of the 2-cells that fit the discs.
* `FurtherNotions.SphereDiscs.HasValue`: the space is a given one.

## Main results

* `FurtherNotions.SphereDiscs.isInvariant_hasValue`: the moves do not change the space.
* `FurtherNotions.SphereDiscs.IsDiscSphere.nonempty_fixedNets_equiv`: the space.
-/

universe w v u t

namespace FurtherNotions.SphereDiscs

open CategoryTheory MonoidalCategory Autonomous CombinatorialMapB StringNet TensorCat
open ShortProofs.TuraevViroExtended

section Colouring

variable {J : Type*} {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {m : J → D} {m' : J → D'}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] {Z : J → Center C} {base : F → D}
  {Y : F → Option (Center C)}

/-- First sides of the 2-cells, which are the `m j` on the discs, and colours of the 2-cells, which
are the `Z j` on the discs. -/
structure IsColouring (M : CombinatorialMapB D V E F) (m : J → D) (Z : J → Center C) (base : F → D)
    (Y : F → Option (Center C)) : Prop where
  face_base : ∀ f, M.face (base f) = f
  base_face : ∀ j, base (M.face (m j)) = m j
  eq_some : ∀ j, Y (M.face (m j)) = some (Z j)
  eq_none : ∀ f, (∀ j, M.face (m j) ≠ f) → Y f = none

/-- The 2-cells without colour are those that are no disc. -/
theorem IsColouring.eq_none_iff (h : IsColouring M m Z base Y) (f : F) :
    Y f = none ↔ f ∈ {f | ∀ j, M.face (m j) ≠ f} := by
  refine ⟨fun e j hj => ?_, h.eq_none f⟩
  subst hj
  exact Option.some_ne_none _ ((h.eq_some j).symm.trans e)

/-- Different discs have first sides. -/
theorem exists_base (h : Function.Injective fun j => M.face (m j)) :
    ∃ base : F → D, (∀ f, M.face (base f) = f) ∧ ∀ j, base (M.face (m j)) = m j := by
  classical
  refine ⟨fun f => if hf : ∃ j, M.face (m j) = f then m hf.choose else
    Function.surjInv M.face_surjective f, fun f => ?_, fun j => ?_⟩
  · dsimp only
    split_ifs with hf
    exacts [hf.choose_spec, Function.surjInv_eq _ f]
  · have hf : ∃ i, M.face (m i) = M.face (m j) := ⟨j, rfl⟩
    exact (dif_pos hf).trans (congrArg m (h hf.choose_spec))

/-- Different discs have colours. -/
theorem exists_isColouring (h : Function.Injective fun j => M.face (m j)) (Z : J → Center C)
    (h₁ : ∀ f, M.face (base f) = f) (h₂ : ∀ j, base (M.face (m j)) = m j) :
    ∃ Y, IsColouring M m Z base Y := by
  classical
  refine ⟨fun f => if hf : ∃ j, M.face (m j) = f then some (Z hf.choose) else none, h₁, h₂,
    fun j => ?_, fun f hf => dif_neg fun ⟨j, hj⟩ => hf j hj⟩
  have hf : ∃ i, M.face (m i) = M.face (m j) := ⟨j, rfl⟩
  exact (dif_pos hf).trans (congrArg (fun i => some (Z i)) (h hf.choose_spec))

end Colouring

section Words

/-- The product of the colours along a tree is that of its leaves in their order. -/
theorem nonempty_block_iso {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type*}
    (s : ι → ι) (z : ι → Center C) : ∀ (T : TreeShape) (i : ι),
    Nonempty (T.block s z i ≅ listObj z (T.leaves s i))
  | .nil, _ => ⟨Iso.refl _⟩
  | .leaf r, i => (nonempty_block_iso s z r (s i)).map (whiskerLeftIso (z i))
  | .spike a r, i => by
    obtain ⟨e⟩ := nonempty_block_iso s z a (s i)
    obtain ⟨e'⟩ := nonempty_block_iso s z r (s (a.last s (s i)))
    exact ⟨tensorIso e e' ≪≫ (appIso z _ _).symm⟩

/-- In a braided category the order of the factors does not matter. -/
theorem nonempty_listObj_iso_of_perm {B : Type u} [Category.{v} B] [MonoidalCategory B]
    [BraidedCategory B] {L : Type*} (A : L → B) {l l' : List L} (h : l.Perm l') :
    Nonempty (listObj A l ≅ listObj A l') := by
  induction h with
  | nil => exact ⟨Iso.refl _⟩
  | cons x _ ih => exact ih.map (whiskerLeftIso (A x))
  | swap x y l => exact ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso (β_ (A y) (A x)) _ ≪≫ α_ _ _ _⟩
  | trans _ _ ih ih' =>
    obtain ⟨e⟩ := ih
    exact ih'.map e.trans

end Words

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

variable {J : Type*} {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {m : J → D} {m' : J → D'}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Y : F → Option (Center C)} (Z : J → Center C) (W : Type v) [AddCommGroup W] [Module k W]

/-- The space of fixed string nets is `W` when the discs have the colours `Z j`. -/
def HasValue (M : CombinatorialMapB D V E F) (m : J → D) : Prop :=
  ∀ (o : Orientation M) (base : F → D) (Y : F → Option (Center C)), IsColouring M m Z base Y →
    Nonempty (fixedNets k M o base Y ≃ₗ[k] W)

variable {Z}

omit [IsAlgClosed k] [IsSpherical C] in
/-- The space does not depend on the orientation and the first sides of the other 2-cells. -/
theorem hasValue_iff (h : IsColouring M m Z base Y) (o : Orientation M) :
    HasValue k Z W M m ↔ Nonempty (fixedNets k M o base Y ≃ₗ[k] W) := by
  refine ⟨fun hW => hW o base Y h, fun ⟨e⟩ o₁ base₁ Y₁ h₁ => ?_⟩
  obtain rfl : Y₁ = Y := funext fun f => by
    by_cases hf : ∃ j, M.face (m j) = f
    · obtain ⟨j, rfl⟩ := hf
      rw [h.eq_some, h₁.eq_some]
    · rw [h.eq_none f fun j hj => hf ⟨j, hj⟩, h₁.eq_none f fun j hj => hf ⟨j, hj⟩]
  obtain ⟨T, -⟩ := naturallyEquivalentNets_reorient (k := k) (C := C) (o := o₁) (base := base₁) o
    {f | ∀ j, M.face (m j) ≠ f}
  obtain ⟨T', -⟩ := naturallyEquivalentNets_rebase (k := k) (C := C) (o := o)
    {f | ∀ j, M.face (m j) ≠ f} (fun f => (h₁.face_base f).trans (h.face_base f).symm)
    fun f hf => by
      obtain ⟨j, rfl⟩ : ∃ j, M.face (m j) = f := by
        by_contra hj
        exact hf fun j e => hj ⟨j, e⟩
      rw [h.base_face, h₁.base_face]
  exact ⟨((T Y₁ h.eq_none_iff).trans (T' Y₁ h.eq_none_iff)).trans e⟩

omit [IsAlgClosed k] [IsSpherical C] in
/-- Natural identifications that match the discs keep the space. -/
theorem hasValue_congr (h : IsColouring M m Z base Y) (h₁ : ∀ f, M'.face (base' f) = f)
    (h₂ : ∀ j, base' (M'.face (m' j)) = m' j) {φ : F' → F}
    (hφ : ∀ f j, φ f = M.face (m j) ↔ f = M'.face (m' j))
    (hN : NaturallyEquivalentNets k C M o base M' o' base' φ {f | ∀ j, M.face (m j) ≠ f}) :
    HasValue k Z W M m ↔ HasValue k Z W M' m' := by
  have h' : IsColouring M' m' Z base' fun f => Y (φ f) :=
    ⟨h₁, h₂, fun j => by rw [(hφ _ j).2 rfl, h.eq_some],
      fun f hf => h.eq_none _ fun j hj => hf j ((hφ f j).1 hj.symm).symm⟩
  obtain ⟨T, -⟩ := hN
  rw [hasValue_iff k W h o, hasValue_iff k W h' o']
  exact ⟨fun ⟨e⟩ => ⟨(T Y h.eq_none_iff).symm.trans e⟩, fun ⟨e⟩ => ⟨(T Y h.eq_none_iff).trans e⟩⟩

variable (Z) in
/-- **The moves do not change the space of fixed string nets.** -/
theorem isInvariant_hasValue
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) :
    IsInvariant.{t} fun M m => HasValue k Z W M m where
  edge {D V E F D' V' E' F' _ _ M M' m m' ι d} he h h₁ h₂ hm := by
    obtain ⟨base', hb, hb'⟩ :=
      exists_base ((keeps_of_isEdgeErasure he h₁ h₂ hm).isDiscSphere h).face_injective
    have hf : ∀ j, he.faceMap (M.face (m j)) = M'.face (m' j) := fun j => by
      rw [← hm, he.faceMap_face]
    have hn : ∀ j, M.face (m j) ≠ M.face d := fun j e => h₁ ⟨j, e.symm⟩
    have hn' : ∀ j, M.face (m j) ≠ M.face (M.flip d) := fun j e => h₂ ⟨j, e.symm⟩
    obtain ⟨Y, hY⟩ := exists_isColouring h.face_injective Z (face_splitFirstSide he hb)
      fun j => by rw [splitFirstSide_of_ne he (hn j) (hn' j), hf, hb', hm]
    obtain ⟨o⟩ := nonempty_orientation M
    refine hasValue_congr k W hY hb hb' (fun f j => ?_)
      (naturallyEquivalentNets_splitMerged (k := k) (C := C) he hb o hn hn')
    rw [← faceMap_eq_iff_of_ne he (hn j) (hn' j), Function.surjInv_eq he.faceMap_surjective, hf]
  vertex {D V E F D' V' E' F' _ _ M M' m m' ι d} he h hm := by
    obtain ⟨base', hb, hb'⟩ :=
      exists_base ((keeps_of_isVertexErasure he hm).isDiscSphere h).face_injective
    obtain ⟨Y, hY⟩ := exists_isColouring h.face_injective Z (face_liftBase he hb)
      fun j => by
        have := liftBase_face he hb (M'.face (m' j))
        rwa [hb', hm] at this
    obtain ⟨o'⟩ := nonempty_orientation M'
    refine hasValue_congr k W hY hb hb' (fun f j => ?_)
      (naturallyEquivalentNets_eraseVertex (k := k) (C := C) hdim he
        (liftOrientation_apply he o') (liftBase_face he hb) hb _)
    rw [← hm, ← he.face_eq_iff, hb]

/-- **The fixed string nets of the sphere with discs** are the morphisms of the centre from the unit
to the product of the duals of the colours, in any order. -/
theorem IsDiscSphere.hasValue (h : IsDiscSphere M m)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) {l : List J}
    (hl : l.Nodup) (hl' : ∀ j, j ∈ l) :
    HasValue k Z (𝟙_ (DrinfeldCenter C) ⟶
      listObj (fun j => (treeColour (some (Z j)) : DrinfeldCenter C)) l) M m := by
  refine (isInvariant_hasValue k Z _ hdim).induction (fun {D V E F _ M m} h hm hf => ?_) h
  intro o base Y hY
  obtain ⟨f₀, T, hT, hleaf⟩ := h.exists_isTreeSphere hm hf hY.face_base hY.eq_none
  have hinj : Function.Injective m := fun i j e => h.face_injective (congrArg M.face e)
  obtain ⟨l₁, hl₁⟩ : (T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀)).map M.flip ∈
      Set.range (List.map m) := by
    rw [Set.range_list_map]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj⟩ := (hleaf i).1 hi
    exact ⟨j, hj.symm⟩
  have hnd : l₁.Nodup := List.Nodup.of_map m (hl₁ ▸ hT.nodup_leaves.map M.flip.injective)
  have hall : ∀ j, j ∈ l₁ := fun j => by
    rw [← List.mem_map_of_injective hinj, hl₁]
    exact List.mem_map.2 ⟨M.flip (m j), (hleaf _).2 ⟨j, M.flip_flip _⟩, M.flip_flip _⟩
  obtain ⟨e₁⟩ := nonempty_block_iso (⇑(M.rot⁻¹ * M.flip))
    (fun i => treeColour (Y (M.face (M.flip i)))) T (base f₀)
  obtain ⟨e₂⟩ := nonempty_listObj_iso_of_perm
    (fun j => (treeColour (some (Z j)) : DrinfeldCenter C))
    ((List.perm_ext_iff_of_nodup hnd hl).2 fun j => iff_of_true (hall j) (hl' j))
  have e₃ : listObj (fun i => treeColour (Y (M.face (M.flip i))))
      (T.leaves (⇑(M.rot⁻¹ * M.flip)) (base f₀)) =
        listObj (fun j => treeColour (some (Z j))) l₁ := by
    rw [← listObj_map (fun x => treeColour (Y (M.face x))) M.flip, ← hl₁, listObj_map]
    simp only [hY.eq_some]
  exact ⟨(treeNetEquiv k o hT hdim).trans (Linear.homCongr k (Iso.refl _)
    ((show treeObject M base Y f₀ T ≅ _ from e₁ ≪≫ eqToIso e₃) ≪≫ e₂))⟩

end FurtherNotions.SphereDiscs
