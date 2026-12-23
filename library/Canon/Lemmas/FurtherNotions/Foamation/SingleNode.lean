/-
The two numberings of a single node.
-/
import Canon.Lemmas.FoamCategories.Sl2.SaddleNonzero
import Canon.Lemmas.FoamCategories.Sl2.TrivialDegrees
import Canon.Lemmas.FurtherNotions.Foamation.DiagramImages

/-!
# The two numberings of a single node

On two uprights there is a single node, and both ways of numbering give every word the same ladder.
The foams of the diagrams differ by signs all the same, and no isomorphisms of the images of words
with their ladders that respect composition hide these signs.

* `FurtherNotions.Foamation.exists_eq_smul_id`: the endomorphisms of a ladder without rungs are the
  multiples of the identity.
* `FurtherNotions.Foamation.not_hasFoamationValues`: a 2-functor with the values of the foamation
  numbered from the back does not have those numbered from the front.
-/

open CategoryTheory Bicategory PresentedBicategory FoamCat FoamCat.Sl2 FurtherTheory SaddleNonzero

noncomputable section

namespace FurtherNotions.Foamation

section Multiples

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]
  {a b c : B}

theorem zsmul_whiskerRight (n : ℤ) {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    (n • η) ▷ h = n • η ▷ h :=
  map_zsmul (AddMonoidHom.mk' (· ▷ h) fun η θ => LocallyPreadditive.add_whiskerRight η θ h) n η

theorem whiskerLeft_zsmul (n : ℤ) (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    f ◁ (n • η) = n • f ◁ η :=
  map_zsmul (AddMonoidHom.mk' (f ◁ ·) fun η θ => LocallyPreadditive.whiskerLeft_add f η θ) n η

end Multiples

section Ladders

variable {m : ℕ} {a b : Foam m}

/-- An endomorphism of a shifted ladder without rungs is a multiple of the identity. -/
theorem exists_eq_smul_id {s : ℤ}
    (φ : Foam.ladderSum a a [] s ⟶ Foam.ladderSum a a [] s) : ∃ r : ℤ, φ = r • 𝟙 _ := by
  obtain ⟨hs, hX, -⟩ := ladderSum_spec (a := a) (b := a) [] s
  rcases isEmpty_or_nonempty (Foam.ladderSum a a [] s).ι with he | ⟨⟨p⟩⟩
  · exact ⟨0, funext fun p => he.elim p⟩
  obtain ⟨c, hc, hd, e⟩ := Hom₂.mem_degree_iff.1 (φ p p).2
  have hw : ((Foam.ladderSum a a [] s).X p).1.1 = [] := (hX p).1
  have hc' : c ∈ foamCells (Foam.labelsOf a) [] [] := by
    have h := hc
    rwa [hw] at h
  obtain ⟨r, hr⟩ := exists_smul_one_of_degree_zero hc'
    (mem_homogeneousPart_of_eq hd (sub_self _))
  refine ⟨r, funext fun i => funext fun j => ?_⟩
  obtain rfl := hs.elim i p
  obtain rfl := hs.elim j i
  have h1 : ((r • 𝟙 (Foam.ladderSum a a [] s) : Foam.ladderSum a a [] s ⟶ _) j j).1 =
      r • 𝟙 ((Foam.ladderSum a a [] s).X j).1 :=
    congrArg (fun η => r • Subtype.val η) (Mat_.id_apply_self _ j)
  refine Subtype.ext ?_
  rw [h1, id_eq_cell, ← e]
  refine Eq.trans (cell_eq_cell_iff.2 ?_) (cell_smul r _)
  rwa [hw]

/-- The entries of a multiple of a constant matrix that vanishes. -/
theorem smul_mem_foamIdeal {F G : a ⟶ b} {ρ : Cell m} (h : Rep (Foam.matrix ρ F G) fun _ _ => ρ)
    {n : ℤ} (hz : n • Foam.matrix ρ F G = 0) (p : F.ι) (q : G.ι) :
    n • ρ ∈ foamIdeal (Foam.labelsOf a) (F.X p).1.1 (G.X q).1.1 := by
  obtain ⟨hm, e⟩ := h p q
  have h0 : n • cell (F.X p).1 (G.X q).1 ρ hm = 0 :=
    (congrArg (n • ·) e.symm).trans (congrArg Subtype.val (congrFun (congrFun hz p) q))
  exact (cell_eq_zero_iff (hm := Submodule.smul_mem _ n hm)).1 ((cell_smul n hm).trans h0)

end Ladders

section Saddles

/-- The two saddles that part the uprights `1, 1` and join them again. -/
abbrev saddles : Cell 2 :=
  foamCell (some oneOne) [] (.create lower) [] * foamCell (some oneOne) [] (.annihilate lower) []

/-- No multiple of the identity of the uprights `1, 1` vanishes. -/
theorem smul_one_notMem {n : ℤ} (hn : n ≠ 0) :
    n • (1 : Cell 2) ∉ foamIdeal (some oneOne) [] [] := by
  intro h
  have hd : foamCell (some oneOne) [] (.dot 1) [] - foamCell (some oneOne) [] (.dot 0) [] ∈
      foamCells (some oneOne) [] [] :=
    sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)
  refine smul_dots_notMem hn (foamIdeal_le_zeroIdeal ?_)
  have h' := mul_mem_ideal_of_mem_cells h hd
  rwa [smul_mul_assoc, one_mul] at h'

/-- No multiple of the two saddles vanishes. -/
theorem smul_saddles_notMem {n : ℤ} (hn : n ≠ 0) :
    n • saddles ∉ foamIdeal (some oneOne) [] [] := by
  intro h
  have hs : _ ∈ foamIdeal (some oneOne) [] [] := mem_foamIdeal
    (Or.inr (Or.inl (LocalRelation.saddle (x := some oneOne) lower oneOne rfl rfl rfl)))
    (sub_mem (mul_mem_cells (foamCell_mem_of_eq (t := iShape) rfl rfl)
      (foamCell_mem_of_eq rfl rfl)) (sub_mem (foamCell_mem_of_eq rfl rfl)
        (foamCell_mem_of_eq rfl rfl)))
  refine smul_dots_notMem hn (foamIdeal_le_zeroIdeal ?_)
  have h' := sub_mem h (zsmul_mem hs n)
  rwa [smul_sub, sub_sub_cancel] at h'

/-- The bubble of `F E` at the weight zero. -/
abbrev bubble : SlCell 2 := KacMoody.bubbleCCW ℤ (slRoot 2) 0 0 0

/-- Both numberings give the bubble the two saddles up to sign, with opposite signs. -/
theorem diagramFoam_bubble (front : Bool) : diagramFoam front (some oneOne) bubble =
    (((bif front then 1 else -1 : ℤˣ) * slBubble ℤ 2 0 0 : ℤˣ) : ℤ) • saddles := by
  have hn : nodeFrom front (0 : Fin (2 - 1)) = 0 := Subsingleton.elim (α := Fin 1) _ _
  have e : bubble = FreeAlgebra.ι ℤ ([], KacMoody.Gen.unit 0 0, []) *
      FreeAlgebra.ι ℤ ([], KacMoody.Gen.lcounit 0 0, []) := by
    rw [bubble, KacMoody.bubbleCCW, pow_zero, mul_one]
    rfl
  have h₁ : sourceFoam front (KacMoody.Gen.unit (0 : Fin (2 - 1)) 0) (some oneOne) =
      foamCell (some oneOne) [] (.create lower) [] := by
    change (1 : ℤ) • (-1 : ℤ) ^ ((oneOne (Step.right ((1, nodeFrom front 0) : Step 2)) : ℕ) + 1) •
      foamCell (some oneOne) [] (.create (-1, nodeFrom front 0)) [] = _
    rw [hn, one_smul]
    exact one_smul ℤ _
  have h₂ : sourceFoam front (KacMoody.Gen.lcounit (0 : Fin (2 - 1)) 0) (some oneOne) =
      (((bif front then 1 else -1 : ℤˣ) * slBubble ℤ 2 0 0 : ℤˣ) : ℤ) •
        foamCell (some oneOne) [] (.annihilate lower) [] := by
    change (((bif front then 1 else -1 : ℤˣ) ^ (0 + 1 : ℤ) * slBubble ℤ 2 0 0 : ℤˣ) : ℤ) •
      foamCell (some oneOne) [] (.annihilate (-1, nodeFrom front 0)) [] = _
    rw [hn, zero_add, zpow_one]
    rfl
  rw [e, map_mul, diagramFoam_gen, diagramFoam_gen, h₁, h₂, mul_smul_comm]

/-- The two saddles have degree `2`. -/
theorem saddles_mem_cellsDeg : saddles ∈ cellsDeg (some oneOne) [] [] 2 := by
  have h₁ : foamCell (some oneOne) [] (.create lower) [] ∈ cellsDeg (some oneOne) [] iShape 1 :=
    foamCell_mem_cellsDeg rfl rfl fun ℓ hℓ => by
      obtain rfl : oneOne = ℓ := Option.some.inj hℓ
      decide
  have h₂ : foamCell (some oneOne) [] (.annihilate lower) [] ∈ cellsDeg (some oneOne) iShape [] 1 :=
    foamCell_mem_cellsDeg rfl rfl fun ℓ hℓ => by
      obtain rfl : oneOne = ℓ := Option.some.inj hℓ
      decide
  exact ⟨mul_mem_cells h₁.1 h₂.1,
    mem_homogeneousPart_of_eq (mul_mem_homogeneousPart h₁.2 h₂.2) one_add_one_eq_two⟩

end Saddles

section Numbering

variable {a : Foam 2} {s t : ℤ} {F G : a ⟶ a}

/-- The nonempty sums of copies of the ladder without rungs with the shift `s`. -/
def IsTrivialLadder (s : ℤ) (F : a ⟶ a) : Prop :=
  (∀ p, (F.X p).1.1 = [] ∧ (F.X p).2 = s) ∧ Nonempty F.ι

theorem isTrivialLadder_ladderSum (ha : Foam.labelsOf a = some oneOne) (s : ℤ) :
    IsTrivialLadder s (Foam.ladderSum a a [] s) :=
  ⟨fun p => ⟨((ladderSum_spec _ _).2.1 p).1, ((ladderSum_spec _ _).2.1 p).2.1⟩,
    (ladderSum_spec _ _).2.2 ⟨rfl, by simp [ha]⟩⟩

theorem IsTrivialLadder.comp (hF : IsTrivialLadder s F) (hG : IsTrivialLadder t G) :
    IsTrivialLadder (s + t) (F ≫ G) := by
  obtain ⟨hF, ⟨p⟩⟩ := hF
  obtain ⟨hG, ⟨q⟩⟩ := hG
  exact ⟨fun x => ⟨congrArg₂ (· ++ ·) (hG x.2).1 (hF x.1).1,
    congrArg₂ (· + ·) (hF x.1).2 (hG x.2).2⟩, ⟨(p, q)⟩⟩

/-- Different multiples of a foam without torsion give different matrices. -/
theorem eq_of_smul_matrix_eq (ha : Foam.labelsOf a = some oneOne) (hF : IsTrivialLadder s F)
    (hG : IsTrivialLadder t G) {ρ : Cell 2} (hρ : ρ ∈ cellsDeg (some oneOne) [] [] (s - t))
    (h0 : ∀ n : ℤ, n ≠ 0 → n • ρ ∉ foamIdeal (some oneOne) [] []) {n n' : ℤ}
    (h : n • Foam.matrix ρ F G = n' • Foam.matrix ρ F G) : n = n' := by
  by_contra hn
  obtain ⟨hF, ⟨p⟩⟩ := hF
  obtain ⟨hG, ⟨q⟩⟩ := hG
  have hr : Rep (Foam.matrix ρ F G) fun _ _ => ρ := rep_matrix fun p q => by
    refine ⟨?_, mk_mem_grading_deg Gen.degree
      (fun x u v ρ h _ => relations_homogeneous x u v ρ h) _ ?_⟩
    · rw [(hF p).1, (hG q).1, ha]
      exact hρ.1
    · rw [(hF p).2, (hG q).2]
      exact hρ.2
  have h' := smul_mem_foamIdeal hr (n := n - n') (by rw [sub_smul, h, sub_self]) p q
  rw [(hF p).1, (hG q).1, ha] at h'
  exact h0 _ (sub_ne_zero.2 hn) h'

variable {Φ : Pseudofunctor (UdotSl ℤ 2) (Foam 2)}

/-- **A 2-functor numbered from the back is not numbered from the front**, although both numberings
give every word the same ladder.

The isomorphisms of the empty word with the shift `s` for the two numberings would differ by an
integer `r s`. Identities give `r 0 = 1`, composition `r 1 * r 1 = r 2`, and the bubble, whose foams
are opposite, `r 0 = -r 2`. -/
theorem not_hasFoamationValues (h : HasFoamationValues false 2 Φ) :
    ¬HasFoamationValues true 2 Φ := by
  intro h'
  obtain ⟨κ, hκ⟩ := (hasFoamationValues_iff.1 h).2.2
  obtain ⟨ι, hι⟩ := (hasFoamationValues_iff.1 h').2.2
  have ha : Foam.labelsOf (Φ.obj (UdotSl.obj 2 0)) = some oneOne := by
    rw [h.obj_eq]
    exact ofWeight_eq_some_iff.2 ⟨by decide, by decide⟩
  have hL := isTrivialLadder_ladderSum ha
  have h1 (s : ℤ) : (1 : Cell 2) ∈ cellsDeg (some oneOne) [] [] (s - s) :=
    ⟨one_mem_cells _ _, mem_homogeneousPart_of_eq one_mem_homogeneousPart (sub_self s).symm⟩
  have hr : ∀ s, ∃ r : ℤ, (κ [] 0 0 rfl s).hom = r • (ι [] 0 0 rfl s).hom := fun s => by
    obtain ⟨r, e⟩ := exists_eq_smul_id ((ι [] 0 0 rfl s).inv ≫ (κ [] 0 0 rfl s).hom)
    exact ⟨r, by rw [(Iso.inv_comp_eq _).1 e, Preadditive.comp_zsmul, Category.comp_id]⟩
  choose r hr using hr
  have h₀ : 1 = r 0 := by
    have e₁ := (Iso.inv_comp_eq _).1 (hι.id 0)
    have e₂ := (Iso.inv_comp_eq _).1 (hκ.id 0)
    rw [hr] at e₂
    have e := e₁.symm.trans e₂
    rw [Preadditive.zsmul_comp, ← Preadditive.comp_zsmul, cancel_epi] at e
    exact eq_of_smul_matrix_eq ha (hL 0) ⟨fun _ => ⟨rfl, rfl⟩, ⟨PUnit.unit⟩⟩ (h1 0)
      (fun n hn => smul_one_notMem hn) ((one_smul _ _).trans e)
  have h₁ : r 1 * r 1 = r 2 := by
    have c₁ := (Iso.inv_comp_eq _).1 (hι.comp [] [] 0 0 0 rfl rfl 1 1)
    have c₂ := (Iso.inv_comp_eq _).1 (hκ.comp [] [] 0 0 0 rfl rfl 1 1)
    have e : (κ ([] ++ []) 0 0 rfl (1 + 1)).hom = r 2 • (ι ([] ++ []) 0 0 rfl (1 + 1)).hom := hr 2
    rw [e, hr, zsmul_whiskerRight, whiskerLeft_zsmul] at c₂
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp] at c₂
    have c := (congrArg (fun η => r 1 • r 1 • η) c₁).symm.trans c₂
    rw [smul_smul, ← Preadditive.comp_zsmul, ← Preadditive.comp_zsmul] at c
    exact eq_of_smul_matrix_eq ha (hL 2) ((hL 1).comp (hL 1)) (h1 2)
      (fun n hn => smul_one_notMem hn) ((cancel_epi _).1 c)
  have h₂ : r 0 = -r 2 := by
    have hγ : bubble ∈ SkewHowe.uCells 0 [] [] := KacMoody.bubbleCCW_mem_cells 0 0 0
    have hd : bubble ∈ PreCell.homogeneousPart ℤ (SkewHowe.uDeg 2) (2 - 0) :=
      mem_homogeneousPart_of_eq (KacMoody.bubbleCCW_mem_homogeneousPart 0 0 0) rfl
    have hb := SkewHowe.rep_wordDiagram (lam := 0) (mu := 0) (hx := rfl) (hy := rfl) hγ hd
    have b₁ := (Iso.inv_comp_eq _).1 (map₂_eq_matrix h' ((areImages_iff h'.map₂_add).2 hι) hb)
    have b₂ := (Iso.inv_comp_eq _).1 (map₂_eq_matrix h ((areImages_iff h.map₂_add).2 hκ) hb)
    have hw (front : Bool) : ofWeight 2 (weightFrom front (0 : Fin (2 - 1) → ℤ)) = some oneOne :=
      ofWeight_eq_some_iff.2 (by cases front <;> exact ⟨by decide, by decide⟩)
    rw [hw, diagramFoam_bubble, matrix_smul] at b₁ b₂
    rw [hr, hr, Preadditive.comp_zsmul, b₁, Preadditive.zsmul_comp, ← Preadditive.comp_zsmul,
      ← Preadditive.comp_zsmul, Units.smul_def, Units.smul_def, smul_smul, smul_smul] at b₂
    have e := eq_of_smul_matrix_eq ha (hL 2) (hL 0) saddles_mem_cellsDeg
      (fun n hn => smul_saddles_notMem hn) ((cancel_epi (ι [] 0 0 rfl 2).hom).1 b₂)
    rcases Int.units_eq_one_or (slBubble ℤ 2 0 0) with hu | hu <;> rw [hu] at e <;>
      simpa [neg_eq_iff_eq_neg] using e
  nlinarith

end Numbering

end FurtherNotions.Foamation
