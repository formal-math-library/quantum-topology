/-
The diagram of the box of a vertex on the words of its points.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.RowWindows
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackValue
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackWords
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.TopWindows
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.VertexStep

/-!
# The box of a vertex on words of points

The rows of a vertex at the end of the move are the two sheets of the loop beside the legs below
the crossing, the corners and legs above it and the legs with their windows on top. For bracketed
rows with these words, a value of the lanes and a value of the caps of the corners, the box
of the vertex holds a diagram from nothing to the top row whose value is the coupon, the cups of
the chords, the two values and the change of brackets.

## Main results

* `LatticeConjectures.Skein.ThickGraph.flatMap_legWindow_eq_ofFn`: the points of the top row
  are the windows of the legs.
* `LatticeConjectures.Skein.StackProfile.exists_vertexStack`: the diagram and its value.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB RibbonDiagramB
open LatticeConjectures.Skein.LabelledLanes
open LatticeConjectures.Modular (IsCups capEval create)
open scoped CategoryTheory.Prod

noncomputable section

namespace LatticeConjectures.Skein

universe u w v m

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {P : Type*} [DecidableEq P] {L : PlaquetteCurves Γ P} {p : P}
  {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

namespace ThickGraph

variable (G : ThickGraph Γ) {v : V} {M : Type m} {S : M → C} {s : M} {up : E → Bool} {col : E → M}

omit [DecidableEq V] [DecidableEq P] in
/-- The legs of a vertex are its darts. -/
theorem mem_legDarts (hΓ : Γ.IsTrivalent) {d : D} : d ∈ G.legDarts v ↔ Γ.vert d = v := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [legDarts, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp [Γ.vert_rot_apply, G.vert_base]
  · rcases hΓ.eq_or_eq_or_eq_of_vert_eq (r := G.base v) (d := d)
      (h.trans (G.vert_base v).symm) with e | e | e <;> simp [legDarts, e]

omit [DecidableEq V] in
/-- The two sheets of a loop at a vertex hold its points there. -/
theorem mem_loopWords {a : WordLabel L} :
    a ∈ (loopWord L p (G.base v) false).map Sum.inl ++ (loopWord L p (G.base v) true).map Sum.inl ↔
      ∃ q : LoopEnd L p v, a = wordIncl (Sum.inl q) := by
  simp only [List.mem_append, List.mem_map, mem_loopWord, G.vert_base]
  constructor
  · rintro (⟨q, ⟨hv, -, hp⟩, rfl⟩ | ⟨q, ⟨hv, -, hp⟩, rfl⟩) <;> exact ⟨⟨q, hp, hv⟩, rfl⟩
  · rintro ⟨q, rfl⟩
    cases h : q.1.2.2.1
    · exact Or.inl ⟨q.1, ⟨q.2.2, h, q.2.1⟩, rfl⟩
    · exact Or.inr ⟨q.1, ⟨q.2.2, h, q.2.1⟩, rfl⟩

omit [DecidableEq V] in
/-- The windows of the legs hold the points that are not capped. -/
theorem wordIncl_mem_legWindows {i : StackLabel L p v} :
    wordIncl i ∈ (G.legDarts v).flatMap (G.legWindow L p) ↔ i.corner = false := by
  rw [List.mem_flatMap]
  rcases i with ⟨q, hp, hv⟩ | ⟨d, hd⟩
  · constructor
    · rintro ⟨d, -, h⟩
      rcases G.mem_legWindow.1 h with ⟨q', -, -, hc, he⟩ | he
      · obtain rfl : q = q' := Sum.inl.inj he
        exact hc
      · simp [wordIncl] at he
    · intro hc
      exact ⟨q.1, (G.mem_legDarts L.trivalent).2 hv,
        G.mem_legWindow.2 (Or.inl ⟨q, hp, rfl, hc, rfl⟩)⟩
  · exact ⟨fun _ => rfl,
      fun _ => ⟨d, (G.mem_legDarts L.trivalent).2 hd, G.mem_legWindow.2 (Or.inr rfl)⟩⟩

omit [DecidableEq V] in
/-- The points of the top row from left to right are the windows of the legs. -/
theorem flatMap_legWindow_eq_ofFn :
    (G.legDarts v).flatMap (G.legWindow L p) =
      List.ofFn fun j => wordIncl (G.topLabelAt L p v j).1 := by
  let pt : WordLabel L → Unit × Bool := G.wordPoint () (fun _ => true) fun _ => ()
  have hsub : ((G.legDarts v).flatMap (G.legWindow L p)).Sublist (G.highWord L p pt v) :=
    List.Sublist.flatMap_right _ fun d _ => List.sublist_append_right _ _
  have hpw : ((G.legDarts v).flatMap (G.legWindow L p)).Pairwise
      fun a b => G.wordHigh a < G.wordHigh b :=
    (G.pairwise_highWord (fun _ => rfl) v).sublist hsub
  refine List.Perm.eq_of_pairwise (le := fun a b => G.wordHigh a < G.wordHigh b)
    (fun a b _ _ h h' => absurd h (not_lt.2 h'.le)) hpw
    (List.pairwise_ofFn.2 fun i j hij => by
      rw [wordHigh_wordIncl, wordHigh_wordIncl]; exact G.strictMono_topPosition hij)
    ((List.perm_ext_iff_of_nodup (hpw.imp fun h e => by simp [e] at h)
      (List.nodup_ofFn.2 fun i j h => (G.topLabelAt L p v).injective
        (Subtype.ext (wordIncl_injective h)))).2 fun a => ?_)
  rw [List.mem_ofFn]
  constructor
  · intro ha
    obtain ⟨i, rfl⟩ := G.mem_highWord.1 (hsub.subset ha)
    have hi := (G.wordIncl_mem_legWindows).1 ha
    refine ⟨(G.topLabelAt L p v).symm ⟨i, ?_⟩, by rw [Equiv.apply_symm_apply]⟩
    rcases i with q | d
    exacts [hi, trivial]
  · rintro ⟨j, rfl⟩
    refine (G.wordIncl_mem_legWindows).2 ?_
    obtain ⟨⟨q | d, hi⟩, hj⟩ : ∃ i, G.topLabelAt L p v j = i := ⟨_, rfl⟩ <;> rw [hj]
    exacts [hi, rfl]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] [DecidableEq V] in
/-- A row with the windows of the legs shows the entries of the top row. -/
theorem ends_labelRow_eq_topRow {W' : FreeMonoidalCategory (WordLabel L)}
    (hW' : labels W' = (G.legDarts v).flatMap (G.legWindow L p)) :
    ends (labelRow (pointLabel S (G.wordPoint s up col)) W') =
      ends (G.topRow L p v (S s) true up fun e => S (col e)) := by
  rw [ends_labelRow, hW', G.flatMap_legWindow_eq_ofFn, List.map_ofFn, topRow]
  refine Eq.trans ?_ (show _ = ([] : List (C × Bool)) ++ _ from rfl).symm
  rw [List.nil_append, ends_listRow]
  exact congrArg List.ofFn (funext fun j => G.pointLabel_wordPoint S s up col _)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [DecidableEq V] [DecidableEq P]
  [MonoidalCategory C] [RightRigidCategory C] [Category.{v} C] in
/-- The points of the top row are those of the rows that are not on corners. -/
theorem boundary_topRow_pts {K : StackProfile}
    (hK : ∀ i : TopLabel L p v, K.across (G.topPlace L p v i) = G.topPosition i.1) (X : C)
    (dir : Bool) (up' : E → Bool) (col' : E → C) :
    (boundary (G.topRow L p v X dir up' col')).pts =
      (fun i : StackLabel L p v => K.topPoint G X dir up' col' i) '' {i | i.corner = false} := by
  ext a
  rw [G.mem_boundary_topRow hK]
  constructor
  · rintro ⟨⟨q | d, hi⟩, rfl⟩
    · exact ⟨Sum.inl q, hi, rfl⟩
    · exact ⟨Sum.inr d, rfl, rfl⟩
  · rintro ⟨q | d, hi, rfl⟩
    · exact ⟨⟨Sum.inl q, hi⟩, rfl⟩
    · exact ⟨⟨Sum.inr d, trivial⟩, rfl⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] [DecidableEq V] in
/-- Read as names, a part of the word below the crossing is in the order of the positions. -/
theorem pairwise_lowPosition {lab : WordLabel L → StackLabel L p v}
    (hlab : ∀ i, lab (wordIncl i) = i) {l : List (WordLabel L)}
    (hl : l.Sublist (G.lowWord L p v)) :
    l.Pairwise fun a b => G.lowPosition (lab a) < G.lowPosition (lab b) := by
  have hlow : ∀ x ∈ G.lowWord L p v, G.lowPosition (lab x) = G.wordLow x := fun x hx => by
    obtain ⟨i, rfl⟩ := G.mem_lowWord.1 hx
    rw [hlab, G.wordLow_wordIncl]
  exact ((G.pairwise_lowWord v).sublist hl).imp_of_mem fun ha hb h => by
    rwa [hlow _ (hl.subset ha), hlow _ (hl.subset hb)]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] [DecidableEq V] in
/-- Read as names, the word above the crossing is in the order of the positions. -/
theorem pairwise_topPosition {lab : WordLabel L → StackLabel L p v}
    (hlab : ∀ i, lab (wordIncl i) = i) :
    (G.highWord L p (G.wordPoint s up col) v).Pairwise
      fun a b => G.topPosition (lab a) < G.topPosition (lab b) :=
  (G.pairwise_highWord (fun _ => rfl) v).imp_of_mem fun {a b} ha hb h => by
    obtain ⟨i, rfl⟩ := G.mem_highWord.1 ha
    obtain ⟨j, rfl⟩ := G.mem_highWord.1 hb
    rwa [hlab, hlab, ← G.wordHigh_wordIncl, ← G.wordHigh_wordIncl]

end ThickGraph

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The evaluation of two empty rows followed by the unitor is the identification with the
unit. -/
theorem rowEval_unit_comp_leftUnitor :
    (rowEval (C := C) (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit)).hom ≫
        ((λ_ (𝟙_ C)).hom :
          obj (C := C) (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit) ⟶ 𝟙_ C) =
      eqToHom ((Boundary.evalObj_empty_tensor _).trans Boundary.evalObj_empty) := by
  change (eqToHom (congrArg tensorList (map_ptObj_pointList_boundary
    (FreeMonoidalCategory.unit.tensor (FreeMonoidalCategory.unit : FreeMonoidalCategory
      (C × Bool))))) ≫
    ((λ_ (𝟙_ C)).symm ≪≫ (Iso.refl (𝟙_ C) ⊗ᵢ Iso.refl (𝟙_ C))).hom) ≫ (λ_ (𝟙_ C)).hom = _
  rw [show ((λ_ (𝟙_ C)).symm ≪≫ (Iso.refl (𝟙_ C) ⊗ᵢ Iso.refl (𝟙_ C))).hom = (λ_ (𝟙_ C)).inv by
    simp]
  exact ((Category.assoc _ _ _).trans (congrArg (eqToHom _ ≫ ·) (Iso.inv_hom_id _))).trans
    (Category.comp_id _)

namespace StackProfile

/-- **The stack of a vertex on rows of words.** For rows with the words of the vertex, with
cups of the chords in the two sheets, a value of the lanes and a value of the caps, the box holds
a diagram from nothing to the top row with the figure of the three layers, whose value is the
coupon, the cups, the two values and the change of brackets. -/
theorem exists_vertexStack (K : StackProfile) (G : ThickGraph Γ) {v : V}
    (hθ : TensorCat.IsRibbon θ) (hK : 17 / 16 < K.upright 1)
    (hplace : ∀ i : TopLabel L p v, K.across (G.topPlace L p v i) = G.topPosition i.1)
    {M : Type m} {S : M → C} (s : M) (up : E → Bool) (col : E → M)
    (φ : ∀ v, 𝟙_ C ⟶ G.coupColour up (fun e => S (col e)) v)
    {Xb Xt WC W W' : FreeMonoidalCategory (WordLabel L)}
    (hXb : labels Xb = (loopWord L p (G.base v) false).map Sum.inl)
    (hXt : labels Xt = (loopWord L p (G.base v) true).map Sum.inl)
    (hWC : labels WC = (G.legDarts v).map fun d => Sum.inr (d, true))
    (hW : labels W = G.highWord L p (G.wordPoint s up col) v)
    (hW' : labels W' = (G.legDarts v).flatMap (G.legWindow L p))
    {fB fT}
    (hfB : IsCups (obj := fun a => TangleB.RibbonCat.signedObj
        (pointLabel S (G.wordPoint s up col) a)) wordChord
      (pointCupAt θ S (G.wordPoint_chord s up col)) (labels Xb) fB)
    (hfT : IsCups (obj := fun a => TangleB.RibbonCat.signedObj
        (pointLabel S (G.wordPoint s up col) a)) wordChord
      (pointCupAt θ S (G.wordPoint_chord s up col)) (labels Xt) fT)
    {F : labelObj (pointLabel S (G.wordPoint s up col)) ((Xb.tensor Xt).tensor WC) ⟶
      labelObj (pointLabel S (G.wordPoint s up col)) W}
    (hF : IsLaneValue (pointLabel S (G.wordPoint s up col)) hθ G.wordRank
      ((Xb.tensor Xt).tensor WC) W F)
    {κ : labelObj (pointLabel S (G.wordPoint s up col)) W ⟶
      labelObj (pointLabel S (G.wordPoint s up col)) W'}
    (hκ : IsCapValue (pt := pointLabel S (G.wordPoint s up col)) wordPartner
      (capEval (pointCap θ S) (G.wordPoint_partner s up col)) W W' κ) :
    ∃ (hC : G.coupColour up (fun e => S (col e)) v =
        tensorList (endObjs (labelRow (pointLabel S (G.wordPoint s up col)) WC)))
      (hT : ends (labelRow (pointLabel S (G.wordPoint s up col)) W') =
        ends (G.topRow L p v (S s) true up fun e => S (col e)))
      (Λ : Diagram (boundary (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit))
        (boundary (G.topRow L p v (S s) true up fun e => S (col e)))),
      Λ.figure.map (K.stackBox G v) =
          G.lowLayer L p (S s) true up (fun e => S (col e)) φ v ⊔
            G.crossLayer L p (S s) true up (fun e => S (col e)) v ⊔
              G.topLayer L (K.upright 1) p (S s) true up (fun e => S (col e)) v ∧
      ∀ hA hB, Λ.presentedVal hθ hA hB =
        (rowEval (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit)).hom ≫
          ((λ_ (𝟙_ C)).hom ≫ (φ v ≫ eqToHom hC ≫ (rowIso _).hom) ≫
            create (q := (labelObj (pointLabel S (G.wordPoint s up col)) Xb,
                labelObj (pointLabel S (G.wordPoint s up col)) Xt))
              ((fB ≫ (flatten _ Xb).inv) ×ₘ (fT ≫ (flatten _ Xt).inv))
              (labelObj (pointLabel S (G.wordPoint s up col)) WC) ≫
            F ≫ κ ≫ (rowTransport hT).hom :
            obj (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit) ⟶
              obj (G.topRow L p v (S s) true up fun e => S (col e))) ≫
          (rowEval (G.topRow L p v (S s) true up fun e => S (col e))).inv := by
  classical
  have : Nonempty (StackLabel L p v) := ⟨Sum.inr ⟨G.base v, G.vert_base v⟩⟩
  set lab : WordLabel L → StackLabel L p v := Function.invFun wordIncl
  have hlab : ∀ i, lab (wordIncl i) = i := Function.leftInverse_invFun wordIncl_injective
  -- the stack
  obtain ⟨BC, hB, DC, Y, D₁, D₂, D₁₂, D₃, Λ, hBC, hval, hYc, hY, hT, hS, hS', hD₂, h0, hann,
      hplane, hcrit, hone, hlegs, hends, hfig⟩ :=
    K.exists_stackDiagram G (Finite.equivFin (StackLabel L p v)).symm hθ L.trivalent hK hplace
      (S s) true up (fun e => S (col e)) φ
  have hY' : Y.pts = range fun i : StackLabel L p v =>
      K.topPoint G (S s) true up (fun e => S (col e)) i :=
    hY.trans (K.boundary_stackLanes_one (G := G) _ _)
  have hZ := G.boundary_topRow_pts hplace (S s) true up fun e => S (col e)
  -- the words of the three rows
  have hAC : labels ((Xb.tensor Xt).tensor WC) = G.lowWord L p v := by
    simp only [labels, hXb, hXt, hWC, ThickGraph.lowWord, List.append_assoc] at *
  have hsubA : (labels (Xb.tensor Xt)).Sublist (G.lowWord L p v) :=
    hAC ▸ List.sublist_append_left _ _
  have hsubC : (labels WC).Sublist (G.lowWord L p v) :=
    hAC ▸ List.sublist_append_right _ _
  have hpair := fun {l : List (WordLabel L)} => G.pairwise_lowPosition hlab (l := l)
  have hsub : (labels W').Sublist (labels W) := by
    rw [hW, hW', ThickGraph.highWord]
    exact List.Sublist.flatMap_right _ fun d _ => List.sublist_append_right _ _
  have hlW : (labels W).Pairwise fun a b => G.topPosition (lab a) < G.topPosition (lab b) :=
    hW ▸ G.pairwise_topPosition hlab
  have hmW' : ∀ i : StackLabel L p v, wordIncl i ∈ labels W' ↔ i.corner = false :=
    fun i => hW' ▸ G.wordIncl_mem_legWindows
  obtain ⟨eC, eZ, hmain⟩ := presentedVal_stackContent (lab := lab) (lbl := wordIncl)
    (pt := G.wordPoint s up col) (σ := wordPartner) (τ := wordChord) (rank := G.wordRank) hθ
    (le_trans (by norm_num) hK.le) hB hYc (isCentred_boundary _) hBC hY' hZ hT hS hS' hD₂ h0 hann
    hplane hcrit hone hlegs hends hlab (G.pointLabel_wordPoint S s up col)
    (G.wordPoint_partner s up col) (G.wordPoint_chord s up col)
    (fun q hc => ⟨⟨(Modular.pointCurve_joinPoint _).trans q.2.1,
      by rw [(joinPoint_corner hc).1]; exact q.2.2⟩, rfl⟩)
    (fun q => ⟨⟨(Modular.pointCurve_chord _).trans q.2.1,
      (L.chord_vert _).trans q.2.2⟩, rfl⟩)
    (fun i j h => wordIncl_injective
      (List.inj_on_of_nodup_map (G.nodup_map_wordRank v) (G.mem_lowWord.2 ⟨i, rfl⟩)
        (G.mem_lowWord.2 ⟨j, rfl⟩) h))
    (fun i j h => G.wordRank_lt_of_level_lt (by rwa [wordLevel_wordIncl, wordLevel_wordIncl]))
    (hpair hsubA) (fun a => by
      rw [← G.mem_loopWords, ← hXb, ← hXt]
      rfl)
    (hpair hsubC)
    (fun a => by
      rw [hWC, List.mem_map]
      exact ⟨fun ⟨d, hd, h⟩ => ⟨⟨d, (G.mem_legDarts L.trivalent).1 hd⟩, h.symm⟩,
        fun ⟨d, h⟩ => ⟨d.1, (G.mem_legDarts L.trivalent).2 d.2, h.symm⟩⟩)
    hlW (fun a => by rw [hW, G.mem_highWord, mem_range]; exact exists_congr fun i => eq_comm)
    hsub hmW' hfB hfT hF hκ
  obtain ⟨hC, hφ⟩ := exists_eq_rowComparison_of_arrow (φ := φ v) hval eC
  refine ⟨hC, G.ends_labelRow_eq_topRow hW', Λ, hfig, fun hA hZc => ?_⟩
  refine (hmain _ hφ).trans ?_
  have hZ' : (rowComparison (boundary (G.topRow L p v (S s) true up fun e => S (col e)))
      (labelRow (pointLabel S (G.wordPoint s up col)) W') eZ).inv =
      (rowTransport (G.ends_labelRow_eq_topRow (S := S) (s := s) (up := up) (col := col)
        hW')).hom ≫
        (rowEval (G.topRow L p v (S s) true up fun e => S (col e))).inv := by
    simp [rowComparison, rowEval, rowTransport]
  rw [hZ', ← rowEval_unit_comp_leftUnitor]
  exact (by intros; simp only [Category.assoc] : ∀ {A B X₁ X₂ X₃ X₄ X₅ X₆ X₇ : C} (a : A ⟶ B)
    (b : B ⟶ X₁) (c : X₁ ⟶ X₂) (d : X₂ ⟶ X₃) (e : X₃ ⟶ X₄) (f : X₄ ⟶ X₅) (g : X₅ ⟶ X₆)
    (h : X₆ ⟶ X₇), (a ≫ b) ≫ c ≫ d ≫ e ≫ f ≫ g ≫ h =
      a ≫ (b ≫ c ≫ d ≫ e ≫ f ≫ g) ≫ h) _ _ _ _ _ _ _ _

end StackProfile

end LatticeConjectures.Skein
