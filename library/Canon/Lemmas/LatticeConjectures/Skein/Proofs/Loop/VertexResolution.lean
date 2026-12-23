/-
The vertices of a moved loop resolved: roots that come in.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.BandEnds
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.EndMaps
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.RowWindows
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.SplitWords
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.VertexSum
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.WordStack

/-!
# The vertices of a moved loop resolved

At a vertex the stack of the moved loop and the state has one value for all choices of junctions on
the bands. Followed by the maps at the three legs for a choice, it is the combination of the
coupons of the local configurations with the entries of the kernel of the net and the ratios of
the fusion weights. This file treats the vertices at which the root comes in.

## Main results

* `LatticeConjectures.Skein.ThickGraph.exists_windowEnds_eq`: the maps at a vertex leg by leg.
* `LatticeConjectures.Skein.ThickGraph.exists_endMap_eq_legEnd`,
  `LatticeConjectures.Skein.ThickGraph.exists_endMap_eq_rootEnd`: the maps at the two kinds of leg.
* `LatticeConjectures.Skein.ThickGraph.exists_isCups_loopWord`: the cups of the two sheets.
* `LatticeConjectures.Skein.ThickGraph.exists_vertexResolution_incoming`: the resolution.
-/

open CategoryTheory MonoidalCategory Limits CombinatorialMapB FusionTheory RibbonGraphB
  RibbonDiagramB
open LatticeConjectures.Skein.LabelledLanes
open scoped CategoryTheory.Prod

noncomputable section

namespace LatticeConjectures.Skein

open LatticeConjectures.Modular

universe u v w t

namespace ThickGraph

section Windows

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  (G : ThickGraph Γ) {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {n : E → ℕ} (a : ∀ e, Fin (n e) → C × Bool) (up : E → Bool) (col : E → C)

/-- **The maps at a vertex, leg by leg**, read on a row with the same entries in which the two
outer groups are bracketed to the left and the last leg is split. -/
theorem exists_windowEnds_eq (v : V) {d₀ d₁ d₂ : D} (hlegs : G.legDarts v = [d₀, d₁, d₂])
    {U₀ U₁ Ud Up : FreeMonoidalCategory (C × Bool)} (h₀ : ends U₀ = ends (listRow (G.endList a d₀)))
    (h₁ : ends U₁ = ends (listRow (G.endList a d₁)))
    (h₂ : ends (Ud.tensor Up) = ends (listRow (G.endList a d₂)))
    (h : ends (((U₀.tensor U₁).tensor Ud).tensor Up) =
      ends ((G.windowRow a v 0).tensor ((G.windowRow a v 1).tensor (G.windowRow a v 2))))
    (f : ∀ d, obj (listRow (G.endList a d)) ⟶
      obj (FreeMonoidalCategory.of (G.legEnd up col d))) :
    ∃ e, (rowTransport h).hom ≫ G.windowEnds a up col f v ≫ eqToHom (G.obj_vertexRow up col v) =
      ((α_ (obj U₀ ⊗ obj U₁) (obj Ud) (obj Up)).hom ≫
        (α_ (obj U₀) (obj U₁) (obj Ud ⊗ obj Up)).hom) ≫
        (((rowTransport h₀).hom ≫ f d₀) ⊗ₘ
          (((rowTransport h₁).hom ≫ f d₁) ⊗ₘ ((rowTransport h₂).hom ≫ f d₂))) ≫ eqToHom e := by
  simp only [legDarts, List.cons.injEq, and_true] at hlegs
  obtain ⟨rfl, rfl, rfl⟩ := hlegs
  refine ⟨G.obj_vertexRow up col v, ?_⟩
  have hm : ends (((U₀.tensor U₁).tensor Ud).tensor Up) =
      ends (U₀.tensor (U₁.tensor (Ud.tensor Up))) := by simp [ends]
  have h' : ends (U₀.tensor (U₁.tensor (Ud.tensor Up))) =
      ends ((G.windowRow a v 0).tensor ((G.windowRow a v 1).tensor (G.windowRow a v 2))) :=
    hm.symm.trans h
  have hα : (rowTransport hm).hom = ((α_ (obj U₀ ⊗ obj U₁) (obj Ud) (obj Up)).hom ≫
      (α_ (obj U₀) (obj U₁) (obj Ud ⊗ obj Up)).hom) :=
    (rowMap_eq_rowTransport ((α_ (U₀.tensor U₁) Ud Up).hom ≫
      (α_ U₀ U₁ (Ud.tensor Up)).hom) hm).symm
  have ht : (rowTransport h').hom = ((rowTransport h₀).hom ⊗ₘ
      ((rowTransport h₁).hom ⊗ₘ (rowTransport h₂).hom)) :=
    (rowTransport_tensor h₀ ((congrArg₂ (· ++ ·) h₁ h₂)) h').trans
      (congrArg (_ ⊗ₘ ·) (rowTransport_tensor h₁ h₂ _))
  rw [← rowTransport_trans hm h', hα, ht, windowEnds]
  have key : ∀ {X A A' A'' B₁ B₂ B₁' B₂' B₁'' B₂'' Z : C} (al : X ⟶ A ⊗ (B₁ ⊗ B₂))
      (t₀ : A ⟶ A') (t₁ : B₁ ⟶ B₁') (t₂ : B₂ ⟶ B₂') (f₀ : A' ⟶ A'') (f₁ : B₁' ⟶ B₁'')
      (f₂ : B₂' ⟶ B₂'') (z : A'' ⊗ (B₁'' ⊗ B₂'') ⟶ Z),
      (al ≫ (t₀ ⊗ₘ (t₁ ⊗ₘ t₂))) ≫ (f₀ ⊗ₘ (f₁ ⊗ₘ f₂)) ≫ z =
        al ≫ ((t₀ ≫ f₀) ⊗ₘ ((t₁ ≫ f₁) ⊗ₘ (t₂ ≫ f₂))) ≫ z := by
    intros
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
  exact key _ (rowTransport h₀).hom (rowTransport h₁).hom (rowTransport h₂).hom
    (f (Γ.rot (Γ.rot (G.base v)))) (f (Γ.rot (G.base v))) (f (G.base v)) (eqToHom _)

/-- Along the branching a leg starts its ribbon exactly where the branching chooses it. -/
theorem wordPoint_leg {M : Type t} {P : Type*} {L : PlaquetteCurves Γ P} (s : M) {dir : E → D}
    (hb : Γ.IsBranching dir) (col : E → M) (d : D) :
    G.wordPoint (L := L) s (G.alongBranching dir) col (Sum.inr (d, true)) =
      (col (Γ.edge d), decide (dir (Γ.edge d) = d)) := by
  rw [← G.isHead_beq_alongBranching hb]
  simp [wordPoint]

end Windows

section Legs

variable {M D : Type u} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D] {V E F P : Type*}
  [DecidableEq P] [Fintype E] {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ)
  {T : FusionTheory M} {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [HasFiniteBiproducts C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}
  {σ : Splittings B θ S} (ν : σ.Vacuum)
  (pe : ∀ q, (realFunctor T S).obj (pointObj T q) ≅ pointColour S q)
  {L : PlaquetteCurves Γ P} {p : P} {s : M} {b : {dir : E → D // Γ.IsBranching dir}}
  {c : (x : E ⊕ V) → T.SiteBasis Γ x} (htail : G.tail = b.1)
  (k : ∀ e, EdgeChoice b (netBundle L (fun q => decide (q = p)) b.1 T fun _ => s) c e)
  {α : Type u} {pt : α → M × Bool} {wα : Bool → List α} {a₀ : α} {d : D}

/-- **The map at a leg where the band starts**: the two windows beside the label, in the
junction. -/
theorem exists_endMap_eq_legEnd (hd : G.tail (Γ.edge d) = d)
    {e : E} (hde : Γ.edge d = e)
    (hA : ∀ top, (wα top).map pt =
      (bundleWord L (fun q => decide (q = p)) b.1 e top).map
        (Modular.pointLabel L fun _ => s))
    (ha : pt a₀ = (configLabel b.1 c e, true)) :
    ∃ (h : ends (labelRow (pointLabel S pt) (((listTree (wα false)).tensor
        (listTree (wα true))).tensor (FreeMonoidalCategory.of a₀))) =
          ends (listRow (G.endList (G.bandColour L p (S s) true (G.alongBranching b.1)
            fun e => S (T.dartLabel Γ c (b.1 e))) d)))
      (e₁ : labelObj (pointLabel S pt) (FreeMonoidalCategory.of a₀) =
        S (configLabel b.1 c e))
      (e₂ : S (k e).1 = obj (FreeMonoidalCategory.of
        (G.legEnd (G.alongBranching b.1) (fun e => S (k e).1) d))),
      (rowTransport h).hom ≫ G.endMap (G.bandColour L p (S s) true (G.alongBranching b.1)
          fun e => S (T.dartLabel Γ c (b.1 e))) (G.alongBranching b.1) (fun e => S (k e).1)
          (G.choiceTail S L p s htail ν pe k) (G.choiceHead S L p s htail ν pe k) d =
        ((((rowWindow S (hA false)).hom ⊗ₘ (rowWindow S (hA true)).hom) ⊗ₘ eqToHom e₁) ≫
          ν.legEnd pe (bundleWord L (fun q => decide (q = p)) b.1 e) (k e).2) ≫
            eqToHom e₂ := by
  subst hde
  have hH : G.isHead d = false := by simp [isHead, hd]
  have hlist : G.endList (G.bandColour L p (S s) true (G.alongBranching b.1)
      fun e => S (T.dartLabel Γ c (b.1 e))) d =
        List.ofFn (G.bandColour L p (S s) true (G.alongBranching b.1)
          (fun e => S (T.dartLabel Γ c (b.1 e))) (Γ.edge d)) := by
    rw [endList, hH, cond_false]
  have hX : ends (listRow (List.ofFn (G.bandColour L p (S s) true (G.alongBranching b.1)
      (fun e => S (T.dartLabel Γ c (b.1 e))) (Γ.edge d)))) =
      (laneWord L p b.1 s (T.dartLabel Γ c (b.1 (Γ.edge d))) (Γ.edge d)).map
        fun q => (S q.1, q.2) :=
    (ends_listRow _).trans (G.ofFn_bandColour_laneWord S L p s htail _)
  have h₁ : ends (labelRow (pointLabel S pt) (((listTree (wα false)).tensor
      (listTree (wα true))).tensor (FreeMonoidalCategory.of a₀))) =
        ends (listRow (List.ofFn (G.bandColour L p (S s) true (G.alongBranching b.1)
          (fun e => S (T.dartLabel Γ c (b.1 e))) (Γ.edge d)))) := by
    rw [hX, ends_labelRow]
    have he : ∀ top, (wα top).map (pointLabel S pt) =
        ((bundleWord L (fun q => decide (q = p)) b.1 (Γ.edge d) top).map
          (Modular.pointLabel L fun _ => s)).map fun q : M × Bool => (S q.1, q.2) := fun top => by
      rw [← hA top, List.map_map]
      rfl
    simp only [LabelledLanes.labels, labels_listTree, List.map_append, List.map_cons,
      List.map_nil, he, List.append_assoc]
    simp only [pointLabel, ha, configLabel]
  obtain ⟨e, he⟩ := rowTransport_comp_tailWindow S (pt' := id)
    (ptW := Modular.pointLabel L fun _ => s)
    (w := bundleWord L (fun q => decide (q = p)) b.1 (Γ.edge d))
    (g := (T.dartLabel Γ c (b.1 (Γ.edge d)), true)) (List.map_id _) (List.map_id _) rfl
    (hA false) (hA true) hX h₁
  refine ⟨h₁.trans (by rw [hlist]), e,
    by simp [legEnd, hH, alongBranching, htail], ?_⟩
  rw [endMap, dif_neg (by simp [hH]), choiceTail, tailMap]
  simp only [Category.assoc]
  rw [← Category.assoc (rowTransport _).hom,
    rowTransport_comp_eqToHom _ (congrArg listRow hlist) _]
  have key : ∀ {X Y W Q R R' R'' : C} (t : X ⟶ Y) (r : Y ⟶ W) (l : W ⟶ Q) (n : Q ⟶ R)
      (m : X ⟶ Q) (e₁ : R = R') (e₂ : R' = R'') (e₃ : R = R''), t ≫ r ≫ l = m →
      t ≫ r ≫ (l ≫ n) ≫ eqToHom e₁ ≫ eqToHom e₂ = m ≫ n ≫ eqToHom e₃ := by
    rintro X Y W Q R _ _ t r l n m rfl rfl e₃ h
    simp [← h]
  exact key _ _ _ _ _ _ _ _ he

/-- **The map at a leg where the band ends**: the dual label beside the two windows, in the
junction. -/
theorem exists_endMap_eq_rootEnd (hd : G.tail (Γ.edge d) ≠ d)
    {e : E} (hde : Γ.edge d = e)
    (hR : ∀ top, (wα top).map pt =
      ((bundleWord L (fun q => decide (q = p)) b.1 e top).map joinPoint).reverse.map
        (Modular.pointLabel L fun _ => s))
    (ha : pt a₀ = (configLabel b.1 c e, false)) :
    ∃ (h : ends (labelRow (pointLabel S pt) ((FreeMonoidalCategory.of a₀).tensor
        ((listTree (wα true)).tensor (listTree (wα false))))) =
          ends (listRow (G.endList (G.bandColour L p (S s) true (G.alongBranching b.1)
            fun e => S (T.dartLabel Γ c (b.1 e))) d)))
      (e₁ : labelObj (pointLabel S pt) (FreeMonoidalCategory.of a₀) =
        (S (configLabel b.1 c e))ᘁ)
      (e₂ : (S (k e).1)ᘁ = obj (FreeMonoidalCategory.of
        (G.legEnd (G.alongBranching b.1) (fun e => S (k e).1) d))),
      (rowTransport h).hom ≫ G.endMap (G.bandColour L p (S s) true (G.alongBranching b.1)
          fun e => S (T.dartLabel Γ c (b.1 e))) (G.alongBranching b.1) (fun e => S (k e).1)
          (G.choiceTail S L p s htail ν pe k) (G.choiceHead S L p s htail ν pe k) d =
        ((eqToHom e₁ ⊗ₘ ((rowWindow S (hR true)).hom ⊗ₘ (rowWindow S (hR false)).hom)) ≫
          ν.rootEnd pe (pointLabel_joinPoint (L := L) fun _ => s)
            (bundleWord L (fun q => decide (q = p)) b.1 e) (k e).2) ≫
            eqToHom e₂ := by
  subst hde
  have hH : G.isHead d = true := by simp [isHead, Ne.symm hd]
  set a := G.bandColour L p (S s) true (G.alongBranching b.1)
    fun e => S (T.dartLabel Γ c (b.1 e)) with ha'
  have hlist : G.endList a d =
      List.ofFn fun j => ((a (Γ.edge d) j.rev).1, !(a (Γ.edge d) j.rev).2) := by
    rw [endList, hH, cond_true]
  have hX : ends (listRow (List.ofFn fun j => ((a (Γ.edge d) j.rev).1,
      !(a (Γ.edge d) j.rev).2))) =
      ((laneWord L p b.1 s (T.dartLabel Γ c (b.1 (Γ.edge d))) (Γ.edge d)).map
        opposite).reverse.map fun q => (S q.1, q.2) :=
    ends_rev_row (σ := opposite) (pt := id) (fun _ => rfl)
      (G.ofFn_bandColour_laneWord S L p s htail _)
  have h₁ : ends (labelRow (pointLabel S pt) ((FreeMonoidalCategory.of a₀).tensor
      ((listTree (wα true)).tensor (listTree (wα false))))) =
        ends (listRow (List.ofFn fun j => ((a (Γ.edge d) j.rev).1,
          !(a (Γ.edge d) j.rev).2))) := by
    rw [hX, ends_labelRow]
    have he : ∀ top, (wα top).map (pointLabel S pt) =
        ((bundleWord L (fun q => decide (q = p)) b.1 (Γ.edge d) top).map
          (Modular.pointLabel L fun _ => s)).reverse.map fun q : M × Bool => (S q.1, !q.2) :=
      fun top => by
        have := congrArg (List.map fun q : M × Bool => (S q.1, q.2)) (hR top)
        simpa [List.map_map, List.map_reverse, Function.comp_def, pointLabel_joinPoint, opposite]
          using this
    simp only [LabelledLanes.labels, labels_listTree, List.map_append, List.map_cons,
      List.map_nil, he]
    simp [pointLabel, ha, configLabel, opposite, List.map_reverse, Function.comp_def]
  obtain ⟨e, he⟩ := rowTransport_comp_headWindow S (pointLabel_joinPoint (L := L) fun _ => s)
    (pt' := id) (σ' := opposite) (fun _ => rfl)
    (w := bundleWord L (fun q => decide (q = p)) b.1 (Γ.edge d))
    (g := (T.dartLabel Γ c (b.1 (Γ.edge d)), true)) (List.map_id _) (List.map_id _) rfl
    (hR true) (hR false) hX h₁
  refine ⟨h₁.trans (by rw [hlist]), e,
    by simp [legEnd, hH, alongBranching, htail], ?_⟩
  rw [endMap, dif_pos hH, choiceHead, headMap]
  simp only [Category.assoc]
  rw [← Category.assoc (rowTransport _).hom,
    rowTransport_comp_eqToHom _ (congrArg listRow hlist) _]
  have key : ∀ {X Y W Q R R' R'' : C} (t : X ⟶ Y) (r : Y ⟶ W) (l : W ⟶ Q) (n : Q ⟶ R)
      (m : X ⟶ Q) (e₁ : R = R') (e₂ : R' = R'') (e₃ : R = R''), t ≫ r ≫ l = m →
      t ≫ r ≫ (l ≫ n) ≫ eqToHom e₁ ≫ eqToHom e₂ = m ≫ n ≫ eqToHom e₃ := by
    rintro X Y W Q R _ _ t r l n m rfl rfl e₃ h
    simp [← h]
  exact key _ _ _ _ _ _ _ _ he

end Legs

section Resolution

variable {M D : Type u} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D] {V E F P : Type*}
  [Fintype E] [DecidableEq V] [DecidableEq P] {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ)
  {T : FusionTheory M} {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [HasFiniteBiproducts C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}
  {σ : Splittings B θ S} (ν : σ.Vacuum)
  (pe : ∀ q, (realFunctor T S).obj (pointObj T q) ≅ pointColour S q)
  {L : PlaquetteCurves Γ P} {p : P} {b : {dir : E → D // Γ.IsBranching dir}}

omit [Fintype E] [DecidableEq V] [DecidableEq P] [HasFiniteBiproducts C] in
/-- The coupons of a vertex whose root comes in and is its first leg are those of the
splittings. -/
theorem exists_vertexBasis_eq_splitCoupon (hΓ : Γ.IsTrivalent) {v : V}
    (hbase : G.base v = rootDart b.2 hΓ v)
    (ho : b.1 (Γ.edge (rootDart b.2 hΓ v)) ≠ rootDart b.2 hΓ v) (col : E → M) :
    ∃ e, ∀ i, G.vertexBasis b.2 hΓ σ col v i = σ.splitCoupon _ _ _ i ≫ eqToHom e := by
  have he : S (col (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v)))) ⊗
      (S (col (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v)))) ⊗
        (S (col (Γ.edge (rootDart b.2 hΓ v))))ᘁ) =
      G.coupColour (G.alongBranching b.1) (fun e => S (col e)) v := by
    obtain ⟨-, hr⟩ := rootDart_spec b.2 hΓ v
    rw [G.coupColour_eq_legRow b.2, hbase, 
      show Γ.firstLeg b.1 (rootDart b.2 hΓ v) = _ from if_neg ho,
      show Γ.secondLeg b.1 (rootDart b.2 hΓ v) = _ from if_neg ho]
    simp only [legRow, legObject, if_neg ho, if_pos (of_not_not fun h => ho (hr.1.2 h)),
      if_pos (of_not_not fun h => ho (hr.2.2 h))]
  refine ⟨he, fun i => ?_⟩
  · simp only [vertexBasis, rootBasis, dif_neg ho, Module.Basis.map_apply, legRowTo,
      dif_pos hbase]
    simp [Linear.homCongr, eqToHom_trans]

omit [Preadditive C] [Linear ℂ C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [HasFiniteBiproducts C] in
/-- Three identifications and one of their product make one identification. -/
theorem tensorHom_three_eqToHom_comp {A A' B B' C₁ C₁' Z : C} (ha : A = A') (hb : B = B')
    (hc : C₁ = C₁') (hz : A' ⊗ (B' ⊗ C₁') = Z) (hz' : A ⊗ (B ⊗ C₁) = Z) :
    (eqToHom ha ⊗ₘ (eqToHom hb ⊗ₘ eqToHom hc)) ≫ eqToHom hz = eqToHom hz' := by
  subst ha hb hc hz
  simp

omit [Fintype M] [DecidableEq M] [Preadditive C] [Linear ℂ C] [BraidedCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [HasFiniteBiproducts C] in
/-- The cups of a word are cups of an equal word, read through the window of the equation. -/
theorem isCups_comp_wordWindow {α : Type*} {pt : α → M × Bool} {τ : α → α}
    {cup : ∀ a, 𝟙_ C ⟶ pointColour S (pt a) ⊗ pointColour S (pt (τ a))} {l l' : List α}
    (e : l = l') {g : 𝟙_ C ⟶ wordObj (fun x => pointColour S (pt x)) l}
    (hg : IsCups τ cup l g) :
    IsCups τ cup l' (g ≫ (wordWindow S (congrArg (List.map pt) e)).hom) := by
  subst e
  simpa [wordWindow] using hg

omit [Fintype E] [DecidableEq V] in
include ν in
/-- **The cups of the chords in one sheet** at a root that comes in. -/
theorem exists_isCups_loopWord (hθ : TensorCat.IsRibbon θ)
    (hcup : letI := ν.realMonoidal
      ∀ q, Functor.LaxMonoidal.ε (realFunctor T S) ≫ (realFunctor T S).map (Modular.cup q) ≫
          Functor.OplaxMonoidal.δ (realFunctor T S) (pointObj T q) (pointObj T (opposite q)) ≫
            ((pe q).hom ⊗ₘ (pe (opposite q)).hom) = pointCup θ S q)
    (s : M) {r : D} (hr : Γ.IsRoot b.1 r) (ho : b.1 (Γ.edge r) ≠ r) (up : E → Bool)
    (col : E → M) (top : Bool) :
    ∃ g, IsCups (obj := fun x => pointColour S (G.wordPoint s up col x)) wordChord
      (pointCupAt θ S (G.wordPoint_chord s up col)) ((loopWord L p r top).map Sum.inl) g := by
  obtain ⟨g, hg, -⟩ := exists_isCups_rootRotate_netRowWord ν pe L (fun q => decide (q = p))
    (fun _ => s) hθ hcup b.2 hr (out := false) (iff_of_false ho Bool.false_ne_true)
  obtain ⟨g₀, hg₀⟩ := IsCups.exists_pullback
    (obj := fun y => pointColour S (G.wordPoint (L := L) s up col (Sum.inl y)))
    (τ := L.chord) (q := id)
    (fun y => pointCupAt θ S (G.wordPoint_chord (L := L) s up col) (Sum.inl y))
    Function.injective_id (fun _ => rfl) (hg top) (loopWord L p r top)
    (by rw [List.map_id]; exact (loopWord_eq_netWord (L := L) (p := p) b.2 hr ho top).symm)
  obtain ⟨g₁, hg₁, -⟩ := Reflection.isCups_map (Sum.inl : _ → WordLabel L)
    (fun x => pointColour S (G.wordPoint (L := L) s up col x)) (σ' := wordChord)
    (cup' := pointCupAt θ S (G.wordPoint_chord s up col)) (fun _ => HEq.rfl) hg₀
    (fun _ _ => rfl)
  exact ⟨g₁, hg₁⟩

omit [Fintype E] [HasFiniteBiproducts C] in
/-- **The coupon of a splitting vertex on the row of its legs**, two of them bracketed first. -/
theorem vertexCoupon_comp_rowIso_three_incoming (hΓ : Γ.IsTrivalent) {v : V}
    {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hbase : G.base v = rootDart b.2 hΓ v)
    (ho : b.1 (Γ.edge (rootDart b.2 hΓ v)) ≠ rootDart b.2 hΓ v)
    {x₀ : VertexVector T b.2 hΓ (configLabel b.1 c) v}
    (hx : localConfig Γ b.1 c v =
      stateConfig Γ b.1 v (vertexState T b.2 hΓ (configLabel b.1 c) v x₀))
    {p₀ p₁ p₂ : C × Bool}
    (hC : G.coupColour (G.alongBranching b.1) (fun e => S (configLabel b.1 c e)) v =
      tensorList (endObjs (((FreeMonoidalCategory.of p₀).tensor (.of p₁)).tensor (.of p₂))))
    (ea : signedObj p₀ =
      S (configLabel b.1 c (Γ.edge (Γ.firstLeg b.1 (rootDart b.2 hΓ v)))))
    (eb : signedObj p₁ =
      S (configLabel b.1 c (Γ.edge (Γ.secondLeg b.1 (rootDart b.2 hΓ v)))))
    (ec : signedObj p₂ = (S (configLabel b.1 c (Γ.edge (rootDart b.2 hΓ v))))ᘁ) :
    (G.vertexCoupon b.2 hΓ σ (configLabel b.1 c) v (localConfig Γ b.1 c v) ≫ eqToHom hC ≫
        (rowIso (((FreeMonoidalCategory.of p₀).tensor (.of p₁)).tensor (.of p₂))).hom) ≫
      ((eqToHom ea ⊗ₘ eqToHom eb) ⊗ₘ eqToHom ec) =
      η_ (S (configLabel b.1 c (Γ.edge (rootDart b.2 hΓ v))))
          (S (configLabel b.1 c (Γ.edge (rootDart b.2 hΓ v))))ᘁ ≫ σ.split _ _ _ x₀ ▷ _ := by
  obtain ⟨eφ, heφ⟩ := G.exists_vertexBasis_eq_splitCoupon (σ := σ) hΓ hbase ho
    (configLabel b.1 c)
  rw [hx, G.vertexCoupon_stateConfig b.2 hΓ σ, heφ, Splittings.splitCoupon_apply]
  rw [show (rowIso (((FreeMonoidalCategory.of p₀).tensor (.of p₁)).tensor (.of p₂))).hom = _ from
    rowIso_three _ _ _]
  have key : ∀ {A A' B B' X X' Y₀ Y : C} (ha : A' = A) (hb : B' = B) (hc : X' = X)
      (h₁ : A ⊗ (B ⊗ X) = Y) (h₂ : Y = A' ⊗ (B' ⊗ X')) (η : 𝟙_ C ⟶ Y₀)
      (f : Y₀ ⟶ (A ⊗ B) ⊗ X),
      (((η ≫ f ≫ (α_ A B X).hom) ≫ eqToHom h₁) ≫ eqToHom h₂ ≫ (α_ A' B' X').inv) ≫
        ((eqToHom ha ⊗ₘ eqToHom hb) ⊗ₘ eqToHom hc) = η ≫ f := by
    rintro A A' B B' X X' Y₀ Y rfl rfl rfl rfl h₂ η f
    simp
  exact key ea eb ec eφ hC _ _

omit [Preadditive C] [Linear ℂ C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [HasFiniteBiproducts C] in
/-- The value of a stack followed by maps on its three windows, assembled from the readings of
its parts. -/
theorem stackValue_comp_windows {X₀ X₁ X₂ X₃ X₄ X₅ X₆ A A' Q₀ Q₁ Q₂ Q₀' Q₁' Q₂' Z : C}
    {φ : 𝟙_ C ⟶ X₀} {cr cr' : X₀ ⟶ X₁} {F : X₁ ⟶ X₂} {κ : X₂ ⟶ X₃} {rv : X₁ ⟶ X₃}
    {t : X₃ ⟶ X₄} {t' : X₄ ⟶ X₅} {W : X₅ ⟶ X₆} {z : X₆ ⟶ Z} {tt : X₃ ⟶ X₅} {al : X₃ ⟶ A}
    {al' : A ⟶ A'} {f₀₁₂ : A' ⟶ Q₀' ⊗ (Q₁' ⊗ Q₂')} {g₀₁₂ : A' ⟶ Q₀ ⊗ (Q₁ ⊗ Q₂)}
    {w : Q₀ ⊗ (Q₁ ⊗ Q₂) ⟶ Q₀' ⊗ (Q₁' ⊗ Q₂')} {z' : Q₀' ⊗ (Q₁' ⊗ Q₂') ⟶ Z}
    (hcr : cr = cr') (hrv : rv = F ≫ κ) (ht : t ≫ t' = tt)
    (hW : tt ≫ W ≫ z = (al ≫ al') ≫ f₀₁₂ ≫ z') (hf : f₀₁₂ = g₀₁₂ ≫ w) :
    (φ ≫ cr ≫ F ≫ κ ≫ t) ≫ t' ≫ W ≫ z = (φ ≫ cr' ≫ rv ≫ al ≫ al') ≫ g₀₁₂ ≫ w ≫ z' := by
  subst hcr hrv ht hf
  simp only [Category.assoc] at hW ⊢
  rw [hW]

/-- **The stack at a vertex whose root comes in, resolved.** One map from nothing to the top row is
the value of a diagram with the three layers of the vertex, and followed by the maps at the three
legs for any choice of junctions it is the combination of the coupons of the local
configurations. -/
theorem exists_vertexResolution_incoming (hθ : TensorCat.IsRibbon θ)
    (hcup : letI := ν.realMonoidal
      ∀ q, Functor.LaxMonoidal.ε (realFunctor T S) ≫ (realFunctor T S).map (Modular.cup q) ≫
          Functor.OplaxMonoidal.δ (realFunctor T S) (pointObj T q) (pointObj T (opposite q)) ≫
            ((pe q).hom ⊗ₘ (pe (opposite q)).hom) = pointCup θ S q)
    (hev : letI := ν.realMonoidal
      ∀ q, Functor.LaxMonoidal.μ (realFunctor T S) (pointObj T q) (pointObj T (opposite q)) ≫
          (realFunctor T S).map (adjointHom (Modular.cup q)) ≫
            Functor.OplaxMonoidal.η (realFunctor T S) =
        ((pe q).hom ⊗ₘ (pe (opposite q)).hom) ≫ pointCap θ S q)
    (s : M) (htail : G.tail = b.1) {c : (x : E ⊕ V) → T.SiteBasis Γ x} {v : V}
    (hbase : G.base v = rootDart b.2 L.trivalent v)
    (ho : b.1 (Γ.edge (rootDart b.2 L.trivalent v)) ≠ rootDart b.2 L.trivalent v)
    (hc : T.IsAdmissibleAt Γ b.1 c v)
    (K : StackProfile) (hK : 17 / 16 < K.upright 1)
    (hplace : ∀ i : TopLabel L p v, K.across (G.topPlace L p v i) = G.topPosition i.1) :
    ∃ φ₀ : 𝟙_ C ⟶ obj (G.topRow L p v (S s) true (G.alongBranching b.1)
        fun e => S (configLabel b.1 c e)),
      (∃ Λ : Diagram (boundary (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit))
          (boundary (G.topRow L p v (S s) true (G.alongBranching b.1)
            fun e => S (configLabel b.1 c e))),
        Λ.figure.map (K.stackBox G v) =
            G.lowLayer L p (S s) true (G.alongBranching b.1) (fun e => S (configLabel b.1 c e))
              (fun v => G.vertexCoupon b.2 L.trivalent σ (configLabel b.1 c) v
                (localConfig Γ b.1 c v)) v ⊔
              G.crossLayer L p (S s) true (G.alongBranching b.1)
                (fun e => S (configLabel b.1 c e)) v ⊔
              G.topLayer L (K.upright 1) p (S s) true (G.alongBranching b.1)
                (fun e => S (configLabel b.1 c e)) v ∧
        ∀ hA hB, Λ.presentedVal hθ hA hB =
          (rowEval (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit)).hom ≫
            ((λ_ (𝟙_ C)).hom ≫ φ₀ :
              obj (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit) ⟶ _) ≫
            (rowEval _).inv) ∧
      ∀ (k : ∀ e, EdgeChoice b (netBundle L (fun q => decide (q = p)) b.1 T fun _ => s) c e)
        (h : ends (G.topRow L p v (S s) true (G.alongBranching b.1)
            fun e => S (configLabel b.1 c e)) =
          ends ((G.windowRow (G.bandColour L p (S s) true (G.alongBranching b.1)
              fun e => S (T.dartLabel Γ c (b.1 e))) v 0).tensor
            ((G.windowRow (G.bandColour L p (S s) true (G.alongBranching b.1)
                fun e => S (T.dartLabel Γ c (b.1 e))) v 1).tensor
              (G.windowRow (G.bandColour L p (S s) true (G.alongBranching b.1)
                fun e => S (T.dartLabel Γ c (b.1 e))) v 2)))),
        φ₀ ≫ (rowTransport h).hom ≫
            G.windowEnds (G.bandColour L p (S s) true (G.alongBranching b.1)
              fun e => S (T.dartLabel Γ c (b.1 e))) (G.alongBranching b.1) (fun e => S (k e).1)
              (G.endMap (G.bandColour L p (S s) true (G.alongBranching b.1)
                fun e => S (T.dartLabel Γ c (b.1 e))) (G.alongBranching b.1) (fun e => S (k e).1)
                (G.choiceTail S L p s htail ν pe k) (G.choiceHead S L p s htail ν pe k)) v ≫
            eqToHom (G.obj_vertexRow (G.alongBranching b.1) (fun e => S (k e).1) v) =
          ∑ l, (rootFactor Γ b v (netKernels L (fun q => decide (q = p)) (fun _ => s) B b) l
              (localConfig Γ b.1 c v) (fun d => (k (Γ.edge d)).junction) * weightRatio b c v l) •
            G.vertexCoupon b.2 L.trivalent σ (choiceLabel c k) v l := by
  classical
  have hΓ := L.trivalent
  obtain ⟨-, hr⟩ := rootDart_spec b.2 L.trivalent v
  obtain ⟨x₀, hx⟩ := exists_localConfig_eq_vertexState b.2 L.trivalent c hc
  let r := rootDart b.2 L.trivalent v
  let up := G.alongBranching b.1
  let col := configLabel b.1 c
  let pt : WordLabel L → M × Bool := G.wordPoint s up col
  let d₀ := Γ.firstLeg b.1 r
  let d₁ := Γ.secondLeg b.1 r
  have hb : G.base v = r := hbase
  have hor : b.1 (Γ.edge r) ≠ r := ho
  obtain ⟨t₀, t₁, t₂⟩ := G.tail_rot_of_isRoot htail (r := r) hr ho
  have hd₀ : d₀ = Γ.rot (Γ.rot r) := if_neg ho
  have hd₁ : d₁ = Γ.rot r := if_neg ho
  have hlegs : G.legDarts v = [d₀, d₁, r] := by rw [legDarts, hd₀, hd₁, hb]
  have hl₀ : b.1 (Γ.edge d₀) = d₀ := by rw [hd₀, ← htail]; exact t₀
  have hl₁ : b.1 (Γ.edge d₁) = d₁ := by rw [hd₁, ← htail]; exact t₁
  -- the words
  let side : D → Bool → List (WordLabel L) := fun d top => (loopSide L p d false top).map Sum.inl
  let w₀ := cornerLabels L p (Γ.rot (Γ.rot r))
  let w₁ := cornerLabels L p (Γ.rot r)
  let w₂ := cornerLabels L p r
  have hA := fun top => map_wordPoint_bundle_root (L := L) (p := p) (dir := b.1) G s up col hl₀ top
  have hB := fun top => map_wordPoint_bundle_root (L := L) (p := p) (dir := b.1) G s up col hl₁ top
  have hR := fun top => G.rootWindow_map_wordPoint (L := L) (p := p) s up col b.2 ho top
  -- the value of the lanes and caps
  obtain ⟨F, κ, hF, hκ, hFκ⟩ := exists_rootLanes_vertexBody_eq hθ S (pointCap θ S)
    (G.wordPoint_partner (L := L) s up col) involutive_wordPartner (rank := G.wordRank)
    (R := windowPair L p r) (A := windowPair L p d₀) (B := windowPair L p d₁)
    (a := legTree L d₀) (b := legTree L d₁) (d := legTree L r) (w₀ := w₀) (w₁ := w₁) (w₂ := w₂)
    (G.isSheeted_windowPair r) (G.isSheeted_windowPair _) (G.isSheeted_windowPair _)
    (G.isMiddle_legTree _) (G.isMiddle_legTree _) (G.isMiddle_legTree r)
    (G.wordRank_cornerLabels _) (G.wordRank_cornerLabels _) (G.wordRank_cornerLabels r)
  -- the cups
  have hm : ∀ top, (loopWord L p r top).Nodup := hb ▸ nodup_loopWord G v
  obtain ⟨gB, hgB⟩ := G.exists_isCups_loopWord ν pe (p := p) hθ hcup s hr ho up col false
  obtain ⟨gT, hgT⟩ := G.exists_isCups_loopWord ν pe (p := p) hθ hcup s hr ho up col true
  -- the rows
  let Q := restPair wordPartner (windowPair L p d₀) (windowPair L p d₁) w₀ w₁ w₂
  let R := windowPair L p r
  let WC := ((legTree L d₀).tensor (legTree L d₁)).tensor (legTree L r)
  have hQ : labels (Q.1.tensor R.1) = (loopWord L p r false).map Sum.inl ∧
      labels (Q.2.tensor R.2) = (loopWord L p r true).map Sum.inl := by
    simp only [Q, R, hd₀, hd₁]
    exact ⟨(labels_restPair_loopWord r false).symm, (labels_restPair_loopWord r true).symm⟩
  obtain ⟨hC, hT, Λ, hΛ, hval⟩ := K.exists_vertexStack G hθ hK hplace s up col
    (fun v => G.vertexCoupon b.2 L.trivalent σ (configLabel b.1 c) v (localConfig Γ b.1 c v))
    (Xb := Q.1.tensor R.1) (Xt := Q.2.tensor R.2) (WC := WC)
    (W := contentRow pt wordPartner R (windowPair L p d₀) (windowPair L p d₁) (legTree L d₀)
      (legTree L d₁) (legTree L r) w₀ w₁ w₂)
    (W' := outRow R (windowPair L p d₀) (windowPair L p d₁) (legTree L d₀) (legTree L d₁)
      (legTree L r))
    (by rw [hb]; exact hQ.1) (by rw [hb]; exact hQ.2)
    (by simp [WC, hlegs, LabelledLanes.labels])
    (by simpa only [R, hd₀, hd₁, hb] using (G.highWord_eq_labels (p := p) pt (v := v)
      (hb.symm ▸ t₀) (hb.symm ▸ t₁) (hb.symm ▸ t₂)).symm)
    (by simp [hlegs, legWindow, R, LabelledLanes.labels, labels_listTree, hd₀, hd₁, t₀, t₁, t₂])
    (isCups_comp_wordWindow hQ.1.symm hgB) (isCups_comp_wordWindow hQ.2.symm hgT) hF hκ
  refine ⟨_, ⟨Λ, hΛ, hval⟩, fun k h => ?_⟩
  -- the maps at the legs
  obtain ⟨h₀, ea, ea', hE₀⟩ := G.exists_endMap_eq_legEnd (d := d₀) (hde := rfl)
    (a₀ := Sum.inr (d₀, true))
    (wα := side d₀) ν pe htail k (by rw [htail]; exact hl₀) hA
    (by rw [G.wordPoint_leg s b.2, decide_eq_true hl₀])
  obtain ⟨h₁, eb, eb', hE₁⟩ := G.exists_endMap_eq_legEnd (d := d₁) (hde := rfl)
    (a₀ := Sum.inr (d₁, true))
    (wα := side d₁) ν pe htail k (by rw [htail]; exact hl₁) hB
    (by rw [G.wordPoint_leg s b.2, decide_eq_true hl₁])
  obtain ⟨h₂, ec, ec', hE₂⟩ := G.exists_endMap_eq_rootEnd (d := r) (hde := rfl)
    (a₀ := Sum.inr (r, true))
    (wα := side r) ν pe htail k t₂ hR (by rw [G.wordPoint_leg s b.2, decide_eq_false hor])
  obtain ⟨e, he⟩ := G.exists_windowEnds_eq _ up (fun e => S (k e).1) v hlegs
    (Ud := labelRow (pointLabel S pt) (legTree L r))
    (Up := labelRow (pointLabel S pt) (R.2.tensor R.1)) h₀ h₁ h₂ (hT.trans h)
    (G.endMap _ up (fun e => S (k e).1) (G.choiceTail S L p s htail ν pe k)
      (G.choiceHead S L p s htail ν pe k))
  obtain ⟨ek, hek⟩ := G.exists_vertexBasis_eq_splitCoupon (σ := σ) L.trivalent hbase ho
    (choiceLabel c k)
  set row := (eqToHom ea' ⊗ₘ (eqToHom eb' ⊗ₘ eqToHom ec')) ≫ eqToHom e
  have hrow : row = eqToHom ek := tensorHom_three_eqToHom_comp ea' eb' ec' e ek
  refine Eq.trans ?_ (vertexRow_eq_sum_rootFactor ν pe L (fun q => decide (q = p)) (fun _ => s) G
    L.trivalent c k hθ hcup hev v hx ho row (fun i => by rw [hrow]; exact hek i)
    (G.wordPoint_partner s up col) (τ := L.chord) (i := Sum.inl) (f := id) Sum.inl_injective
    Function.injective_id (fun _ => rfl) (chord := wordChord) (fun _ => rfl) (fun _ => rfl)
    (cup := pointCupAt θ S (G.wordPoint_chord s up col)) (fun _ _ => rfl)
    (wA := side d₀) (wB := side d₁) (wR := side r) (w₀ := w₀) (w₁ := w₁) (w₂ := w₂)
    (la := Sum.inr (d₀, true)) (lb := Sum.inr (d₁, true)) (lc := Sum.inr (r, true))
    (cornerLabels_map_wordPoint (G := G) s up col r 0)
    (cornerLabels_map_wordPoint (G := G) s up col r 1)
    (cornerLabels_map_wordPoint (G := G) s up col r 2) hA hB hR
    (m := fun top => loopWord L p r top) hm
    (by simp only [side, hd₀, hd₁]; exact map_inl_loopWord_mirror r)
    (fun top => (List.map_id _).trans (loopWord_eq_netWord (L := L) (p := p) b.2 hr ho top))
    hgB hgT (G.vertexCoupon_comp_rowIso_three_incoming hΓ hbase ho hx hC ea eb ec))
  refine stackValue_comp_windows ?_ hFκ (rowTransport_trans hT h) he ?_
  · exact congrArg (fun n => create n _)
      (Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _))
  · rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    exact congrArg₂ (· ⊗ₘ ·) hE₀ (congrArg₂ (· ⊗ₘ ·) hE₁ hE₂)

end Resolution

end ThickGraph

end LatticeConjectures.Skein
