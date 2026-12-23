import Canon.Lemmas.LatticeConjectures.Modular.Matching
import Canon.Lemmas.RibbonGraph.EvalLaws.Plug
import Canon.Lemmas.Tangle.Coloured.ValueBlock
import Canon.Lemmas.Tangle.Coloured.ValueCup

/-!
# The value of a word of cups

A word of slabs whose generators are all cups, read upwards from nothing, inserts adjacent pairs
of points one after the other. So its value is the morphism of the cups of the matching that
pairs the two ends of each string (`LatticeConjectures.Modular.IsCups`).

## Main results

* `LatticeConjectures.Skein.exists_isCups_cval_wordClass`: the value of a word of cups.
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
open LatticeConjectures.Modular TangleB.RibbonCat RibbonGraphB

universe w v u

noncomputable section

namespace LatticeConjectures.Skein

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- The object of a word of labelled points is the product of the objects of their labels. -/
theorem wordObj_eq_listObj {α β : Type*} (o : β → V) (g : α → β) :
    ∀ l : List α, wordObj (fun a => o (g a)) l = listObj o (l.map g)
  | [] => rfl
  | a :: l => congrArg (o (g a) ⊗ ·) (wordObj_eq_listObj o g l)

/-- A pair created beside a product, in the form of the generator of a cup and in the form of
an inserted pair. -/
theorem leftUnitor_inv_comp_cup {X Y W W' : V} (η : 𝟙_ V ⟶ X ⊗ Y) {Y' : V} (hY : Y = Y')
    (η' : 𝟙_ V ⟶ X ⊗ Y') (hη : η ≫ X ◁ eqToHom hY = η') (hW : W = W')
    (h : X ⊗ Y ⊗ W = X ⊗ Y' ⊗ W') :
    (λ_ W).inv ≫ η ▷ W ≫ (α_ X Y W).hom =
      eqToHom hW ≫ ((λ_ W').inv ≫ (η' ≫ X ◁ (ρ_ Y').inv) ▷ W' ≫
        (α_ X (Y' ⊗ 𝟙_ V) W').hom ≫ X ◁ ((α_ Y' (𝟙_ V) W').hom ≫ Y' ◁ (λ_ W').hom)) ≫
          eqToHom h.symm := by
  subst hY hW hη
  simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp]
  monoidal

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {θ : 𝟭 V ≅ 𝟭 V} {α : Type w} {pt : α → V × Bool} {σ : α → α}
  {cup : ∀ a, 𝟙_ V ⟶ signedObj (pt a) ⊗ signedObj (pt (σ a))}

omit [Preadditive V] [MonoidalPreadditive V] in
/-- A pair inserted behind passive points is the cup with these points as passive factors. -/
theorem exists_insertion_listWhiskerLeft {a : α} (ha : pt (σ a) = ((pt a).1, !(pt a).2))
    (hcup : cup a ≫ signedObj (pt a) ◁ eqToHom (congrArg signedObj ha) =
      (letterPairing θ (pt a)).coevaluation') :
    ∀ (L R : List α) (eb : L.map pt ++ ([] ++ R.map pt) = (L ++ R).map pt)
      (et : L.map pt ++ ([pt a, ((pt a).1, !(pt a).2)] ++ R.map pt) =
        (L ++ a :: σ a :: R).map pt),
      ∃ h, Insertion (obj := fun b => signedObj (pt b)) σ cup a (L ++ R) (L ++ a :: σ a :: R) h ∧
        h = eqToHom (wordObj_eq_listObj signedObj pt _) ≫ (castIso signedObj eb.symm).hom ≫
          listWhiskerLeft signedObj (L.map pt)
            ((appIso signedObj [] (R.map pt)).hom ≫
              ((letterPairing θ (pt a)).coevaluation' ≫ signedObj (pt a) ◁
                (ρ_ (signedObj ((pt a).1, !(pt a).2))).inv) ▷ listObj signedObj (R.map pt) ≫
              (appIso signedObj [pt a, ((pt a).1, !(pt a).2)] (R.map pt)).inv) ≫
            (castIso signedObj et).hom ≫ eqToHom (wordObj_eq_listObj signedObj pt _).symm
  | [], R, eb, et => by
    refine ⟨_, .here R, ?_⟩
    change (λ_ _).inv ≫ cup a ▷ _ ≫ (α_ _ _ _).hom = _
    simp only [castIso, eqToIso.hom, List.nil_append, eqToHom_trans, eqToHom_trans_assoc]
    refine (leftUnitor_inv_comp_cup (cup a) (congrArg signedObj ha) _ hcup
      (wordObj_eq_listObj signedObj pt R)
      (congrArg (fun Z => signedObj (pt a) ⊗ Z) (congrArg₂ (fun Z Z' => Z ⊗ Z')
        (congrArg signedObj ha) (wordObj_eq_listObj signedObj pt R)))).trans ?_
    rfl
  | x :: L, R, eb, et => by
    have eb' : L.map pt ++ ([] ++ R.map pt) = (L ++ R).map pt := (List.cons.inj eb).2
    have et' : L.map pt ++ ([pt a, ((pt a).1, !(pt a).2)] ++ R.map pt) =
        (L ++ a :: σ a :: R).map pt := (List.cons.inj et).2
    obtain ⟨h, hi, rfl⟩ := exists_insertion_listWhiskerLeft ha hcup L R eb' et'
    refine ⟨_, hi.cons x, ?_⟩
    simp only [castIso, eqToIso.hom, whiskerLeft_comp, whiskerLeft_eqToHom]
    rfl

omit [Category.{v} V] [MonoidalCategory V] [Preadditive V] [MonoidalPreadditive V]
  [BraidedCategory V] [RightRigidCategory V] in
/-- If points of one colour of `ι` have one label, the colours carry the labels. -/
theorem exists_colour [Nonempty V] {ι : Type*} (chord : α → ι) {l : List α}
    (h : ∀ c ∈ l, ∀ d ∈ l, chord c = chord d → (pt c).1 = (pt d).1) :
    ∃ col : ι → V, ∀ c ∈ l, col (chord c) = (pt c).1 := by
  classical
  refine ⟨fun i => if h : ∃ c ∈ l, chord c = i then (pt h.choose).1 else Classical.arbitrary V,
    fun c hc => ?_⟩
  have hex : ∃ d ∈ l, chord d = chord c := ⟨c, hc, rfl⟩
  simp only [dif_pos hex]
  exact h _ hex.choose_spec.1 c hc hex.choose_spec.2

omit [Category.{v} V] [MonoidalCategory V] [Preadditive V] [MonoidalPreadditive V]
  [BraidedCategory V] [RightRigidCategory V] in
/-- The last slab of a word of cups creates two neighbours of one colour. -/
theorem exists_cup_slab_split {ι : Type*} (chord : α → ι) {L R : List Bool} {b : Bool}
    {l : List α} {β : List ι}
    (hw : l.map (fun a => (pt a).2) = (⟨L, Gen.cup b, R⟩ : Slab sig).tgt)
    (hA : (TangleB.FramedHom.stacking.slabClass (⟨L, Gen.cup b, R⟩ : Slab sig)).Admits β
      (l.map chord)) :
    ∃ Ll a a' Rl, l = Ll ++ a :: a' :: Rl ∧ β = (Ll ++ Rl).map chord ∧ chord a = chord a' ∧
      Ll.map (fun a => (pt a).2) = L ∧ (pt a).2 = b ∧ Rl.map (fun a => (pt a).2) = R := by
  have : Nonempty ι := by
    rcases l with - | ⟨a, l⟩
    · simp [Slab.tgt, Gen.cod] at hw
    · exact ⟨chord a⟩
  obtain ⟨cl, _, _, cr, rfl, hlast, hlen, hlen', x, rfl, rfl⟩ :=
    (TangleB.RibbonCat.admits_slabClass_iff _ _).1 hA
  obtain ⟨Ll, t, rfl, rfl, ht⟩ := List.map_eq_append_iff.1 hlast
  match t, ht with
  | [], ht => simp at ht
  | [_], ht => simp at ht
  | a :: b' :: Rl, ht =>
    simp only [List.map_cons, List.cons_append, List.nil_append, List.cons.injEq] at ht
    simp only [List.map_append, List.map_cons, Slab.tgt, Gen.cod] at hw
    obtain ⟨e₁, e₂⟩ := List.append_inj hw (by simpa using hlen)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e₂
    exact ⟨Ll, a, b', Rl, rfl, by simp [ht.2.2], ht.1.trans ht.2.1.symm, e₁, e₂.1, e₂.2.2⟩

/-- The value of a slab with one cup is the insertion of the created pair. -/
theorem exists_insertion_cval_cupSlab (hθ : TensorCat.IsRibbon θ) {a : α}
    (ha : pt (σ a) = ((pt a).1, !(pt a).2))
    (hcup : cup a ≫ signedObj (pt a) ◁ eqToHom (congrArg signedObj ha) =
      (letterPairing θ (pt a)).coevaluation') {L R : List Bool} {Ll Rl : List α}
    (hL : Ll.map (fun a => (pt a).2) = L) (hR : Rl.map (fun a => (pt a).2) = R)
    (hc : (TangleB.FramedHom.stacking.slabClass
      (⟨L, Gen.cup (pt a).2, R⟩ : Slab sig)).NoCircles) :
    ∃ h, Insertion (obj := fun b => signedObj (pt b)) σ cup a (Ll ++ Rl) (Ll ++ a :: σ a :: Rl) h ∧
      (TangleB.FramedHom.stacking.slabClass (⟨L, Gen.cup (pt a).2, R⟩ : Slab sig)).cval hθ
          ((Ll ++ Rl).map pt) ((Ll ++ a :: σ a :: Rl).map pt) =
        eqToHom (wordObj_eq_listObj signedObj pt _).symm ≫ h ≫
          eqToHom (wordObj_eq_listObj signedObj pt _) := by
  obtain ⟨h, hins, heq⟩ :=
    exists_insertion_listWhiskerLeft (cup := cup) ha hcup Ll Rl (by simp) (by simp [ha])
  refine ⟨h, hins, ?_⟩
  rw [heq, TangleB.FramedHom.cval_castIso hθ _
    (show (Ll ++ Rl).map pt = Ll.map pt ++ ([] ++ Rl.map pt) by simp)
    (show (Ll ++ a :: σ a :: Rl).map pt =
      Ll.map pt ++ ([pt a, ((pt a).1, !(pt a).2)] ++ Rl.map pt) by simp [ha])]
  erw [TangleB.FramedHom.cval_slabClass hθ ⟨L, Gen.cup (pt a).2, R⟩ hc (Ll.map pt) []
    [pt a, ((pt a).1, !(pt a).2)] (Rl.map pt) (by rw [List.map_map]; exact hL)
    (by rw [List.map_map]; exact hR) rfl rfl
    ((TangleB.RibbonCat.admits_genClass_iff _).2 ⟨_, rfl, rfl⟩)]
  rw [show (genClass (Gen.cup (S := sig) (pt a).2)).cval hθ [] [pt a, ((pt a).1, !(pt a).2)] =
    (letterPairing θ (pt a)).coevaluation' ≫ signedObj (pt a) ◁
      (ρ_ (signedObj ((pt a).1, !(pt a).2))).inv from
    TangleB.FramedHom.cval_cup hθ (pt a).2 (pt a).1]
  simp

/-- **The value of a word of cups.** Let a word of cups go from nothing to the signs of the
points `l`, with one colour of `ι` on each string, `chord` giving the colours at the top. If two
different points of one colour are partners, and partners have one colour and opposite
directions, the value of the word is the morphism of cups of the matching. -/
theorem exists_isCups_cval_wordClass (hθ : TensorCat.IsRibbon θ) {ι : Type*} (chord : α → ι) :
    ∀ (W : List (Slab sig)), (∀ s ∈ W, ∃ b, s.gen = Gen.cup b) →
    ∀ {w : List Bool} (h : IsPath [] W w), (TangleB.FramedHom.stacking.wordClass W h).NoCircles →
    ∀ (l : List α), l.Nodup → (∀ a ∈ l, ∀ b ∈ l, a ≠ b → chord a = chord b → b = σ a) →
    ∀ (hflip : ∀ a ∈ l, pt (σ a) = ((pt a).1, !(pt a).2)),
      (∀ a (ha : a ∈ l), cup a ≫ signedObj (pt a) ◁ eqToHom (congrArg signedObj (hflip a ha)) =
        (letterPairing θ (pt a)).coevaluation') →
      l.map (fun a => (pt a).2) = w →
      (TangleB.FramedHom.stacking.wordClass W h).Admits [] (l.map chord) →
      ∃ f, IsCups (obj := fun a => signedObj (pt a)) σ cup l f ∧
        (TangleB.FramedHom.stacking.wordClass W h).cval hθ [] (l.map pt) =
          f ≫ eqToHom (wordObj_eq_listObj signedObj pt l) := by
  intro W
  induction W using List.reverseRecOn with
  | nil =>
    intro _ w h _ l _ _ _ _ hw _
    obtain rfl : [] = w := h
    obtain rfl : l = [] := List.map_eq_nil_iff.1 hw
    exact ⟨_, IsCups.nil, (TangleB.FramedHom.cval_strands hθ []).trans (by simp)⟩
  | append_singleton W s ih =>
    intro hW w h hc l hl hσ hflip hcup hw hadm
    obtain ⟨L, g, R⟩ := s
    obtain ⟨b, rfl⟩ : ∃ b, g = Gen.cup b := hW ⟨L, g, R⟩ (by simp)
    obtain ⟨m, h₁, h₂⟩ := isPath_append_iff.1 h
    rw [TangleB.FramedHom.wordClass_append_eq h h₁ h₂] at hc hadm ⊢
    obtain rfl : m = (⟨L, Gen.cup b, R⟩ : Slab sig).src := h₂.1
    obtain rfl : (⟨L, Gen.cup b, R⟩ : Slab sig).tgt = w := h₂.2
    rw [show TangleB.FramedHom.stacking.wordClass _ h₂ =
      TangleB.FramedHom.stacking.slabClass (⟨L, Gen.cup b, R⟩ : Slab sig) from
        TangleB.FramedHom.stacking.wordClass_singleton _ _] at hc hadm ⊢
    obtain ⟨hc₁, hc₂⟩ := TangleB.FramedHom.stacking.noCircles_comp hc
    obtain ⟨β, hA₁, hA₂⟩ := (TangleB.FramedHom.stacking.admits_comp_iff _ _).1 hadm
    obtain ⟨Ll, a, b', Rl, rfl, rfl, hab, hL, hb, hR⟩ := exists_cup_slab_split chord hw hA₂
    have hne : a ≠ b' := by
      have := (List.nodup_append.1 hl).2.1
      simp only [List.nodup_cons, List.mem_cons, not_or] at this
      exact this.1.1
    obtain rfl : b' = σ a := hσ a (by simp) b' (by simp) hne hab
    have hpt := hflip a (by simp)
    have hsub : ∀ c ∈ Ll ++ Rl, c ∈ Ll ++ a :: σ a :: Rl := by
      intro c hc'
      rcases List.mem_append.1 hc' with hc' | hc' <;> simp [hc']
    have hA₁' : (TangleB.FramedHom.stacking.wordClass W h₁).Admits [] ((Ll ++ Rl).map chord) := by
      simpa using hA₁
    have hm : (Ll ++ Rl).map (fun a => (pt a).2) =
        (⟨L, Gen.cup b, R⟩ : Slab sig).src := by
      simp [Slab.src, Gen.dom, hL, hR]
    obtain ⟨f₀, hf₀, hv₀⟩ := ih (fun s hs => hW s (List.mem_append_left _ hs)) h₁ hc₁ (Ll ++ Rl)
      (hl.sublist (List.Sublist.append_left ((List.sublist_cons_self _ _).trans
        (List.sublist_cons_self _ _)) Ll))
      (fun c hc' d hd => hσ c (hsub c hc') d (hsub d hd)) (fun c hc' => hflip c (hsub c hc'))
      (fun c hc' => hcup c (hsub c hc')) hm hA₁'
    subst hb
    obtain ⟨hh, hins, heq⟩ :=
      exists_insertion_cval_cupSlab (cup := cup) hθ hpt (hcup a (by simp)) hL hR hc₂
    refine ⟨_, hf₀.insert hins, ?_⟩
    -- the colours of the middle
    have : Nonempty V := ⟨𝟙_ V⟩
    obtain ⟨col, hcol⟩ := exists_colour (pt := pt) chord
      (l := Ll ++ a :: σ a :: Rl) fun c hc' d hd e => by
        by_cases h : c = d
        · rw [h]
        · rw [hσ c hc' d hd h e, hflip c hc']
    have hmid : ((Ll ++ Rl).map chord).map col = ((Ll ++ Rl).map pt).map Prod.fst := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun c hc' => hcol c (hsub c hc')
    have hf : (TangleB.FramedHom.stacking.wordClass W h₁).Admits
        (([] : List (V × Bool)).map Prod.fst) (((Ll ++ Rl).map pt).map Prod.fst) := by
      rw [← hmid]
      exact hA₁'.map col
    have hg : (TangleB.FramedHom.stacking.slabClass
        (⟨L, Gen.cup (pt a).2, R⟩ : Slab sig)).Admits
        (((Ll ++ Rl).map pt).map Prod.fst) (((Ll ++ a :: σ a :: Rl).map pt).map Prod.fst) := by
      refine (TangleB.RibbonCat.admits_slabClass_iff _ _).2
        ⟨(Ll.map pt).map Prod.fst, [], [(pt a).1, (pt a).1], (Rl.map pt).map Prod.fst,
          by simp, by simp [hpt], by simp [← hL], by simp [← hR], _, rfl, rfl⟩
    have hu : (([] : List (V × Bool)).map Prod.snd) = [] := rfl
    have hv : ((Ll ++ Rl).map pt).map Prod.snd =
        (⟨L, Gen.cup (pt a).2, R⟩ : Slab sig).src := by
      rw [List.map_map]; exact hm
    rw [TangleB.FramedHom.cval_comp hθ hc hf hg hu hv
      (by rw [List.map_map]; exact hw), hv₀, heq]
    simp

end LatticeConjectures.Skein
