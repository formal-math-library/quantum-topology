import Canon.Lemmas.LatticeConjectures.Skein.Loop.CupsWord

/-!
# The value of a word of caps of neighbours

A word of slabs whose generators are all caps, each joining two points that are neighbours on the
bottom line, has as value the row of these caps between straight strands, whatever the order of
the slabs.

## Main definitions

* `LatticeConjectures.Skein.AdjacentCaps`: a morphism is a row of caps of neighbours.

## Main results

* `LatticeConjectures.Skein.exists_adjacentCaps_cval_wordClass`: the value of a word of caps.
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
open LatticeConjectures.Modular TangleB.RibbonCat RibbonGraphB

universe w v u

noncomputable section

namespace LatticeConjectures.Skein

variable {α : Type w} {V : Type u} [Category.{v} V] [MonoidalCategory V] {obj : α → V}
  (σ : α → α) (cap : ∀ a, obj a ⊗ obj (σ a) ⟶ 𝟙_ V)

/-- The cap of the first two points of a word. -/
def dropPair (a : α) (l : List α) : wordObj obj (a :: σ a :: l) ⟶ wordObj obj l :=
  (α_ _ _ _).inv ≫ cap a ▷ _ ≫ (λ_ _).hom

/-- `AdjacentCaps σ cap l l' f`: the word `l'` is left when some pairs of neighbours `a, σ a` of
`l` are capped, and `f` is the row of these caps between straight strands. -/
inductive AdjacentCaps : (l l' : List α) → (wordObj obj l ⟶ wordObj obj l') → Prop
  | nil : AdjacentCaps [] [] (𝟙 (𝟙_ V))
  | keep (x : α) {l l' : List α} {f : wordObj obj l ⟶ wordObj obj l'} :
      AdjacentCaps l l' f → AdjacentCaps (x :: l) (x :: l') (obj x ◁ f)
  | drop (a : α) {l l' : List α} {f : wordObj obj l ⟶ wordObj obj l'} :
      AdjacentCaps l l' f → AdjacentCaps (a :: σ a :: l) l' (dropPair σ cap a l ≫ f)

/-- No cap changes nothing. -/
theorem AdjacentCaps.refl : ∀ l : List α, AdjacentCaps σ cap l l (𝟙 (wordObj obj l))
  | [] => .nil
  | x :: l => by
    have h := (AdjacentCaps.refl l).keep x
    rw [MonoidalCategory.whiskerLeft_id] at h
    exact h

variable {σ cap}

/-- The points left by a row of caps are among the points of the word, in their order. -/
theorem AdjacentCaps.sublist {l l' : List α} {f : wordObj obj l ⟶ wordObj obj l'}
    (h : AdjacentCaps σ cap l l' f) : l'.Sublist l := by
  induction h with
  | nil => exact .slnil
  | keep x _ ih => exact ih.cons_cons x
  | drop a _ ih => exact (ih.cons _).cons _

/-- One more cap of neighbours that splits no pair keeps a row of caps one. -/
theorem AdjacentCaps.delete (a : α) : ∀ (L : List α) {R l' : List α}
    {f : wordObj obj (L ++ R) ⟶ wordObj obj l'}, AdjacentCaps σ cap (L ++ R) l' f →
    (L ++ a :: σ a :: R).Nodup → (∀ x, x ∉ l' → ¬[x, a, σ x].Sublist (L ++ a :: σ a :: R)) →
    AdjacentCaps σ cap (L ++ a :: σ a :: R) l' (underPrefix L (dropPair σ cap a R) ≫ f)
  | [], _, _, _, h, _, _ => h.drop a
  | [x], R, l', f, h, hnd, hs => by
    cases h with
    | @keep _ _ l'' f' h' =>
      change AdjacentCaps σ cap (x :: a :: σ a :: R) (x :: l'')
        (obj x ◁ dropPair σ cap a R ≫ obj x ◁ f')
      rw [← MonoidalCategory.whiskerLeft_comp]
      exact (h'.drop a).keep x
    | drop _ h' =>
      refine (hs x (fun hx => (List.nodup_cons.1 hnd).1 ?_) (by simp)).elim
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (h'.sublist.subset hx)))
  | x :: y :: L, R, l', f, h, hnd, hs => by
    cases h with
    | @keep _ _ l'' f' h' =>
      change AdjacentCaps σ cap (x :: ((y :: L) ++ a :: σ a :: R)) (x :: l'')
        (obj x ◁ underPrefix (y :: L) (dropPair σ cap a R) ≫ obj x ◁ f')
      rw [← MonoidalCategory.whiskerLeft_comp]
      exact (AdjacentCaps.delete a (y :: L) h' (List.nodup_cons.1 hnd).2 fun z hz hsl =>
        hs z (fun hz' => (List.mem_cons.1 hz').elim
          (fun e => (List.nodup_cons.1 hnd).1 (e ▸ hsl.subset List.mem_cons_self)) hz)
          (hsl.cons x)).keep x
    | @drop _ _ _ f' h' =>
      have e : obj x ◁ obj (σ x) ◁ underPrefix L (dropPair σ cap a R) ≫
          dropPair σ cap x (L ++ R) ≫ f' =
        dropPair σ cap x (L ++ a :: σ a :: R) ≫ underPrefix L (dropPair σ cap a R) ≫ f' := by
        generalize underPrefix L (dropPair σ cap a R) = k
        simp only [dropPair, Category.assoc]
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
          leftUnitor_naturality_assoc]
      change AdjacentCaps σ cap (x :: σ x :: (L ++ a :: σ a :: R)) l'
        (obj x ◁ obj (σ x) ◁ underPrefix L (dropPair σ cap a R) ≫
          dropPair σ cap x (L ++ R) ≫ f')
      rw [e]
      exact (AdjacentCaps.delete a L h' (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).2
        fun z hz hsl => hs z hz ((hsl.cons (σ x)).cons x)).drop x

/-- The row of caps from a word without repetition to another is unique. -/
theorem AdjacentCaps.unique {l l' : List α} {f g : wordObj obj l ⟶ wordObj obj l'}
    (hl : l.Nodup) (hf : AdjacentCaps σ cap l l' f) (hg : AdjacentCaps σ cap l l' g) : f = g := by
  induction hf with
  | nil => cases hg; rfl
  | keep x hf' ih =>
    cases hg with
    | keep _ hg' => rw [ih (List.nodup_cons.1 hl).2 hg']
    | drop _ hg' =>
      exact absurd (List.mem_cons_of_mem _ (hg'.sublist.subset List.mem_cons_self))
        (List.nodup_cons.1 hl).1
  | drop a hf' ih =>
    cases hg with
    | keep _ hg' =>
      exact absurd (List.mem_cons_of_mem _ (hf'.sublist.subset List.mem_cons_self))
        (List.nodup_cons.1 hl).1
    | drop _ hg' => rw [ih (List.nodup_cons.1 (List.nodup_cons.1 hl).2).2 hg']

/-- Two different members of a list occur in it in one of the two orders. -/
theorem pair_sublist_or {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    [a, b].Sublist l ∨ [b, a].Sublist l := by
  obtain ⟨L, R, rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.1 hb with h | h
  · exact Or.inr ((List.singleton_sublist.2 h).append (by simp : [a].Sublist (a :: R)))
  · obtain h | h := List.mem_cons.1 h
    · exact absurd h.symm hne
    · exact Or.inl (((List.singleton_sublist.2 h).cons_cons a).trans (List.sublist_append_right ..))

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {θ : 𝟭 V ≅ 𝟭 V} {pt : α → V × Bool}
  {cap : ∀ a, signedObj (pt a) ⊗ signedObj (pt (σ a)) ⟶ 𝟙_ V}

omit [Preadditive V] [MonoidalPreadditive V] in
/-- A pair capped behind passive points is the cap with these points as passive factors. -/
theorem underPrefix_dropPair_eq {a : α} (ha : pt a = ((pt (σ a)).1, !(pt (σ a)).2))
    (hcap : eqToHom (congrArg signedObj ha) ▷ signedObj (pt (σ a)) ≫
      (letterPairing θ (pt (σ a))).evaluation' = cap a) :
    ∀ (L R : List α) (eb : L.map pt ++ ([((pt (σ a)).1, !(pt (σ a)).2), pt (σ a)] ++ R.map pt) =
        (L ++ a :: σ a :: R).map pt) (et : L.map pt ++ ([] ++ R.map pt) = (L ++ R).map pt),
      underPrefix L (dropPair (obj := fun b => signedObj (pt b)) σ cap a R) =
        eqToHom (wordObj_eq_listObj signedObj pt _) ≫ (castIso signedObj eb.symm).hom ≫
          listWhiskerLeft signedObj (L.map pt)
            ((appIso signedObj [((pt (σ a)).1, !(pt (σ a)).2), pt (σ a)] (R.map pt)).hom ≫
              (signedObj ((pt (σ a)).1, !(pt (σ a)).2) ◁ (ρ_ (signedObj (pt (σ a)))).hom ≫
                (letterPairing θ (pt (σ a))).evaluation') ▷ listObj signedObj (R.map pt) ≫
              (appIso signedObj [] (R.map pt)).inv) ≫
            (castIso signedObj et).hom ≫ eqToHom (wordObj_eq_listObj signedObj pt _).symm
  | [], R, eb, et => by
    have key : ∀ {X X' Y W W' : V} (hX : X = X') (hW : W = W') (ε : X' ⊗ Y ⟶ 𝟙_ V)
        (h : X ⊗ Y ⊗ W = X' ⊗ Y ⊗ W'),
        (α_ X Y W).inv ≫ (eqToHom hX ▷ Y ≫ ε) ▷ W ≫ (λ_ W).hom =
          eqToHom h ≫ ((X' ◁ (Y ◁ (λ_ W').inv ≫ (α_ Y (𝟙_ V) W').inv) ≫
            (α_ X' (Y ⊗ 𝟙_ V) W').inv) ≫ (X' ◁ (ρ_ Y).hom ≫ ε) ▷ W' ≫ (λ_ W').hom) ≫
              eqToHom hW.symm := by
      intro X X' Y W W' hX hW ε h
      subst hX hW
      simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id]
      monoidal
    change (α_ _ _ _).inv ≫ cap a ▷ _ ≫ (λ_ _).hom = _
    rw [← hcap]
    simp only [castIso, eqToIso.hom, List.nil_append, eqToHom_trans, eqToHom_trans_assoc]
    exact key (congrArg signedObj ha) (wordObj_eq_listObj signedObj pt R) _ _
  | x :: L, R, eb, et => by
    have eb' : L.map pt ++ ([((pt (σ a)).1, !(pt (σ a)).2), pt (σ a)] ++ R.map pt) =
        (L ++ a :: σ a :: R).map pt := (List.cons.inj eb).2
    have et' : L.map pt ++ ([] ++ R.map pt) = (L ++ R).map pt := (List.cons.inj et).2
    change signedObj (pt x) ◁ underPrefix L (dropPair σ cap a R) = _
    rw [underPrefix_dropPair_eq ha hcap L R eb' et']
    simp only [castIso, eqToIso.hom, MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom]
    rfl

omit [Category.{v} V] [MonoidalCategory V] [Preadditive V] [MonoidalPreadditive V]
  [BraidedCategory V] [RightRigidCategory V] in
/-- The first slab of a word of caps caps two neighbours of one colour. -/
theorem exists_cap_slab_split {ι : Type*} (chord : α → ι) {L R : List Bool} {b : Bool}
    {l : List α} {β : List ι}
    (hv : l.map (fun a => (pt a).2) = (⟨L, Gen.cap b, R⟩ : Slab sig).src)
    (hA : (TangleB.FramedHom.stacking.slabClass (⟨L, Gen.cap b, R⟩ : Slab sig)).Admits
      (l.map chord) β) :
    ∃ Ll a a' Rl, l = Ll ++ a :: a' :: Rl ∧ β = (Ll ++ Rl).map chord ∧ chord a = chord a' ∧
      Ll.map (fun a => (pt a).2) = L ∧ (pt a').2 = b ∧ Rl.map (fun a => (pt a).2) = R := by
  have : Nonempty ι := by
    rcases l with - | ⟨a, l⟩
    · simp [Slab.src, Gen.dom] at hv
    · exact ⟨chord a⟩
  obtain ⟨cl, _, _, cr, hfirst, rfl, hlen, hlen', x, rfl, rfl⟩ :=
    (TangleB.RibbonCat.admits_slabClass_iff _ _).1 hA
  obtain ⟨Ll, t, rfl, rfl, ht⟩ := List.map_eq_append_iff.1 hfirst
  match t, ht with
  | [], ht => simp at ht
  | [_], ht => simp at ht
  | a :: b' :: Rl, ht =>
    simp only [List.map_cons, List.cons_append, List.nil_append, List.cons.injEq] at ht
    simp only [List.map_append, List.map_cons, Slab.src, Gen.dom] at hv
    obtain ⟨e₁, e₂⟩ := List.append_inj hv (by simpa using hlen)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e₂
    exact ⟨Ll, a, b', Rl, rfl, by simp [ht.2.2], ht.1.trans ht.2.1.symm, e₁, e₂.2.1, e₂.2.2⟩

omit [Category.{v} V] [MonoidalCategory V] [Preadditive V] [MonoidalPreadditive V]
  [BraidedCategory V] [RightRigidCategory V] in
/-- With a colour on each string, a word that admits the strings admits the labels of the
points. -/
theorem admits_map_label {ι : Type*} {chord : α → ι} {col : ι → V} {W : List (Slab sig)}
    {v w : List Bool} {h : IsPath v W w} {l l' l'' : List α}
    (hcol : ∀ c ∈ l, col (chord c) = (pt c).1)
    (hA : (TangleB.FramedHom.stacking.wordClass W h).Admits (l'.map chord) (l''.map chord))
    (hl' : l' ⊆ l) (hl'' : l'' ⊆ l) :
    (TangleB.FramedHom.stacking.wordClass W h).Admits
      ((l'.map pt).map Prod.fst) ((l''.map pt).map Prod.fst) := by
  have h' := hA.map col
  rw [List.map_map, List.map_map,
    List.map_congr_left (f := col ∘ chord) (g := fun c => (pt c).1) fun c hc => hcol c (hl' hc),
    List.map_congr_left (f := col ∘ chord) (l := l'') (g := fun c => (pt c).1)
      fun c hc => hcol c (hl'' hc)] at h'
  rw [List.map_map, List.map_map]
  exact h'

/-- The value of a slab with one cap is the cap of its two neighbours behind the passive
points. -/
theorem cval_capSlab (hθ : TensorCat.IsRibbon θ) {a : α}
    (ha : pt a = ((pt (σ a)).1, !(pt (σ a)).2))
    (hcap : eqToHom (congrArg signedObj ha) ▷ signedObj (pt (σ a)) ≫
      (letterPairing θ (pt (σ a))).evaluation' = cap a) {L R : List Bool} {Ll Rl : List α}
    (hL : Ll.map (fun a => (pt a).2) = L) (hR : Rl.map (fun a => (pt a).2) = R)
    (hc : (TangleB.FramedHom.stacking.slabClass
      (⟨L, Gen.cap (pt (σ a)).2, R⟩ : Slab sig)).NoCircles) :
    (TangleB.FramedHom.stacking.slabClass (⟨L, Gen.cap (pt (σ a)).2, R⟩ : Slab sig)).cval hθ
        ((Ll ++ a :: σ a :: Rl).map pt) ((Ll ++ Rl).map pt) =
      eqToHom (wordObj_eq_listObj signedObj pt _).symm ≫
        underPrefix Ll (dropPair (obj := fun b => signedObj (pt b)) σ cap a Rl) ≫
          eqToHom (wordObj_eq_listObj signedObj pt _) := by
  rw [TangleB.FramedHom.cval_castIso hθ _
    (show (Ll ++ a :: σ a :: Rl).map pt =
      Ll.map pt ++ ([((pt (σ a)).1, !(pt (σ a)).2), pt (σ a)] ++ Rl.map pt) by simp [ha])
    (show (Ll ++ Rl).map pt = Ll.map pt ++ ([] ++ Rl.map pt) by simp),
    underPrefix_dropPair_eq ha hcap Ll Rl (by simp [ha]) (by simp)]
  erw [TangleB.FramedHom.cval_slabClass hθ ⟨L, Gen.cap (pt (σ a)).2, R⟩ hc (Ll.map pt)
    [((pt (σ a)).1, !(pt (σ a)).2), pt (σ a)] [] (Rl.map pt) (by rw [List.map_map]; exact hL)
    (by rw [List.map_map]; exact hR) rfl rfl
    ((TangleB.RibbonCat.admits_genClass_iff _).2 ⟨_, rfl, rfl⟩)]
  rw [show (genClass (Gen.cap (S := sig) (pt (σ a)).2)).cval hθ
      [((pt (σ a)).1, !(pt (σ a)).2), pt (σ a)] [] =
    signedObj ((pt (σ a)).1, !(pt (σ a)).2) ◁ (ρ_ (signedObj (pt (σ a)))).hom ≫
      (letterPairing θ (pt (σ a))).evaluation' from
    TangleB.FramedHom.cval_cap hθ (pt (σ a)).2 (pt (σ a)).1]
  simp

/-- **The value of a word of caps of neighbours.** Let a word of caps go from the signs of the
points `l` to those of the points `l'` that are left, with one colour of `ι` on each string. If
two different points of one colour are neighbours `a, σ a` and are not left, partners have one
colour and opposite directions, and a point between a point and its partner is none, the value of
the word is the row of these caps. -/
theorem exists_adjacentCaps_cval_wordClass (hθ : TensorCat.IsRibbon θ) {ι : Type*}
    (chord : α → ι) :
    ∀ (W : List (Slab sig)), (∀ s ∈ W, ∃ b, s.gen = Gen.cap b) →
    ∀ {v w : List Bool} (h : IsPath v W w),
      (TangleB.FramedHom.stacking.wordClass W h).NoCircles →
    ∀ (l l' : List α), l.Nodup → l'.Sublist l →
    (∀ x y, x ∉ l' → ¬[x, y, σ x].Sublist l) →
    (∀ a b, [a, b].Sublist l → chord a = chord b → b = σ a ∧ a ∉ l' ∧ b ∉ l') →
    (∀ a, [a, σ a].Sublist l → chord a = chord (σ a) →
      ∃ ha : pt a = ((pt (σ a)).1, !(pt (σ a)).2),
        eqToHom (congrArg signedObj ha) ▷ signedObj (pt (σ a)) ≫
          (letterPairing θ (pt (σ a))).evaluation' = cap a) →
    l.map (fun a => (pt a).2) = v → l'.map (fun a => (pt a).2) = w →
    (TangleB.FramedHom.stacking.wordClass W h).Admits (l.map chord) (l'.map chord) →
    ∃ f, AdjacentCaps (obj := fun a => signedObj (pt a)) σ cap l l' f ∧
      (TangleB.FramedHom.stacking.wordClass W h).cval hθ (l.map pt) (l'.map pt) =
        eqToHom (wordObj_eq_listObj signedObj pt l).symm ≫ f ≫
          eqToHom (wordObj_eq_listObj signedObj pt l') := by
  classical
  intro W
  induction W with
  | nil =>
    intro _ v w h _ l l' _ hsub _ _ _ hv hw _
    obtain rfl : v = w := h
    obtain rfl : l' = l := hsub.eq_of_length (by
      simpa using congrArg List.length (hw.trans hv.symm))
    refine ⟨_, AdjacentCaps.refl σ cap l', ?_⟩
    subst hv
    refine (show (TangleB.FramedHom.strands (l'.map fun a => (pt a).2)).cval hθ (l'.map pt)
      (l'.map pt) = 𝟙 _ from ?_).trans (by simp)
    rw [show l'.map (fun a => (pt a).2) = (l'.map pt).map Prod.snd by rw [List.map_map]; rfl]
    exact TangleB.FramedHom.cval_strands hθ _
  | cons s W ih =>
    intro hW v w h hc l l' hl hsub hadj hchord hcap hv hw hadm
    obtain ⟨L, g, R⟩ := s
    obtain ⟨b, rfl⟩ : ∃ b, g = Gen.cap b := hW ⟨L, g, R⟩ (by simp)
    obtain rfl : v = (⟨L, Gen.cap b, R⟩ : Slab sig).src := h.1
    change (TangleB.FramedHom.stacking.comp
      (TangleB.FramedHom.stacking.slabClass (⟨L, Gen.cap b, R⟩ : Slab sig))
      (TangleB.FramedHom.stacking.wordClass W h.2)).NoCircles at hc
    change (TangleB.FramedHom.stacking.comp
      (TangleB.FramedHom.stacking.slabClass (⟨L, Gen.cap b, R⟩ : Slab sig))
      (TangleB.FramedHom.stacking.wordClass W h.2)).Admits _ _ at hadm
    obtain ⟨hc₁, hc₂⟩ := TangleB.FramedHom.stacking.noCircles_comp hc
    obtain ⟨β, hA₁, hA₂⟩ := (TangleB.FramedHom.stacking.admits_comp_iff _ _).1 hadm
    obtain ⟨Ll, a, b', Rl, rfl, rfl, hab, hL, hb, hR⟩ := exists_cap_slab_split chord hv hA₁
    obtain ⟨hbe, hal, hbl⟩ := hchord a b' (((List.nil_sublist Rl).cons_cons b').cons_cons a |>.trans
      (List.sublist_append_right ..)) hab
    subst hbe
    obtain ⟨hpt, hcapa⟩ := hcap a (((List.nil_sublist Rl).cons_cons (σ a)).cons_cons a |>.trans
      (List.sublist_append_right ..)) hab
    have hsl : (Ll ++ Rl).Sublist (Ll ++ a :: σ a :: Rl) :=
      List.Sublist.append_left ((List.sublist_cons_self _ _).trans
        (List.sublist_cons_self _ _)) Ll
    have hsub' : l'.Sublist (Ll ++ Rl) := by
      have h' := hsub.filter (fun c => decide (c ≠ a ∧ c ≠ σ a))
      rw [List.filter_eq_self.2 (fun c hc' => decide_eq_true
        ⟨fun e => hal (e ▸ hc'), fun e => hbl (e ▸ hc')⟩)] at h'
      refine h'.trans ?_
      rw [List.filter_append, List.filter_cons_of_neg (by simp), List.filter_cons_of_neg (by simp),
        ← List.filter_append]
      exact List.filter_sublist
    have hA₂' : (TangleB.FramedHom.stacking.wordClass W h.2).Admits ((Ll ++ Rl).map chord)
        (l'.map chord) := by simpa using hA₂
    have hm : (Ll ++ Rl).map (fun a => (pt a).2) =
        (⟨L, Gen.cap b, R⟩ : Slab sig).tgt := by
      simp [Slab.tgt, Gen.cod, hL, hR]
    obtain ⟨f₀, hf₀, hv₀⟩ := ih (fun s hs => hW s (List.mem_cons_of_mem _ hs)) h.2 hc₂
      (Ll ++ Rl) l' (hl.sublist hsl) hsub' (fun z y hz' hz => hadj z y hz' (hz.trans hsl))
      (fun c d hcd => hchord c d (hcd.trans hsl)) (fun c hc' => hcap c (hc'.trans hsl)) hm hw hA₂'
    refine ⟨_, hf₀.delete a Ll hl fun z hz' hz => hadj z a hz' hz, ?_⟩
    -- the colours
    have : Nonempty V := ⟨𝟙_ V⟩
    obtain ⟨col, hcol⟩ := exists_colour (pt := pt) chord
      (l := Ll ++ a :: σ a :: Rl) fun c hc' d hd he => by
        by_cases e : c = d
        · rw [e]
        · rcases pair_sublist_or hc' hd e with h₁ | h₁
          · obtain ⟨rfl, -⟩ := hchord c d h₁ he
            rw [(hcap c h₁ he).1]
          · obtain ⟨rfl, -⟩ := hchord d c h₁ he.symm
            rw [(hcap d h₁ he.symm).1]
    have hg := admits_map_label (pt := pt) hcol hA₂' hsl.subset hsub.subset
    have hf : (TangleB.FramedHom.stacking.slabClass (⟨L, Gen.cap b, R⟩ : Slab sig)).Admits
        (((Ll ++ a :: σ a :: Rl).map pt).map Prod.fst) (((Ll ++ Rl).map pt).map Prod.fst) := by
      refine (TangleB.RibbonCat.admits_slabClass_iff _ _).2
        ⟨(Ll.map pt).map Prod.fst, [(pt (σ a)).1, (pt (σ a)).1], [], (Rl.map pt).map Prod.fst,
          by simp [hpt], by simp, by simp [← hL], by simp [← hR], _, rfl, rfl⟩
    change TangleB.FramedHom.cval hθ (TangleB.FramedHom.stacking.comp
      (TangleB.FramedHom.stacking.slabClass (⟨L, Gen.cap b, R⟩ : Slab sig))
      (TangleB.FramedHom.stacking.wordClass W h.2)) _ _ = _
    rw [TangleB.FramedHom.cval_comp hθ hc hf hg (by rw [List.map_map]; exact hv)
      (by rw [List.map_map]; exact hm) (by rw [List.map_map]; exact hw), hv₀]
    subst hb
    rw [cval_capSlab hθ hpt hcapa hL hR hc₁]
    simp

end LatticeConjectures.Skein
