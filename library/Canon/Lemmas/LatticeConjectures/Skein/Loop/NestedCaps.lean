import Canon.Lemmas.LatticeConjectures.Skein.Loop.CapsWord
import Canon.Lemmas.LatticeConjectures.Skein.Loop.DistinctHeights
import Canon.Lemmas.LatticeConjectures.Skein.Loop.EndChord
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Caps
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal

/-!
# The value of nested planar caps

A diagram without coupons in the plane of the centres, each ribbon of which has one maximum of
the height and both ends on the bottom line, joins a word of points to their partners in the
opposite order. Its value is the nested caps of the word: one cap inside the other, the last
point of the word innermost.

## Main definitions

* `LatticeConjectures.Skein.nestedCaps`: the nested caps of a word, as a morphism of words.

## Main results

* `LatticeConjectures.Skein.nestedCaps_eq_nestedEval`: the nested caps of a word are those of the
  word beside its partners.
* `LatticeConjectures.Skein.cval_wordClass_eq_nestedCaps`: the value of a word of nested caps.
* `LatticeConjectures.Skein.presentedVal_eq_nestedCaps`: the value of nested planar caps.
* `LatticeConjectures.Skein.exists_evaluation_eq_capEval`: the caps of points in signed objects.
-/

open CategoryTheory MonoidalCategory Set Autonomous Autonomous.WordCat
open LatticeConjectures.Modular TangleB.RibbonCat RibbonGraphB
open scoped ContDiff

universe t w v u

noncomputable section

namespace LatticeConjectures.Skein

section Words

variable {α : Type w} {V : Type u} [Category.{v} V] [MonoidalCategory V] {obj : α → V}
  (σ : α → α) (cap : ∀ a, obj a ⊗ obj (σ a) ⟶ 𝟙_ V)

/-- The nested caps of a word and its partners in the opposite order, which stand in front of
`acc`. -/
def nestedCaps : ∀ w acc : List α,
    wordObj obj (w ++ (w.map σ).reverseAux acc) ⟶ wordObj obj acc
  | [], _ => 𝟙 _
  | a :: w, acc => obj a ◁ nestedCaps w (σ a :: acc) ≫ dropPair σ cap a acc

/-- The innermost of nested caps may be taken first. -/
theorem nestedCaps_concat (a : α) : ∀ (w acc : List α)
    (e : (w ++ [a]) ++ ((w ++ [a]).map σ).reverseAux acc =
      w ++ a :: σ a :: (w.map σ).reverseAux acc),
    nestedCaps σ cap (w ++ [a]) acc = eqToHom (congrArg (wordObj obj) e) ≫
      underPrefix w (dropPair σ cap a ((w.map σ).reverseAux acc)) ≫ nestedCaps σ cap w acc
  | [], acc, _ => by
    change obj a ◁ 𝟙 _ ≫ dropPair σ cap a acc = 𝟙 _ ≫ dropPair σ cap a acc ≫ 𝟙 _
    simp
  | x :: w, acc, e => by
    have e' : (w ++ [a]) ++ ((w ++ [a]).map σ).reverseAux (σ x :: acc) =
        w ++ a :: σ a :: (w.map σ).reverseAux (σ x :: acc) := (List.cons.inj e).2
    change obj x ◁ nestedCaps σ cap (w ++ [a]) (σ x :: acc) ≫ dropPair σ cap x acc =
      eqToHom _ ≫ obj x ◁ underPrefix w (dropPair σ cap a _) ≫
        obj x ◁ nestedCaps σ cap w (σ x :: acc) ≫ dropPair σ cap x acc
    rw [nestedCaps_concat a w (σ x :: acc) e']
    simp only [MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc]

/-- The nested caps of a word are those of the word beside its partners. -/
theorem nestedCaps_eq_nestedEval {M : Type t} {X : M × Bool → V}
    (ev : ∀ p, X p ⊗ X (opposite p) ⟶ 𝟙_ V) {pt : α → M × Bool}
    (hσ : ∀ a, pt (σ a) = opposite (pt a)) : ∀ w acc : List α,
    nestedCaps (obj := fun a => X (pt a)) σ (capEval ev hσ) w acc =
      (appendIso _ w ((w.map σ).reverseAux acc)).hom ≫ nestedEval ev hσ w acc
  | [], acc => (Iso.inv_hom_id (λ_ _)).symm
  | a :: w, acc => by
    change X (pt a) ◁ nestedCaps (obj := fun a => X (pt a)) σ (capEval ev hσ) w (σ a :: acc) ≫
        (α_ _ _ _).inv ≫ capEval ev hσ a ▷ _ ≫ (λ_ _).hom =
      (X (pt a) ◁ (appendIso _ w _).hom ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).hom ≫
        X (pt a) ◁ nestedEval ev hσ w (σ a :: acc) ≫ (α_ _ _ _).inv ≫ capEval ev hσ a ▷ _ ≫
          (λ_ _).hom
    rw [nestedCaps_eq_nestedEval ev hσ w (σ a :: acc), Category.assoc, Iso.inv_hom_id_assoc,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Words

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- The caps of points are the pairings of the letters that are their labels. -/
theorem exists_evaluation_eq_capEval {M : Type t} {α : Type w} (S : M → V) {σ : α → α}
    {pt : α → M × Bool} (hσ : ∀ a, pt (σ a) = opposite (pt a)) (a : α) :
    ∃ ha : (S (pt a).1, (pt a).2) = (S (pt (σ a)).1, !(pt (σ a)).2),
      eqToHom (congrArg signedObj ha) ▷ signedObj (S (pt (σ a)).1, (pt (σ a)).2) ≫
          (letterPairing θ (S (pt (σ a)).1, (pt (σ a)).2)).evaluation' =
        capEval (pointCap θ S) hσ a := by
  have key : ∀ (p q : M × Bool) (h : q = opposite p)
      (ha : (S p.1, p.2) = (S q.1, !q.2)),
      eqToHom (congrArg signedObj ha) ▷ signedObj (S q.1, q.2) ≫
          (letterPairing θ (S q.1, q.2)).evaluation' =
        pointColour S p ◁ eqToHom (congrArg (pointColour S) h) ≫ pointCap θ S p := by
    rintro ⟨s, b⟩ _ rfl ha
    cases b <;> simp <;> rfl
  have ha : (S (pt a).1, (pt a).2) = (S (pt (σ a)).1, !(pt (σ a)).2) := by simp [hσ a, opposite]
  exact ⟨ha, key _ _ (hσ a) ha⟩

variable [Preadditive V] [MonoidalPreadditive V]

section Slabs

variable {α : Type w} {σ : α → α} {pt : α → V × Bool}
  {cap : ∀ a, signedObj (pt a) ⊗ signedObj (pt (σ a)) ⟶ 𝟙_ V}

/-- In a word without repetition of points and their partners in the opposite order, only the
last point and its partner are neighbours. -/
theorem eq_middle_of_append_eq {w L R : List α} {a : α} (hnd : (w ++ (w.map σ).reverse).Nodup)
    (ha : a ∈ w) (h : w ++ (w.map σ).reverse = L ++ a :: σ a :: R) :
    w = L ++ [a] ∧ R = (L.map σ).reverse := by
  obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem ha
  have hnd' : (L ++ a :: σ a :: R).Nodup := h ▸ hnd
  simp only [List.map_append, List.map_cons, List.reverse_append, List.reverse_cons,
    List.append_assoc, List.cons_append, List.nil_append] at h hnd
  have h₁ := List.nodup_append.1 hnd
  have h₂ := List.nodup_append.1 hnd'
  obtain ⟨rfl, -, h'⟩ := (List.append_cons_inj_of_notMem (fun hm => h₁.2.2 _ hm _ (by simp) rfl)
    (fun hm => (List.nodup_cons.1 h₁.2.1).1 hm)).1 h
  have h₃ : (w₂ ++ ((w₂.map σ).reverse ++ σ a :: (w₁.map σ).reverse)).Nodup :=
    (List.nodup_cons.1 h₁.2.1).2
  rw [← List.append_assoc] at h' h₃
  have h₄ := List.nodup_append.1 h₃
  obtain ⟨h₅, -, rfl⟩ := (List.append_cons_inj_of_notMem (x₂ := []) (fun hm =>
    h₄.2.2 _ hm _ (by simp) rfl) (fun hm => (List.nodup_cons.1 h₄.2.1).1 hm)).1 h'
  obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 h₅
  exact ⟨rfl, rfl⟩

/-- Two points of one colour of the word that is left after the innermost cap are a point and its
partner. -/
theorem pair_mem_of_middle {σ : α → α} {ι : Type*} (chord : α → ι) {Ll : List α} {a : α}
    (hn : (Ll ++ a :: σ a :: (Ll.map σ).reverse).Nodup)
    (hsl : (Ll ++ (Ll.map σ).reverse).Sublist (Ll ++ [a] ++ ((Ll ++ [a]).map σ).reverse))
    (hchord : ∀ c d, [c, d].Sublist (Ll ++ [a] ++ ((Ll ++ [a]).map σ).reverse) →
      chord c = chord d → c ∈ Ll ++ [a] ∧ d = σ c) (c d : α)
    (hcd : [c, d].Sublist (Ll ++ (Ll.map σ).reverse)) (e : chord c = chord d) :
    c ∈ Ll ∧ d = σ c := by
  obtain ⟨hc', hd⟩ := hchord c d (hcd.trans hsl) e
  refine ⟨?_, hd⟩
  rcases List.mem_append.1 hc' with hc' | hc'
  · exact hc'
  · obtain rfl := List.mem_singleton.1 hc'
    rcases List.mem_append.1 (hcd.subset List.mem_cons_self) with hm | hm
    · exact hm
    · exact absurd (List.mem_cons_of_mem _ hm)
        (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1

open scoped Classical in
/-- **The value of a word of nested caps.** Let a word of caps go from the signs of the points of
`w` and, in the opposite order, their partners to the empty word, with one colour of `ι` on each
string. If two points of one colour are a point of `w` and its partner, and partners have one
colour and opposite directions, the value of the word is the nested caps. -/
theorem cval_wordClass_eq_nestedCaps (hθ : TensorCat.IsRibbon θ) {ι : Type*} (chord : α → ι) :
    ∀ (W : List (Slab sig)), (∀ s ∈ W, ∃ b, s.gen = Gen.cap b) →
    ∀ {v : List Bool} (h : IsPath v W []),
      (TangleB.FramedHom.stacking.wordClass W h).NoCircles →
    ∀ w : List α, (w ++ (w.map σ).reverse).Nodup →
    (∀ a b, [a, b].Sublist (w ++ (w.map σ).reverse) → chord a = chord b → a ∈ w ∧ b = σ a) →
    (∀ a ∈ w, ∃ ha : pt a = ((pt (σ a)).1, !(pt (σ a)).2),
      eqToHom (congrArg signedObj ha) ▷ signedObj (pt (σ a)) ≫
        (letterPairing θ (pt (σ a))).evaluation' = cap a) →
    (w ++ (w.map σ).reverse).map (fun a => (pt a).2) = v →
    (TangleB.FramedHom.stacking.wordClass W h).Admits ((w ++ (w.map σ).reverse).map chord) [] →
      (TangleB.FramedHom.stacking.wordClass W h).cval hθ ((w ++ (w.map σ).reverse).map pt) [] =
        eqToHom (wordObj_eq_listObj signedObj pt _).symm ≫
          nestedCaps (obj := fun a => signedObj (pt a)) σ cap w [] := by
  intro W
  induction W with
  | nil =>
    intro _ v h _ w _ _ _ hv _
    obtain rfl : v = [] := h
    obtain rfl : w = [] := by
      have := congrArg List.length hv
      simpa using this
    refine (show (TangleB.FramedHom.strands []).cval hθ [] [] = 𝟙 _ from
      TangleB.FramedHom.cval_strands hθ []).trans ?_
    exact (Category.id_comp (𝟙 (𝟙_ V))).symm
  | cons s W ih =>
    intro hW v h hc w hnd hchord hcap hv hadm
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
    obtain ⟨Ll, a, b', Rl, hl, rfl, hcol₀, hL, hb, hR⟩ := exists_cap_slab_split chord hv hA₁
    have hab : [a, b'].Sublist (w ++ (w.map σ).reverse) := by
      rw [hl]
      exact (((List.nil_sublist Rl).cons_cons b').cons_cons a).trans (List.sublist_append_right ..)
    obtain ⟨haw, rfl⟩ := hchord a b' hab hcol₀
    obtain ⟨rfl, rfl⟩ := eq_middle_of_append_eq hnd haw hl
    have hsl : (Ll ++ (Ll.map σ).reverse).Sublist (Ll ++ [a] ++ ((Ll ++ [a]).map σ).reverse) := by
      rw [hl]
      exact List.Sublist.append_left ((List.sublist_cons_self _ _).trans
        (List.sublist_cons_self _ _)) Ll
    obtain ⟨hpt, hcapa⟩ := hcap a haw
    rw [hl] at hv
    have hA₂' : (TangleB.FramedHom.stacking.wordClass W h.2).Admits
        ((Ll ++ (Ll.map σ).reverse).map chord) [] := by simpa using hA₂
    have hm : (Ll ++ (Ll.map σ).reverse).map (fun a => (pt a).2) =
        (⟨L, Gen.cap b, R⟩ : Slab sig).tgt := by
      simp [Slab.tgt, Gen.cod, hL, hR]
    have hchord' := pair_mem_of_middle (σ := σ) chord (hl ▸ hnd) hsl hchord
    have hv₀ := ih (fun s hs => hW s (List.mem_cons_of_mem _ hs)) h.2 hc₂ Ll (hnd.sublist hsl)
      hchord' (fun c hc' => hcap c (List.mem_append_left _ hc')) hm hA₂'
    have : Nonempty V := ⟨𝟙_ V⟩
    obtain ⟨col, hcol⟩ := exists_colour (pt := pt) chord
      (l := Ll ++ [a] ++ ((Ll ++ [a]).map σ).reverse) fun c hc' d hd he => by
        by_cases e : c = d
        · rw [e]
        · rcases pair_sublist_or hc' hd e with h₁ | h₁
          · obtain ⟨h₂, rfl⟩ := hchord c d h₁ he
            rw [(hcap c h₂).1]
          · obtain ⟨h₂, rfl⟩ := hchord d c h₁ he.symm
            rw [(hcap d h₂).1]
    have hg := admits_map_label (pt := pt) (l'' := []) hcol hA₂' hsl.subset (List.nil_subset _)
    have hf : (TangleB.FramedHom.stacking.slabClass (⟨L, Gen.cap b, R⟩ : Slab sig)).Admits
        (((Ll ++ [a] ++ ((Ll ++ [a]).map σ).reverse).map pt).map Prod.fst)
        (((Ll ++ (Ll.map σ).reverse).map pt).map Prod.fst) := by
      refine (TangleB.RibbonCat.admits_slabClass_iff _ _).2
        ⟨(Ll.map pt).map Prod.fst, [(pt (σ a)).1, (pt (σ a)).1], [],
          ((Ll.map σ).reverse.map pt).map Prod.fst,
          by simp [hpt], by simp, by simp [← hL], by simp [← hR], _, rfl, rfl⟩
    change TangleB.FramedHom.cval hθ (TangleB.FramedHom.stacking.comp
      (TangleB.FramedHom.stacking.slabClass (⟨L, Gen.cap b, R⟩ : Slab sig))
      (TangleB.FramedHom.stacking.wordClass W h.2)) _ _ = _
    rw [TangleB.FramedHom.cval_comp hθ hc (vt := []) hf hg (by rw [List.map_map, hl]; exact hv)
      (by rw [List.map_map]; exact hm) rfl, hv₀]
    subst hb
    rw [nestedCaps_concat σ cap a Ll [] hl,
      TangleB.FramedHom.cval_castIso hθ _ (congrArg (List.map pt) hl) rfl,
      cval_capSlab hθ hpt hcapa hL hR hc₁]
    simp only [castIso, eqToIso.hom, eqToHom_trans_assoc]
    have conj : ∀ {A A' B B' Z : V} (f : A' ⟶ B') (g : B' ⟶ Z) (h₁ h₂ : A = A') (h₃ : B' = B)
        (h₄ : B = B'), (eqToHom h₁ ≫ f ≫ eqToHom h₃) ≫ eqToHom h₄ ≫ g = eqToHom h₂ ≫ f ≫ g := by
      intros A A' B B' Z f g h₁ h₂ h₃ h₄
      subst h₁ h₃
      simp
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    exact conj _ _ _ _ _ _

end Slabs

/-- **The value of nested planar caps.** Let a diagram without coupons and annular ribbons go from
a centred row `A` to a row without points, in the plane of the centres, with at most one critical
point of the height on each ribbon, each a nondegenerate maximum. Let the points of `A` be
labelled by a word `w` followed by the partners of its labels in the opposite order, each ribbon
ending at a label of `w` and at its partner. Then the value is the nested caps `cap` of `w`. -/
theorem presentedVal_eq_nestedCaps (hθ : TensorCat.IsRibbon θ) {A B : Boundary V}
    (D : Diagram A B) (h0 : D.graph.coupons = 0) (hann : ∀ r, D.graph.annular r = false)
    (hA : A.IsCentred) (hB : B.IsCentred) (hplane : D.InCentrePlane)
    (hcrit : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 = 0 →
      iteratedDeriv 2 (fun s => (D.strand r s).2.2) s < 0)
    (hone : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (deriv (D.strand r) s).2.2 = 0 → (deriv (D.strand r) s').2.2 = 0 → s = s')
    {α : Type w} (P : α → (ℝ × ℝ) × (ℝ × ℝ) × V × Bool) (σ : α → α) (w : List α)
    (hl : A.pointList = (w ++ (w.map σ).reverse).map P) (hl' : B.pointList = [])
    (hends : ∀ a b, [a, b].Sublist (w ++ (w.map σ).reverse) → ∀ r e e',
      D.strand r (level e) = ((P a).1.1, (P a).1.2, level false) →
      D.strand r (level e') = ((P b).1.1, (P b).1.2, level false) → a ∈ w ∧ b = σ a)
    (cap : ∀ a, signedObj ((P a).2.2.1, (P a).2.2.2) ⊗
      signedObj ((P (σ a)).2.2.1, (P (σ a)).2.2.2) ⟶ 𝟙_ V)
    (hcap : ∀ a ∈ w,
      ∃ ha : ((P a).2.2.1, (P a).2.2.2) = ((P (σ a)).2.2.1, !(P (σ a)).2.2.2),
        eqToHom (congrArg signedObj ha) ▷ signedObj ((P (σ a)).2.2.1, (P (σ a)).2.2.2) ≫
          (letterPairing θ ((P (σ a)).2.2.1, (P (σ a)).2.2.2)).evaluation' = cap a) :
    D.presentedVal hθ hA hB =
      A.evalObjIso.hom ≫
        eqToHom ((congrArg (listObj signedObj)
          (show A.colWord = (w ++ (w.map σ).reverse).map
              (fun a => ((P a).2.2.1, (P a).2.2.2)) by
            rw [Boundary.colWord, hl, List.map_map]; rfl)).trans
          (wordObj_eq_listObj signedObj (fun a => ((P a).2.2.1, (P a).2.2.2))
            (w ++ (w.map σ).reverse)).symm) ≫
        nestedCaps (obj := fun a => signedObj ((P a).2.2.1, (P a).2.2.2)) σ cap w [] ≫
        eqToHom (congrArg (listObj signedObj) (show [] = B.colWord by
          rw [Boundary.colWord, hl', List.map_nil])) ≫
        B.evalObjIso.inv := by
  obtain ⟨D', hiso, h0', hann', hplane', hcrit', hheight', q, hsame⟩ :=
    exists_isotopicB_distinct_heights D h0 hann hplane (fun x => x < 0) hcrit hone
  obtain ⟨W, hW, hWcap⟩ := exists_isMorseWord_of_maxima h0' hA hB hann' hplane' hcrit' hheight'
  obtain ⟨hp, hcl⟩ := hplane'.exists_tangleClass_eq_wordClass h0' hA hB hann' hW
  obtain ⟨chord, hadm, hchord⟩ := exists_admits_chord D' h0' hA hB
    (fun _ => P) (w ++ (w.map σ).reverse) [] hl (by simpa using hl')
  have hcolA : (w ++ (w.map σ).reverse).map (fun a => ((P a).2.2.1, (P a).2.2.2)) =
      A.colWord := by
    rw [Boundary.colWord, hl, List.map_map]
    rfl
  have hcolB : ([] : List (V × Bool)) = B.colWord := by
    rw [Boundary.colWord, hl', List.map_nil]
  have hnd : (w ++ (w.map σ).reverse).Nodup := by
    have h : A.pointList.Nodup :=
      hA.pairwise_pointList.imp fun {a b} h e => by subst e; exact lt_irrefl _ h
    rw [hl] at h
    exact h.of_map P
  have hpairs : ∀ a b, [a, b].Sublist (w ++ (w.map σ).reverse) →
      chord false a = chord false b → a ∈ w ∧ b = σ a := fun a b hab h => by
    obtain ⟨r', e, e', h1, h2⟩ :=
      (hchord false a (hab.subset (by simp)) false b (hab.subset (by simp))).1 h
    obtain ⟨r, rfl⟩ := q.surjective r'
    exact hends a b hab r e e' ((hsame r e).symm.trans h1) ((hsame r e').symm.trans h2)
  have hc := D'.noCircles_tangleClass h0' hA hB hann'
  rw [hcl] at hc hadm
  have hsigns : B.signs = [] := by
    rw [hB.signs_eq, ← hcolB]; rfl
  have key : ∀ {v u : List Bool} (hp : IsPath v W u), u = [] →
      (TangleB.FramedHom.stacking.wordClass W hp).NoCircles →
      (w ++ (w.map σ).reverse).map (fun a => (P a).2.2.2) = v →
      (TangleB.FramedHom.stacking.wordClass W hp).Admits
        ((w ++ (w.map σ).reverse).map (chord false)) [] →
      (TangleB.FramedHom.stacking.wordClass W hp).cval hθ
          ((w ++ (w.map σ).reverse).map fun a => ((P a).2.2.1, (P a).2.2.2)) [] =
        eqToHom (wordObj_eq_listObj signedObj (fun a => ((P a).2.2.1, (P a).2.2.2)) _).symm ≫
          nestedCaps (obj := fun a => signedObj ((P a).2.2.1, (P a).2.2.2)) σ cap w [] := by
    intro v u hp hu hc hv hadm
    subst hu
    exact cval_wordClass_eq_nestedCaps (σ := σ) (cap := cap)
      (pt := fun a => ((P a).2.2.1, (P a).2.2.2)) hθ (chord false) W hWcap hp hc w hnd hpairs hcap
      hv hadm
  rw [Diagram.presentedVal_eq_val hθ hA hB hann, Diagram.val_eq_freeVal hθ h0 hA hB,
    D.freeVal_eq_of_isotopicB hθ h0 hA hB hiso h0', Diagram.freeVal, hcl,
    TangleB.FramedHom.cval_castIso hθ _ hcolA.symm hcolB.symm,
    key hp hsigns hc (by rw [hA.signs_eq, ← hcolA, List.map_map]; rfl) hadm]
  simp only [Boundary.evalObjIso, Iso.trans_hom, eqToIso.hom, Autonomous.castIso, Category.assoc]
  congr 2
  have key' : ∀ {A A₁ B B' D Z : V} (p : A = A₁) (q : A₁ = B) (e : A = B) (g : B ⟶ B')
      (h : B' ⟶ D) (r : D ⟶ Z),
      eqToHom p ≫ ((eqToHom q ≫ g) ≫ h) ≫ r = eqToHom e ≫ g ≫ h ≫ r := by
    intros A A₁ B B' D Z p q e g h r
    subst p q
    simp
  exact key' _ _ _ _ _ _

end LatticeConjectures.Skein
