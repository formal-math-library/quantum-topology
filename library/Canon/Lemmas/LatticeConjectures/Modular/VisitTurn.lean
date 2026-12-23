/-
The end of a visit turns to the other sheet at a corner.
-/
import Canon.Lemmas.LatticeConjectures.Modular.VisitState

/-!
# The end of a visit at a corner

The move of an end from one sheet to the other at a corner puts the point of the corner and its
partner across the rim in their places: the sheet that the end leaves gets complete cups, with
the scalar of the exchange of the last pair, the sheet it comes into gets an open one.

## Main results

* `LatticeConjectures.Modular.map_singlePush_rimCap`: the caps of a corner with one point more.
* `LatticeConjectures.Modular.endVertex_topBottom`,
  `LatticeConjectures.Modular.endVertex_bottomTop`:
  the two turns.
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace LatticeConjectures.Modular

section Corners

variable {α : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {obj : α → C} {k : α} {w₀ w₁ w₂ w₃ w₄ w₅ v : List α}

/-- A point pushed into the first corner of six parts is inserted into the word. -/
theorem IsShuffle.corner₀ {G : obj k ⊗ wordObj obj w₁ ⟶ wordObj obj v}
    (s : IsShuffle obj [k] w₁ v ((ρ_ (obj k)).hom ▷ _ ≫ G)) :
    IsShuffle obj [k] (w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅)))))
      (w₀ ++ (v ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅))))) ((ρ_ (obj k)).hom ▷ _ ≫
        Modular.pushPast (sixIso obj w₀ w₁ w₂ w₃ w₄ w₅)
          (Modular.pushInto (Iso.refl _) G (Iso.refl _)) (sixIso obj w₀ v w₂ w₃ w₄ w₅)) := by
  have h := (s.intoPart (w₂ ++ (w₃ ++ (w₄ ++ w₅))) (appendIso obj w₂ _ ≪≫ whiskerLeftIso _
    (appendIso obj w₃ _ ≪≫ whiskerLeftIso _ (appendIso obj w₄ w₅)))).pastPart w₀
  rw [pushPast_conj] at h
  exact h

/-- A point pushed into the middle corner of six parts is inserted into the word. -/
theorem IsShuffle.corner₁ {G : obj k ⊗ wordObj obj w₃ ⟶ wordObj obj v}
    (s : IsShuffle obj [k] w₃ v ((ρ_ (obj k)).hom ▷ _ ≫ G)) :
    IsShuffle obj [k] (w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅)))))
      (w₀ ++ (w₁ ++ (w₂ ++ (v ++ (w₄ ++ w₅))))) ((ρ_ (obj k)).hom ▷ _ ≫
        Modular.pushPast (sixIso obj w₀ w₁ w₂ w₃ w₄ w₅)
          (Modular.pushPast (Iso.refl _) (Modular.pushPast (Iso.refl _)
            (Modular.pushInto (Iso.refl _) G (Iso.refl _)) (Iso.refl _)) (Iso.refl _))
          (sixIso obj w₀ w₁ w₂ v w₄ w₅)) := by
  have h := (((s.intoPart (w₄ ++ w₅) (appendIso obj w₄ w₅)).pastPart w₂).pastPart w₁).pastPart w₀
  rw [pushPast_conj] at h
  exact h

/-- A point pushed into the last corner of six parts is inserted into the word. -/
theorem IsShuffle.corner₂ {G : obj k ⊗ wordObj obj w₅ ⟶ wordObj obj v}
    (s : IsShuffle obj [k] w₅ v ((ρ_ (obj k)).hom ▷ _ ≫ G)) :
    IsShuffle obj [k] (w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ w₅)))))
      (w₀ ++ (w₁ ++ (w₂ ++ (w₃ ++ (w₄ ++ v))))) ((ρ_ (obj k)).hom ▷ _ ≫
        Modular.pushPast (sixIso obj w₀ w₁ w₂ w₃ w₄ w₅)
          (Modular.pushPast (Iso.refl _) (Modular.pushPast (Iso.refl _)
            (Modular.pushPast (Iso.refl _) (Modular.pushPast (Iso.refl _) G (Iso.refl _))
              (Iso.refl _)) (Iso.refl _)) (Iso.refl _))
          (sixIso obj w₀ w₁ w₂ w₃ w₄ v)) := by
  have h0 : IsShuffle obj [k] w₅ v ((ρ_ (obj k)).hom ▷ _ ≫
      obj k ◁ (Iso.refl (wordObj obj w₅)).hom ≫ G ≫ (Iso.refl (wordObj obj v)).inv) := by
    simpa using s
  have h := ((((h0.pastPart w₄).pastPart w₃).pastPart w₂).pastPart w₁).pastPart w₀
  rw [pushPast_conj] at h
  simp only [show ∀ x y : C, whiskerLeftIso x (Iso.refl y) = Iso.refl _ from fun x y => by
    ext; simp, Iso.trans_refl] at h
  exact h

omit [BraidedCategory C] in
/-- A push into the first of two parts. -/
theorem pushInto_refl {Y R R' V : C} (h : Y ⊗ R ⟶ R') :
    Modular.pushInto (Iso.refl (R ⊗ V)) h (Iso.refl (R' ⊗ V)) = (α_ Y R V).inv ≫ h ▷ V := by
  simp [Modular.pushInto]

/-- A push past the first of two parts. -/
theorem pushPast_refl {Y R V V' : C} (h : Y ⊗ V ⟶ V') :
    Modular.pushPast (Iso.refl (R ⊗ V)) h (Iso.refl (R ⊗ V')) =
      ((α_ Y R V).symm ≪≫ whiskerRightIso (β_ Y R) V ≪≫ α_ R Y V).hom ≫ R ◁ h := by
  simp [Modular.pushPast]

end Corners

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool} {σ τ : α → α}

section Sheet

variable [BraidedCategory T.Obj] [DecidableEq α] (hτ : ∀ a, pt (τ a) = opposite (pt a))
  {R V V' : T.Obj} {l l' : List α} {a : pointsObj T pt l ≅ R ⊗ V}
  {b : pointsObj T pt l' ≅ R ⊗ V'} {k z : α} {m : pointObj T (pt k) ⊗ V ⟶ V'}
  (s : IsShuffle (fun a => pointObj T (pt a)) [k] l l'
    ((ρ_ (pointObj T (pt k))).hom ▷ _ ≫ pushPast a m b)) (hl : l'.Nodup)
include s hl

/-- An end comes into a sheet with a partner put at a corner. -/
theorem closedSheet_comp_turn (hk : τ z = k) :
    closedSheet hτ l a ≫ R ◁ ((cupAt hτ z ≫ pointObj T (pt z) ◁
        eqToHom (congrArg (fun a => pointObj T (pt a)) hk)) ▷ V ≫ (α_ _ _ _).hom ≫
          pointObj T (pt z) ◁ m) = openSheet hτ z l' b := by
  subst hk
  simpa using closedSheet_comp_open hτ s hl

/-- An end leaves a sheet for a place at a corner. -/
theorem openSheet_comp_turn {c : ℂ} (hτi : Function.Involutive τ) (hk : z = k)
    (hc : cupAt hτ z ≫ (β_ (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))))
    (hy : τ z ∈ l)
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (l.filter fun x => decide (x ≠ τ z)) f)
    (hg : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ) l' f) :
    openSheet hτ z l a ≫ R ◁ ((eqToHom (congrArg (fun a => pointObj T (pt a)) hk) ≫
        (λ_ _).inv) ▷ V ≫ (α_ _ _ _).hom ≫ 𝟙_ T.Obj ◁ m) =
      (if l'.idxOf (τ z) < l'.idxOf z then c else 1) • closedSheet hτ l' b := by
  subst hk
  rw [show ((eqToHom (congrArg (fun a => pointObj T (pt a)) (rfl : z = z)) ≫
      (λ_ _).inv) ▷ V ≫ (α_ _ _ _).hom ≫ 𝟙_ T.Obj ◁ m) = m ≫ (λ_ V').inv by
    rw [leftUnitor_inv_naturality]; simp]
  rw [MonoidalCategory.whiskerLeft_comp,
    reassoc_of% openSheet_comp_push hτ hτi hc s hl hy hf hg, closedSheet, Linear.smul_comp,
    Category.assoc]

end Sheet

section Linear

variable (B : T.Braiding) {q : T.Obj × T.Obj} (r : ℂ)

/-- A scalar in the bottom component of a morphism of sheets. -/
theorem map_smul_fst {p : T.Obj × T.Obj} (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) :
    (tensor T.Obj).map (X := p) (Y := q) (r • f, g) =
      r • (tensor T.Obj).map (X := p) (Y := q) (f, g) := by
  simp [tensorHom_def, Linear.smul_comp, MonoidalLinear.smul_whiskerRight]

/-- A scalar in the top component of a morphism of sheets. -/
theorem map_smul_snd {p : T.Obj × T.Obj} (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) :
    (tensor T.Obj).map (X := p) (Y := q) (f, r • g) =
      r • (tensor T.Obj).map (X := p) (Y := q) (f, g) := by
  simp [tensorHom_def, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul]

/-- Scalars in both components of a morphism of sheets. -/
theorem map_smul_both {p : T.Obj × T.Obj} {c : ℂ} {n n' : p ⟶ q} (h₁ : n.1 = r • n'.1)
    (h₂ : n.2 = c • n'.2) :
    (tensor T.Obj).map n = (r * c) • (tensor T.Obj).map n' := by
  rw [show n = (r • n'.1, c • n'.2) from Prod.ext h₁ h₂, map_smul_fst, map_smul_snd, smul_smul]
  rfl

/-- A scalar in a morphism whiskered on the right inside a composite. -/
theorem comp_smul_whiskerRight_comp {P Q R X S : T.Obj} {f g : Q ⟶ R} (h : f = r • g)
    (a : P ⟶ Q ⊗ X) (b : R ⊗ X ⟶ S) : a ≫ f ▷ X ≫ b = r • (a ≫ g ▷ X ≫ b) := by
  simp [h, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- A scalar in a pair created in front of a word. -/
theorem whiskerTurn_smul {X R Y V V' : T.Obj} {Z : T.Obj} (f : X ⟶ R ⊗ (Z ⊗ V)) (η : Z ⟶ Y)
    (g : Y ⊗ V ⟶ V') :
    f ≫ R ◁ ((r • η) ▷ V ≫ g) = r • (f ≫ R ◁ (η ▷ V ≫ g)) := by
  simp [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul]

end Linear

variable (hσ : ∀ a, pt (σ a) = opposite (pt a)) (hτ : ∀ a, pt (τ a) = opposite (pt a))
  (B : T.Braiding)

/-- **The caps of a corner with one point more**: the point and its partner across the rim are
put in their places. -/
theorem map_singlePush_rimCap {k : α} {l l' : List α} (hl : l'.Nodup) (hσj : Function.Injective σ)
    (h : Splits [k] l l') :
    letI := B.braidedCategory
    (tensor T.Obj).map (X := (pointObj T (pt k), pointObj T (pt (σ k))) ⊗
          (pointsObj T pt l, pointsObj T pt (l.map σ)))
        (Y := (pointsObj T pt l', pointsObj T pt (l'.map σ)))
        ((letI := reverseBraiding T.Obj; singlePush T pt k l l'),
          singlePush T pt (σ k) (l.map σ) (l'.map σ)) ≫ rimCap hσ B l' =
      pairCap (k' := (pointObj T (pt k), pointObj T (pt (σ k))))
        (k := (pointsObj T pt l, pointsObj T pt (l.map σ))) (foldCap hσ B k) (rimCap hσ B l) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  obtain ⟨H, hH, e⟩ := exists_shuffle_rimCap hσ B
    (@Splits.isShuffle _ _ _ T _ (reverseBraiding T.Obj) pt _ _ _ h)
  have hs : IsShuffle (fun a => pointObj T (pt a)) [σ k] (l.map σ) (l'.map σ)
      ((ρ_ (pointObj T (pt (σ k)))).hom ▷ _ ≫ (ρ_ _).inv ▷ _ ≫ H) := by
    rw [hom_inv_whiskerRight_assoc]; exact hH
  rw [← eq_singlePush hs (hl.map hσj)]
  let g : ((pointObj T (pt k), pointObj T (pt (σ k))) : T.Obj × T.Obj) ⟶
      (pointsObj T pt [k], pointsObj T pt ([k].map σ)) := ((ρ_ _).inv, (ρ_ _).inv)
  change (tensor T.Obj).map ((g ▷ ((pointsObj T pt l, pointsObj T pt (l.map σ)) : T.Obj × T.Obj)) ≫
    ((@wordShuffle _ _ _ T _ (reverseBraiding T.Obj) pt [k] l l', H) :
      (pointsObj T pt [k], pointsObj T pt ([k].map σ)) ⊗
        (pointsObj T pt l, pointsObj T pt (l.map σ)) ⟶
      (pointsObj T pt l', pointsObj T pt (l'.map σ)))) ≫ rimCap hσ B l' = _
  rw [Functor.map_comp, Category.assoc, e, ← map_rightUnitor_inv_rimCap B hσ k, pairCap, pairCap,
    ← tensorHom_id g, ← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom_assoc,
    CategoryTheory.Functor.map_id, Category.id_comp]

include hσ in
/-- A corner with one point more, in the two sheets. -/
theorem isShuffle_cornerPair {k : α} {l l' : List α} (h : Splits [k] l l') :
    letI := B.braidedCategory
    @IsShuffle α T.Obj _ _ (reverseBraiding T.Obj) (fun b => pointObj T (pt b)) [k] l l'
        ((ρ_ (pointObj T (pt k))).hom ▷ _ ≫
          (letI := reverseBraiding T.Obj; singlePush T pt k l l')) ∧
      IsShuffle (fun b => pointObj T (pt b)) [σ k] (l.map σ) (l'.map σ)
        ((ρ_ (pointObj T (pt (σ k)))).hom ▷ _ ≫ singlePush T pt (σ k) (l.map σ) (l'.map σ)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hb := @Splits.isShuffle _ _ _ T _ (reverseBraiding T.Obj) pt _ _ _ h
  obtain ⟨H, hH, -⟩ := exists_shuffle_rimCap hσ B hb
  exact ⟨@isShuffle_singlePush _ _ _ T α pt (reverseBraiding T.Obj) _ _ _ ⟨_, hb⟩,
    isShuffle_singlePush ⟨H, hH⟩⟩

/-- The corners of a word without repetitions have none. -/
theorem nodup_corner_of_word {W : VertexWords α} (h : (W.word σ false).Nodup) (j : Fin 3) :
    (W.corner j).Nodup := by
  refine h.sublist ?_
  fin_cases j <;> simp only [VertexWords.word, VertexWords.cornerIn, cond_false]
  · exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  · exact ((((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _))
  · exact (((((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _))

/-- A front vertex whose cups have a scalar. -/
theorem frontVertex_smul {R q K₀ A K₁ B' K₂ : T.Obj × T.Obj} {S : T.Obj}
    (e : letI := B.braidedCategory; (tensor T.Obj).obj q ≅ S) (r : ℂ)
    {n n' : 𝟙_ (T.Obj × T.Obj) ⟶ R ⊗ (q ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B' ⊗ K₂)))))}
    (h : (tensor T.Obj).map n' = r • (tensor T.Obj).map n)
    (κ₀ : letI := B.braidedCategory; (tensor T.Obj).obj K₀ ⟶ 𝟙_ T.Obj)
    (κ₁ : letI := B.braidedCategory; (tensor T.Obj).obj K₁ ⟶ 𝟙_ T.Obj)
    (κ₂ : letI := B.braidedCategory; (tensor T.Obj).obj K₂ ⟶ 𝟙_ T.Obj) (a b : T.Obj) :
    letI := B.braidedCategory
    frontVertex e n' κ₀ κ₁ κ₂ a b = r • frontVertex e n κ₀ κ₁ κ₂ a b := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  simp only [frontVertex, markedVertex, create, h, Linear.comp_smul,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

variable (hσi : Function.Involutive σ) (hτi : Function.Involutive τ) {R F S : Bool → List α}
  {C C' : Fin 3 → List α} {a z z' : α} {p : M × Bool} {c u : ℂ} [DecidableEq α]

include hσi in
/-- **An end turns from the top sheet to the bottom one** at the corner `g`. -/
theorem endVertex_topBottom (g : Fin 3) (hza : σ a = z) (hz' : τ z' = a)
    (hz : pt z = p) (hzp : pt z' = p)
    (hc : letI := B.braidedCategory
      cupAt hτ z ≫ (β_ (pointObj T (pt z)) (pointObj T (pt (τ z)))).hom =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))))
    (hu : letI := B.braidedCategory
      ∀ x : T.Obj, u • ((endIso hz true).inv ▷ x ≫
        (tensor T.Obj).map (X := endPair T pt z true)
          (Y := endPair T pt z' false ⊗ (pointObj T (pt a), pointObj T (pt (σ a))))
          (cupAt hτ z' ≫ _ ◁ eqToHom (congrArg (fun b => pointObj T (pt b)) hz'),
            eqToHom (congrArg (fun b => pointObj T (pt b)) hza.symm) ≫ (λ_ _).inv) ▷ x ≫
        split _ _ x ≫
        (tensor T.Obj).obj (endPair T pt z' false) ◁
          capBehind (k := (pointObj T (pt a), pointObj T (pt (σ a)))) (foldCap hσ B a) x ≫
          (endIso hzp false).hom ▷ x) =
      (BraidSlide.crossing true (pointObj T p) x).hom ≫
        (BraidSlide.crossing false (pointObj T p) x).inv)
    (hC : ∀ j, j ≠ g → C' j = C j) (hs : Splits [a] (C g) (C' g))
    (hy : τ z ∈ (VertexWords.mk R F S C).word σ true)
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (((VertexWords.mk R F S C).word σ true).filter fun x => decide (x ≠ τ z)) f)
    (hn : ∀ top, ((VertexWords.mk R F S C').word σ top).Nodup)
    (hk : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      ((VertexWords.mk R F S C').word σ true) f) (x₁ x₂ : T.Obj) :
    letI := B.braidedCategory
    endVertex hσ hτ B ⟨R, F, S, C⟩ hz true x₁ x₂ ≫
        (tensor T.Obj).obj (pointsPair T pt (fun top => ((R top).map σ).reverse)) ◁
          ((BraidSlide.place true (pointObj T p)
              [wordBundle T pt F ⊗ x₁, wordBundle T pt S ⊗ x₂] g).hom ≫
            (BraidSlide.place false (pointObj T p)
              [wordBundle T pt F ⊗ x₁, wordBundle T pt S ⊗ x₂] g).inv) =
      (u * if ((VertexWords.mk R F S C').word σ true).idxOf (τ z) <
          ((VertexWords.mk R F S C').word σ true).idxOf z then c else 1) •
        endVertex hσ hτ B ⟨R, F, S, C'⟩ hzp false x₁ x₂ := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  obtain ⟨c₀, c₁, c₂, rfl⟩ : ∃ l₀ l₁ l₂, C = ![l₀, l₁, l₂] :=
    ⟨C 0, C 1, C 2, funext fun j => by fin_cases j <;> rfl⟩
  obtain ⟨d₀, d₁, d₂, rfl⟩ : ∃ l₀ l₁ l₂, C' = ![l₀, l₁, l₂] :=
    ⟨C' 0, C' 1, C' 2, funext fun j => by fin_cases j <;> rfl⟩
  let ι : endPair T pt z true ⟶
      endPair T pt z' false ⊗ (pointObj T (pt a), pointObj T (pt (σ a))) :=
    ((u • (cupAt hτ z' ≫ _ ◁ eqToHom (congrArg (fun b => pointObj T (pt b)) hz')),
      eqToHom (congrArg (fun b => pointObj T (pt b)) hza.symm) ≫ (λ_ _).inv) :
        ((𝟙_ T.Obj, pointObj T (pt z)) : T.Obj × T.Obj) ⟶
          (pointObj T (pt z'), 𝟙_ T.Obj) ⊗ (pointObj T (pt a), pointObj T (pt (σ a))))
  have h : ∀ x : T.Obj, (endIso hz true).inv ▷ x ≫ (tensor T.Obj).map ι ▷ x ≫ split _ _ x ≫
      (tensor T.Obj).obj (endPair T pt z' false) ◁
        capBehind (k := (pointObj T (pt a), pointObj T (pt (σ a)))) (foldCap hσ B a) x ≫
          (endIso hzp false).hom ▷ x =
      (BraidSlide.crossing true (pointObj T p) x).hom ≫
        (BraidSlide.crossing false (pointObj T p) x).inv := fun x =>
    (comp_smul_whiskerRight_comp u (map_smul_fst u _ _) _ _).trans (hu x)
  have hd := nodup_corner_of_word (hn false) g
  fin_cases g
  · obtain rfl : d₁ = c₁ := hC 1 (by decide)
    obtain rfl : d₂ = c₂ := hC 2 (by decide)
    obtain ⟨sb, st⟩ := isShuffle_cornerPair hσ B (show Splits [a] c₀ d₀ from hs)
    refine (frontVertex_corner₀ (A := pointsPair T pt F) (B := pointsPair T pt S)
      (K₀ := (pointsObj T pt c₀, pointsObj T pt (c₀.map σ)))
      (K₁ := (pointsObj T pt d₁, pointsObj T pt (d₁.map σ)))
      (K₂ := (pointsObj T pt d₂, pointsObj T pt (d₂.map σ)))
      (endIso hz true) (endIso hzp false) ι (foldCap hσ B a) h
      (sheetState (σ := σ) hτ B ⟨R, F, S, ![c₀, d₁, d₂]⟩ z true) _ _ _ x₁ x₂ _
      (map_singlePush_rimCap hσ B hd hσi.injective hs)).trans ?_
    have e₁ := @closedSheet_comp_turn _ _ _ T α pt τ (reverseBraiding T.Obj) _
      hτ _ _ _ _ _ _ _ a z' _
      (letI := reverseBraiding T.Obj; IsShuffle.corner₀ (w₀ := ((R false).map σ).reverse)
        (w₂ := F false) (w₃ := d₁)
        (w₄ := S false) (w₅ := d₂) sb) (hn false) hz'
    have e₂ := openSheet_comp_turn (T := T) hτ
      (IsShuffle.corner₀ (w₀ := ((R true).map σ).reverse)
        (w₂ := F true) (w₃ := d₁.map σ)
        (w₄ := S true) (w₅ := d₂.map σ) st) (hn true) hτi hza.symm hc hy hf hk
    simp only [pushInto_refl] at e₁ e₂
    exact frontVertex_smul B _ _ (map_smul_both u
      ((whiskerTurn_smul u _ _ _).trans (congrArg (u • ·) e₁)) e₂) _ _ _ x₁ x₂
  · obtain rfl : d₀ = c₀ := hC 0 (by decide)
    obtain rfl : d₂ = c₂ := hC 2 (by decide)
    obtain ⟨sb, st⟩ := isShuffle_cornerPair hσ B (show Splits [a] c₁ d₁ from hs)
    refine (frontVertex_corner₁ (A := pointsPair T pt F) (B := pointsPair T pt S)
      (K₀ := (pointsObj T pt d₀, pointsObj T pt (d₀.map σ)))
      (K₁ := (pointsObj T pt c₁, pointsObj T pt (c₁.map σ)))
      (K₂ := (pointsObj T pt d₂, pointsObj T pt (d₂.map σ)))
      (endIso hz true) (endIso hzp false) ι (foldCap hσ B a) h
      (sheetState (σ := σ) hτ B ⟨R, F, S, ![d₀, c₁, d₂]⟩ z true) _ _ _ x₁ x₂ _
      (map_singlePush_rimCap hσ B hd hσi.injective hs)).trans ?_
    have e₁ := @closedSheet_comp_turn _ _ _ T α pt τ (reverseBraiding T.Obj) _
      hτ _ _ _ _ _ _ _ a z' _
      (letI := reverseBraiding T.Obj; IsShuffle.corner₁ (w₀ := ((R false).map σ).reverse) (w₁ := d₀)
        (w₂ := F false)
        (w₄ := S false) (w₅ := d₂) sb) (hn false) hz'
    have e₂ := openSheet_comp_turn (T := T) hτ
      (IsShuffle.corner₁ (w₀ := ((R true).map σ).reverse) (w₁ := d₀.map σ)
        (w₂ := F true)
        (w₄ := S true) (w₅ := d₂.map σ) st) (hn true) hτi hza.symm hc hy hf hk
    simp only [pushInto_refl, pushPast_refl] at e₁ e₂
    exact frontVertex_smul B _ _ (map_smul_both u
      ((whiskerTurn_smul u _ _ _).trans (congrArg (u • ·) e₁)) e₂) _ _ _ x₁ x₂
  · obtain rfl : d₀ = c₀ := hC 0 (by decide)
    obtain rfl : d₁ = c₁ := hC 1 (by decide)
    obtain ⟨sb, st⟩ := isShuffle_cornerPair hσ B (show Splits [a] c₂ d₂ from hs)
    refine (frontVertex_corner₂ (A := pointsPair T pt F) (B := pointsPair T pt S)
      (K₀ := (pointsObj T pt d₀, pointsObj T pt (d₀.map σ)))
      (K₁ := (pointsObj T pt d₁, pointsObj T pt (d₁.map σ)))
      (K₂ := (pointsObj T pt c₂, pointsObj T pt (c₂.map σ)))
      (endIso hz true) (endIso hzp false) ι (foldCap hσ B a) h
      (sheetState (σ := σ) hτ B ⟨R, F, S, ![d₀, d₁, c₂]⟩ z true) _ _ _ x₁ x₂ _
      (map_singlePush_rimCap hσ B hd hσi.injective hs)).trans ?_
    have e₁ := @closedSheet_comp_turn _ _ _ T α pt τ (reverseBraiding T.Obj) _
      hτ _ _ _ _ _ _ _ a z' _
      (letI := reverseBraiding T.Obj; IsShuffle.corner₂ (w₀ := ((R false).map σ).reverse) (w₁ := d₀)
        (w₂ := F false) (w₃ := d₁)
        (w₄ := S false) sb) (hn false) hz'
    have e₂ := openSheet_comp_turn (T := T) hτ
      (IsShuffle.corner₂ (w₀ := ((R true).map σ).reverse) (w₁ := d₀.map σ)
        (w₂ := F true) (w₃ := d₁.map σ)
        (w₄ := S true) st) (hn true) hτi hza.symm hc hy hf hk
    simp only [pushPast_refl] at e₁ e₂
    exact frontVertex_smul B _ _ (map_smul_both u
      ((whiskerTurn_smul u _ _ _).trans (congrArg (u • ·) e₁)) e₂) _ _ _ x₁ x₂

include hσi in
/-- **An end turns from the bottom sheet to the top one** at the corner `g`. -/
theorem endVertex_bottomTop (g : Fin 3) (hza : a = z) (hz' : τ z' = σ a)
    (hz : pt z = p) (hzp : pt z' = p)
    (hc : letI := B.braidedCategory
      cupAt hτ z ≫ (β_ (pointObj T (pt (τ z))) (pointObj T (pt z))).inv =
      c • (cupAt hτ (τ z) ≫
        pointObj T (pt (τ z)) ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hτi z))))
    (hu : letI := B.braidedCategory
      ∀ x : T.Obj, u • ((endIso hz false).inv ▷ x ≫
        (tensor T.Obj).map (X := endPair T pt z false)
          (Y := endPair T pt z' true ⊗ (pointObj T (pt a), pointObj T (pt (σ a))))
          (eqToHom (congrArg (fun b => pointObj T (pt b)) hza.symm) ≫ (λ_ _).inv,
            cupAt hτ z' ≫ _ ◁ eqToHom (congrArg (fun b => pointObj T (pt b)) hz')) ▷ x ≫
        split _ _ x ≫
        (tensor T.Obj).obj (endPair T pt z' true) ◁
          capBehind (k := (pointObj T (pt a), pointObj T (pt (σ a)))) (foldCap hσ B a) x ≫
          (endIso hzp true).hom ▷ x) =
      (BraidSlide.crossing false (pointObj T p) x).hom ≫
        (BraidSlide.crossing true (pointObj T p) x).inv)
    (hC : ∀ j, j ≠ g → C' j = C j) (hs : Splits [a] (C g) (C' g))
    (hy : τ z ∈ (VertexWords.mk R F S C).word σ false)
    (hf : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      (((VertexWords.mk R F S C).word σ false).filter fun x => decide (x ≠ τ z)) f)
    (hn : ∀ top, ((VertexWords.mk R F S C').word σ top).Nodup)
    (hk : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ)
      ((VertexWords.mk R F S C').word σ false) f) (x₁ x₂ : T.Obj) :
    letI := B.braidedCategory
    endVertex hσ hτ B ⟨R, F, S, C⟩ hz false x₁ x₂ ≫
        (tensor T.Obj).obj (pointsPair T pt (fun top => ((R top).map σ).reverse)) ◁
          ((BraidSlide.place false (pointObj T p)
              [wordBundle T pt F ⊗ x₁, wordBundle T pt S ⊗ x₂] g).hom ≫
            (BraidSlide.place true (pointObj T p)
              [wordBundle T pt F ⊗ x₁, wordBundle T pt S ⊗ x₂] g).inv) =
      (u * if ((VertexWords.mk R F S C').word σ false).idxOf (τ z) <
          ((VertexWords.mk R F S C').word σ false).idxOf z then c else 1) •
        endVertex hσ hτ B ⟨R, F, S, C'⟩ hzp true x₁ x₂ := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  obtain ⟨c₀, c₁, c₂, rfl⟩ : ∃ l₀ l₁ l₂, C = ![l₀, l₁, l₂] :=
    ⟨C 0, C 1, C 2, funext fun j => by fin_cases j <;> rfl⟩
  obtain ⟨d₀, d₁, d₂, rfl⟩ : ∃ l₀ l₁ l₂, C' = ![l₀, l₁, l₂] :=
    ⟨C' 0, C' 1, C' 2, funext fun j => by fin_cases j <;> rfl⟩
  let ι : endPair T pt z false ⟶
      endPair T pt z' true ⊗ (pointObj T (pt a), pointObj T (pt (σ a))) :=
    ((eqToHom (congrArg (fun b => pointObj T (pt b)) hza.symm) ≫ (λ_ _).inv,
      u • (cupAt hτ z' ≫ _ ◁ eqToHom (congrArg (fun b => pointObj T (pt b)) hz'))) :
        ((pointObj T (pt z), 𝟙_ T.Obj) : T.Obj × T.Obj) ⟶
          (𝟙_ T.Obj, pointObj T (pt z')) ⊗ (pointObj T (pt a), pointObj T (pt (σ a))))
  have h : ∀ x : T.Obj, (endIso hz false).inv ▷ x ≫ (tensor T.Obj).map ι ▷ x ≫ split _ _ x ≫
      (tensor T.Obj).obj (endPair T pt z' true) ◁
        capBehind (k := (pointObj T (pt a), pointObj T (pt (σ a)))) (foldCap hσ B a) x ≫
          (endIso hzp true).hom ▷ x =
      (BraidSlide.crossing false (pointObj T p) x).hom ≫
        (BraidSlide.crossing true (pointObj T p) x).inv := fun x =>
    (comp_smul_whiskerRight_comp u (map_smul_snd u _ _) _ _).trans (hu x)
  have hd := nodup_corner_of_word (hn false) g
  fin_cases g
  · obtain rfl : d₁ = c₁ := hC 1 (by decide)
    obtain rfl : d₂ = c₂ := hC 2 (by decide)
    obtain ⟨sb, st⟩ := isShuffle_cornerPair hσ B (show Splits [a] c₀ d₀ from hs)
    refine (frontVertex_corner₀ (A := pointsPair T pt F) (B := pointsPair T pt S)
      (K₀ := (pointsObj T pt c₀, pointsObj T pt (c₀.map σ)))
      (K₁ := (pointsObj T pt d₁, pointsObj T pt (d₁.map σ)))
      (K₂ := (pointsObj T pt d₂, pointsObj T pt (d₂.map σ)))
      (endIso hz false) (endIso hzp true) ι (foldCap hσ B a) h
      (sheetState (σ := σ) hτ B ⟨R, F, S, ![c₀, d₁, d₂]⟩ z false) _ _ _ x₁ x₂ _
      (map_singlePush_rimCap hσ B hd hσi.injective hs)).trans ?_
    have e₁ := @openSheet_comp_turn _ _ _ T α pt τ (reverseBraiding T.Obj) _ hτ _ _ _ _ _ _ _ a z _
      (letI := reverseBraiding T.Obj; IsShuffle.corner₀ (w₀ := ((R false).map σ).reverse)
        (w₂ := F false) (w₃ := d₁)
        (w₄ := S false) (w₅ := d₂) sb) (hn false) _ hτi hza.symm hc hy hf hk
    have e₂ := closedSheet_comp_turn (T := T) (z := z') hτ
      (IsShuffle.corner₀ (w₀ := ((R true).map σ).reverse)
        (w₂ := F true) (w₃ := d₁.map σ)
        (w₄ := S true) (w₅ := d₂.map σ) st) (hn true) hz'
    simp only [pushInto_refl] at e₁ e₂
    exact frontVertex_smul B _ _ ((map_smul_both _ e₁
      ((whiskerTurn_smul u _ _ _).trans (congrArg (u • ·) e₂))).trans
        (congrArg (· • _) (mul_comm _ u))) _ _ _ x₁ x₂
  · obtain rfl : d₀ = c₀ := hC 0 (by decide)
    obtain rfl : d₂ = c₂ := hC 2 (by decide)
    obtain ⟨sb, st⟩ := isShuffle_cornerPair hσ B (show Splits [a] c₁ d₁ from hs)
    refine (frontVertex_corner₁ (A := pointsPair T pt F) (B := pointsPair T pt S)
      (K₀ := (pointsObj T pt d₀, pointsObj T pt (d₀.map σ)))
      (K₁ := (pointsObj T pt c₁, pointsObj T pt (c₁.map σ)))
      (K₂ := (pointsObj T pt d₂, pointsObj T pt (d₂.map σ)))
      (endIso hz false) (endIso hzp true) ι (foldCap hσ B a) h
      (sheetState (σ := σ) hτ B ⟨R, F, S, ![d₀, c₁, d₂]⟩ z false) _ _ _ x₁ x₂ _
      (map_singlePush_rimCap hσ B hd hσi.injective hs)).trans ?_
    have e₁ := @openSheet_comp_turn _ _ _ T α pt τ (reverseBraiding T.Obj) _ hτ _ _ _ _ _ _ _ a z _
      (letI := reverseBraiding T.Obj; IsShuffle.corner₁ (w₀ := ((R false).map σ).reverse) (w₁ := d₀)
        (w₂ := F false)
        (w₄ := S false) (w₅ := d₂) sb) (hn false) _ hτi hza.symm hc hy hf hk
    have e₂ := closedSheet_comp_turn (T := T) (z := z') hτ
      (IsShuffle.corner₁ (w₀ := ((R true).map σ).reverse) (w₁ := d₀.map σ)
        (w₂ := F true)
        (w₄ := S true) (w₅ := d₂.map σ) st) (hn true) hz'
    simp only [pushInto_refl, pushPast_refl] at e₁ e₂
    exact frontVertex_smul B _ _ ((map_smul_both _ e₁
      ((whiskerTurn_smul u _ _ _).trans (congrArg (u • ·) e₂))).trans
        (congrArg (· • _) (mul_comm _ u))) _ _ _ x₁ x₂
  · obtain rfl : d₀ = c₀ := hC 0 (by decide)
    obtain rfl : d₁ = c₁ := hC 1 (by decide)
    obtain ⟨sb, st⟩ := isShuffle_cornerPair hσ B (show Splits [a] c₂ d₂ from hs)
    refine (frontVertex_corner₂ (A := pointsPair T pt F) (B := pointsPair T pt S)
      (K₀ := (pointsObj T pt d₀, pointsObj T pt (d₀.map σ)))
      (K₁ := (pointsObj T pt d₁, pointsObj T pt (d₁.map σ)))
      (K₂ := (pointsObj T pt c₂, pointsObj T pt (c₂.map σ)))
      (endIso hz false) (endIso hzp true) ι (foldCap hσ B a) h
      (sheetState (σ := σ) hτ B ⟨R, F, S, ![d₀, d₁, c₂]⟩ z false) _ _ _ x₁ x₂ _
      (map_singlePush_rimCap hσ B hd hσi.injective hs)).trans ?_
    have e₁ := @openSheet_comp_turn _ _ _ T α pt τ (reverseBraiding T.Obj) _ hτ _ _ _ _ _ _ _ a z _
      (letI := reverseBraiding T.Obj; IsShuffle.corner₂ (w₀ := ((R false).map σ).reverse) (w₁ := d₀)
        (w₂ := F false) (w₃ := d₁)
        (w₄ := S false) sb) (hn false) _ hτi hza.symm hc hy hf hk
    have e₂ := closedSheet_comp_turn (T := T) (z := z') hτ
      (IsShuffle.corner₂ (w₀ := ((R true).map σ).reverse) (w₁ := d₀.map σ)
        (w₂ := F true) (w₃ := d₁.map σ)
        (w₄ := S true) st) (hn true) hz'
    simp only [pushPast_refl] at e₁ e₂
    exact frontVertex_smul B _ _ ((map_smul_both _ e₁
      ((whiskerTurn_smul u _ _ _).trans (congrArg (u • ·) e₂))).trans
        (congrArg (· • _) (mul_comm _ u))) _ _ _ x₁ x₂

end LatticeConjectures.Modular
