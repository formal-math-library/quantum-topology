/-
A block with a circle is split by the births and the deaths of the circle.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.LocalMoves
import Canon.Lemmas.FoamCategories.Kirby.TangleBicategoryLinear
import Canon.Lemmas.FoamCategories.Kirby.TowerBlocks
import Canon.Lemmas.FoamCategories.Kirby.Windows.Splitting

/-!
# A block with a circle

If the words of three blocks are moved to one word of crossings on smoothings with one diagram,
the first with one circle and the other two without, and their shifts differ by the degrees of
the two births, the first block is the sum of the other two.  Maps in the degree of the identity
are scalars and there are none above it, so any births and deaths with the circle value `θ` split
the block.

## Main definitions

* `FoamCat.stackSummand`: a smoothing below a fixed complex, as a functor.

## Main results

* `FoamCat.eq_zero_of_bareDisks_deg_lt`: no morphisms above the degree of the bare disks.
* `FoamCat.isSplitting_of_twoSummands`: scalars and a triangle make every two births a basis.
* `FoamCat.isSplitting_circleBlock`: a block with a circle.
-/

open CategoryTheory BarNatan Finset

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

section Degree

variable {R : Type} [CommRing R] {N : ℕ}

/-- **No morphisms in the wrong degree.** -/
theorem eq_zero_of_deg_bareDisks_sub (X Y : ShiftedDotted R N)
    (h : ∀ d : ℕ, (bareDisks X.smoothing Y.smoothing).deg - 2 * d ≠ X.shift - Y.shift)
    (f : X ⟶ Y) : f = 0 := by
  refine WideSubcategory.hom_ext _ ?_
  have hf : Cob3Dotl.degPart R (X.shift - Y.shift) f.hom = f.hom := by
    refine Cob3Dotl.degPart_of_mem R ?_
    have h1 := f.property
    change f.hom ∈ Cob3Dotl.shiftedHom R X.obj Y.obj at h1
    unfold Cob3Dotl.shiftedHom at h1
    rw [Cob3Dotl.homogeneous_eq_homDeg] at h1
    exact h1
  refine hf.symm.trans ?_
  refine Submodule.span_induction (p := fun g _ => Cob3Dotl.degPart R (X.shift - Y.shift) g = 0)
    ?_ (map_zero _) ?_ ?_ (Cob3Dotl.mem_span_isDisks R f.hom)
  · rintro _ ⟨C, hC, rfl⟩
    refine Cob3Dotl.degPart_of_mem_of_ne R (Cob3Dotl.homMk_mem_homDeg R C) fun e => ?_
    obtain ⟨δ, hδ, -, rfl⟩ := (DottedCobordism.isDisks_iff C).1 hC
    have e' := (deg_disks X.smoothing Y.smoothing δ hδ).symm.trans
      ((DottedCobordism.deg_eq_degree _).trans e)
    rw [deg_bareDisks] at h
    exact h _ e'
  · rintro g g' _ _ hg hg'
    rw [map_add, hg, hg', add_zero]
  · rintro r g _ hg
    rw [map_smul, hg, smul_zero]

/-- **No morphisms above the degree of the bare disks.** -/
theorem eq_zero_of_bareDisks_deg_lt (X Y : ShiftedDotted R N)
    (h : (bareDisks X.smoothing Y.smoothing).deg < X.shift - Y.shift) (f : X ⟶ Y) : f = 0 :=
  eq_zero_of_deg_bareDisks_sub X Y (fun d => by omega) f

end Degree

section Abstract

variable {k : Type} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]

/-- **Any two births are a basis.**  If `Z` is the sum of `X` and `X₀`, their endomorphisms are
scalars and no map goes from `X` to `X₀`, then births and deaths with the circle value `θ` such
that the dotted ones compose to zero split `Z`. -/
theorem isSplitting_of_twoSummands {X X₀ Z : C} (T : TwoSummands Z X₀ X)
    (hX : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (hX₀ : ∀ f : X₀ ⟶ X₀, ∃ c : k, f = c • 𝟙 X₀)
    (h0 : ∀ f : X ⟶ X₀, f = 0) {θ : k} (hθ : θ ≠ 0) {A : X ⟶ Z} {D : X₀ ⟶ Z} {E : Z ⟶ X}
    {B : Z ⟶ X₀} (hAE : A ≫ E = θ • 𝟙 X) (hDB : D ≫ B = θ • 𝟙 X₀) (hDE : D ≫ E = 0) :
    IsSplitting θ A D E B := by
  refine ⟨hθ, hAE, hDB, h0 _, ?_⟩
  set G := θ • 𝟙 Z - (E ≫ A + B ≫ D) with hG
  have hAG : A ≫ G = 0 := by
    simp [G, reassoc_of% hAE, reassoc_of% h0 (A ≫ B), Linear.comp_smul]
  have hDG : D ≫ G = 0 := by
    simp [G, reassoc_of% hDE, reassoc_of% hDB, Linear.comp_smul]
  have hsplit : ∀ {W : C} (f : W ⟶ Z),
      f = (f ≫ T.fst) ≫ T.inl + (f ≫ T.snd) ≫ T.inr := fun f => by
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, T.total, Category.comp_id]
  obtain ⟨a, ha⟩ := hX (A ≫ T.snd)
  have hA : A = a • T.inr := by
    rw [hsplit A, h0 (A ≫ T.fst), Limits.zero_comp, zero_add, ha, Linear.smul_comp,
      Category.id_comp]
  have hscal : ∀ {W Y : C} {t : W ⟶ Y} {c : k}, c • t = 0 → c = 0 ∨ t = 0 := fun {W Y t c} h => by
    by_cases hc : c = 0
    · exact Or.inl hc
    · exact Or.inr ((IsUnit.smul_eq_zero (Ne.isUnit hc)).1 h)
  have hinr : T.inr ≫ G = 0 := by
    rw [hA, Linear.smul_comp] at hAG
    rcases hscal hAG with e | e
    · rw [hA, e, zero_smul, Limits.zero_comp] at hAE
      have hid : 𝟙 X = 0 := (hscal hAE.symm).resolve_left hθ
      rw [← Category.id_comp (T.inr ≫ G), hid, Limits.zero_comp]
    · exact e
  obtain ⟨d, hd⟩ := hX₀ (D ≫ T.fst)
  have hinl : T.inl ≫ G = 0 := by
    have e := hsplit D
    rw [hd] at e
    rw [e, Preadditive.add_comp, Category.assoc, Category.assoc, hinr, Limits.comp_zero, add_zero,
      Linear.smul_comp, Category.id_comp] at hDG
    rcases hscal hDG with e' | e'
    · have hB : T.inr ≫ B = 0 := h0 _
      rw [e, e', zero_smul, Limits.zero_comp, zero_add, Category.assoc, hB,
        Limits.comp_zero] at hDB
      have hid : 𝟙 X₀ = 0 := (hscal hDB.symm).resolve_left hθ
      rw [← Category.id_comp (T.inl ≫ G), hid, Limits.zero_comp]
    · exact e'
  have : G = 0 := by
    rw [← Category.id_comp G, ← T.total, Preadditive.add_comp, Category.assoc, Category.assoc,
      hinr, hinl, Limits.comp_zero, Limits.comp_zero, add_zero]
  exact sub_eq_zero.1 this

end Abstract

section Stack

variable {k : Type} [CommRing k] {a b c : ℕ}

/-- A smoothing in one degree below a fixed complex, as a functor of the smoothing. -/
def stackSummand (C : TangleKom k (b + c)) (r : ℤ) :
    ShiftedDotted k (a + b) ⥤
      HomotopyCategory (Mat_ (ShiftedDotted k (a + c))) (ComplexShape.up ℤ) where
  obj P := toHtpy.obj (C.stack (summandKom r P)).1
  map {P P'} φ := toHtpy.map
    (stackHom (Y := summandKom r P) (Y' := summandKom r P') (𝟙 C.1) (oneSummandHom r φ))
  map_id P := by
    have e : oneSummandHom (c := ComplexShape.up ℤ) r (𝟙 P) = 𝟙 (summandKom r P).1 :=
      HomologicalComplex.hom_ext _ _ fun p => by
        funext x z
        obtain rfl : x = z := Subsingleton.elim (α := PLift (p = r)) _ _
        exact (Mat_.id_apply_self ((oneSummand (ComplexShape.up ℤ) r P).X p) x).symm
    rw [e, stackHom_id]
    exact toHtpy.map_id _
  map_comp {P P' P''} φ ψ := by
    have e : oneSummandHom (c := ComplexShape.up ℤ) r φ ≫ oneSummandHom r ψ =
        oneSummandHom r (φ ≫ ψ) := HomologicalComplex.hom_ext _ _ fun p => by
      funext x z
      exact Fintype.sum_subsingleton (fun _ : PLift (p = r) => φ ≫ ψ) x
    rw [← Functor.map_comp, stackHom_comp, Category.id_comp]
    exact congrArg (fun f => toHtpy.map
      (stackHom (Y := summandKom r P) (Y' := summandKom r P'') (𝟙 C.1) f)) e.symm

instance stackSummand_additive (C : TangleKom k (b + c)) (r : ℤ) :
    (stackSummand (a := a) C r).Additive where
  map_add {P P' φ ψ} := by
    have e : oneSummandHom (c := ComplexShape.up ℤ) r (φ + ψ) =
        oneSummandHom r φ + oneSummandHom r ψ :=
      HomologicalComplex.hom_ext _ _ fun p => rfl
    exact ((congrArg (fun f => toHtpy.map
        (stackHom (Y := summandKom r P) (Y' := summandKom r P') (𝟙 C.1) f)) e).trans
      (congrArg toHtpy.map (stackHom_add_right _ _ _))).trans (toHtpy.map_add)

instance stackSummand_linear (C : TangleKom k (b + c)) (r : ℤ) :
    (stackSummand (a := a) C r).Linear k where
  map_smul {P P'} φ s := by
    have e : oneSummandHom (c := ComplexShape.up ℤ) r (s • φ) = s • oneSummandHom r φ :=
      HomologicalComplex.hom_ext _ _ fun p => rfl
    exact ((congrArg (fun f => toHtpy.map
        (stackHom (Y := summandKom r P) (Y' := summandKom r P') (𝟙 C.1) f)) e).trans
      (congrArg toHtpy.map (stackHom_smul_right _ _ _))).trans (toHtpy.map_smul s _)

/-- Below an invertible complex every class comes from the smoothings. -/
theorem stackSummand_map_surjective (C : TangleKom k (b + c)) (C' : TangleKom k (c + b))
    (e : HomotopyEquiv (C'.stack C).1 (straightKom k b).1)
    (e' : HomotopyEquiv (C.stack C').1 (straightKom k c).1) (r : ℤ)
    {P P' : ShiftedDotted k (a + b)}
    (g : (stackSummand C r).obj P ⟶ (stackSummand C r).obj P') :
    ∃ φ : P ⟶ P', (stackSummand C r).map φ = g := by
  obtain ⟨f, hf, -⟩ := stackAbove_bijective C C' e e' g
  obtain ⟨φ, hφ⟩ := (map_oneSummandHom_bijective r).2 (toHtpy.map f)
  exact ⟨φ, (map_stackHom_congr rfl hφ).trans hf⟩

end Stack

section Pictures

variable {k : Type} [Field k] {N : ℕ}

/-- The endomorphisms of a smoothing without circles are the scalars. -/
theorem exists_eq_smul_id_of_isEmpty_loop {X : ShiftedDotted k N} (hX : IsEmpty X.smoothing.Loop)
    (f : X ⟶ X) :
    ∃ c : k, f = c • 𝟙 X := by
  obtain ⟨G, hG, -⟩ := exists_free_generator_of_pair_eq X X rfl (by simp)
  obtain ⟨a, ha⟩ := hG f
  obtain ⟨b, hb⟩ := hG (𝟙 X)
  by_cases h : b = 0
  · exact ⟨0, by rw [← Category.comp_id f, hb, h, zero_smul, zero_smul, Limits.comp_zero]⟩
  · exact ⟨a / b, by rw [ha, hb, smul_smul, div_mul_cancel₀ a h]⟩

/-- No maps go down two degrees between smoothings without circles with one diagram. -/
theorem eq_zero_of_pair_eq {X Y : ShiftedDotted k N} (hX : IsEmpty X.smoothing.Loop)
    (hY : IsEmpty Y.smoothing.Loop) (hp : X.smoothing.pair = Y.smoothing.pair)
    (hs : 0 < X.shift - Y.shift) (f : X ⟶ Y) : f = 0 := by
  refine eq_zero_of_bareDisks_deg_lt X Y ?_ f
  have h1 := two_mul_arcCircles_of_pair_eq hp
  have h2 := two_mul_card_even X.smoothing
  rw [deg_bareDisks, Fintype.card_eq_zero, Fintype.card_eq_zero]
  omega

/-- Smoothings with one diagram pair their points alike. -/
theorem pair_eq_of_toDiagram_eq {n b : ℕ} {O O' : Smoothing (n + b)}
    (h : O.toDiagram = (O'.toDiagram : Diagram n b)) : O.pair = O'.pair := by
  funext i
  have := congrFun (congrArg Subtype.val h) ((boundaryEquiv n b).symm i)
  simpa [Smoothing.toDiagram] using this

end Pictures

section Block

variable {k : Type} [Field k] {n b c : ℕ}

/-- **A block with a circle is split** by any births and deaths in the degrees of the circle that
have the circle value `θ` and whose dotted ones compose to zero. -/
theorem isSplitting_circleBlock {x y z x₁ y₁ z₁ x₂ y₂ z₂ : TowerStage} {u u' v : List PlanarPiece}
    {D₀ : Diagram n b} (hv : IsCrossingWord b v)
    (hm : WordMove n (x.word ++ y.word ++ z.word) (u' ++ v))
    (hm₁ : WordMove n (x₁.word ++ y₁.word ++ z₁.word) (u ++ v))
    (hm₂ : WordMove n (x₂.word ++ y₂.word ++ z₂.word) (u ++ v))
    (hu' : HasSmoothing k n u' D₀ 1) (hu : HasSmoothing k n u D₀ 0)
    (hb : towerAfter n [x, y, z] = c) (hb₁ : towerAfter n [x₁, y₁, z₁] = c)
    (hb₂ : towerAfter n [x₂, y₂, z₂] = c) (hc : wordAfter n (x.word ++ y.word ++ z.word) = c)
    (hc₁ : wordAfter n (x₁.word ++ y₁.word ++ z₁.word) = c)
    (hc₂ : wordAfter n (x₂.word ++ y₂.word ++ z₂.word) = c)
    (hh₁ : z₁.hShift + y₁.hShift + x₁.hShift +
        (wordCrossings (x₁.word ++ y₁.word ++ z₁.word) / 2 : ℕ) =
      z.hShift + y.hShift + x.hShift + (wordCrossings (x.word ++ y.word ++ z.word) / 2 : ℕ))
    (hh₂ : z₂.hShift + y₂.hShift + x₂.hShift +
        (wordCrossings (x₂.word ++ y₂.word ++ z₂.word) / 2 : ℕ) =
      z.hShift + y.hShift + x.hShift + (wordCrossings (x.word ++ y.word ++ z.word) / 2 : ℕ))
    (hq₁ : z₁.qShift + y₁.qShift + x₁.qShift +
        (wordCrossings (x₁.word ++ y₁.word ++ z₁.word) / 2 : ℕ) =
      z.qShift + y.qShift + x.qShift + (wordCrossings (x.word ++ y.word ++ z.word) / 2 : ℕ) + 1)
    (hq₂ : z₂.qShift + y₂.qShift + x₂.qShift +
        (wordCrossings (x₂.word ++ y₂.word ++ z₂.word) / 2 : ℕ) + 1 =
      z.qShift + y.qShift + x.qShift + (wordCrossings (x.word ++ y.word ++ z.word) / 2 : ℕ))
    {θ : k} (hθ : θ ≠ 0)
    {A : toHtpy.obj (castTop hb₁ (towerComplex k n [x₁, y₁, z₁])).1 ⟶
      toHtpy.obj (castTop hb (towerComplex k n [x, y, z])).1}
    {D : toHtpy.obj (castTop hb₂ (towerComplex k n [x₂, y₂, z₂])).1 ⟶
      toHtpy.obj (castTop hb (towerComplex k n [x, y, z])).1}
    {E : toHtpy.obj (castTop hb (towerComplex k n [x, y, z])).1 ⟶
      toHtpy.obj (castTop hb₁ (towerComplex k n [x₁, y₁, z₁])).1}
    {B : toHtpy.obj (castTop hb (towerComplex k n [x, y, z])).1 ⟶
      toHtpy.obj (castTop hb₂ (towerComplex k n [x₂, y₂, z₂])).1}
    (hAE : A ≫ E = θ • 𝟙 _) (hDB : D ≫ B = θ • 𝟙 _) (hDE : D ≫ E = 0) :
    IsSplitting θ A D E B := by
  obtain ⟨hbc, O, d, hO, hl, hd, ⟨F⟩⟩ := nonempty_blockIso_smoothing hv hm hu' hb hc
  obtain ⟨_, O₁, d₁, hO₁, hl₁, hd₁, ⟨F₁⟩⟩ := nonempty_blockIso_smoothing hv hm₁ hu hb₁ hc₁
  obtain ⟨_, O₂, d₂, hO₂, hl₂, hd₂, ⟨F₂⟩⟩ := nonempty_blockIso_smoothing hv hm₂ hu hb₂ hc₂
  subst hbc
  simp only [castTop_rfl] at F F₁ F₂
  have hr₁ : z₁.hShift + y₁.hShift + x₁.hShift + d₁ = z.hShift + y.hShift + x.hShift + d := by
    omega
  have hr₂ : z₂.hShift + y₂.hShift + x₂.hShift + d₂ = z.hShift + y.hShift + x.hShift + d := by
    omega
  rw [hr₁] at F₁
  rw [hr₂] at F₂
  obtain ⟨C', ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inverse_crossingWord (k := k) hv
  have : IsEmpty O₂.Loop := Fintype.card_eq_zero_iff.1 hl₂
  have : IsEmpty O₁.Loop := Fintype.card_eq_zero_iff.1 hl₁
  obtain ⟨T₀, -, -⟩ := ShiftedDotted.exists_twoSummands_disks (R := k) (O := O₂) (O' := O₁) (B := O)
    (Smoothing.nonempty_iso (hO₂.trans hO₁.symm) (hl₂.trans hl₁.symm)).some
    (fun q => congrFun (pair_eq_of_toDiagram_eq (hO.trans hO₂.symm)) q)
    (Fintype.equivFinOfCardEq hl).symm
    (m := z₂.qShift + y₂.qShift + x₂.qShift + d₂) (m' := z.qShift + y.qShift + x.qShift + d)
    (m'' := z₁.qShift + y₁.qShift + x₁.qShift + d₁) (by omega) (by omega)
  let S := stackSummand (a := n) (crossingWordKom (k := k) hv) (z.hShift + y.hShift + x.hShift + d)
  have hsurj : ∀ {P P' : ShiftedDotted k (n + b)} (g : S.obj P ⟶ S.obj P'),
      ∃ φ : P ⟶ P', S.map φ = g := fun g =>
    stackSummand_map_surjective (crossingWordKom (k := k) hv) C' e₂ e₁ _ g
  have hconj : ∀ {W W' V V' : HomotopyCategory (Mat_ (ShiftedDotted k (n + b))) (ComplexShape.up ℤ)}
      (i : W ≅ V) (j : W' ≅ V') (f : W ⟶ W'), f = i.hom ≫ (i.inv ≫ f ≫ j.hom) ≫ j.inv :=
    fun i j f => by simp
  refine isSplitting_of_twoSummands ((T₀.map S).ofIso F.symm F₂.symm F₁.symm) (fun f => ?_)
    (fun f => ?_) (fun f => ?_) hθ hAE hDB hDE
  · obtain ⟨φ, hφ⟩ := hsurj (F₁.inv ≫ f ≫ F₁.hom)
    obtain ⟨s, rfl⟩ := exists_eq_smul_id_of_isEmpty_loop (X := ShiftedDotted.of k O₁ _) ‹_› φ
    have e : F₁.inv ≫ f ≫ F₁.hom = s • 𝟙 _ :=
      hφ.symm.trans ((S.map_smul s _).trans (congrArg (s • ·) (S.map_id _)))
    exact ⟨s, by rw [hconj F₁ F₁ f, e]; simp⟩
  · obtain ⟨φ, hφ⟩ := hsurj (F₂.inv ≫ f ≫ F₂.hom)
    obtain ⟨s, rfl⟩ := exists_eq_smul_id_of_isEmpty_loop (X := ShiftedDotted.of k O₂ _) ‹_› φ
    have e : F₂.inv ≫ f ≫ F₂.hom = s • 𝟙 _ :=
      hφ.symm.trans ((S.map_smul s _).trans (congrArg (s • ·) (S.map_id _)))
    exact ⟨s, by rw [hconj F₂ F₂ f, e]; simp⟩
  · obtain ⟨φ, hφ⟩ := hsurj (F₁.inv ≫ f ≫ F₂.hom)
    have e : F₁.inv ≫ f ≫ F₂.hom = 0 := hφ.symm.trans ((congrArg S.map
      (eq_zero_of_pair_eq (X := ShiftedDotted.of k O₁ _) (Y := ShiftedDotted.of k O₂ _) ‹_› ‹_›
        (pair_eq_of_toDiagram_eq (hO₁.trans hO₂.symm))
        (by simp only [ShiftedDotted.shift_of]; omega) φ)).trans (S.map_zero _ _))
    rw [hconj F₁ F₂ f, e]
    simp

end Block

end FoamCat

end
