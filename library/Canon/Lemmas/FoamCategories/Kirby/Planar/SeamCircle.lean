/-
A circle through a seam is born, dotted and killed.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.OneSummand
import Canon.Lemmas.FoamCategories.Kirby.Planar.DotStack
import Canon.Lemmas.FoamCategories.Kirby.Planar.LoopDot
import Canon.Lemmas.FoamCategories.Kirby.Planar.PlanarArrows
import Canon.Lemmas.FoamCategories.Kirby.Planar.SeamLoop

/-!
# Births and deaths of a circle through a seam

Stacks of maps between single smoothings are the maps stacked, up to isomorphisms at the two
ends.  So any birth, the dot at a seam point of the one circle of a stack and any death compose to
a map that is not zero.

## Main results

* `FoamCat.exists_conj_stackHom`: stacked maps of smoothings.
* `FoamCat.birth_lowerSeamDot_death_ne_zero`, `FoamCat.birth_upperSeamDot_death_ne_zero`: a seam
  dot between a birth and a death.
-/

open CategoryTheory Limits BarNatan Finset

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {a b c : ℕ}

/-- **A stack of maps of smoothings is the stacked map**, up to isomorphisms at the two ends. -/
theorem exists_conj_stackHom {P P' : ShiftedDotted k (b + c)} {Q Q' : ShiftedDotted k (a + b)}
    (f : P ⟶ P') (g : Q ⟶ Q') (r r' : ℤ) (hS : 𝟙 (stackObj P Q) ≠ 0)
    (hS' : 𝟙 (stackObj P' Q') ≠ 0) :
    ∃ (i : toHtpy.obj ((summandKom r P).stack (summandKom r' Q)).1 ≅
        toHtpy.obj (summandKom (r + r') (stackObj P Q)).1)
      (i' : toHtpy.obj ((summandKom r P').stack (summandKom r' Q')).1 ≅
        toHtpy.obj (summandKom (r + r') (stackObj P' Q')).1),
      toHtpy.map (stackHom (X := summandKom r P) (X' := summandKom r P') (Y := summandKom r' Q)
          (Y' := summandKom r' Q') (oneSummandHom r f) (oneSummandHom r' g)) =
        i.hom ≫ toHtpy.map (oneSummandHom (r + r') (stackMap f g)) ≫ i'.inv := by
  classical
  let U := fun {N : ℕ} (O : ShiftedDotted k N) => oneSummand (ComplexShape.up ℤ) (r + r') O
  have hsub : ∀ {O : ShiftedDotted k (b + c)} {O₁ : ShiftedDotted k (a + b)},
      Subsingleton (((summandKom r O).stack (summandKom r' O₁)).1.X (r + r')).ι :=
    fun {O O₁} => ⟨fun z w => Subtype.ext (funext fun l => match l with
      | ⟨0, _⟩ => by
        obtain ⟨⟨p, hp⟩, ⟨u⟩⟩ := z.1 ⟨0, by omega⟩
        obtain ⟨⟨p', hp'⟩, ⟨u'⟩⟩ := w.1 ⟨0, by omega⟩
        obtain rfl : p = r := u
        obtain rfl : p' = p := u'
        rfl
      | ⟨1, _⟩ => by
        obtain ⟨⟨p, hp⟩, ⟨u⟩⟩ := z.1 ⟨1, by omega⟩
        obtain ⟨⟨p', hp'⟩, ⟨u'⟩⟩ := w.1 ⟨1, by omega⟩
        obtain rfl : p = r' := u
        obtain rfl : p' = p := u'
        rfl)⟩
  have main : ∀ {O : ShiftedDotted k (b + c)} {O₁ : ShiftedDotted k (a + b)},
      𝟙 (stackObj O O₁) ≠ 0 →
      ∃ (z : AboveIndex (stackFamily (summandKom r O).1 (summandKom r' O₁).1) (r + r'))
        (i : ((summandKom r O).stack (summandKom r' O₁)).1 ≅ U (stackObj O O₁)),
        ((upperSummand z.1).1 : ℤ) = r ∧ ((lowerSummand z.1).1 : ℤ) = r' ∧
          i.hom.f (r + r') z ⟨rfl⟩ = (stackSummandIso z.1).hom := by
    intro O O₁ hne
    let z : AboveIndex (stackFamily (summandKom r O).1 (summandKom r' O₁).1) (r + r') :=
      ⟨fun l => match l with
        | ⟨0, _⟩ => ⟨⟨r, fun hz => hne (id_stackObj_eq_zero (Or.inl
            (id_eq_zero_of_isZero r O hz)))⟩, ⟨rfl⟩⟩
        | ⟨1, _⟩ => ⟨⟨r', fun hz => hne (id_stackObj_eq_zero (Or.inr
            (id_eq_zero_of_isZero r' O₁ hz)))⟩, ⟨rfl⟩⟩, Fin.sum_univ_two _⟩
    obtain ⟨i₀⟩ : Nonempty (((summandKom r O).stack (summandKom r' O₁)).1 ≅
        U (stackObj O O₁)) := nonempty_stack_oneSummand (Or.inl rfl) r r' O O₁
    have := hsub (O := O) (O₁ := O₁)
    have : Subsingleton ((U (stackObj O O₁)).X (r + r')).ι :=
      inferInstanceAs (Subsingleton (PLift _))
    have h₁ : i₀.hom.f (r + r') z ⟨rfl⟩ ≫ i₀.inv.f (r + r') ⟨rfl⟩ z = 𝟙 _ := by
      have e := congrFun (congrFun (congrArg (fun u => HomologicalComplex.Hom.f u (r + r'))
        i₀.hom_inv_id) z) z
      exact ((Fintype.sum_subsingleton _ _).symm.trans e).trans (Mat_.id_apply_self
        (((summandKom r O).stack (summandKom r' O₁)).1.X (r + r')) z)
    have h₂ : i₀.inv.f (r + r') ⟨rfl⟩ z ≫ i₀.hom.f (r + r') z ⟨rfl⟩ = 𝟙 _ := by
      have e := congrFun (congrFun (congrArg (fun u => HomologicalComplex.Hom.f u (r + r'))
        i₀.inv_hom_id) ⟨rfl⟩) ⟨rfl⟩
      exact ((Fintype.sum_subsingleton _ _).symm.trans e).trans (Mat_.id_apply_self
        ((U (stackObj O O₁)).X (r + r')) ⟨rfl⟩)
    have hr : ∀ {Z : ShiftedDotted k (a + c)} (v : _ ⟶ Z),
        i₀.hom.f (r + r') z ⟨rfl⟩ ≫ i₀.inv.f (r + r') ⟨rfl⟩ z ≫ v = v := fun v =>
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v) h₁).trans (Category.id_comp v))
    let u : stackObj O O₁ ≅ stackObj O O₁ :=
      { hom := i₀.inv.f (r + r') ⟨rfl⟩ z ≫ (stackSummandIso z.1).hom
        inv := (stackSummandIso z.1).inv ≫ i₀.hom.f (r + r') z ⟨rfl⟩
        hom_inv_id := (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans h₂)
        inv_hom_id := (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (hr (stackSummandIso z.1).hom)).trans
            (stackSummandIso z.1).inv_hom_id) }
    refine ⟨z, i₀ ≪≫ oneSummandMapIso (r + r') u, rfl, rfl, ?_⟩
    refine (Fintype.sum_subsingleton _ ⟨rfl⟩).trans ?_
    exact hr (stackSummandIso z.1).hom
  obtain ⟨z, i, hz₀, hz₁, hi⟩ := main hS
  obtain ⟨w, i', hw₀, hw₁, hi'⟩ := main hS'
  refine ⟨toHtpy.mapIso i, toHtpy.mapIso i', ?_⟩
  rw [← Category.assoc, Functor.mapIso_hom, ← toHtpy.map_comp, Functor.mapIso_inv,
    ← toHtpy.map_comp]
  refine congrArg toHtpy.map ?_
  rw [Iso.eq_comp_inv]
  refine HomologicalComplex.hom_ext _ _ fun p => funext fun z' => funext fun y => ?_
  obtain rfl : p = r + r' := y.down
  have := hsub (O := P) (O₁ := Q)
  have := hsub (O := P') (O₁ := Q')
  have : ∀ O : ShiftedDotted k (a + c), Subsingleton ((U O).X (r + r')).ι :=
    fun _ => inferInstanceAs (Subsingleton (PLift _))
  obtain rfl : z' = z := Subsingleton.elim _ _
  obtain rfl : y = (⟨rfl⟩ : PLift _) := Subsingleton.elim (α := PLift _) _ _
  refine (Fintype.sum_subsingleton _
    (show (((summandKom r P').stack (summandKom r' Q')).1.X (r + r')).ι from w)).trans
    ((congrArg (_ ≫ ·) hi').trans ?_)
  refine Eq.trans ?_ ((Fintype.sum_subsingleton _
    (show ((U (stackObj P Q)).X (r + r')).ι from ⟨rfl⟩)).trans (congrArg (· ≫ _) hi)).symm
  have hslot : ∀ {N : ℕ} {t : ℤ} {A A' : ShiftedDotted k N} (u : A ⟶ A')
      (x : ComplexSummand (oneSummand (ComplexShape.up ℤ) t A))
      (x' : ComplexSummand (oneSummand (ComplexShape.up ℤ) t A')),
      (x.1 : ℤ) = t → (x'.1 : ℤ) = t →
        slotEntry (slotHom (oneSummandHom (c := ComplexShape.up ℤ) t u)) x x' = u := by
    rintro N t A A' u ⟨⟨p, _⟩, x⟩ ⟨⟨p', _⟩, x'⟩ h₁ h₂
    simp only at h₁ h₂
    subst h₁ h₂
    exact congrFun (congrFun (slotHom_self _ _) x) x'
  have e := stackHom_summand (X := summandKom r P) (X' := summandKom r P') (Y := summandKom r' Q)
    (Y' := summandKom r' Q') (oneSummandHom r f) (oneSummandHom r' g) z' w
  rw [hslot f _ _ hz₀ hw₀, hslot g _ _ hz₁ hw₁] at e
  exact e

/-- The bare disks out of a renamed smoothing. -/
theorem eqToHom_comp_bareDisks {N : ℕ} {B B' O : Smoothing N} (e : B' = B) :
    eqToHom (congrArg (Cob3Dotl.of k) e.symm) ≫ Cob3Dotl.homMk k (bareDisks B' O) =
      Cob3Dotl.homMk k (bareDisks B O) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

/-- The degree of the bare disks between smoothings with one pairing. -/
theorem deg_bareDisks_of_pair_eq {N : ℕ} {O B : Smoothing N} (h : O.pair = B.pair) :
    (bareDisks O B).deg = Fintype.card O.Loop + Fintype.card B.Loop := by
  have h₁ := two_mul_arcCircles_of_pair_eq h
  have h₂ := two_mul_card_even O
  rw [deg_bareDisks]
  omega

variable {K : Type} [Field K]

/-- **A birth, a stacked map that is a dot on the one circle and a death** are not zero. -/
theorem birth_stackDot_death_ne_zero {P P' : ShiftedDotted K (b + c)}
    {Q Q' : ShiftedDotted K (a + b)} {X₀ : ShiftedDotted K (a + c)} (f : P ⟶ P') (g : Q ⟶ Q')
    (r r' : ℤ) [IsEmpty X₀.smoothing.Loop] (hB : Fintype.card (stackObj P Q).smoothing.Loop = 1)
    (hp : (stackObj P Q).smoothing.pair = X₀.smoothing.pair)
    (hX : X₀.shift = (stackObj P Q).shift + 1)
    (hP : (stackObj P' Q').shift = (stackObj P Q).shift + 2)
    (l : (stackObj P Q).smoothing.Loop)
    (e : (stackObj P' Q').smoothing = (stackObj P Q).smoothing)
    (hfg : (stackMap f g).hom = Cob3Dotl.homMk K (dotAt (stackObj P Q).smoothing (.inr (.inl l))) ≫
      eqToHom (congrArg (Cob3Dotl.of K) e.symm))
    {α : toHtpy.obj (summandKom (r + r') X₀).1 ⟶
      toHtpy.obj ((summandKom r P).stack (summandKom r' Q)).1}
    {ε : toHtpy.obj ((summandKom r P').stack (summandKom r' Q')).1 ⟶
      toHtpy.obj (summandKom (r + r') X₀).1} (hα : α ≠ 0) (hε : ε ≠ 0) :
    α ≫ toHtpy.map (stackHom (X := summandKom r P) (X' := summandKom r P') (Y := summandKom r' Q)
      (Y' := summandKom r' Q') (oneSummandHom r f) (oneSummandHom r' g)) ≫ ε ≠ 0 := by
  have hO : Fintype.card X₀.smoothing.Loop = 0 := Fintype.card_eq_zero
  have t₁ : IsTopPair X₀ (stackObj P Q) := by
    have := deg_bareDisks_of_pair_eq hp.symm
    rw [IsTopPair, ← deg_bareDisks_eq_degree, this, hB, hO, hX]
    omega
  have t₂ : IsTopPair (stackObj P' Q') X₀ := by
    have := deg_bareDisks_of_pair_eq ((congrArg Smoothing.pair e).trans hp)
    rw [IsTopPair, ← deg_bareDisks_eq_degree, this, hO, hP, hX,
      show Fintype.card (stackObj P' Q').smoothing.Loop = 1 from by simp only [e, hB]]
    omega
  obtain ⟨i, i', hi⟩ := exists_conj_stackHom f g r r'
    (fun h => topMap_ne_zero t₁ (by rw [← Category.comp_id (topMap _ _ t₁), h, comp_zero]))
    (fun h => topMap_ne_zero t₂ (by rw [← Category.id_comp (topMap _ _ t₂), h, zero_comp]))
  obtain ⟨φ, hφ⟩ := (map_oneSummandHom_bijective (r + r')).2 (α ≫ i.hom)
  obtain ⟨ψ, hψ⟩ := (map_oneSummandHom_bijective (r + r')).2 (i'.inv ≫ ε)
  beta_reduce at hφ hψ
  have hzero : toHtpy.map (oneSummandHom (c := ComplexShape.up ℤ) (r + r')
      (0 : X₀ ⟶ stackObj P Q)) = 0 :=
    (congrArg toHtpy.map (HomologicalComplex.hom_ext _ 0 fun _ => rfl)).trans (toHtpy.map_zero _ _)
  obtain ⟨s, rfl⟩ := exists_eq_smul_topMap t₁ φ
  obtain ⟨t, rfl⟩ := exists_eq_smul_topMap t₂ ψ
  have hs : s ≠ 0 := fun h => hα (by
    rw [h, zero_smul, hzero] at hφ
    rw [← Category.comp_id α, ← i.hom_inv_id, ← Category.assoc, ← hφ]
    exact zero_comp)
  have hzero' : toHtpy.map (oneSummandHom (c := ComplexShape.up ℤ) (r + r')
      (0 : stackObj P' Q' ⟶ X₀)) = 0 :=
    (congrArg toHtpy.map (HomologicalComplex.hom_ext _ 0 fun _ => rfl)).trans (toHtpy.map_zero _ _)
  have ht : t ≠ 0 := fun h => hε (by
    rw [h, zero_smul, hzero'] at hψ
    rw [← Category.id_comp ε, ← i'.hom_inv_id, Category.assoc, ← hψ]
    exact comp_zero)
  intro H
  have hmap : toHtpy.map (oneSummandHom (c := ComplexShape.up ℤ) (r + r')
      ((s • topMap _ _ t₁) ≫ stackMap f g ≫ (t • topMap _ _ t₂))) = 0 := by
    refine Eq.trans ?_ H
    rw [hi]
    simp only [Category.assoc]
    rw [← reassoc_of% hφ, ← hψ, ← toHtpy.map_comp, ← toHtpy.map_comp]
    refine congrArg toHtpy.map (HomologicalComplex.hom_ext _ _ fun p => funext fun x => funext
      fun z => ?_)
    exact ((Fintype.sum_subsingleton (fun _ : PLift (p = r + r') => _ ≫ _) x).trans
      (congrArg (_ ≫ ·)
      (Fintype.sum_subsingleton (fun _ : PLift (p = r + r') => _ ≫ _) x))).symm
  have h0 : (s • topMap _ _ t₁) ≫ stackMap f g ≫ (t • topMap _ _ t₂) = 0 :=
    (map_oneSummandHom_bijective (r + r')).1 (hmap.trans
      ((congrArg toHtpy.map (HomologicalComplex.hom_ext
        (oneSummandHom (c := ComplexShape.up ℤ) (r + r') (0 : X₀ ⟶ X₀)) 0 fun _ => rfl)).trans
          (toHtpy.map_zero _ _)).symm)
  rw [Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, smul_smul,
    IsUnit.smul_eq_zero (Ne.isUnit (mul_ne_zero hs ht))] at h0
  refine homMk_birth_loopDot_death_ne_zero (R := K) hB (fun j => congrFun hp j) l ?_
  have h1 := congrArg InducedWideCategory.Hom.hom h0
  change (topMap _ _ t₁).hom ≫ (stackMap f g).hom ≫ (topMap _ _ t₂).hom = 0 at h1
  rw [hom_topMap, hfg, hom_topMap] at h1
  refine Eq.trans (congrArg (fun u => _ ≫ u) ?_) h1
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_comp_bareDisks e))).symm

variable {O : Smoothing (b + c)} {O' : Smoothing (a + b)} {O₀ : Smoothing (a + c)} {t q s : ℤ}
  [IsEmpty O₀.Loop]
  (hB : Fintype.card
    (stackObj (ShiftedDotted.of K O t) (ShiftedDotted.of K O' q)).smoothing.Loop = 1)
  (hp : (stackObj (ShiftedDotted.of K O t) (ShiftedDotted.of K O' q)).smoothing.pair = O₀.pair)
  (hs : s = t + q + 1) (S : Set (Fin b))
  (hY : ∀ i ∈ S, ∃ j ∈ S, O'.pair (boundaryEquiv a b (.inr i)) = boundaryEquiv a b (.inr j))
  (hX : ∀ i ∈ S, ∃ j ∈ S, O.pair (boundaryEquiv b c (.inl i)) = boundaryEquiv b c (.inl j))
  {i : Fin b} (hi : i ∈ S) (r r' : ℤ)

include hB hp hs hY hX hi

/-- **A birth, a dot at the seam on the lower smoothing and a death** are not zero. -/
theorem birth_lowerSeamDot_death_ne_zero
    {α : toHtpy.obj (summandKom (r + r') (ShiftedDotted.of K O₀ s)).1 ⟶ toHtpy.obj
      ((summandKom r (ShiftedDotted.of K O t)).stack (summandKom r' (ShiftedDotted.of K O' q))).1}
    {ε : toHtpy.obj ((summandKom r (ShiftedDotted.of K O t)).stack
        (summandKom r' (ShiftedDotted.of K O' (q + 2)))).1 ⟶
      toHtpy.obj (summandKom (r + r') (ShiftedDotted.of K O₀ s)).1} (hα : α ≠ 0) (hε : ε ≠ 0) :
    α ≫ toHtpy.map (stackHom (X := summandKom r (ShiftedDotted.of K O t))
      (X' := summandKom r (ShiftedDotted.of K O t))
      (Y := summandKom r' (ShiftedDotted.of K O' q))
      (Y' := summandKom r' (ShiftedDotted.of K O' (q + 2)))
      (oneSummandHom r (𝟙 (ShiftedDotted.of K O t)))
      (oneSummandHom r' (smoothingDot O' (boundaryEquiv a b (.inr i)) q))) ≫ ε ≠ 0 := by
  obtain ⟨l, hl⟩ := (exists_loop_stackDot (ShiftedDotted.of K O t) (ShiftedDotted.of K O' q) S
    hY hX hi).1
  have : IsEmpty (ShiftedDotted.of K O₀ s).smoothing.Loop := ‹_›
  let P := ShiftedDotted.of K O t
  have hF : (fun z => (stackSlots P (ShiftedDotted.of K O' q) z).smoothing) =
      fun z => (stackSlots P (ShiftedDotted.of K O' (q + 2)) z).smoothing :=
    funext fun z => match z with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
  refine birth_stackDot_death_ne_zero (X₀ := ShiftedDotted.of K O₀ s) _ _ r r' hB hp
    (by simp only [shift_stackObj, ShiftedDotted.shift_of]; omega)
    (by simp only [P, shift_stackObj, ShiftedDotted.shift_of]; omega) l
    (congrArg ((stackArcs a b c).smoothing) hF.symm)
    ?_ hα hε
  rw [stackMap_hom_of_eq (f := 𝟙 P) (g := smoothingDot O' (boundaryEquiv a b (.inr i)) q)
    (Cob3Dotl.homMk_id K O).symm rfl, ← hl]
  exact homMk_dotMap_of_eq _ hF fun z => match z with
    | ⟨0, _⟩ => HEq.rfl
    | ⟨1, _⟩ => HEq.rfl

/-- **A birth, a dot at the seam on the upper smoothing and a death** are not zero. -/
theorem birth_upperSeamDot_death_ne_zero
    {α : toHtpy.obj (summandKom (r + r') (ShiftedDotted.of K O₀ s)).1 ⟶ toHtpy.obj
      ((summandKom r (ShiftedDotted.of K O t)).stack (summandKom r' (ShiftedDotted.of K O' q))).1}
    {ε : toHtpy.obj ((summandKom r (ShiftedDotted.of K O (t + 2))).stack
        (summandKom r' (ShiftedDotted.of K O' q))).1 ⟶
      toHtpy.obj (summandKom (r + r') (ShiftedDotted.of K O₀ s)).1} (hα : α ≠ 0) (hε : ε ≠ 0) :
    α ≫ toHtpy.map (stackHom (X := summandKom r (ShiftedDotted.of K O t))
      (X' := summandKom r (ShiftedDotted.of K O (t + 2)))
      (Y := summandKom r' (ShiftedDotted.of K O' q))
      (Y' := summandKom r' (ShiftedDotted.of K O' q))
      (oneSummandHom r (smoothingDot O (boundaryEquiv b c (.inl i)) t))
      (oneSummandHom r' (𝟙 (ShiftedDotted.of K O' q)))) ≫ ε ≠ 0 := by
  obtain ⟨l, hl⟩ := (exists_loop_stackDot (ShiftedDotted.of K O t) (ShiftedDotted.of K O' q) S
    hY hX hi).2
  have : IsEmpty (ShiftedDotted.of K O₀ s).smoothing.Loop := ‹_›
  let Q := ShiftedDotted.of K O' q
  have hF : (fun z => (stackSlots (ShiftedDotted.of K O t) Q z).smoothing) =
      fun z => (stackSlots (ShiftedDotted.of K O (t + 2)) Q z).smoothing :=
    funext fun z => match z with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
  refine birth_stackDot_death_ne_zero (X₀ := ShiftedDotted.of K O₀ s) _ _ r r' hB hp
    (by simp only [shift_stackObj, ShiftedDotted.shift_of]; omega)
    (by simp only [Q, shift_stackObj, ShiftedDotted.shift_of]; omega) l
    (congrArg ((stackArcs a b c).smoothing) hF.symm)
    ?_ hα hε
  rw [stackMap_hom_of_eq (f := smoothingDot O (boundaryEquiv b c (.inl i)) t) (g := 𝟙 Q)
    rfl (Cob3Dotl.homMk_id K O').symm, ← hl]
  exact homMk_dotMap_of_eq _ hF fun z => match z with
    | ⟨0, _⟩ => HEq.rfl
    | ⟨1, _⟩ => HEq.rfl

end FoamCat

end
