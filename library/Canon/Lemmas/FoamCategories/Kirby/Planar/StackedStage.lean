/-
Maps of planar stages beside planar stages, after and before other maps.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.StackedTop
import Canon.Lemmas.FoamCategories.Kirby.Planar.StageCircle

/-!
# Maps of stages between maps

Between planar stages whose circles are at most one more than the degree between them every map
that is not zero is a unit times the canonical class.  So such a map of one of two planar stages,
after or before any map that is not zero from or to a third, gives a map that is not zero, as
long as the degree stays that large.

## Main results

* `FoamCat.exists_smul_topClass_of_ne_zero`, `FoamCat.eqUpToUnit_of_loops_le`: maps of one stage.
* `FoamCat.comp_whiskerRight_ne_zero`, `FoamCat.whiskerRight_comp_ne_zero`,
  `FoamCat.comp_whiskerLeft_ne_zero`, `FoamCat.whiskerLeft_comp_ne_zero`: maps of two stages.
-/

open CategoryTheory Limits BarNatan Finset Bicategory

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {K : Type} [Field K]

/-- Over a field no shifted smoothing is zero. -/
theorem id_shiftedDotted_ne_zero {N : ℕ} (X : ShiftedDotted K N) : 𝟙 X ≠ 0 := fun e => by
  have ht : IsTopPair (ShiftedDotted.of K X.smoothing
      (X.shift + (bareDisks X.smoothing X.smoothing).toCobordism.degree)) X :=
    (add_sub_cancel_left X.shift _ :)
  exact topMap_ne_zero ht ((Category.comp_id _).symm.trans
    ((congrArg (topMap _ _ ht ≫ ·) e).trans comp_zero))

variable {n m c : ℕ} {x x' p p' u : List PlanarPiece}

/-- The circles of two stacked planar stages are those of the two words together. -/
theorem card_loop_stackObj_of_hasSmoothing (hx : IsPlanarWord n m x) (hp : IsPlanarWord m c p)
    {D : Diagram n c} {l : ℕ} (h : HasSmoothing K n (x ++ p) D l) (q t : ℤ) :
    Fintype.card (stackObj (planarObj K hp t) (planarObj K hx q)).smoothing.Loop = l := by
  obtain ⟨-, e⟩ :=
    ((hasSmoothing_planarSmoothing hx).append (hasSmoothing_planarSmoothing hp)).unique h
  exact (loopCount_stackObj (planarObj K hp t) (planarObj K hx q)).trans
    ((congrArg (· + _) (Nat.add_comm _ _)).trans e)

variable {hx : IsPlanarWord n m x} {hx' : IsPlanarWord n m x'} {h q q' : ℤ}

/-- **A map that is not zero in the degree of the circles** is a unit times the canonical
class. -/
theorem exists_smul_topClass_of_ne_zero {D D' : Diagram n m} {l l' : ℕ}
    (hs : HasSmoothing K n x D l) (hs' : HasSmoothing K n x' D' l')
    {δ : towerArrow K n [(h, q, x)] hx.after ⟶ towerArrow K n [(h, q', x')] hx'.after}
    (hδ : δ ≠ 0) (hl : (l + l' : ℤ) ≤ q - q' + 1) :
    ∃ (ht : IsTopPair (planarObj K hx q) (planarObj K hx' q')) (s : Kˣ),
      δ = (s : K) • topClass h ht := by
  obtain ⟨f, rfl⟩ := (stageClass_bijective hx hx' h).2 δ
  have hf : f ≠ 0 := fun e => hδ (by
    rw [e]
    simpa using stageClass_smul hx hx' h (0 : K) (0 : planarObj K hx q ⟶ planarObj K hx' q'))
  have ht : IsTopPair (planarObj K hx q) (planarObj K hx' q') := by
    refine isTopPair_of_ne_zero hf ?_
    rw [← card_loop_planarSmoothing (hp := hx) hs, ← card_loop_planarSmoothing (hp := hx') hs']
      at hl
    exact hl
  obtain ⟨s, hs₀⟩ := eqUpToUnit_topClass h ht hδ
  exact ⟨ht, s, hs₀⟩

/-- **Maps that are not zero in the degree of the circles** agree up to a unit. -/
theorem eqUpToUnit_of_loops_le {D D' : Diagram n m} {l l' : ℕ}
    (hs : HasSmoothing K n x D l) (hs' : HasSmoothing K n x' D' l')
    {δ δ' : towerArrow K n [(h, q, x)] hx.after ⟶ towerArrow K n [(h, q', x')] hx'.after}
    (hδ : δ ≠ 0) (hδ' : δ' ≠ 0) (hl : (l + l' : ℤ) ≤ q - q' + 1) : EqUpToUnit K δ δ' := by
  obtain ⟨ht, s, e⟩ := exists_smul_topClass_of_ne_zero (hx := hx) (hx' := hx') hs hs' hδ hl
  exact EqUpToUnit.trans (g := topClass (hp := hx) (hp' := hx') h ht) ⟨s, e⟩
    (EqUpToUnit.symm (f := δ') (g := topClass (hp := hx) (hp' := hx') h ht)
      (eqUpToUnit_topClass h ht hδ'))

section Right

variable (hp : IsPlanarWord m c p) {hu : IsPlanarWord n c u} {r r' t H Q : ℤ}
  {δ : towerArrow K n [(r', q, x)] hx.after ⟶ towerArrow K n [(r', q', x')] hx'.after}
  {Dx Dx' : Diagram n m} (sx : HasSmoothing K n x Dx 0) (sx' : HasSmoothing K n x' Dx' 0)
  (hδ : δ ≠ 0) (hq : -1 ≤ q - q') {D₀ D₁ D₂ : Diagram n c} {l₀ l₁ l₂ : ℕ}
  (su : HasSmoothing K n u D₀ l₀) (s₁ : HasSmoothing K n (x ++ p) D₁ l₁)
  (s₂ : HasSmoothing K n (x' ++ p) D₂ l₂) (hH : H = r + r')

include sx sx' hδ hq su s₁ s₂ hH

/-- **A map of the lower of two stages after a map** that is not zero. -/
theorem comp_whiskerRight_ne_zero (h₁ : (l₀ + l₁ : ℤ) ≤ Q - (t + q) + 1)
    (h₂ : (l₀ + l₂ : ℤ) ≤ Q - (t + q') + 1)
    {α : towerArrow K n [(H, Q, u)] hu.after ⟶
      towerArrow K n [(r', q, x)] hx.after ≫ towerArrow K m [(r, t, p)] hp.after} (hα : α ≠ 0) :
    α ≫ δ ▷ towerArrow K m [(r, t, p)] hp.after ≠ 0 := by
  obtain ⟨ht, s, rfl⟩ := exists_smul_topClass_of_ne_zero (hx := hx) (hx' := hx') sx sx' hδ
    (by omega)
  obtain ⟨i, i', e⟩ := exists_conj_whiskerRight (r := r) (r' := r') hp (topMap _ _ ht)
    (id_shiftedDotted_ne_zero _) (id_shiftedDotted_ne_zero _)
  subst hH
  have : IsEmpty (planarObj K hx q).smoothing.Loop := isEmpty_loop_planarSmoothing (hp := hx) sx
  rw [TangleBicat.smul_whiskerRight, Linear.comp_smul, Ne, IsUnit.smul_eq_zero s.isUnit]
  intro H0
  refine comp_stackClass_ne_zero (C := Cobordism.id (planarObj K hp t).smoothing)
    (C' := (bareDisks (planarObj K hx q).smoothing (planarObj K hx' q').smoothing).toCobordism)
    (f := 𝟙 (planarObj K hp t)) (g := topMap _ _ ht)
    (Cob3Dotl.homMk_id K (planarObj K hp t).smoothing).symm (hom_topMap_ofCobordism ht)
    ((Cobordism.degree_id _).trans (sub_self _).symm) ht.symm
    (reachesTop_id _) (reachesTop_of_isEmpty rfl)
    (A := planarObj K hu Q) (r := r + r') ?_ ?_
    (inv_comp_comp_hom_ne_zero (planarStageIso (k := K) hu (r + r') Q) i hα) ?_
  · rw [card_loop_stackObj_of_hasSmoothing hx hp s₁, shift_stackObj,
      show Fintype.card (planarObj K hu Q).smoothing.Loop = l₀ from
        card_loop_planarSmoothing (hp := hu) su]
    exact h₁
  · rw [card_loop_stackObj_of_hasSmoothing hx' hp s₂, shift_stackObj,
      show Fintype.card (planarObj K hu Q).smoothing.Loop = l₀ from
        card_loop_planarSmoothing (hp := hu) su]
    exact h₂
  · refine Eq.trans ?_ (show (planarStageIso (k := K) hu (r + r') Q).inv ≫
      (α ≫ topClass r' ht ▷ towerArrow K m [(r, t, p)] hp.after) ≫ i'.hom = 0 by
        rw [H0, zero_comp, comp_zero])
    simp only [topClass, e, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- **A map of the lower of two stages before a map** that is not zero. -/
theorem whiskerRight_comp_ne_zero (h₁ : (l₁ + l₀ : ℤ) ≤ t + q - Q + 1)
    (h₂ : (l₂ + l₀ : ℤ) ≤ t + q' - Q + 1)
    {α : towerArrow K n [(r', q', x')] hx'.after ≫ towerArrow K m [(r, t, p)] hp.after ⟶
      towerArrow K n [(H, Q, u)] hu.after} (hα : α ≠ 0) :
    δ ▷ towerArrow K m [(r, t, p)] hp.after ≫ α ≠ 0 := by
  obtain ⟨ht, s, rfl⟩ := exists_smul_topClass_of_ne_zero (hx := hx) (hx' := hx') sx sx' hδ
    (by omega)
  obtain ⟨i, i', e⟩ := exists_conj_whiskerRight (r := r) (r' := r') hp (topMap _ _ ht)
    (id_shiftedDotted_ne_zero _) (id_shiftedDotted_ne_zero _)
  subst hH
  have : IsEmpty (planarObj K hx' q').smoothing.Loop :=
    isEmpty_loop_planarSmoothing (hp := hx') sx'
  rw [TangleBicat.smul_whiskerRight, Linear.smul_comp, Ne, IsUnit.smul_eq_zero s.isUnit]
  intro H0
  refine stackClass_comp_ne_zero (C := Cobordism.id (planarObj K hp t).smoothing)
    (C' := (bareDisks (planarObj K hx q).smoothing (planarObj K hx' q').smoothing).toCobordism)
    (f := 𝟙 (planarObj K hp t)) (g := topMap _ _ ht)
    (Cob3Dotl.homMk_id K (planarObj K hp t).smoothing).symm (hom_topMap_ofCobordism ht)
    ((Cobordism.degree_id _).trans (sub_self _).symm) ht.symm
    (reachesBottom_id _) (reachesBottom_of_isEmpty rfl)
    (A := planarObj K hu Q) (r := r + r') ?_ ?_
    (inv_comp_comp_hom_ne_zero i' (planarStageIso (k := K) hu (r + r') Q) hα) ?_
  · rw [card_loop_stackObj_of_hasSmoothing hx' hp s₂, shift_stackObj,
      show Fintype.card (planarObj K hu Q).smoothing.Loop = l₀ from
        card_loop_planarSmoothing (hp := hu) su]
    exact h₂
  · rw [card_loop_stackObj_of_hasSmoothing hx hp s₁, shift_stackObj,
      show Fintype.card (planarObj K hu Q).smoothing.Loop = l₀ from
        card_loop_planarSmoothing (hp := hu) su]
    exact h₁
  · refine Eq.trans ?_ (show i.inv ≫ (topClass r' ht ▷ towerArrow K m [(r, t, p)] hp.after ≫ α) ≫
      (planarStageIso (k := K) hu (r + r') Q).hom = 0 by rw [H0, zero_comp, comp_zero])
    simp only [topClass, e, Category.assoc, Iso.inv_hom_id_assoc]
    rfl

end Right

section Left

variable {hp : IsPlanarWord m c p} {hp' : IsPlanarWord m c p'} (hx)
  {hu : IsPlanarWord n c u} {r r' t t' H Q : ℤ}
  {δ : towerArrow K m [(r, t, p)] hp.after ⟶ towerArrow K m [(r, t', p')] hp'.after}
  {Dp Dp' : Diagram m c} (sp : HasSmoothing K m p Dp 0) (sp' : HasSmoothing K m p' Dp' 0)
  (hδ : δ ≠ 0) (hq : -1 ≤ t - t') {D₀ D₁ D₂ : Diagram n c} {l₀ l₁ l₂ : ℕ}
  (su : HasSmoothing K n u D₀ l₀) (s₁ : HasSmoothing K n (x ++ p) D₁ l₁)
  (s₂ : HasSmoothing K n (x ++ p') D₂ l₂) (hH : H = r + r')

include sp sp' hδ hq su s₁ s₂ hH

/-- **A map of the upper of two stages after a map** that is not zero. -/
theorem comp_whiskerLeft_ne_zero (h₁ : (l₀ + l₁ : ℤ) ≤ Q - (t + q) + 1)
    (h₂ : (l₀ + l₂ : ℤ) ≤ Q - (t' + q) + 1)
    {α : towerArrow K n [(H, Q, u)] hu.after ⟶
      towerArrow K n [(r', q, x)] hx.after ≫ towerArrow K m [(r, t, p)] hp.after} (hα : α ≠ 0) :
    α ≫ towerArrow K n [(r', q, x)] hx.after ◁ δ ≠ 0 := by
  obtain ⟨ht, s, rfl⟩ := exists_smul_topClass_of_ne_zero (hx := hp) (hx' := hp') sp sp' hδ
    (by omega)
  obtain ⟨i, i', e⟩ := exists_conj_whiskerLeft (r := r) (r' := r') hx (topMap _ _ ht)
    (id_shiftedDotted_ne_zero _) (id_shiftedDotted_ne_zero _)
  subst hH
  have : IsEmpty (planarObj K hp t).smoothing.Loop := isEmpty_loop_planarSmoothing (hp := hp) sp
  rw [TangleBicat.whiskerLeft_smul, Linear.comp_smul, Ne, IsUnit.smul_eq_zero s.isUnit]
  intro H0
  refine comp_stackClass_ne_zero
    (C := (bareDisks (planarObj K hp t).smoothing (planarObj K hp' t').smoothing).toCobordism)
    (C' := Cobordism.id (planarObj K hx q).smoothing)
    (f := topMap _ _ ht) (g := 𝟙 (planarObj K hx q))
    (hom_topMap_ofCobordism ht) (Cob3Dotl.homMk_id K (planarObj K hx q).smoothing).symm
    ht.symm ((Cobordism.degree_id _).trans (sub_self _).symm)
    (reachesTop_of_isEmpty rfl) (reachesTop_id _)
    (A := planarObj K hu Q) (r := r + r') ?_ ?_
    (inv_comp_comp_hom_ne_zero (planarStageIso (k := K) hu (r + r') Q) i hα) ?_
  · rw [card_loop_stackObj_of_hasSmoothing hx hp s₁, shift_stackObj,
      show Fintype.card (planarObj K hu Q).smoothing.Loop = l₀ from
        card_loop_planarSmoothing (hp := hu) su]
    exact h₁
  · rw [card_loop_stackObj_of_hasSmoothing hx hp' s₂, shift_stackObj,
      show Fintype.card (planarObj K hu Q).smoothing.Loop = l₀ from
        card_loop_planarSmoothing (hp := hu) su]
    exact h₂
  · refine Eq.trans ?_ (show (planarStageIso (k := K) hu (r + r') Q).inv ≫
      (α ≫ towerArrow K n [(r', q, x)] hx.after ◁ topClass r ht) ≫ i'.hom = 0 by
        rw [H0, zero_comp, comp_zero])
    simp only [topClass, e, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- **A map of the upper of two stages before a map** that is not zero. -/
theorem whiskerLeft_comp_ne_zero (h₁ : (l₁ + l₀ : ℤ) ≤ t + q - Q + 1)
    (h₂ : (l₂ + l₀ : ℤ) ≤ t' + q - Q + 1)
    {α : towerArrow K n [(r', q, x)] hx.after ≫ towerArrow K m [(r, t', p')] hp'.after ⟶
      towerArrow K n [(H, Q, u)] hu.after} (hα : α ≠ 0) :
    towerArrow K n [(r', q, x)] hx.after ◁ δ ≫ α ≠ 0 := by
  obtain ⟨ht, s, rfl⟩ := exists_smul_topClass_of_ne_zero (hx := hp) (hx' := hp') sp sp' hδ
    (by omega)
  obtain ⟨i, i', e⟩ := exists_conj_whiskerLeft (r := r) (r' := r') hx (topMap _ _ ht)
    (id_shiftedDotted_ne_zero _) (id_shiftedDotted_ne_zero _)
  subst hH
  have : IsEmpty (planarObj K hp' t').smoothing.Loop :=
    isEmpty_loop_planarSmoothing (hp := hp') sp'
  rw [TangleBicat.whiskerLeft_smul, Linear.smul_comp, Ne, IsUnit.smul_eq_zero s.isUnit]
  intro H0
  refine stackClass_comp_ne_zero
    (C := (bareDisks (planarObj K hp t).smoothing (planarObj K hp' t').smoothing).toCobordism)
    (C' := Cobordism.id (planarObj K hx q).smoothing)
    (f := topMap _ _ ht) (g := 𝟙 (planarObj K hx q))
    (hom_topMap_ofCobordism ht) (Cob3Dotl.homMk_id K (planarObj K hx q).smoothing).symm
    ht.symm ((Cobordism.degree_id _).trans (sub_self _).symm)
    (reachesBottom_of_isEmpty rfl) (reachesBottom_id _)
    (A := planarObj K hu Q) (r := r + r') ?_ ?_
    (inv_comp_comp_hom_ne_zero i' (planarStageIso (k := K) hu (r + r') Q) hα) ?_
  · rw [card_loop_stackObj_of_hasSmoothing hx hp' s₂, shift_stackObj,
      show Fintype.card (planarObj K hu Q).smoothing.Loop = l₀ from
        card_loop_planarSmoothing (hp := hu) su]
    exact h₂
  · rw [card_loop_stackObj_of_hasSmoothing hx hp s₁, shift_stackObj,
      show Fintype.card (planarObj K hu Q).smoothing.Loop = l₀ from
        card_loop_planarSmoothing (hp := hu) su]
    exact h₁
  · refine Eq.trans ?_ (show i.inv ≫
      (towerArrow K n [(r', q, x)] hx.after ◁ topClass r ht ≫ α) ≫
        (planarStageIso (k := K) hu (r + r') Q).hom = 0 by rw [H0, zero_comp, comp_zero])
    simp only [topClass, e, Category.assoc, Iso.inv_hom_id_assoc]
    rfl

end Left

end FoamCat

end
