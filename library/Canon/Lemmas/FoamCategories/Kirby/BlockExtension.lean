/-
The maps of dots and of local moves as extensions of maps of blocks.
-/
import Canon.Lemmas.FoamCategories.Kirby.AssociatorUnique
import Canon.Lemmas.FoamCategories.Kirby.CrossingWordInverse
import Canon.Lemmas.FoamCategories.Kirby.StageMoves
import Canon.Lemmas.FoamCategories.Kirby.TangleBicategoryLinear

/-!
# Dots and local moves as extended maps of blocks

The class of a map of an upper part of a tower whiskered below, of a dot on one stage and of a
map of three stages rebracketed by the associativity of stacking are the extensions of the classes
in the bicategory of complexes of tangles.

## Main definitions

* `FoamCat.blockClass`: the class of a chain map between blocks, as a map of arrows.
* `FoamCat.stackRebracketing`: the associativity of stacking as a rebracketing.

## Main results

* `FoamCat.blockClass_whiskerBelow`: whiskering below is extending below.
* `FoamCat.blockClass_stageBelowHom`, `FoamCat.blockClass_whiskerThree`: extending above.
* `FoamCat.IsDotMap.eq_extend`, `FoamCat.IsStageMove.eq_extend`: dots and local moves extended.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k]

/-- The class of a chain map between blocks, as a map of arrows. -/
def blockClass {n c : ℕ} {B B' : List TowerStage} (hB : towerAfter n B = c)
    (hB' : towerAfter n B' = c) (q : towerAfter n B' = towerAfter n B)
    (f : (towerComplex k n B).1 ⟶ (castTop q (towerComplex k n B')).1) :
    towerArrow k n B hB ⟶ towerArrow k n B' hB' :=
  toHtpy.map (castTopMap hB hB' q f)

/-- Extending below nothing changes nothing. -/
theorem extendBelow_nil {n c : ℕ} {B B' : List TowerStage} (hpre : towerAfter n [] = n)
    (hB : towerAfter n B = c) (hB' : towerAfter n B' = c) (h : towerAfter n ([] ++ B) = c)
    (h' : towerAfter n ([] ++ B') = c) (g : towerArrow k n B hB ⟶ towerArrow k n B' hB') :
    extendBelow [] hpre hB hB' h h' g = g := by
  simp only [extendBelow, joinIso]
  exact (Iso.inv_comp_eq _).2 (leftUnitor_naturality g)

/-- Extending below one stage more. -/
theorem extendBelow_cons {n m p c : ℕ} (s : TowerStage) (pre : List TowerStage)
    {B B' : List TowerStage} (hs : towerAfter n [s] = m) (hpre : towerAfter m pre = p)
    (hsp : towerAfter n (s :: pre) = p) (hB : towerAfter p B = c) (hB' : towerAfter p B' = c)
    (hm : towerAfter m (pre ++ B) = c) (hm' : towerAfter m (pre ++ B') = c)
    (h : towerAfter n (s :: (pre ++ B)) = c) (h' : towerAfter n (s :: (pre ++ B')) = c)
    (g : towerArrow k p B hB ⟶ towerArrow k p B' hB') :
    extendBelow (s :: pre) hsp hB hB' h h' g = (consIso s (pre ++ B) hs hm h).hom ≫
      towerArrow k n [s] hs ◁ extendBelow pre hpre hB hB' hm hm' g ≫
        (consIso s (pre ++ B') hs hm' h').inv := by
  subst hs
  simp only [extendBelow, joinIso, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeft_comp, Category.assoc, List.cons_append]
  rw [← whisker_exchange_assoc]
  simp

/-- Splitting a stage off a tower with a further stage is a renaming. -/
theorem consIso_cons {n m c : ℕ} (s t : TowerStage) (R : List TowerStage)
    (hs : towerAfter n [s] = m) (hS : towerAfter m (t :: R) = c)
    (h : towerAfter n (s :: t :: R) = c) :
    consIso (k := k) s (t :: R) hs hS h = eqToIso
      (show towerArrow k n (s :: t :: R) h = towerArrow k n [s] hs ≫ towerArrow k m (t :: R) hS
        by subst hs; exact castTop_stack hS _ _) := by
  subst hs hS
  rfl

/-- Renamings of arrows are those of their classes. -/
theorem eqToHom_arrow {x y : TangleBicat k} {f g : x ⟶ y} (e : f = g) :
    (eqToHom e : f ⟶ g) =
      (eqToHom (congrArg (fun u => toHtpy.obj u.1) e) : toHtpy.obj f.1 ⟶ toHtpy.obj g.1) := by
  subst e
  rfl

/-- A map of the upper factor carried to the stack is the class whiskered. -/
theorem toHtpy_map_stackAboveHom {a b c c₁ c₂ : ℕ} (Y : TangleKom k (a + b))
    {X : TangleKom k (b + c₁)} {X' : TangleKom k (b + c₂)} (h₁ : c₁ = c) (h₂ : c₂ = c)
    (q : c₂ = c₁) (g : X.1 ⟶ (castTop q X').1)
    (e : toHtpy.obj (castTop h₁ (X.stack Y)).1 = toHtpy.obj ((castTop h₁ X).stack Y).1)
    (e' : toHtpy.obj ((castTop h₂ X').stack Y).1 = toHtpy.obj (castTop h₂ (X'.stack Y)).1) :
    toHtpy.map (castTopMap h₁ h₂ q (transportHom rfl rfl q q (Iso.refl _) (Iso.refl _)
        (stackAboveHom Y q g))) =
      eqToHom e ≫ stackClass (toHtpy.map (castTopMap h₁ h₂ q g)) (𝟙 (toHtpy.obj Y.1)) ≫
        eqToHom e' := by
  subst h₁ h₂
  rw [classId_eq]
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine Eq.trans ?_ (Category.comp_id _).symm
  refine Eq.trans ?_ (stackClass_map g (𝟙 Y.1)).symm
  refine congrArg toHtpy.map ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- One stage put below a map of an upper part that is not empty. -/
theorem blockClass_consStage {n c : ℕ} (s : TowerStage) {M M' : List TowerStage} (hM : M ≠ [])
    (hM' : M' ≠ []) (hS : towerAfter (wordAfter n s.word) M = c)
    (hS' : towerAfter (wordAfter n s.word) M' = c)
    (q : towerAfter (wordAfter n s.word) M' = towerAfter (wordAfter n s.word) M)
    (h : towerAfter n (s :: M) = c) (h' : towerAfter n (s :: M') = c)
    (p : towerAfter n (s :: M') = towerAfter n (s :: M))
    (e : towerAfter (wordAfter n s.word) M = towerAfter n (s :: M))
    (e' : towerAfter (wordAfter n s.word) M' = towerAfter n (s :: M'))
    (g : (towerComplex k (wordAfter n s.word) M).1 ⟶
      (castTop q (towerComplex k (wordAfter n s.word) M')).1) :
    blockClass h h' p (transportHom e e' q p (towerConsIso n s hM) (towerConsIso n s hM')
        (stackAboveHom (s.toKom k n) q g)) =
      (consIso s M rfl hS h).hom ≫ towerArrow k n [s] rfl ◁ blockClass hS hS' q g ≫
        (consIso s M' rfl hS' h').inv := by
  obtain ⟨t, R, rfl⟩ := List.exists_cons_of_ne_nil hM
  obtain ⟨t', R', rfl⟩ := List.exists_cons_of_ne_nil hM'
  rw [consIso_cons s t R rfl hS h, consIso_cons s t' R' rfl hS' h', eqToIso.hom, eqToIso.inv,
    eqToHom_arrow, eqToHom_arrow]
  exact toHtpy_map_stackAboveHom (s.toKom k n) h h' q g _ _

/-- **Whiskering below is extending below.** -/
theorem blockClass_whiskerBelow : ∀ {n c : ℕ} (pre : List TowerStage) {M M' : List TowerStage}
    (hM : M ≠ []) (hM' : M' ≠ [])
    (hh : towerAfter (towerAfter n pre) M' = towerAfter (towerAfter n pre) M)
    (p : towerAfter n (pre ++ M') = towerAfter n (pre ++ M))
    (h₁ : towerAfter (towerAfter n pre) M = c) (h₁' : towerAfter (towerAfter n pre) M' = c)
    (h : towerAfter n (pre ++ M) = c) (h' : towerAfter n (pre ++ M') = c)
    (g : (towerComplex k (towerAfter n pre) M).1 ⟶
      (castTop hh (towerComplex k (towerAfter n pre) M')).1),
    blockClass h h' p (whiskerBelow pre hM hM' hh p g) =
      extendBelow pre rfl h₁ h₁' h h' (blockClass h₁ h₁' hh g)
  | _, _, [], _, _, _, _, hh, _, h₁, h₁', h, h', g =>
    (extendBelow_nil rfl h₁ h₁' h h' _).symm
  | n, _, [s], M, M', hM, hM', hh, p, h₁, h₁', h, h', g => by
    refine (blockClass_consStage s hM hM' h₁ h₁' hh h h' p _ _ g).trans ?_
    refine Eq.symm ((extendBelow_cons s [] rfl rfl rfl h₁ h₁' h₁ h₁' h h' _).trans ?_)
    erw [extendBelow_nil]
    rfl
  | n, _, s :: t :: pre, M, M', hM, hM', hh, p, h₁, h₁', h, h', g => by
    have hm : towerAfter (wordAfter n s.word) (t :: pre ++ M) = _ := h
    have hm' : towerAfter (wordAfter n s.word) (t :: pre ++ M') = _ := h'
    refine (blockClass_consStage s (M := t :: pre ++ M) (M' := t :: pre ++ M')
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hm hm' _ h h' p _ _ _).trans ?_
    refine Eq.symm ((extendBelow_cons s (t :: pre) rfl rfl rfl h₁ h₁' hm hm' h h' _).trans ?_)
    exact congrArg (fun u => (consIso s (t :: pre ++ M) rfl hm h).hom ≫
      towerArrow k n [s] rfl ◁ u ≫ (consIso s (t :: pre ++ M') rfl hm' h').inv)
      (blockClass_whiskerBelow (t :: pre) hM hM' hh _ h₁ h₁' hm hm' g).symm

variable (k) in
/-- The associativity of stacking, as a rebracketing. -/
def stackRebracketing : StackRebracketing k :=
  fun _ _ _ _ P Q R => (stackComplexAssocIso (Or.inl rfl) P.2 Q.2 R.2).symm

/-- A stage with nothing above it. -/
theorem consIso_nil {n m : ℕ} (s : TowerStage) (hs : towerAfter n [s] = m)
    (hS : towerAfter m [] = m) (h : towerAfter n [s] = m) :
    consIso (k := k) s [] hs hS h = (ρ_ (towerArrow k n [s] hs)).symm := by
  subst hs
  rfl

/-- A unit put between two arrows and taken away. -/
theorem unit_collapse {x y z : TangleBicat k} {W : x ⟶ z} (f : x ⟶ y) (g : y ⟶ z)
    (i : W ≅ f ≫ g) :
    i.hom ≫ f ◁ (λ_ g).inv ≫ (α_ f (𝟙 y) g).inv ≫ (ρ_ f).hom ▷ g = i.hom := by
  simp

/-- Splitting off one stage is splitting off the lowest. -/
theorem joinIso_single {n m c : ℕ} (x : TowerStage) (U : List TowerStage)
    (hx : towerAfter n [x] = m) (hU : towerAfter m U = c) (h : towerAfter n (x :: U) = c) :
    joinIso (k := k) [x] U hx hU h = consIso x U hx hU h := by
  subst hx
  ext
  exact unit_collapse _ _ (consIso x U rfl hU h)

/-- Brackets moved past renamings of arrows. -/
theorem regroup_eqToHom {x y z w v : TangleBicat k} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w)
    (u : w ⟶ v) {A : y ⟶ w} {B : x ⟶ w} (e₁ : g ≫ h = A) (e₂ : f ≫ g ≫ h = B)
    (q : f ≫ (g ≫ h) ≫ u = f ≫ A ≫ u) (r : (f ≫ A) ≫ u = B ≫ u) :
    f ◁ (α_ g h u).inv ≫ eqToHom q ≫ (α_ f A u).inv ≫ eqToHom r =
      f ◁ (α_ g h u).inv ≫ (α_ f (g ≫ h) u).inv ≫ eqToHom e₂ ▷ u := by
  subst e₁ e₂
  simp

/-- Splitting off three stages below a further one moves the brackets. -/
theorem joinIso_three {n b c : ℕ} (x y z w : TowerStage) (R : List TowerStage)
    (hB : towerAfter n [x, y, z] = b) (hU : towerAfter b (w :: R) = c)
    (h : towerAfter n (x :: y :: z :: w :: R) = c)
    (hz : towerAfter (towerAfter (towerAfter n [x]) [y]) [z] = b)
    (e : towerArrow k n (x :: y :: z :: w :: R) h = towerArrow k n [x] rfl ≫
      towerArrow k _ [y] rfl ≫ towerArrow k _ [z] hz ≫ towerArrow k b (w :: R) hU)
    (f : towerArrow k n [x] rfl ≫ towerArrow k _ [y] rfl ≫ towerArrow k _ [z] hz =
      towerArrow k n [x, y, z] hB) :
    joinIso (k := k) [x, y, z] (w :: R) hB hU h = eqToIso e ≪≫
      whiskerLeftIso (towerArrow k n [x] rfl) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (eqToIso f) (towerArrow k b (w :: R) hU) := by
  subst hB
  ext
  rw [joinIso, joinIso, joinIso_single]
  simp only [List.cons_append, List.nil_append, consIso_cons, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv]
  simp only [whiskerLeft_comp, whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc,
    eqToHom_trans_assoc]
  refine congrArg (eqToHom e ≫ ·) ?_
  refine (regroup_eqToHom _ _ _ _ ?_ f _ _).trans ?_
  · exact (castTop_stack hz _ _).symm
  · simp

/-- A complex as an arrow between numbers of points. -/
abbrev komArrow {a b : ℕ} (X : TangleKom k (a + b)) : (⟨a⟩ : TangleBicat k) ⟶ ⟨b⟩ := X

/-- A unit put above three arrows and taken away. -/
theorem unit_collapse_three {x y z w : TangleBicat k} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w)
    {A : y ⟶ w} {B : x ⟶ w} (e₁ : g ≫ h = A) (e₂ : f ≫ A = B) :
    eqToHom e₂.symm ≫ f ◁ (eqToHom e₁.symm ≫ g ◁ (ρ_ h).inv ≫ (α_ g h (𝟙 w)).inv ≫
        eqToHom e₁ ▷ 𝟙 w) ≫ (α_ f A (𝟙 w)).inv ≫ eqToHom e₂ ▷ 𝟙 w = (ρ_ B).inv := by
  subst e₁ e₂
  simp

/-- Four stacked complexes as arrows. -/
theorem castTop_stack_four {a b c d m t : ℕ} {e : ℕ → ℕ} (P : ∀ d, TangleKom k (d + e d))
    (Z : TangleKom k (c + d)) (Y : TangleKom k (b + c)) (X : TangleKom k (a + b)) (hB : d = m)
    (he : e m = t) (q : e d = t) :
    komArrow (castTop q ((((P d).stack Z).stack Y).stack X)) =
      komArrow X ≫ komArrow Y ≫ komArrow (castTop hB Z) ≫ komArrow (castTop he (P m)) := by
  subst hB he
  rfl

/-- Three stacked complexes as arrows. -/
theorem castTop_stack_three {a b c d m : ℕ} (Z : TangleKom k (c + d)) (Y : TangleKom k (b + c))
    (X : TangleKom k (a + b)) (hB : d = m) :
    komArrow X ≫ komArrow Y ≫ komArrow (castTop hB Z) =
      komArrow (castTop hB ((Z.stack Y).stack X)) := by
  subst hB
  rfl

/-- Splitting off the empty tower above three stages. -/
theorem joinIso_nil_three {n b : ℕ} (x y z : TowerStage) (hB : towerAfter n [x, y, z] = b)
    (hU : towerAfter b [] = b) (h : towerAfter n [x, y, z] = b) :
    joinIso (k := k) [x, y, z] [] hB hU h = (ρ_ (towerArrow k n [x, y, z] hB)).symm := by
  subst hB
  ext
  rw [joinIso, joinIso, joinIso_single]
  simp only [List.cons_append, List.nil_append, consIso_cons, consIso_nil, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv]
  exact unit_collapse_three _ _ _ _ _

/-- Nothing is extended above three stages. -/
theorem extendAbove_nil {n b : ℕ} {x y z x' y' z' : TowerStage}
    (g : ∀ (hB : towerAfter n [x, y, z] = b) (hB' : towerAfter n [x', y', z'] = b),
      towerArrow k n [x, y, z] hB ⟶ towerArrow k n [x', y', z'] hB')
    (hB : towerAfter n [x, y, z] = b) (hB' : towerAfter n [x', y', z'] = b)
    (h : towerAfter n [x, y, z] = b) (h' : towerAfter n [x', y', z'] = b)
    (hU : towerAfter b [] = b) :
    extendAbove [] hB hB' hU h h' (g hB hB') = g h h' := by
  rw [extendAbove, joinIso_nil_three, joinIso_nil_three]
  exact (Iso.inv_comp_eq _).2 (rightUnitor_naturality _)

/-- A map of the lower factor carried to the stack is the class whiskered. -/
theorem toHtpy_map_stackBelowHom {a b b₁ b₂ t : ℕ} {e : ℕ → ℕ}
    (P : ∀ d, TangleKom k (d + e d)) {X : TangleKom k (a + b₁)} {X' : TangleKom k (a + b₂)}
    (h : b₂ = b₁) (hB : b₁ = b) (hB' : b₂ = b) (he : e b = t) (q₁ : e b₁ = t) (q₂ : e b₂ = t)
    (p : e b₂ = e b₁) (g : X.1 ⟶ (castTop h X').1)
    (u : komArrow (castTop q₁ ((P b₁).stack X)) =
      komArrow (castTop hB X) ≫ komArrow (castTop he (P b)))
    (u' : komArrow (castTop hB' X') ≫ komArrow (castTop he (P b)) =
      komArrow (castTop q₂ ((P b₂).stack X'))) :
    (toHtpy.map (castTopMap q₁ q₂ p (stackBelowHom P h g)) :
        komArrow (castTop q₁ ((P b₁).stack X)) ⟶ komArrow (castTop q₂ ((P b₂).stack X'))) =
      eqToHom u ≫ (toHtpy.map (castTopMap hB hB' h g) :
          komArrow (castTop hB X) ⟶ komArrow (castTop hB' X')) ▷
            komArrow (castTop he (P b)) ≫ eqToHom u' := by
  subst h hB he
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine Eq.trans ?_ (Category.comp_id _).symm
  exact ((congrArg (fun i => stackClass i (toHtpy.map g)) (classId_eq _)).trans
    (stackClass_map (𝟙 (P b₂).1) g)).symm

/-- **Extending a dot or another map of one stage above.** -/
theorem blockClass_stageBelowHom {n b c : ℕ} {x x' : TowerStage}
    (h : towerAfter n [x'] = towerAfter n [x])
    (g : (towerComplex k n [x]).1 ⟶ (castTop h (towerComplex k n [x'])).1)
    (post : List TowerStage) (hB : towerAfter n [x] = b) (hB' : towerAfter n [x'] = b)
    (hpost : towerAfter b post = c) (hS : towerAfter n (x :: post) = c)
    (hS' : towerAfter n (x' :: post) = c)
    (p : towerAfter n (x' :: post) = towerAfter n (x :: post)) :
    blockClass hS hS' p (stageBelowHom h g post p) =
      extendAbove post hB hB' hpost hS hS' (blockClass hB hB' h g) := by
  rw [extendAbove, joinIso_single, joinIso_single]
  cases post with
  | nil =>
    obtain rfl : c = b := hpost.symm
    rw [consIso_nil, consIso_nil]
    exact ((Iso.inv_comp_eq _).2 (rightUnitor_naturality _)).symm
  | cons w R =>
    rw [consIso_cons, consIso_cons, eqToIso.hom, eqToIso.inv]
    exact toHtpy_map_stackBelowHom (e := fun b => towerAfter b (w :: R))
      (fun b => towerComplex k b (w :: R)) h hB hB' hpost hS hS' p g _ _

/-- The class of the regrouping of four stacked complexes by the associativity of stacking. -/
theorem toHtpy_map_regroup {a b c d e : ℕ} (P : TangleKom k (d + e)) (Z : TangleKom k (c + d))
    (Y : TangleKom k (b + c)) (X : TangleKom k (a + b)) :
    (toHtpy.map ((stackRebracketing k).regroup P Z Y X) :
        komArrow X ≫ komArrow Y ≫ komArrow Z ≫ komArrow P ⟶
          (komArrow X ≫ komArrow Y ≫ komArrow Z) ≫ komArrow P) =
      komArrow X ◁ (α_ (komArrow Y) (komArrow Z) (komArrow P)).inv ≫
        (α_ (komArrow X) (komArrow Y ≫ komArrow Z) (komArrow P)).inv := by
  refine (toHtpy.map_comp _ _).trans ?_
  refine congrArg (· ≫ _) ?_
  exact (stackClass_map _ _).symm.trans (congrArg (stackClass _) (classId_eq _).symm)

/-- The class of the ungrouping is the inverse. -/
theorem toHtpy_map_ungroup {a b c d e : ℕ} (P : TangleKom k (d + e)) (Z : TangleKom k (c + d))
    (Y : TangleKom k (b + c)) (X : TangleKom k (a + b)) :
    (toHtpy.map ((stackRebracketing k).ungroup P Z Y X) :
        (komArrow X ≫ komArrow Y ≫ komArrow Z) ≫ komArrow P ⟶
          komArrow X ≫ komArrow Y ≫ komArrow Z ≫ komArrow P) =
      (α_ (komArrow X) (komArrow Y ≫ komArrow Z) (komArrow P)).hom ≫
        komArrow X ◁ (α_ (komArrow Y) (komArrow Z) (komArrow P)).hom := by
  refine (toHtpy.map_comp _ _).trans ?_
  refine congrArg (_ ≫ ·) ?_
  exact (stackClass_map _ _).symm.trans (congrArg (stackClass _) (classId_eq _).symm)

/-- The class of a map of three stacked complexes rebracketed below a fourth. -/
theorem toHtpy_map_whiskerThree {a b c d₁ b' c' d₂ m t : ℕ} {e : ℕ → ℕ}
    (P : ∀ d, TangleKom k (d + e d)) {Z : TangleKom k (c + d₁)} {Y : TangleKom k (b + c)}
    {X : TangleKom k (a + b)} {Z' : TangleKom k (c' + d₂)} {Y' : TangleKom k (b' + c')}
    {X' : TangleKom k (a + b')} (h : d₂ = d₁) (hB : d₁ = m) (hB' : d₂ = m) (he : e m = t)
    (q₁ : e d₁ = t) (q₂ : e d₂ = t) (p : e d₂ = e d₁)
    (g : ((Z.stack Y).stack X).1 ⟶ (castTop h ((Z'.stack Y').stack X')).1)
    (u : komArrow (castTop q₁ ((((P d₁).stack Z).stack Y).stack X)) =
      komArrow X ≫ komArrow Y ≫ komArrow (castTop hB Z) ≫ komArrow (castTop he (P m)))
    (v : komArrow X ≫ komArrow Y ≫ komArrow (castTop hB Z) =
      komArrow (castTop hB ((Z.stack Y).stack X)))
    (v' : komArrow X' ≫ komArrow Y' ≫ komArrow (castTop hB' Z') =
      komArrow (castTop hB' ((Z'.stack Y').stack X')))
    (u' : komArrow X' ≫ komArrow Y' ≫ komArrow (castTop hB' Z') ≫ komArrow (castTop he (P m)) =
      komArrow (castTop q₂ ((((P d₂).stack Z').stack Y').stack X'))) :
    (toHtpy.map (castTopMap q₁ q₂ p ((stackRebracketing k).regroup (P d₁) Z Y X ≫
        stackBelowHom P h g ≫
          castTopHom p ((stackRebracketing k).ungroup (P d₂) Z' Y' X'))) :
        komArrow (castTop q₁ ((((P d₁).stack Z).stack Y).stack X)) ⟶
          komArrow (castTop q₂ ((((P d₂).stack Z').stack Y').stack X'))) =
      (eqToHom u ≫ komArrow X ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
          eqToHom v ▷ komArrow (castTop he (P m))) ≫
        (toHtpy.map (castTopMap hB hB' h g) : komArrow (castTop hB ((Z.stack Y).stack X)) ⟶
            komArrow (castTop hB' ((Z'.stack Y').stack X'))) ▷ komArrow (castTop he (P m)) ≫
          eqToHom v'.symm ▷ komArrow (castTop he (P m)) ≫ (α_ _ _ _).hom ≫
            komArrow X' ◁ (α_ _ _ _).hom ≫ eqToHom u' := by
  subst h hB he
  have L : eqToHom u ≫ komArrow X ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
      eqToHom v ▷ komArrow (P d₂) = toHtpy.map ((stackRebracketing k).regroup (P d₂) Z Y X) :=
    (Category.id_comp _).trans ((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·)
      (id_whiskerRight _ _)).trans (Category.comp_id _))).trans (toHtpy_map_regroup _ Z Y X).symm)
  have R : eqToHom v'.symm ▷ komArrow (P d₂) ≫ (α_ _ _ _).hom ≫
      komArrow X' ◁ (α_ _ _ _).hom ≫ eqToHom u' =
        toHtpy.map ((stackRebracketing k).ungroup (P d₂) Z' Y' X') :=
    (congrArg (· ≫ _) (id_whiskerRight _ _)).trans ((Category.id_comp _).trans
      ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (toHtpy_map_ungroup _ Z' Y' X').symm))
  refine Eq.trans ?_ (congrArg₂ (fun l r => l ≫ _ ≫ r) L R).symm
  refine (toHtpy.map_comp _ _).trans (congrArg (_ ≫ ·) ((toHtpy.map_comp _ _).trans ?_))
  refine congrArg (· ≫ _) ?_
  exact ((congrArg (fun i => stackClass i (toHtpy.map g)) (classId_eq _)).trans
    (stackClass_map (𝟙 (P d₂).1) g)).symm

/-- **Extending a map of three stages above.** -/
theorem blockClass_whiskerThree {n b c : ℕ} {x y z x' y' z' : TowerStage}
    (h : towerAfter n [x', y', z'] = towerAfter n [x, y, z])
    (g : (towerComplex k n [x, y, z]).1 ⟶ (castTop h (towerComplex k n [x', y', z'])).1)
    (post : List TowerStage) (hB : towerAfter n [x, y, z] = b)
    (hB' : towerAfter n [x', y', z'] = b) (hpost : towerAfter b post = c)
    (hS : towerAfter n (x :: y :: z :: post) = c) (hS' : towerAfter n (x' :: y' :: z' :: post) = c)
    (p : towerAfter n (x' :: y' :: z' :: post) = towerAfter n (x :: y :: z :: post)) :
    blockClass hS hS' p ((stackRebracketing k).whiskerThree h g post p) =
      extendAbove post hB hB' hpost hS hS' (blockClass hB hB' h g) := by
  cases post with
  | nil =>
    obtain rfl : c = b := hpost.symm
    exact (extendAbove_nil (fun p p' => blockClass p p' h g) hB hB' hS hS' hpost).symm
  | cons w R =>
    have u := castTop_stack_four (fun d => towerComplex k d (w :: R)) (z.toKom k _)
      (y.toKom k _) (x.toKom k n) hB hpost hS
    have v := castTop_stack_three (z.toKom k _) (y.toKom k _) (x.toKom k n) hB
    have u' := castTop_stack_four (fun d => towerComplex k d (w :: R)) (z'.toKom k _)
      (y'.toKom k _) (x'.toKom k n) hB' hpost hS'
    have v' := castTop_stack_three (z'.toKom k _) (y'.toKom k _) (x'.toKom k n) hB'
    rw [extendAbove, joinIso_three x y z w R hB hpost hS hB u v,
      joinIso_three x' y' z' w R hB' hpost hS' hB' u' v']
    simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
    refine (toHtpy_map_whiskerThree (fun d => towerComplex k d (w :: R)) h hB hB' hpost hS hS' p
      g u v v' u'.symm).trans ?_
    simp only [Category.assoc]
    rfl

/-- A map renamed along the renaming of its codomain alone. -/
theorem castTopMap_rfl {n b₁ b₂ : ℕ} (p : b₂ = b₁) {X : TangleKom k (n + b₁)}
    {X' : TangleKom k (n + b₂)} (f : X.1 ⟶ (castTop p X').1) : castTopMap rfl p p f = f := by
  subst p
  rfl

/-- The natural rebracketing by isotopies is the associativity of stacking. -/
theorem StackRebracketing.eq_stackRebracketing {α : StackRebracketing k} (hn : α.IsNatural)
    (hp : α.IsPlanar) : α = stackRebracketing k := by
  funext a b c d P Q R
  exact eq_stackComplexAssocIso_symm hn hp P Q R

/-- Equal towers give equal classes of maps. -/
theorem eqToHom_towerObj {n b : ℕ} {S S' : List TowerStage} (e : S = S')
    (h : towerAfter n S = b) (h' : towerAfter n S' = b) :
    eqToHom (towerObj_congr (k := k) e h h') =
      (eqToHom (towerArrow_congr e h h') : towerArrow k n S h ⟶ towerArrow k n S' h') :=
  (eqToHom_arrow _).symm

/-- **The map of a dot** is that of one stage, extended. -/
theorem IsDotMap.eq_extend {n b p pos : ℕ} {S S' : List TowerStage} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    (H : IsDotMap p pos S S' hS hS' f) :
    ∃ (pre post : List TowerStage) (a q : ℤ) (hp : p < towerAfter n pre)
      (eS : S = pre ++ (a, q, []) :: post) (eS' : S' = pre ++ (a, q + 2, []) :: post)
      (hpost : towerAfter (towerAfter n pre) post = b)
      (h₁ : towerAfter (towerAfter n pre) ((a, q, []) :: post) = b)
      (h₁' : towerAfter (towerAfter n pre) ((a, q + 2, []) :: post) = b),
      pre.length = pos ∧ f = eqToHom (towerArrow_congr eS hS (eS ▸ hS)) ≫
        extendBelow pre rfl h₁ h₁' (eS ▸ hS) (eS' ▸ hS')
          (extendAbove (B := [(a, q, [])]) (B' := [(a, q + 2, [])]) post rfl rfl hpost h₁ h₁'
            (blockClass (B := [(a, q, [])]) (B' := [(a, q + 2, [])]) rfl rfl rfl
              (oneSummandHom a (strandDot k _ ⟨p, hp⟩ q)))) ≫
        eqToHom (towerArrow_congr eS'.symm (eS' ▸ hS') hS') := by
  obtain ⟨pre, post, a, q, hp, eS, eS', h, h', hpos, hf⟩ := H
  have h₁ : towerAfter (towerAfter n pre) ((a, q, []) :: post) = b :=
    (towerAfter_append _ _ _).symm.trans (eS ▸ hS)
  have h₁' : towerAfter (towerAfter n pre) ((a, q + 2, []) :: post) = b :=
    (towerAfter_append _ _ _).symm.trans (eS' ▸ hS')
  have hpost : towerAfter (towerAfter n pre) post = b :=
    ((towerAfter_append _ [(a, q, [])] post).symm.trans h₁)
  refine ⟨pre, post, a, q, hp, eS, eS', hpost, h₁, h₁', hpos, hf.trans ?_⟩
  refine congrArg₂ (· ≫ ·) (eqToHom_towerObj eS hS _)
    (congrArg₂ (· ≫ ·) ?_ (eqToHom_towerObj eS'.symm _ hS'))
  refine (blockClass_whiskerBelow pre (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) h h' h₁ h₁'
    (eS ▸ hS) (eS' ▸ hS') _).trans (congrArg (extendBelow pre rfl h₁ h₁' _ _) ?_)
  exact blockClass_stageBelowHom (x := (a, q, [])) (x' := (a, q + 2, [])) rfl _ post rfl rfl hpost
    h₁ h₁' h

/-- **A local move** is an essential map of three stages, extended. -/
theorem IsStageMove.eq_extend {n b pos : ℕ} {S S' : List TowerStage} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    (H : IsStageMove pos S S' hS hS' f) :
    ∃ (pre post : List TowerStage) (x y z x' y' z' : TowerStage) (m : ℕ)
      (eS : S = pre ++ x :: y :: z :: post) (eS' : S' = pre ++ x' :: y' :: z' :: post)
      (hB : towerAfter (towerAfter n pre) [x, y, z] = m)
      (hB' : towerAfter (towerAfter n pre) [x', y', z'] = m) (hpost : towerAfter m post = b)
      (h₁ : towerAfter (towerAfter n pre) (x :: y :: z :: post) = b)
      (h₁' : towerAfter (towerAfter n pre) (x' :: y' :: z' :: post) = b)
      (g : towerArrow k (towerAfter n pre) [x, y, z] hB ⟶
        towerArrow k (towerAfter n pre) [x', y', z'] hB'),
      pre.length = pos ∧ g ≠ 0 ∧ f = eqToHom (towerArrow_congr eS hS (eS ▸ hS)) ≫
        extendBelow pre rfl h₁ h₁' (eS ▸ hS) (eS' ▸ hS')
          (extendAbove (B := [x, y, z]) (B' := [x', y', z']) post hB hB' hpost h₁ h₁' g) ≫
        eqToHom (towerArrow_congr eS'.symm (eS' ▸ hS') hS') := by
  obtain ⟨pre, post, x, y, z, x', y', z', eS, eS', e, h, h', α, g, hpos, hn, hpl, hg, hf⟩ := H
  have h₁ : towerAfter (towerAfter n pre) (x :: y :: z :: post) = b :=
    (towerAfter_append _ _ _).symm.trans (eS ▸ hS)
  have h₁' : towerAfter (towerAfter n pre) (x' :: y' :: z' :: post) = b :=
    (towerAfter_append _ _ _).symm.trans (eS' ▸ hS')
  have hpost : towerAfter (towerAfter (towerAfter n pre) [x, y, z]) post = b :=
    (towerAfter_append _ [x, y, z] post).symm.trans h₁
  refine ⟨pre, post, x, y, z, x', y', z', _, eS, eS', rfl, e, hpost, h₁, h₁',
    blockClass rfl e e g, hpos, fun h0 => hg.false (HomotopyCategory.homotopyOfEq _ _ ?_),
    hf.trans ?_⟩
  · refine Eq.trans ?_ (toHtpy.map_zero _ _).symm
    exact (congrArg toHtpy.map (castTopMap_rfl e g)).symm.trans h0
  · obtain rfl := StackRebracketing.eq_stackRebracketing hn hpl
    refine congrArg₂ (· ≫ ·) (eqToHom_towerObj eS hS _)
      (congrArg₂ (· ≫ ·) ?_ (eqToHom_towerObj eS'.symm _ hS'))
    refine (blockClass_whiskerBelow pre (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) h h' h₁ h₁'
      (eS ▸ hS) (eS' ▸ hS') _).trans (congrArg (extendBelow pre rfl h₁ h₁' _ _) ?_)
    exact blockClass_whiskerThree e g post rfl e hpost h₁ h₁' h

end FoamCat

end
