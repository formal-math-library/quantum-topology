/-
The class of a local move of towers.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.StraightHops
import Canon.Lemmas.FoamCategories.Kirby.Windows.FreeWindow

/-!
# Local moves as lifts

A local move stacks a chain map of some stages of a tower with the identities of the others, where
the associativity of stacking cuts the tower above these stages.  In the bicategory of complexes of
tangles its class is the class of the chain map, whiskered by the stages below and above.

## Main results

* `FoamCat.map_towerSplit`: cutting a tower below its upper stages.
* `FoamCat.blockClass_transport`: the class of a map of a block extended above.
* `FoamCat.isLocalMove_iff`: the class of a local move.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k]

/-- The associativity of stacking as a rebracketing. -/
theorem stackAssociator_eq : stackAssociator k = stackRebracketing k :=
  StackRebracketing.eq_stackRebracketing (existsUnique_rebracketing k).choose_spec.1.1
    (existsUnique_rebracketing k).choose_spec.1.2

/-- The class of a complex put below two isomorphic ones. -/
theorem map_stackOnIso {a b c c' d : ℕ} (h : c' = c) (hc : c = d) (hc' : c' = d)
    {X : TangleKom k (b + c)} {X' : TangleKom k (b + c')} (Y : TangleKom k (a + b))
    {W : TangleKom k (a + c')} (e : X.1 ≅ (castTop h X').1) (e' : (X'.stack Y).1 ≅ W.1)
    (u : komArrow (castTop hc (X.stack Y)) = komArrow Y ≫ komArrow (castTop hc X))
    (u' : komArrow Y ≫ komArrow (castTop hc' X') = komArrow (castTop hc' (X'.stack Y))) :
    (toHtpy.map (castTopMap hc hc' h (stackOnIso h Y e e').hom) :
        komArrow (castTop hc (X.stack Y)) ⟶ komArrow (castTop hc' W)) =
      eqToHom u ≫ komArrow Y ◁ (toHtpy.map (castTopMap hc hc' h e.hom) :
        komArrow (castTop hc X) ⟶ komArrow (castTop hc' X')) ≫ eqToHom u' ≫
          (toHtpy.map (castTopHom hc' e'.hom) : komArrow (castTop hc' (X'.stack Y)) ⟶
            komArrow (castTop hc' W)) := by
  subst h hc
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine (toHtpy.map_comp _ _).trans ?_
  refine congrArg₂ (· ≫ ·) ?_ (Category.id_comp _).symm
  exact ((congrArg (fun i => stackClass (toHtpy.map e.hom) i) (classId_eq _)).trans
    (stackClass_map e.hom (𝟙 Y.1))).symm

/-- The class of the associativity, with the top renamed. -/
theorem map_castTopHom_assoc {a b c d d' : ℕ} (hd : d = d') (P : TangleKom k (c + d))
    (Z : TangleKom k (b + c)) (Y : TangleKom k (a + b))
    (u : komArrow Y ≫ komArrow Z ≫ komArrow (castTop hd P) =
      komArrow (castTop hd ((P.stack Z).stack Y)))
    (u' : komArrow (castTop hd (P.stack (Z.stack Y))) =
      (komArrow Y ≫ komArrow Z) ≫ komArrow (castTop hd P)) :
    eqToHom u ≫ (toHtpy.map (castTopHom hd (stackAssociator k a b c d P Z Y).hom) :
        komArrow (castTop hd ((P.stack Z).stack Y)) ⟶
          komArrow (castTop hd (P.stack (Z.stack Y)))) ≫ eqToHom u' =
      (α_ (komArrow Y) (komArrow Z) (komArrow (castTop hd P))).inv := by
  subst hd
  rw [stackAssociator_eq]
  refine (Category.id_comp _).trans (Category.comp_id _)

/-- One stage more in the splitting of a composite. -/
theorem splitting_step {x y z q : TangleBicat k} (f : x ⟶ y) (g : y ⟶ z) (p : z ⟶ q) {V X : y ⟶ q}
    {W A A' : x ⟶ q} {G : x ⟶ z} (J : V ⟶ g ≫ p) (e₁ : W = f ≫ V) (e₂ : f ≫ g = G)
    (v : g ≫ p = X) (u' : f ≫ X = A) (u : G ≫ p = A') (a : A ⟶ A')
    (ha : ∀ (i : f ≫ g ≫ p = A) (i' : A' = (f ≫ g) ≫ p),
      eqToHom i ≫ a ≫ eqToHom i' = (α_ f g p).inv) :
    eqToHom e₁ ≫ f ◁ (J ≫ eqToHom v) ≫ eqToHom u' ≫ a =
      (eqToHom e₁ ≫ f ◁ J ≫ (α_ f g p).inv ≫ eqToHom e₂ ▷ p) ≫ eqToHom u := by
  subst e₁ e₂ v u' u
  have h := ha rfl rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  simp [h]

/-- **Cutting a tower** below its upper stages is splitting it in two parts. -/
theorem map_towerSplit (w : TowerStage) (R : List TowerStage) : ∀ (B : List TowerStage) {n c : ℕ}
    (s : TowerStage)
    (h : towerAfter (towerAfter n (s :: B)) (w :: R) = towerAfter n (s :: B ++ w :: R))
    (hS : towerAfter n (s :: B ++ w :: R) = c)
    (hU : towerAfter (towerAfter n (s :: B)) (w :: R) = c)
    (u : towerArrow k n (s :: B) rfl ≫ towerArrow k _ (w :: R) hU =
      komArrow (castTop hU ((towerComplex k _ (w :: R)).stack (towerComplex k n (s :: B))))),
    (toHtpy.map (castTopMap hS hU h (towerSplit (k := k) (w :: R) s B h).hom) :
        towerArrow k n (s :: B ++ w :: R) hS ⟶
          komArrow (castTop hU ((towerComplex k _ (w :: R)).stack (towerComplex k n (s :: B))))) =
        (joinIso (s :: B) (w :: R) rfl hU hS).hom ≫ eqToHom u
  | [], n, c, s, h, hS, hU, u => by
    subst hS
    rw [joinIso_single, consIso_cons]
    refine Eq.trans ?_ (Category.id_comp _).symm
    exact toHtpy.map_id _
  | t :: B, n, c, s, h, hS, hU, u => by
    have ih := map_towerSplit w R B (n := towerAfter n [s]) t h hS hU
      (castTop_stack hU _ _).symm
    have key := map_stackOnIso h hS hU (towerComplex k n [s]) (towerSplit (w :: R) t B h)
      (putOnTopStack (towerComplex k _ (t :: B)) (towerComplex k n [s]) (w :: R))
      (castTop_stack hS _ _) (castTop_stack hU _ _).symm
    refine key.trans ?_
    refine (congrArg (fun g => eqToHom _ ≫ (towerArrow k n [s] rfl ◁ g) ≫ eqToHom _ ≫ _)
      ih).trans ?_
    have e : joinIso (k := k) (s :: t :: B) (w :: R) rfl hU hS =
        consIso s (t :: B ++ w :: R) rfl hS hS ≪≫
          whiskerLeftIso _ (joinIso (t :: B) (w :: R) rfl hU hS) ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso (consIso s (t :: B) rfl rfl rfl).symm _ := rfl
    rw [e]
    have e₁ := consIso_cons (k := k) s t (B ++ w :: R) rfl hS hS
    have e₂ := consIso_cons (k := k) (n := n) s t B rfl rfl rfl
    have h2 := splitting_step (towerArrow k n [s] rfl) (towerArrow k _ (t :: B) rfl)
      (towerArrow k _ (w :: R) hU) (joinIso (t :: B) (w :: R) rfl hU hS).hom (castTop_stack hS _ _)
      rfl (castTop_stack hU _ _).symm (castTop_stack hU _ _).symm u _
      (fun i i' => map_castTopHom_assoc hU (towerComplex k _ (w :: R)) (towerComplex k _ (t :: B))
        (towerComplex k n [s]) i i')
    refine h2.trans ?_
    refine congrArg (· ≫ eqToHom u) ?_
    simp only [Iso.trans_hom]
    erw [e₁, e₂]
    rfl

/-- The class of a map carried to isomorphic complexes. -/
theorem toHtpy_map_transportHom {a b₁ b₂ c₁ c₂ d : ℕ} (e : b₁ = c₁) (e' : b₂ = c₂) (q : b₂ = b₁)
    (p : c₂ = c₁) (h₁ : c₁ = d) (h₂ : c₂ = d) (k₁ : b₁ = d) (k₂ : b₂ = d)
    {A : TangleKom k (a + c₁)} {A' : TangleKom k (a + c₂)} {X : TangleKom k (a + b₁)}
    {X' : TangleKom k (a + b₂)} (α : A.1 ≅ (castTop e X).1) (α' : A'.1 ≅ (castTop e' X').1)
    (f : X.1 ⟶ (castTop q X').1) :
    toHtpy.map (castTopMap h₁ h₂ p (transportHom e e' q p α α' f)) ≫
        toHtpy.map (castTopMap h₂ k₂ e' α'.hom) =
      toHtpy.map (castTopMap h₁ k₁ e α.hom) ≫ toHtpy.map (castTopMap k₁ k₂ q f) := by
  subst e e' q h₁
  refine (toHtpy.map_comp _ _).symm.trans ((congrArg toHtpy.map ?_).trans (toHtpy.map_comp _ _))
  exact (Category.assoc _ _ _).trans (congrArg (α.hom ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (f ≫ ·) α'.inv_hom_id).trans (Category.comp_id f))))

/-- Stages put on top of a map are put on top of the lower factor. -/
theorem putOnTopHom_cons {n b b' : ℕ} (q : b' = b) {X : TangleKom k (n + b)}
    {X' : TangleKom k (n + b')} (Ψ : X.1 ⟶ (castTop q X').1) (w : TowerStage)
    (R : List TowerStage) : putOnTopHom q Ψ (w :: R) =
      stackBelowHom (c := fun b => towerAfter b (w :: R)) (fun b => towerComplex k b (w :: R)) q
        Ψ := by
  subst q
  rfl

/-- Splitting a tower in two, with the number of points in between renamed. -/
theorem joinIso_rename {n m c : ℕ} (S U : List TowerStage) (hS : towerAfter n S = m)
    (hU : towerAfter m U = c) (hU' : towerAfter (towerAfter n S) U = c)
    (h : towerAfter n (S ++ U) = c) (e : towerArrow k n S rfl ≫ towerArrow k _ U hU' =
      towerArrow k n S hS ≫ towerArrow k m U hU) :
    (joinIso S U hS hU h).hom = (joinIso S U rfl hU' h).hom ≫ eqToHom e := by
  subst hS
  simp

/-- A map between two cut towers, from its values after cutting. -/
theorem cut_conj {x y z : TangleBicat k} {A A' V V' : x ⟶ z} {f f' : x ⟶ y} {p : y ⟶ z}
    (g : f ⟶ f') (t : A ⟶ A') (J : A ≅ f ≫ p) (J' : A' ≅ f' ≫ p) (u : f ≫ p = V)
    (u' : f' ≫ p = V') (v : V ⟶ V') (hv : v = eqToHom u.symm ≫ g ▷ p ≫ eqToHom u')
    (key : t ≫ J'.hom ≫ eqToHom u' = (J.hom ≫ eqToHom u) ≫ v) : t = J.hom ≫ g ▷ p ≫ J'.inv := by
  subst hv u u'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at key
  rw [← Category.assoc, ← key, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Nothing is put on top of a map. -/
theorem putOnTopHom_nil {n b b' : ℕ} (q : b' = b) {X : TangleKom k (n + b)}
    {X' : TangleKom k (n + b')} (Ψ : X.1 ⟶ (castTop q X').1) : putOnTopHom q Ψ [] = Ψ := by
  subst q
  rfl

/-- Two stacked complexes as arrows, with the number of points in between renamed. -/
theorem castTop_stack_two {a b b₂ t : ℕ} {e : ℕ → ℕ} (P : ∀ d, TangleKom k (d + e d))
    (Y : TangleKom k (a + b₂)) (hB : b₂ = b) (he : e b = t) (q : e b₂ = t) :
    komArrow (castTop hB Y) ≫ komArrow (castTop he (P b)) =
      komArrow (castTop q ((P b₂).stack Y)) := by
  subst hB he
  rfl

/-- The identity with its number of points above renamed is an identity. -/
theorem castTopHom_id {a b b' : ℕ} (h : b = b') (X : TangleKom k (a + b)) :
    castTopHom h (𝟙 X.1) = 𝟙 (castTop h X).1 := by
  subst h
  rfl

/-- A renaming put above an arrow. -/
theorem whiskerLeft_rename {x y z : TangleBicat k} (f : x ⟶ y) {g g' : y ⟶ z} {A A' : x ⟶ z}
    (u : A = f ≫ g) (e : g = g') (u' : f ≫ g' = A') (v : A = A') :
    eqToHom u ≫ f ◁ eqToHom e ≫ eqToHom u' ≫ 𝟙 A' = eqToHom v := by
  subst u e u'
  simp

/-- Cutting off nothing changes nothing. -/
theorem map_towerSplit_nil : ∀ (B : List TowerStage) {n c : ℕ} (s : TowerStage)
    (h : towerAfter (towerAfter n (s :: B)) [] = towerAfter n (s :: B ++ []))
    (hS : towerAfter n (s :: B ++ []) = c) (hB : towerAfter n (s :: B) = c),
    (toHtpy.map (castTopMap hS hB h (towerSplit (k := k) [] s B h).hom) :
        towerArrow k n (s :: B ++ []) hS ⟶ towerArrow k n (s :: B) hB) =
      eqToHom (towerArrow_congr (List.append_nil _) hS hB)
  | [], n, c, s, h, hS, hB => by
    subst hS
    exact toHtpy.map_id _
  | t :: B, n, c, s, h, hS, hB => by
    have ih := map_towerSplit_nil B (n := towerAfter n [s]) t h hS hB
    have key := map_stackOnIso h hS hB (towerComplex k n [s]) (towerSplit [] t B h)
      (putOnTopStack (towerComplex k _ (t :: B)) (towerComplex k n [s]) [])
      (castTop_stack hS _ _) (castTop_stack hB _ _).symm
    refine key.trans ?_
    have e₁ : (toHtpy.map (castTopHom hB (putOnTopStack (towerComplex k _ (t :: B))
        (towerComplex k n [s]) []).hom)) = 𝟙 _ :=
      (congrArg toHtpy.map (castTopHom_id hB _)).trans (toHtpy.map_id _)
    refine (congrArg₂ (fun g g' => eqToHom _ ≫ (towerArrow k n [s] rfl ◁ g) ≫ eqToHom _ ≫ g')
      ih e₁).trans ?_
    exact whiskerLeft_rename _ _ _ _ _

/-- **Extending a map of any block above.** -/
theorem blockClass_transport {n b c : ℕ} {s s' : TowerStage} {B B' : List TowerStage}
    (q : towerAfter n (s' :: B') = towerAfter n (s :: B))
    (Ψ : (towerComplex k n (s :: B)).1 ⟶ (castTop q (towerComplex k n (s' :: B'))).1)
    (hB : towerAfter n (s :: B) = b) (hB' : towerAfter n (s' :: B') = b) :
    ∀ (post : List TowerStage) (hpost : towerAfter b post = c)
      (h₁ : towerAfter n (s :: B ++ post) = c) (h₁' : towerAfter n (s' :: B' ++ post) = c)
      (h : towerAfter n (s' :: B' ++ post) = towerAfter n (s :: B ++ post))
      (e : towerAfter (towerAfter n (s :: B)) post = towerAfter n (s :: B ++ post))
      (e' : towerAfter (towerAfter n (s' :: B')) post = towerAfter n (s' :: B' ++ post)),
    blockClass h₁ h₁' h (transportHom e e' (congrArg (fun b => towerAfter b post) q) h
        (towerSplit post s B e) (towerSplit post s' B' e') (putOnTopHom q Ψ post)) =
      extendAbove post hB hB' hpost h₁ h₁' (blockClass hB hB' q Ψ)
  | [], hpost, h₁, h₁', h, e, e' => by
    obtain rfl : c = b := hpost.symm
    have key := toHtpy_map_transportHom (k := k) e e' q h h₁ h₁' hB hB' (towerSplit [] s B e)
      (towerSplit [] s' B' e') Ψ
    have a := map_towerSplit_nil (k := k) B s e h₁ hB
    have a' := map_towerSplit_nil (k := k) B' s' e' h₁' hB'
    refine Eq.trans ?_ (extendAbove_nil_right hB hB' hpost h₁ h₁' _).symm
    refine ((comp_eqToHom_iff (towerArrow_congr (List.append_nil _) h₁' hB') _ _).1 ?_).trans
      (Category.assoc _ _ _)
    rw [putOnTopHom_nil]
    exact (congrArg (_ ≫ ·) a'.symm).trans (key.trans (congrArg (· ≫ _) a))
  | w :: R, hpost, h₁, h₁', h, e, e' => by
    subst hB
    have key := toHtpy_map_transportHom (k := k) e e'
      (congrArg (fun b => towerAfter b (w :: R)) q) h h₁ h₁' (e.trans h₁) (e'.trans h₁')
      (towerSplit (w :: R) s B e) (towerSplit (w :: R) s' B' e') (putOnTopHom q Ψ (w :: R))
    have u' := castTop_stack_two (k := k) (e := fun b => towerAfter b (w :: R))
      (fun b => towerComplex k b (w :: R)) (towerComplex k n (s' :: B')) hB' hpost (e'.trans h₁')
    have m := toHtpy_map_stackBelowHom (k := k) (e := fun b => towerAfter b (w :: R))
      (fun b => towerComplex k b (w :: R)) q rfl hB' hpost (e.trans h₁) (e'.trans h₁')
      (congrArg (fun b => towerAfter b (w :: R)) q) Ψ (castTop_stack hpost _ _) u'
    refine cut_conj _ _ _ _ (castTop_stack hpost _ _).symm u' _ m ?_
    have r := joinIso_rename (k := k) (s' :: B') (w :: R) hB' hpost (e'.trans h₁') h₁'
      ((castTop_stack (e'.trans h₁') _ _).symm.trans u'.symm)
    have a' := map_towerSplit (k := k) w R B' s' e' h₁' (e'.trans h₁')
      (castTop_stack (e'.trans h₁') _ _).symm
    have a := map_towerSplit (k := k) w R B s e h₁ (e.trans h₁)
      (castTop_stack (e.trans h₁) _ _).symm
    have a'' : (joinIso (s' :: B') (w :: R) hB' hpost h₁').hom ≫ eqToHom u' = _ :=
      (congrArg (· ≫ eqToHom u') r).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans a'.symm))
    rw [a'']
    refine key.trans ?_
    rw [putOnTopHom_cons]
    exact congrArg (· ≫ _) a

/-- The class of a map of a block stacked with identities is the lift of its class. -/
theorem blockClass_whiskerBelow_transport {n b : ℕ} (pre post : List TowerStage)
    {s s' : TowerStage} {B B' : List TowerStage}
    (q : towerAfter (towerAfter n pre) (s' :: B') = towerAfter (towerAfter n pre) (s :: B))
    (Ψ : (towerComplex k (towerAfter n pre) (s :: B)).1 ⟶
      (castTop q (towerComplex k (towerAfter n pre) (s' :: B'))).1)
    (hpost : towerAfter (towerAfter (towerAfter n pre) (s :: B)) post = b)
    (hS : towerAfter n (pre ++ (s :: B ++ post)) = b)
    (hS' : towerAfter n (pre ++ (s' :: B' ++ post)) = b)
    (h : towerAfter (towerAfter n pre) (s' :: B' ++ post) =
      towerAfter (towerAfter n pre) (s :: B ++ post))
    (h' : towerAfter n (pre ++ (s' :: B' ++ post)) = towerAfter n (pre ++ (s :: B ++ post)))
    (e : towerAfter (towerAfter (towerAfter n pre) (s :: B)) post =
      towerAfter (towerAfter n pre) (s :: B ++ post))
    (e' : towerAfter (towerAfter (towerAfter n pre) (s' :: B')) post =
      towerAfter (towerAfter n pre) (s' :: B' ++ post)) :
    blockClass hS hS' h' (whiskerBelow pre (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) h h'
        (transportHom e e' (congrArg (fun b => towerAfter b post) q) h (towerSplit post s B e)
          (towerSplit post s' B' e') (putOnTopHom q Ψ post))) =
      windowMap pre post rfl hpost (blockClass rfl q q Ψ) :=
  (blockClass_whiskerBelow pre _ _ h h' (towerAfter_window rfl hpost)
    (towerAfter_window q hpost) hS hS' _).trans (congrArg (extendBelow pre rfl _ _ _ _)
      (blockClass_transport q Ψ rfl q post hpost _ _ h e e'))

/-- **A local move in terms of classes**: the class of the map of the block, lifted. -/
theorem isLocalMove_iff {n b : ℕ} {pre post : List TowerStage} {s s' : TowerStage}
    {B B' : List TowerStage}
    {q : towerAfter (towerAfter n pre) (s' :: B') = towerAfter (towerAfter n pre) (s :: B)}
    {Ψ : (towerComplex k (towerAfter n pre) (s :: B)).1 ⟶
      (castTop q (towerComplex k (towerAfter n pre) (s' :: B'))).1}
    {S S' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {f : towerObj k n S hS ⟶ towerObj k n S' hS'} :
    IsLocalMove pre post Ψ f ↔
      ∃ (hpost : towerAfter (towerAfter (towerAfter n pre) (s :: B)) post = b)
        (eS : S = pre ++ (s :: B ++ post)) (eS' : S' = pre ++ (s' :: B' ++ post)),
        f = eqToHom (towerArrow_congr eS hS (towerAfter_cut rfl rfl hpost)) ≫
          windowMap pre post rfl hpost (blockClass rfl q q Ψ) ≫
            eqToHom (towerArrow_congr eS'.symm (towerAfter_cut rfl q hpost) hS') := by
  constructor
  · rintro ⟨eS, eS', h, h', hf⟩
    have hpost : towerAfter (towerAfter (towerAfter n pre) (s :: B)) post = b :=
      (towerAfter_append _ _ _).symm.trans ((towerAfter_append _ _ _).symm.trans (eS ▸ hS))
    refine ⟨hpost, eS, eS', hf.trans ?_⟩
    exact congrArg₂ (· ≫ ·) (eqToHom_towerObj eS hS _) (congrArg₂ (· ≫ ·)
      (blockClass_whiskerBelow_transport pre post q Ψ hpost _ _ h h' _ _)
      (eqToHom_towerObj eS'.symm _ hS'))
  · rintro ⟨hpost, eS, eS', hf⟩
    have h : towerAfter (towerAfter n pre) (s' :: B' ++ post) =
        towerAfter (towerAfter n pre) (s :: B ++ post) := by
      rw [towerAfter_append, towerAfter_append, q]
    refine ⟨eS, eS', h, by rw [← eS, ← eS', hS, hS'], hf.trans ?_⟩
    exact congrArg₂ (· ≫ ·) (eqToHom_towerObj eS hS _).symm (congrArg₂ (· ≫ ·)
      (blockClass_whiskerBelow_transport pre post q Ψ hpost _ _ h _ _ _).symm
      (eqToHom_towerObj eS'.symm _ hS').symm)

end FoamCat

end
