import Canon.Lemmas.InfinityCat.CommutativeModules.Admissible
import Canon.Lemmas.InfinityCat.Proofs.StarBarCofinal

/-!
# Inert arrows between star diagrams

Over a chain `m₀ ⟶ m₁` of pointed finite sets, an inert arrow between labelled maps at the
position `1` moves the stars over the first to those over the second, forgetting what it forgets.
An inert arrow from the position `1` to a null map gives inert arrows from the stars, and one from
the position `0` that keeps the labels gives inert arrows to the stars.  So every inert arrow
into or out of the position `1` is the apex of a transformation of cones with inert components.

## Main definitions and results

* `InfinityCat.LabelledSemiInert.starCone`: the stars over an object, as a cone.
* `InfinityCat.LabelledSemiInert.exists_starCone_hom`: between two star cones.
* `InfinityCat.LabelledSemiInert.exists_starCone_hom_const`: to a null map.
* `InfinityCat.LabelledSemiInert.exists_const_hom_starCone`: from the position `0`.
-/

universe v v' u u'

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- A transformation of cones from its parts on the index category and at the apex. -/
theorem exists_coneHom {K : Type u} [Category.{v} K] {L : Type u'} [Category.{v'} L]
    {A B : Join K (Fin 1) ⥤ L} (l : ∀ k : K, A.obj (.left k) ⟶ B.obj (.left k))
    (hl : ∀ {k k' : K} (f : k ⟶ k'), A.map ((Join.inclLeft K (Fin 1)).map f) ≫ l k' =
      l k ≫ B.map ((Join.inclLeft K (Fin 1)).map f))
    (g : A.obj (.right 0) ⟶ B.obj (.right 0))
    (hg : ∀ k : K, A.map (Join.edge k 0) ≫ g = l k ≫ B.map (Join.edge k 0)) :
    ∃ τ : A ⟶ B, (∀ k, τ.app (.left k) = l k) ∧ τ.app (.right 0) = g := by
  refine ⟨Join.mkNatTrans { app := l, naturality := fun _ _ f ↦ hl f }
    (ComposableArrows.homMk₀ g) (NatTrans.ext (funext fun ⟨k, j⟩ ↦ ?_)), fun _ ↦ rfl, rfl⟩
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact hg k

namespace LabelledSemiInert

variable {σ : ComposableArrows FinPtd.{u} 1} {b b' c : LabelledSemiInert σ}

/-- An outside object of the initial part is at the position `1`. -/
theorem lev_eq_one (hb : ¬ IsInitialPart b) : SemiInertOver.lev b.base = 1 :=
  Fin.eq_one_of_ne_zero _ fun h ↦ hb (Or.inl h)

variable (hb : ¬ IsInitialPart b)

/-- The stars over an outside object, as a cone on the simplex category. -/
noncomputable def starCone : Join (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⥤ LabelledSemiInert σ :=
  Join.mapPair (deltaLength ⋙ starBar (lev_eq_one hb)) (𝟭 _) ⋙
    KanExtension.cone IsInitialPart (ComposableArrows.mk₀ b)

/-- The star of an object of the simplex category, in the cone. -/
theorem starCone_obj_left (X : (DeltaN.{u} 1)ᵒᵖ) :
    (starCone hb).obj (.left X) = (star b (deltaLength.obj X).unop.len).obj :=
  rfl

/-- The arrows of stars, in the cone. -/
theorem starCone_map_left {X Y : (DeltaN.{u} 1)ᵒᵖ} (f : X ⟶ Y) :
    (starCone hb).map ((Join.inclLeft _ _).map f) =
      (starArrow b (deltaLength.map f).unop.toOrderHom).hom :=
  rfl

/-- The arrows to the apex, in the cone. -/
theorem starCone_map_edge (X : (DeltaN.{u} 1)ᵒᵖ) :
    (starCone hb).map (Join.edge X 0) = starToBase (lev_eq_one hb) (deltaLength.obj X).unop.len :=
  Category.comp_id _

/-- The first map followed by an arrow. -/
theorem fromZero_eq_bind (g : b ⟶ b') (i : Fin (σ.obj 0).card) :
    fromZero b' i = (fromZero b i).bind g.toHom.hom.right := by
  have hm : σ.map (homOfLE (Fin.zero_le (SemiInertOver.lev b'.base))) =
      σ.map (homOfLE (Fin.zero_le (SemiInertOver.lev b.base))) ≫ σ.map g.toHom.hom.left :=
    (congrArg σ.map (Subsingleton.elim _ _)).trans (σ.map_comp _ _)
  refine (congrFun (congrArg (· ≫ b'.base.obj.hom) hm) i).trans ?_
  refine (congrFun ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) g.toHom.hom.w)) i).trans ?_
  exact (Option.bind_assoc _ _ _).symm

/-- Moving a star along an arrow of the objects under it. -/
def starPush (g : b ⟶ b') {k : ℕ} : StarPoint b k → Option (StarPoint b' k) :=
  Sum.elim (fun t ↦ (g.toHom.hom.right t).map Sum.inl) fun x ↦
    if h : fromZero b' x.1.1 ≠ none then some (Sum.inr (⟨x.1.1, h⟩, x.2)) else none

/-- Moving stars commutes with their maps. -/
theorem map_starMap_starPush (g : b ⟶ b') {k l : ℕ} (f : Fin (l + 1) →o Fin (k + 1))
    (p : StarPoint b k) : (starPush g p).map (starMap f) = starPush g (starMap f p) := by
  rcases p with t | ⟨a, i⟩
  · change ((g.toHom.hom.right t).map Sum.inl).map _ = (g.toHom.hom.right t).map Sum.inl
    rw [Option.map_map]
    rfl
  · change _ = starPush g (starCut a (SimplexCategory.II.map' f i.succ))
    by_cases h : fromZero b' a.1 ≠ none
    · rw [show starPush g (Sum.inr (a, i) : StarPoint b k) =
        some (Sum.inr (⟨a.1, h⟩, i)) from dif_pos h]
      change some (starCut ⟨a.1, h⟩ (SimplexCategory.II.map' f i.succ)) = _
      generalize SimplexCategory.II.map' f i.succ = c
      induction c using Fin.cases with
      | zero =>
        change some (Sum.inl ((fromZero b' a.1).get _)) =
          (g.toHom.hom.right ((fromZero b a.1).get _)).map Sum.inl
        have e := fromZero_eq_bind g a.1
        obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 a.2
        obtain ⟨t', ht'⟩ := Option.ne_none_iff_exists'.1 h
        rw [ht, ht', Option.bind_some] at e
        simp only [ht, ht', Option.get_some, ← e, Option.map_some]
      | succ j =>
        rw [starCut_succ, starCut_succ]
        exact (show starPush g (Sum.inr (a, j) : StarPoint b l) =
          some (Sum.inr (⟨a.1, h⟩, j)) from dif_pos h).symm
    · rw [show starPush g (Sum.inr (a, i) : StarPoint b k) = none from dif_neg h]
      generalize SimplexCategory.II.map' f i.succ = c
      induction c using Fin.cases with
      | zero =>
        change none = (g.toHom.hom.right ((fromZero b a.1).get _)).map Sum.inl
        have e := fromZero_eq_bind g a.1
        obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 a.2
        rw [not_not.1 h, ht, Option.bind_some] at e
        simp only [ht, Option.get_some, ← e, Option.map_none]
      | succ j =>
        rw [starCut_succ]
        exact (show starPush g (Sum.inr (a, j) : StarPoint b l) = none from dif_neg h).symm

/-- Moving stars lies over the arrow. -/
theorem map_starBase_starPush (g : b ⟶ b') {k : ℕ} (p : StarPoint b k) :
    (starPush g p).map starBase = g.toHom.hom.right (starBase p) := by
  rcases p with t | ⟨a, i⟩
  · change ((g.toHom.hom.right t).map Sum.inl).map _ = _
    rw [Option.map_map]
    exact Option.map_id' ..
  · have e := fromZero_eq_bind g a.1
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 a.2
    rw [ht, Option.bind_some] at e
    have ht' : segmentBase a = t := by simp [segmentBase, ht]
    change _ = g.toHom.hom.right (segmentBase a)
    rw [ht']
    by_cases h : fromZero b' a.1 ≠ none
    · rw [show starPush g (Sum.inr (a, i) : StarPoint b k) =
        some (Sum.inr (⟨a.1, h⟩, i)) from dif_pos h, ← e]
      exact Option.some_get _
    · rw [show starPush g (Sum.inr (a, i) : StarPoint b k) = none from dif_neg h, ← e,
        not_not.1 h]
      rfl

/-- Moving stars keeps the images. -/
theorem starEnd_bind_starPush (g : b ⟶ b') {k : ℕ} (i : Fin (σ.obj 0).card) :
    (starEnd (b := b) k i).bind (starPush g) = starEnd k i := by
  by_cases h : fromZero b i ≠ none
  · rw [starEnd, dif_pos h, ← Fin.succ_last, starCut_succ, Option.bind_some]
    by_cases h' : fromZero b' i ≠ none
    · rw [starEnd, dif_pos h', ← Fin.succ_last, starCut_succ]
      exact dif_pos h'
    · rw [starEnd, dif_neg h']
      exact dif_neg h'
  · rw [starEnd, dif_neg h, starEnd, dif_neg]
    · rfl
    · rw [fromZero_eq_bind g, not_not.1 h]
      simp

/-- Moving stars lowers no label. -/
theorem starLabel_eq_of_starPush (g : b ⟶ b') {k : ℕ} {p : StarPoint b k} {p' : StarPoint b' k}
    (h : starPush g p = some p') : starLabel p = starLabel p' := by
  rcases p with t | ⟨a, i⟩
  · obtain ⟨t', -, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl
  · change dite _ _ _ = _ at h
    split at h
    · obtain rfl := Option.some.inj h
      rfl
    · simp at h

/-- Every point of a moved star comes from exactly one point, if the arrow is inert. -/
theorem existsUnique_starPush {g : b ⟶ b'} (hg : FinPtd.IsInert g.toHom.hom.right) {k : ℕ}
    (p' : StarPoint b' k) : ∃! p : StarPoint b k, starPush g p = some p' := by
  rcases p' with t' | ⟨a', i⟩
  · obtain ⟨t, ht, huniq⟩ := hg t'
    refine ⟨Sum.inl t, by change (g.toHom.hom.right t).map _ = _; rw [ht]; rfl, fun p hp ↦ ?_⟩
    rcases p with s | ⟨a, i⟩
    · obtain ⟨s', hs, e⟩ := Option.map_eq_some_iff.1 hp
      exact congrArg Sum.inl (huniq s (hs.trans (congrArg some (Sum.inl.inj e))))
    · change dite _ _ _ = _ at hp
      split at hp
      · exact absurd (Option.some.inj hp) (by simp)
      · simp at hp
  · have ha : fromZero b a'.1 ≠ none := fun h ↦ a'.2 (by rw [fromZero_eq_bind g, h]; rfl)
    refine ⟨Sum.inr (⟨a'.1, ha⟩, i), dif_pos a'.2, fun p hp ↦ ?_⟩
    rcases p with s | ⟨a, j⟩
    · obtain ⟨s', -, e⟩ := Option.map_eq_some_iff.1 hp
      exact absurd e (by simp)
    · change dite _ _ _ = _ at hp
      split at hp
      · simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at hp
        obtain ⟨h₁, rfl⟩ := hp
        subst h₁
        rfl
      · simp at hp

/-- The map of stars of an arrow, as an arrow of labelled maps. -/
noncomputable def starPushArrow (g : b ⟶ b') (k : ℕ) : (star b k).obj ⟶ (star b' k).obj where
  toHom := ObjectProperty.homMk
    { left := 𝟙 _
      right := fun p ↦ (starPush g ((starEquiv b k).symm p)).map (starEquiv b' k)
      w := by
        refine (congrArg (· ≫ starHom b' k) (σ.map_id 0)).trans ((Category.id_comp _).trans ?_)
        funext i
        change _ = ((starEnd k i).map (starEquiv b k)).bind _
        rw [starHom, ← starEnd_bind_starPush g i]
        cases starEnd (b := b) k i with
        | none => rfl
        | some q =>
          exact congrArg (fun r ↦ Option.map (starEquiv b' k) (starPush g r))
            (Equiv.symm_apply_apply _ q).symm }
  label_le p p' h := by
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    change starLabel _ ≤ starLabel ((starEquiv b' k).symm _)
    rw [Equiv.symm_apply_apply]
    exact (starLabel_eq_of_starPush g hq).le

/-- The map of stars of an inert arrow is inert and keeps the labels. -/
theorem isInertHom_starPushArrow {g : b ⟶ b'} (hg : FinPtd.IsInert g.toHom.hom.right) (k : ℕ) :
    IsInertHom (starPushArrow g k) := by
  refine ⟨fun p' ↦ ?_, fun p p' h ↦ ?_, Or.inl rfl⟩
  · obtain ⟨q', rfl⟩ := (starEquiv b' k).surjective p'
    obtain ⟨q, hq, huniq⟩ := existsUnique_starPush hg q'
    refine ⟨starEquiv b k q, ?_, fun p hp ↦ ?_⟩
    · change (starPush g ((starEquiv b k).symm (starEquiv b k q))).map _ = _
      rw [Equiv.symm_apply_apply, hq]
      rfl
    · change (starPush g ((starEquiv b k).symm p)).map _ = _ at hp
      obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 hp
      exact ((starEquiv b k).apply_symm_apply p).symm.trans (congrArg (starEquiv b k)
        (huniq _ (hr.trans (congrArg some ((starEquiv b' k).injective e)))))
  · change (starPush g ((starEquiv b k).symm p)).map _ = _ at h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
    change starLabel _ = starLabel ((starEquiv b' k).symm _)
    rw [Equiv.symm_apply_apply]
    exact starLabel_eq_of_starPush g hq

/-- Arrows with equal maps of targets are equal. -/
theorem hom_ext_right {a d : LabelledSemiInert σ} {f g : a ⟶ d}
    (h : ∀ z, f.toHom.hom.right z = g.toHom.hom.right z) : f = g :=
  LabelledSemiInert.hom_ext (ObjectProperty.hom_ext _
    (CommaMorphism.ext (Subsingleton.elim _ _) (funext h)))

include hb in
/-- An inert arrow between outside objects is the apex of a transformation of star cones with
inert components. -/
theorem exists_starCone_hom (hb' : ¬ IsInitialPart b') {g : b ⟶ b'}
    (hg : FinPtd.IsInert g.toHom.hom.right) :
    ∃ τ : starCone hb ⟶ starCone hb',
      (∀ X, IsInertHom (τ.app (.left X))) ∧ τ.app (.right 0) = g := by
  obtain ⟨τ, hl, hr⟩ := exists_coneHom (A := starCone hb) (B := starCone hb')
    (fun X ↦ starPushArrow g (deltaLength.obj X).unop.len) (fun {X Y} f ↦ by
      let φ := (deltaLength.map f).unop.toOrderHom
      change (starArrow b φ).hom ≫ starPushArrow g _ = starPushArrow g _ ≫ (starArrow b' φ).hom
      refine hom_ext_right fun p ↦ ?_
      change (some (starEquiv b _ (starMap φ ((starEquiv b _).symm p)))).bind
          (fun q ↦ (starPush g ((starEquiv b _).symm q)).map (starEquiv b' _)) =
        ((starPush g ((starEquiv b _).symm p)).map (starEquiv b' _)).bind
          (fun q ↦ some (starEquiv b' _ (starMap φ ((starEquiv b' _).symm q))))
      rw [Option.bind_some, Equiv.symm_apply_apply, ← map_starMap_starPush]
      cases starPush g ((starEquiv b (deltaLength.obj X).unop.len).symm p) with
      | none => rfl
      | some q =>
        exact congrArg (fun r ↦ some (starEquiv b' (deltaLength.obj Y).unop.len (starMap φ r)))
          (Equiv.symm_apply_apply _ q).symm)
    g (fun X ↦ by
      refine (congrArg (· ≫ g) (starCone_map_edge hb X)).trans (Eq.trans ?_
        (congrArg (starPushArrow g _ ≫ ·) (starCone_map_edge hb' X)).symm)
      refine hom_ext_right fun p ↦ ?_
      change g.toHom.hom.right (starBase ((starEquiv b _).symm p)) =
        ((starPush g ((starEquiv b _).symm p)).map (starEquiv b' _)).bind
          (fun q ↦ some (starBase ((starEquiv b' _).symm q)))
      rw [← map_starBase_starPush]
      cases starPush g ((starEquiv b (deltaLength.obj X).unop.len).symm p) with
      | none => rfl
      | some q => exact congrArg (fun r ↦ some (starBase r)) (Equiv.symm_apply_apply _ q).symm)
  exact ⟨τ, fun X ↦ hl X ▸ isInertHom_starPushArrow hg _, hr⟩

/-- An inert arrow from an outside object to a null map gives inert arrows from the stars. -/
theorem exists_starCone_hom_const (hc : SemiInertOver.IsNull c.base) {g : b ⟶ c}
    (hg : FinPtd.IsInert g.toHom.hom.right) :
    ∃ τ : starCone hb ⟶ (Functor.const _).obj c,
      (∀ X, IsInertHom (τ.app (.left X))) ∧ τ.app (.right 0) = g := by
  have hb1 := lev_eq_one hb
  obtain ⟨τ, hl, hr⟩ := exists_coneHom (A := starCone hb) (B := (Functor.const _).obj c)
    (fun X ↦ starToBase hb1 (deltaLength.obj X).unop.len ≫ g) (fun {X Y} f ↦ by
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g)
        (CostructuredArrow.w ((starBar hb1).map (deltaLength.map f))))).trans ?_
      exact (Category.comp_id _).symm)
    g (fun X ↦ by
      exact (congrArg (· ≫ g) (starCone_map_edge hb X)).trans (Category.comp_id _).symm)
  refine ⟨τ, fun X ↦ hl X ▸ ?_, hr⟩
  have hkill : ∀ a : {a : Fin (σ.obj 0).card // fromZero b a ≠ none},
      g.toHom.hom.right (segmentBase a) = none := fun a ↦ by
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 a.2
    have e := fromZero_eq_bind g a.1
    rw [ht, Option.bind_some] at e
    rw [show segmentBase a = t by simp [segmentBase, ht], ← e]
    change ((σ.map (homOfLE (Fin.zero_le _))) a.1).bind c.base.obj.hom = none
    rw [Option.bind_eq_none_iff]
    exact fun j _ ↦ hc j
  have hc1 : ∀ z, c.label z = 1 := fun z ↦ le_antisymm (Fin.le_last _)
    ((hb1.ge.trans (leOfHom g.toHom.hom.left)).trans (c.lev_le_label z))
  refine ⟨fun z ↦ ?_, fun p z h ↦ ?_, Or.inr hc⟩
  · obtain ⟨t, ht, huniq⟩ := hg z
    refine ⟨starEquiv b _ (Sum.inl t), ?_, fun p hp ↦ ?_⟩
    · change g.toHom.hom.right (starBase ((starEquiv b _).symm (starEquiv b _ (Sum.inl t)))) = _
      rw [Equiv.symm_apply_apply]
      exact ht
    · obtain ⟨q, rfl⟩ := (starEquiv b _).surjective p
      change g.toHom.hom.right (starBase ((starEquiv b _).symm (starEquiv b _ q))) = _ at hp
      rw [Equiv.symm_apply_apply] at hp
      rcases q with s | ⟨a, i⟩
      · exact congrArg _ (congrArg Sum.inl (huniq s hp))
      · exact absurd hp (by rw [show starBase (Sum.inr (a, i) : StarPoint b _) = segmentBase a
          from rfl, hkill]; simp)
  · obtain ⟨q, rfl⟩ := (starEquiv b _).surjective p
    change g.toHom.hom.right (starBase ((starEquiv b _).symm (starEquiv b _ q))) = _ at h
    rw [Equiv.symm_apply_apply] at h
    change starLabel ((starEquiv b _).symm (starEquiv b _ q)) = c.label z
    rw [Equiv.symm_apply_apply, hc1]
    rcases q with s | ⟨a, i⟩
    · rfl
    · exact absurd h (by rw [show starBase (Sum.inr (a, i) : StarPoint b _) = segmentBase a
        from rfl, hkill]; simp)

/-- An inert arrow that keeps the labels, from the position `0` to an outside object, gives inert
arrows to the stars. -/
theorem exists_const_hom_starCone {a : LabelledSemiInert σ} (ha : SemiInertOver.lev a.base = 0)
    {g : a ⟶ b} (hg : IsInertHom g) :
    ∃ τ : (Functor.const _).obj a ⟶ starCone hb,
      (∀ X, IsInertHom (τ.app (.left X))) ∧ τ.app (.right 0) = g := by
  have hnone : ∀ i, fromZero b i = none := fun i ↦ by
    by_contra h
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 h
    have e : σ.map (homOfLE (Fin.zero_le (SemiInertOver.lev b.base))) =
        σ.map (eqToHom ha.symm) ≫ σ.map g.toHom.hom.left :=
      (congrArg σ.map (Subsingleton.elim _ _)).trans (σ.map_comp _ _)
    have h₁ : fromZero b i = ((σ.map (eqToHom ha.symm) ≫ a.base.obj.hom) i).bind
        g.toHom.hom.right := by
      refine (congrFun (congrArg (· ≫ b.base.obj.hom) e) i).trans ?_
      refine (congrFun ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) g.toHom.hom.w)) i).trans ?_
      exact (Option.bind_assoc _ _ _).symm
    rw [ht] at h₁
    obtain ⟨z, hz, hzt⟩ := Option.bind_eq_some_iff.1 h₁.symm
    obtain ⟨j, -, hj⟩ := Option.bind_eq_some_iff.1 hz
    have h₀ : a.label z = 0 := (a.label_eq_of_mem_image j z hj).trans ha
    rw [hg.2 z t hzt, label_eq_one (lev_eq_one hb)] at h₀
    exact one_ne_zero h₀
  let u : ∀ k, a ⟶ (star b k).obj := fun k ↦
    { toHom := ObjectProperty.homMk
        { left := homOfLE ha.le
          right := fun z ↦ (g.toHom.hom.right z).map fun t ↦ starEquiv b k (Sum.inl t)
          w := by
            funext i
            refine Eq.trans ?_ (Eq.symm (b := none) ?_)
            · change ((σ.map (homOfLE ha.le)) i).bind (starHom b k) = none
              rw [Option.bind_eq_none_iff]
              intro j _
              rw [starHom, starEnd, dif_neg (not_not.2 (hnone j))]
              rfl
            · change (a.base.obj.hom i).bind _ = none
              rw [Option.bind_eq_none_iff]
              intro z hz
              refine Option.map_eq_none_iff.2 ?_
              by_contra h
              obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 h
              have h₀ : a.label z = 0 := (a.label_eq_of_mem_image i z hz).trans ha
              rw [hg.2 z t ht, label_eq_one (lev_eq_one hb)] at h₀
              exact one_ne_zero h₀ }
      label_le := fun z p h ↦ by
        obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 h
        change _ ≤ starLabel ((starEquiv b k).symm _)
        rw [Equiv.symm_apply_apply]
        exact Fin.le_last _ }
  obtain ⟨τ, hl, hr⟩ := exists_coneHom (A := (Functor.const _).obj a) (B := starCone hb)
    (fun X ↦ u (deltaLength.obj X).unop.len) (fun {X Y} f ↦ by
      let φ := (deltaLength.map f).unop.toOrderHom
      change 𝟙 a ≫ u _ = u _ ≫ (starArrow b φ).hom
      refine Eq.trans (Category.id_comp _) (hom_ext_right fun z ↦ ?_)
      change (g.toHom.hom.right z).map _ = ((g.toHom.hom.right z).map _).bind _
      cases g.toHom.hom.right z with
      | none => rfl
      | some t =>
        exact congrArg (fun r ↦ some (starEquiv b (deltaLength.obj Y).unop.len
          (starMap (deltaLength.map f).unop.toOrderHom r)))
            (Equiv.symm_apply_apply _ (Sum.inl t)).symm)
    g (fun X ↦ by
      refine Eq.trans (Category.id_comp g) (Eq.trans ?_
        (congrArg (u _ ≫ ·) (starCone_map_edge hb X)).symm)
      refine hom_ext_right fun z ↦ ?_
      change g.toHom.hom.right z = ((g.toHom.hom.right z).map _).bind _
      cases g.toHom.hom.right z with
      | none => rfl
      | some t =>
        exact congrArg (fun r ↦ some (starBase r))
          (Equiv.symm_apply_apply (starEquiv b _) (Sum.inl t)).symm)
  refine ⟨τ, fun X ↦ hl X ▸ ⟨fun p ↦ ?_, fun z p h ↦ ?_, Or.inl ha⟩, hr⟩
  · obtain ⟨q, rfl⟩ := (starEquiv b (deltaLength.obj X).unop.len).surjective p
    rcases q with t | ⟨a', i⟩
    · obtain ⟨z, hz, huniq⟩ := hg.1 t
      refine ⟨z, ?_, fun z' hz' ↦ ?_⟩
      · change (g.toHom.hom.right z).map _ = _
        rw [hz]
        rfl
      · obtain ⟨t', ht', e⟩ := Option.map_eq_some_iff.1 hz'
        exact huniq z' (ht'.trans (congrArg some (Sum.inl.inj ((starEquiv b _).injective e))))
    · exact absurd (hnone a'.1) a'.2
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
    change _ = starLabel ((starEquiv b _).symm _)
    rw [Equiv.symm_apply_apply]
    exact (hg.2 z t ht).trans (label_eq_one (lev_eq_one hb) t)

end LabelledSemiInert

end InfinityCat
