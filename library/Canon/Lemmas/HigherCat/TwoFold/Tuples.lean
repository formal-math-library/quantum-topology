import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.HigherCat.HoCatSegalFunctor
import Canon.Lemmas.HigherCat.TwoFold.Rules

/-!
# Invertible values at tuples of cells

By the Segal condition of a symmetric monoidal complete 2-fold Segal space the path component of
a tuple of cells is given by those of its components.  So the image of a tuple with invertible
values in every component, under any map `⟨m⟩ → ⟨1⟩`, has an invertible value; for `m = 0`
these are the images of the cells of `A⟨0⟩`.  A product of two objects is invertible only if both
objects are.

## Main results

* `HigherCat.TwoFold.cls_eq_of_forall_segalMorphism`,
  `HigherCat.TwoFold.exists_cell_of_components`: tuples up to paths.
* `HigherCat.TwoFold.invObj_push`, `HigherCat.TwoFold.invHor_push`,
  `HigherCat.TwoFold.invVert_push`: images of tuples with invertible components.
* `HigherCat.TwoFold.invObj_segalMorphism_of_fold`: the factors of an invertible product.
-/

open CategoryTheory Simplicial Opposite TensorCat

universe u

namespace HigherCat.TwoFold

open NUpleSimplicialSpace

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)}

/-- Two maps of pointed sets applied in turn. -/
theorem Cell.push_push {m m' m'' a b : ℕ} (f : @Quiver.Hom SegalGamma _ m m')
    (g : @Quiver.Hom SegalGamma _ m' m'') (p : Cell A m a b) :
    (p.push f).push g = p.push (f ≫ g) := by
  show ((A.map f).app _ ≫ (A.map g).app _).app (op ⦋0⦌) p = _
  rw [← NatTrans.comp_app, ← A.map_comp]

/-- The maps of pointed sets commute with the maps of levels. -/
theorem Cell.push_reindex {m m' a a' b b' : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (g : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) (h : @Quiver.Hom SegalGamma _ m m')
    (p : Cell A m a b) : (p.reindex f g).push h = (p.push h).reindex f g :=
  congrArg (fun φ => φ.app (op ⦋0⦌) p) ((A.map h).naturality
    ((cellIndexFunctor 1 (1 + 1)).map
      ((f, g) : ((⦋a'⦌, ⦋b'⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋b⦌))).op)

/-- Equal path components stay equal under the maps of pointed sets. -/
theorem Cell.cls_push {m m' a b : ℕ} (f : @Quiver.Hom SegalGamma _ m m') {p q : Cell A m a b}
    (h : p.cls = q.cls) : (p.push f).cls = (q.push f).cls :=
  congrArg (SSet.mapπ₀ ((A.map f).app (op (index a b)))) h

/-- The object of the image of a cell is the image of its object. -/
theorem Cell.toObj_push {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ m m') (p : Cell A m 0 0) :
    (p.push f).toObj = objMap (A.map f) p.toObj :=
  (congrArg (fun φ => φ.app (op ⦋0⦌) p) ((A.map f).naturality (X := op (index 0 0))
    (Y := op (zeroIndex (1 + 1)))
    (Quiver.Hom.op fun i => SimplexCategory.const ⦋0⦌ (index 0 0 i) 0))).symm

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)}

/-- A tuple of cells is determined up to paths by its components. -/
theorem cls_eq_of_forall_segalMorphism (hC : IsSymmetricMonoidalComplete C) {m a b : ℕ}
    {p q : Cell C m a b} (h : ∀ β, (p.push (SegalGamma.segalMorphism m β)).cls =
      (q.push (SegalGamma.segalMorphism m β)).cls) : p.cls = q.cls :=
  (bijective_π₀_of_pi_lift _ (hC.1.2 m (op (index a b)))).1 (funext h)

/-- Every family of cells is, up to paths, the family of components of a tuple. -/
theorem exists_cell_of_components (hC : IsSymmetricMonoidalComplete C) {m a b : ℕ}
    (v : Fin m → Cell C 1 a b) :
    ∃ p : Cell C m a b, ∀ β, (p.push (SegalGamma.segalMorphism m β)).cls = (v β).cls := by
  obtain ⟨c, hc⟩ := (bijective_π₀_of_pi_lift _ (hC.1.2 m (op (index a b)))).2 fun β => (v β).cls
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨p, fun β => congrFun hc β⟩

/-- The invertible objects, read on cells of the level `(0, 0)`. -/
theorem isInvertibleObj_toObj_iff (hC : IsSymmetricMonoidalComplete C) (c : Cell C 1 0 0) :
    IsInvertibleObj C c.toObj ↔ ∃ (p : Cell C 2 0 0) (e : Cell C 0 0 0),
      (p.push (SegalGamma.segalMorphism 2 0)).cls = c.cls ∧
        (p.push foldMorphism).cls = (e.push unitMorphism).cls := by
  have iff := isEquivalentObj_iff_π₀_mk_eq (hC.2 (1 : ℕ))
  have back : ∀ {c c' : Cell C 1 0 0}, SSet.π₀.mk c.toObj = SSet.π₀.mk c'.toObj →
      c.cls = c'.cls := by
    intro c c' h
    have h' : (Cell.ofObj c.toObj).cls = (Cell.ofObj c'.toObj).cls :=
      congrArg (SSet.mapπ₀ ((C.obj (1 : ℕ)).map (toZero (index 0 0)).op)) h
    rwa [Cell.ofObj_toObj, Cell.ofObj_toObj] at h'
  have forth : ∀ {c c' : Cell C 1 0 0}, c.cls = c'.cls →
      SSet.π₀.mk c.toObj = SSet.π₀.mk c'.toObj :=
    fun h => congrArg (SSet.mapπ₀ ((C.obj (1 : ℕ)).map (X := op (index 0 0))
      (Y := op (zeroIndex (1 + 1)))
      (Quiver.Hom.op fun i => SimplexCategory.const ⦋0⦌ (index 0 0 i) 0))) h
  constructor
  · rintro ⟨y, p, e, hx, -, he⟩
    refine ⟨Cell.ofObj p, Cell.ofObj e, back ?_, back ?_⟩
    · rw [Cell.toObj_push, Cell.toObj_ofObj]
      exact (iff _ _).1 hx
    · rw [Cell.toObj_push, Cell.toObj_push, Cell.toObj_ofObj, Cell.toObj_ofObj]
      exact (iff _ _).1 he
  · rintro ⟨p, e, hx, he⟩
    refine ⟨_, p.toObj, e.toObj, (iff _ _).2 ?_, (iff _ _).2 rfl, (iff _ _).2 ?_⟩
    · rw [← Cell.toObj_push]
      exact forth hx
    · rw [← Cell.toObj_push, ← Cell.toObj_push]
      exact forth he

/-- The values on the first half of a morphism out of `⟨m + m⟩` given on the two halves. -/
theorem ofFun_addCases_castAdd {m k : ℕ} (a b : Fin m → Fin (k + 1)) (j : Fin m) :
    (SegalGamma.ofFun (m' := k) (Fin.addCases a b)).hom.toFun (Fin.castAdd m j).succ = a j :=
  show Fin.addCases (motive := fun _ => Fin (k + 1)) a b (Fin.castAdd m j) = a j from
    Fin.addCases_left j

/-- The values on the second half of a morphism out of `⟨m + m⟩` given on the two halves. -/
theorem ofFun_addCases_natAdd {m k : ℕ} (a b : Fin m → Fin (k + 1)) (j : Fin m) :
    (SegalGamma.ofFun (m' := k) (Fin.addCases a b)).hom.toFun (Fin.natAdd m j).succ = b j :=
  show Fin.addCases (motive := fun _ => Fin (k + 1)) a b (Fin.natAdd m j) = b j from
    Fin.addCases_right j

/-- A morphism out of `⟨m + m⟩` after one given on the two halves. -/
theorem ofFun_addCases_comp_eq {m k l : ℕ} (a b : Fin m → Fin (k + 1))
    (φ : @Quiver.Hom SegalGamma _ k l) (ψ : @Quiver.Hom SegalGamma _ (m + m) l)
    (hl : ∀ j, φ.hom.toFun (a j) = ψ.hom.toFun (Fin.castAdd m j).succ)
    (hr : ∀ j, φ.hom.toFun (b j) = ψ.hom.toFun (Fin.natAdd m j).succ) :
    SegalGamma.ofFun (m' := k) (Fin.addCases a b) ≫ φ = ψ := by
  refine SegalGamma.hom_ext (Fin.cases (φ.hom.map_point.trans ψ.hom.map_point.symm) fun j => ?_)
  induction j using Fin.addCases with
  | left j => exact (congrArg φ.hom.toFun (ofFun_addCases_castAdd a b j)).trans (hl j)
  | right j => exact (congrArg φ.hom.toFun (ofFun_addCases_natAdd a b j)).trans (hr j)

/-- The image of a tuple of invertible objects is invertible. -/
theorem isInvertibleObj_toObj_push (hC : IsSymmetricMonoidalComplete C) {m : ℕ}
    (f : @Quiver.Hom SegalGamma _ m (1 : ℕ)) (V : Cell C m 0 0)
    (h : ∀ β, IsInvertibleObj C (V.push (SegalGamma.segalMorphism m β)).toObj) :
    IsInvertibleObj C (V.push f).toObj := by
  choose p e hp he using fun β => (isInvertibleObj_toObj_iff hC _).1 (h β)
  obtain ⟨W, hW⟩ := exists_cell_of_components hC (m := m + m) (Fin.addCases
    (fun β => V.push (SegalGamma.segalMorphism m β))
    fun β => (p β).push (SegalGamma.segalMorphism 2 1))
  obtain ⟨e₀, -⟩ := exists_cell_of_components hC (m := 0) (a := 0) (b := 0) Fin.elim0
  let g : @Quiver.Hom SegalGamma _ (m + m) (2 : ℕ) := SegalGamma.ofFun (m' := 2) (Fin.addCases
    (fun β => if f.hom.toFun β.succ = (0 : Fin 2) then 0 else 1)
    fun β => if f.hom.toFun β.succ = (0 : Fin 2) then 0 else 2)
  let hh : @Quiver.Hom SegalGamma _ (m + m) m :=
    SegalGamma.ofFun (m' := m) (Fin.addCases Fin.succ Fin.succ)
  let l : @Quiver.Hom SegalGamma _ (m + m) m :=
    SegalGamma.ofFun (m' := m) (Fin.addCases Fin.succ fun _ => 0)
  let pr : Fin m → @Quiver.Hom SegalGamma _ (m + m) (2 : ℕ) := fun γ =>
    SegalGamma.ofFun (m' := 2) (Fin.addCases (fun β => if β = γ then 1 else 0)
      fun β => if β = γ then 2 else 0)
  have hl : (W.push l).cls = V.cls := by
    refine cls_eq_of_forall_segalMorphism hC fun γ => ?_
    have e₁ : l ≫ SegalGamma.segalMorphism m γ =
        SegalGamma.segalMorphism (m + m) (Fin.castAdd m γ) := by
      refine ofFun_addCases_comp_eq _ _ _ _ (fun j => ?_) fun j => ?_
      · simp [SegalGamma.segalMorphism]
      · rw [(SegalGamma.segalMorphism m γ).hom.map_point]
        exact (if_neg (by simp; omega)).symm
    rw [Cell.push_push, e₁]
    exact (hW (Fin.castAdd m γ)).trans (congrArg Cell.cls (Fin.addCases_left γ))
  have hpr : ∀ γ, (W.push (pr γ)).cls = (p γ).cls := fun γ => by
    refine cls_eq_of_forall_segalMorphism hC fun i => ?_
    rw [Cell.push_push]
    fin_cases i
    · have e₁ : pr γ ≫ SegalGamma.segalMorphism 2 0 =
          SegalGamma.segalMorphism (m + m) (Fin.castAdd m γ) := by
        refine ofFun_addCases_comp_eq _ _ _ _ (fun j => ?_) fun j => ?_ <;> by_cases hj : j = γ <;>
          simp [hj, SegalGamma.segalMorphism, -Fin.natAdd_eq_addNat] <;> omega
      exact (congrArg (fun φ => (W.push φ).cls) e₁).trans
        (((hW (Fin.castAdd m γ)).trans (congrArg Cell.cls (Fin.addCases_left γ))).trans
          (hp γ).symm)
    · have e₁ : pr γ ≫ SegalGamma.segalMorphism 2 1 =
          SegalGamma.segalMorphism (m + m) (Fin.natAdd m γ) := by
        refine ofFun_addCases_comp_eq _ _ _ _ (fun j => ?_) fun j => ?_ <;> by_cases hj : j = γ <;>
          simp [hj, SegalGamma.segalMorphism, -Fin.natAdd_eq_addNat] <;> omega
      exact (congrArg (fun φ => (W.push φ).cls) e₁).trans
        ((hW (Fin.natAdd m γ)).trans (congrArg Cell.cls (Fin.addCases_right γ)))
  have hh' : (W.push hh).cls = (e₀.push (SegalGamma.unitHom m)).cls := by
    refine cls_eq_of_forall_segalMorphism hC fun γ => ?_
    have e₁ : hh ≫ SegalGamma.segalMorphism m γ = pr γ ≫ foldMorphism := by
      refine ofFun_addCases_comp_eq _ _ _ _ (fun j => ?_) fun j => ?_ <;>
        rw [SegalGamma.comp_toFun]
      · rw [show (pr γ).hom.toFun (Fin.castAdd m j).succ = if j = γ then 1 else 0 from
          ofFun_addCases_castAdd _ _ j]
        by_cases hj : j = γ <;> simp [hj, SegalGamma.segalMorphism, foldMorphism, Fin.val_inj]
      · rw [show (pr γ).hom.toFun (Fin.natAdd m j).succ = if j = γ then 2 else 0 from
          ofFun_addCases_natAdd _ _ j]
        by_cases hj : j = γ <;> simp [hj, SegalGamma.segalMorphism, foldMorphism, Fin.val_inj]
    rw [Cell.push_push, Cell.push_push, e₁,
      SegalGamma.hom_zero_ext (SegalGamma.unitHom m ≫ SegalGamma.segalMorphism m γ) unitMorphism,
      ← Cell.push_push]
    exact ((Cell.cls_push _ (hpr γ)).trans (he γ)).trans
      (Cell.cls_push _ (cls_eq_of_forall_segalMorphism hC fun i => i.elim0))
  refine (isInvertibleObj_toObj_iff hC _).2 ⟨W.push g, e₀, ?_, ?_⟩
  · have e₁ : g ≫ SegalGamma.segalMorphism 2 0 = l ≫ f := by
      refine ofFun_addCases_comp_eq _ _ _ _ (fun j => ?_) fun j => ?_ <;>
        rw [SegalGamma.comp_toFun]
      · rw [show l.hom.toFun (Fin.castAdd m j).succ = j.succ from
          ofFun_addCases_castAdd _ _ j]
        rcases Fin.exists_fin_two.1 ⟨f.hom.toFun j.succ, rfl⟩ with hv | hv <;>
          simp [hv, SegalGamma.segalMorphism]
      · rw [show l.hom.toFun (Fin.natAdd m j).succ = 0 from
          ofFun_addCases_natAdd _ _ j]
        refine Eq.trans ?_ f.hom.map_point.symm
        split_ifs <;> rfl
    rw [Cell.push_push, e₁, ← Cell.push_push]
    exact Cell.cls_push _ hl
  · have e₁ : g ≫ foldMorphism = hh ≫ f := by
      refine ofFun_addCases_comp_eq _ _ _ _ (fun j => ?_) fun j => ?_ <;>
        rw [SegalGamma.comp_toFun]
      · rw [show hh.hom.toFun (Fin.castAdd m j).succ = j.succ from
          ofFun_addCases_castAdd _ _ j]
        rcases Fin.exists_fin_two.1 ⟨f.hom.toFun j.succ, rfl⟩ with hv | hv <;>
          simp [hv, foldMorphism]
      · rw [show hh.hom.toFun (Fin.natAdd m j).succ = j.succ from
          ofFun_addCases_natAdd _ _ j]
        rcases Fin.exists_fin_two.1 ⟨f.hom.toFun j.succ, rfl⟩ with hv | hv <;>
          simp [hv, foldMorphism]
    rw [Cell.push_push, e₁, ← Cell.push_push]
    exact (Cell.cls_push f hh').trans (by
      rw [Cell.push_push, SegalGamma.hom_zero_ext (SegalGamma.unitHom m ≫ f) unitMorphism])

/-- The factors of an invertible product of two objects are invertible. -/
theorem isInvertibleObj_toObj_segalMorphism (hC : IsSymmetricMonoidalComplete C)
    (V : Cell C 2 0 0) (h : IsInvertibleObj C (V.push foldMorphism).toObj) (i : Fin 2) :
    IsInvertibleObj C (V.push (SegalGamma.segalMorphism 2 i)).toObj := by
  obtain ⟨p, e, hp, he⟩ := (isInvertibleObj_toObj_iff hC _).1 h
  obtain ⟨T, hT⟩ := exists_cell_of_components hC ![V.push (SegalGamma.segalMorphism 2 0),
    V.push (SegalGamma.segalMorphism 2 1), p.push (SegalGamma.segalMorphism 2 1)]
  have hV : (T.push (SegalGamma.ofFun (m' := 2) ![1, 2, 0])).cls = V.cls := by
    refine cls_eq_of_forall_segalMorphism hC fun γ => ?_
    fin_cases γ
    · rw [Cell.push_push, show SegalGamma.ofFun (m' := 2) ![1, 2, 0] ≫
        SegalGamma.segalMorphism 2 (⟨0, by omega⟩ : Fin 2) = SegalGamma.segalMorphism 3 0 from
          SegalGamma.hom_ext (by decide)]
      exact hT 0
    · rw [Cell.push_push, show SegalGamma.ofFun (m' := 2) ![1, 2, 0] ≫
        SegalGamma.segalMorphism 2 (⟨1, by omega⟩ : Fin 2) = SegalGamma.segalMorphism 3 1 from
          SegalGamma.hom_ext (by decide)]
      exact hT 1
  have hp' : (T.push (SegalGamma.ofFun (m' := 2) ![1, 1, 2])).cls = p.cls := by
    refine cls_eq_of_forall_segalMorphism hC fun γ => ?_
    fin_cases γ
    · rw [Cell.push_push, show SegalGamma.ofFun (m' := 2) ![1, 1, 2] ≫
        SegalGamma.segalMorphism 2 (⟨0, by omega⟩ : Fin 2) =
          SegalGamma.ofFun (m' := 2) ![1, 2, 0] ≫ foldMorphism from
          SegalGamma.hom_ext (by decide), ← Cell.push_push]
      exact (Cell.cls_push _ hV).trans hp.symm
    · rw [Cell.push_push, show SegalGamma.ofFun (m' := 2) ![1, 1, 2] ≫
        SegalGamma.segalMorphism 2 (⟨1, by omega⟩ : Fin 2) = SegalGamma.segalMorphism 3 2 from
          SegalGamma.hom_ext (by decide)]
      exact hT 2
  fin_cases i
  · refine (isInvertibleObj_toObj_iff hC _).2
      ⟨T.push (SegalGamma.ofFun (m' := 2) ![1, 2, 2]), e, ?_, ?_⟩
    · rw [Cell.push_push, show SegalGamma.ofFun (m' := 2) ![1, 2, 2] ≫
        SegalGamma.segalMorphism 2 0 = SegalGamma.segalMorphism 3 0 from
          SegalGamma.hom_ext (by decide)]
      exact hT 0
    · rw [Cell.push_push, show SegalGamma.ofFun (m' := 2) ![1, 2, 2] ≫ foldMorphism =
        SegalGamma.ofFun (m' := 2) ![1, 1, 2] ≫ foldMorphism from SegalGamma.hom_ext (by decide),
        ← Cell.push_push]
      exact (Cell.cls_push _ hp').trans he
  · refine (isInvertibleObj_toObj_iff hC _).2
      ⟨T.push (SegalGamma.ofFun (m' := 2) ![2, 1, 2]), e, ?_, ?_⟩
    · rw [Cell.push_push, show SegalGamma.ofFun (m' := 2) ![2, 1, 2] ≫
        SegalGamma.segalMorphism 2 0 = SegalGamma.segalMorphism 3 1 from
          SegalGamma.hom_ext (by decide)]
      exact hT 1
    · rw [Cell.push_push, show SegalGamma.ofFun (m' := 2) ![2, 1, 2] ≫ foldMorphism =
        SegalGamma.ofFun (m' := 2) ![1, 1, 2] ≫ foldMorphism from SegalGamma.hom_ext (by decide),
        ← Cell.push_push]
      exact (Cell.cls_push _ hp').trans he

variable {Z : (symmMonoidalFun A C).Obj}

/-- The image of a tuple of objects with invertible values has an invertible value; for `m = 0`,
the image of an object of `A⟨0⟩`. -/
theorem invObj_push (hC : IsSymmetricMonoidalComplete C) {m : ℕ}
    (f : @Quiver.Hom SegalGamma _ m (1 : ℕ)) (q : Cell A m 0 0)
    (h : ∀ β, InvObj C Z (q.push (SegalGamma.segalMorphism m β)).toObj) :
    InvObj C Z (q.push f).toObj :=
  (invObj_toObj_iff_of_valueClass hC (valueClass_push C Z f q)).2
    (isInvertibleObj_toObj_push hC f _ fun β =>
      (invObj_toObj_iff_of_valueClass hC (valueClass_push C Z _ q)).1 (h β))

/-- The factors of a product of two objects with an invertible value have invertible values. -/
theorem invObj_segalMorphism_of_fold (hC : IsSymmetricMonoidalComplete C) (q : Cell A 2 0 0)
    (h : InvObj C Z (q.push foldMorphism).toObj) (i : Fin 2) :
    InvObj C Z (q.push (SegalGamma.segalMorphism 2 i)).toObj :=
  (invObj_toObj_iff_of_valueClass hC (valueClass_push C Z _ q)).2
    (isInvertibleObj_toObj_segalMorphism hC _
      ((invObj_toObj_iff_of_valueClass hC (valueClass_push C Z _ q)).1 h) i)

/-- The image of a tuple of 1-morphisms with invertible values has an invertible value. -/
theorem invHor_push (hC : IsSymmetricMonoidalComplete C) {m : ℕ}
    (f : @Quiver.Hom SegalGamma _ m (1 : ℕ)) (q : Cell A m 1 0)
    (h : ∀ β, InvHor C Z (q.push (SegalGamma.segalMorphism m β))) : InvHor C Z (q.push f) := by
  choose x hx _ using fun β => exists_valueClass_eq_degenerate_of_invHor hC (h β)
  obtain ⟨W, hW⟩ := exists_cell_of_components hC x
  have e : (valueAt C Z q).cls = (W.reindex (SimplexCategory.σ 0) (𝟙 _)).cls :=
    cls_eq_of_forall_segalMorphism hC fun β => by
      rw [Cell.push_reindex]
      exact (valueClass_push C Z _ q).symm.trans
        ((hx β).trans (Cell.cls_reindex _ _ (hW β)).symm)
  refine (invHor_iff_of_valueClass hC
    ((valueClass_push C Z f q).trans ((Cell.cls_push f e).trans
      (congrArg SSet.π₀.mk (Cell.push_reindex _ _ f W))))).2 ?_
  exact isInvertible_degenerate ((horLine 0).op ⋙ C.obj (1 : ℕ)) _

/-- The image of a tuple of 2-morphisms with invertible values has an invertible value. -/
theorem invVert_push (hC : IsSymmetricMonoidalComplete C) {m a : ℕ}
    (f : @Quiver.Hom SegalGamma _ m (1 : ℕ)) (q : Cell A m a 1)
    (h : ∀ β, InvVert C Z (q.push (SegalGamma.segalMorphism m β))) : InvVert C Z (q.push f) := by
  choose x hx _ using fun β => exists_valueClass_eq_degenerate_of_invVert hC (h β)
  obtain ⟨W, hW⟩ := exists_cell_of_components hC x
  have e : (valueAt C Z q).cls = (W.reindex (𝟙 _) (SimplexCategory.σ 0)).cls :=
    cls_eq_of_forall_segalMorphism hC fun β => by
      rw [Cell.push_reindex]
      exact (valueClass_push C Z _ q).symm.trans
        ((hx β).trans (Cell.cls_reindex _ _ (hW β)).symm)
  refine (invVert_iff_of_valueClass hC
    ((valueClass_push C Z f q).trans ((Cell.cls_push f e).trans
      (congrArg SSet.π₀.mk (Cell.push_reindex _ _ f W))))).2 ?_
  exact isInvertible_degenerate ((vertLine a).op ⋙ C.obj (1 : ℕ)) _

end HigherCat.TwoFold
