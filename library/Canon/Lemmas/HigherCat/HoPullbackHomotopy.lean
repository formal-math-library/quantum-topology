import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.HoPullbackSegal
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Maps of cospans that commute up to homotopy

A map of cospans of Kan complexes whose second square commutes up to a given homotopy acts on the
components of the homotopy fibre products. A map of homotopy fibre products that moves the paths
along a homotopy of weak equivalences is a weak equivalence.

## Main definitions

* `HigherCat.HoCospanMap f g f' g'`: a map of cospans whose second square commutes up to homotopy.
* `HigherCat.HoCospanMap.components`: its effect on components.

## Main statements

* `HigherCat.HoCospanMap.bijective_components`: it is bijective for weak equivalences.
* `HigherCat.HoCospanMap.components_map`: it is natural.
* `HigherCat.isWeakEquivalence_of_hoPullback_homotopy`: moving paths along a homotopy.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open SSet (ι₀ ι₁)

noncomputable section

namespace HigherCat

variable {X Y Z X' Y' Z' : SSet.{u}}

/-- A map of cospans whose second square commutes up to a homotopy. -/
structure HoCospanMap (f : X ⟶ Z) (g : Y ⟶ Z) (f' : X' ⟶ Z') (g' : Y' ⟶ Z') where
  /-- The map on the first object. -/
  left : X ⟶ X'
  /-- The map on the second object. -/
  right : Y ⟶ Y'
  /-- The map on the base. -/
  base : Z ⟶ Z'
  /-- The homotopy. -/
  path : Y ⟶ pathSpace Z'
  left_comm : f ≫ base = left ≫ f'
  path_zero : path ≫ pathSpace.ev Z' 0 = g ≫ base
  path_one : path ≫ pathSpace.ev Z' 1 = right ≫ g'

namespace HoCospanMap

variable {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} (φ : HoCospanMap f g f' g')

/-- The homotopy fibre product over the space of paths. -/
abbrev roof : SSet.{u} :=
  hoPullback ((f ≫ φ.base) ≫ pathSpace.const Z') φ.path

/-- Change of the base. -/
def toBase : hoPullback f g ⟶ hoPullback (f ≫ φ.base) (g ≫ φ.base) :=
  hoPullback.map (𝟙 X) (𝟙 Y) φ.base (Category.id_comp _).symm (Category.id_comp _).symm

/-- The start of the paths. -/
def start : φ.roof ⟶ hoPullback (f ≫ φ.base) (g ≫ φ.base) :=
  hoPullback.map (𝟙 X) (𝟙 Y) (pathSpace.ev Z' 0)
    (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id, Category.id_comp])
    (φ.path_zero.trans (Category.id_comp _).symm)

/-- The end of the paths. -/
def finish : φ.roof ⟶ hoPullback f' g' :=
  hoPullback.map φ.left φ.right (pathSpace.ev Z' 1)
    (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id, φ.left_comm]) φ.path_one

variable [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z']

theorem isWeakEquivalence_start : IsWeakEquivalence φ.start :=
  have := kanComplex_pathSpace Z'
  isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id X)
    (isWeakEquivalence_id Y) (isWeakEquivalence_pathSpace_ev Z' 0) _ _

/-- The components of the homotopy fibre product over the space of paths. -/
def startEquiv : SSet.π₀ φ.roof ≃ SSet.π₀ (hoPullback (f ≫ φ.base) (g ≫ φ.base)) :=
  Equiv.ofBijective _ φ.isWeakEquivalence_start.bijective_mapπ₀

/-- The effect on components. -/
def components (c : SSet.π₀ (hoPullback f g)) : SSet.π₀ (hoPullback f' g') :=
  SSet.mapπ₀ φ.finish (φ.startEquiv.symm (SSet.mapπ₀ φ.toBase c))

theorem mapπ₀_startEquiv_symm {A : SSet.{u}} (k : φ.roof ⟶ A) (k' : hoPullback f g ⟶ A)
    (k'' : hoPullback (f ≫ φ.base) (g ≫ φ.base) ⟶ A) (h : φ.start ≫ k'' = k)
    (h' : φ.toBase ≫ k'' = k') (c : SSet.π₀ (hoPullback f g)) :
    SSet.mapπ₀ k (φ.startEquiv.symm (SSet.mapπ₀ φ.toBase c)) = SSet.mapπ₀ k' c := by
  subst h h'
  refine (SSet.mapπ₀_comp_apply _ _ _).trans ((congrArg (SSet.mapπ₀ k'')
    (φ.startEquiv.apply_symm_apply _)).trans (SSet.mapπ₀_comp_apply _ _ _).symm)

/-- The effect on the first part. -/
theorem mapπ₀_fst_components (c : SSet.π₀ (hoPullback f g)) :
    SSet.mapπ₀ (hoPullback.fst f' g') (φ.components c) =
      SSet.mapπ₀ (hoPullback.fst f g ≫ φ.left) c :=
  (SSet.mapπ₀_comp_apply _ _ _).symm.trans (φ.mapπ₀_startEquiv_symm _ _
    (hoPullback.fst _ _ ≫ φ.left) (by simp [start, finish]) (by simp [toBase]) c)

/-- The effect on the second part. -/
theorem mapπ₀_snd_components (c : SSet.π₀ (hoPullback f g)) :
    SSet.mapπ₀ (hoPullback.snd f' g') (φ.components c) =
      SSet.mapπ₀ (hoPullback.snd f g ≫ φ.right) c :=
  (SSet.mapπ₀_comp_apply _ _ _).symm.trans (φ.mapπ₀_startEquiv_symm _ _
    (hoPullback.snd _ _ ≫ φ.right) (by simp [start, finish]) (by simp [toBase]) c)

/-- **Weak equivalences induce a bijection of components.** -/
theorem bijective_components [SSet.KanComplex Z] [SSet.KanComplex X'] [SSet.KanComplex Y']
    (hl : IsWeakEquivalence φ.left) (hr : IsWeakEquivalence φ.right)
    (hb : IsWeakEquivalence φ.base) : Function.Bijective φ.components := by
  have := kanComplex_pathSpace Z'
  have h₁ : IsWeakEquivalence φ.toBase := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_id X) (isWeakEquivalence_id Y) hb _ _
  have h₂ : IsWeakEquivalence φ.finish :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hl hr
      (isWeakEquivalence_pathSpace_ev Z' 1) _ _
  exact h₂.bijective_mapπ₀.comp (φ.startEquiv.symm.bijective.comp h₁.bijective_mapπ₀)

/-- **The effect on components is natural.** -/
theorem components_map {U V W U' V' W' : SSet.{u}} [SSet.KanComplex U] [SSet.KanComplex V]
    [SSet.KanComplex W'] {k : U ⟶ W} {l : V ⟶ W} {k' : U' ⟶ W'} {l' : V' ⟶ W'}
    (ψ : HoCospanMap k l k' l') {a : X ⟶ U} {b : Y ⟶ V} {c : Z ⟶ W} (hf : f ≫ c = a ≫ k)
    (hg : g ≫ c = b ≫ l) {a' : X' ⟶ U'} {b' : Y' ⟶ V'} {c' : Z' ⟶ W'} (hf' : f' ≫ c' = a' ≫ k')
    (hg' : g' ≫ c' = b' ≫ l') (hl : φ.left ≫ a' = a ≫ ψ.left) (hr : φ.right ≫ b' = b ≫ ψ.right)
    (hb : φ.base ≫ c' = c ≫ ψ.base) (hp : φ.path ≫ (ihom Δ[1]).map c' = b ≫ ψ.path)
    (x : SSet.π₀ (hoPullback f g)) :
    SSet.mapπ₀ (hoPullback.map a' b' c' hf' hg') (φ.components x) =
      ψ.components (SSet.mapπ₀ (hoPullback.map a b c hf hg) x) := by
  have e : (f ≫ φ.base) ≫ c' = a ≫ k ≫ ψ.base := by
    rw [Category.assoc, hb, ← Category.assoc, hf, Category.assoc]
  have e' : (g ≫ φ.base) ≫ c' = b ≫ l ≫ ψ.base := by
    rw [Category.assoc, hb, ← Category.assoc, hg, Category.assoc]
  let r : φ.roof ⟶ ψ.roof := hoPullback.map a b ((ihom Δ[1]).map c')
    (by rw [Category.assoc, pathSpace.const_map, ← Category.assoc, e, Category.assoc]) hp
  let s : hoPullback (f ≫ φ.base) (g ≫ φ.base) ⟶ hoPullback (k ≫ ψ.base) (l ≫ ψ.base) :=
    hoPullback.map a b c' e e'
  have h₁ : r ≫ ψ.start = φ.start ≫ s :=
    hoPullback.hom_ext (by simp [r, s, start]) (by simp [r, s, start])
      (by simp [r, s, start, ← Functor.map_comp, pathSpace.map_ev])
  have h₂ : r ≫ ψ.finish = φ.finish ≫ hoPullback.map a' b' c' hf' hg' :=
    hoPullback.hom_ext (by simp [r, finish, hl]) (by simp [r, finish, hr])
      (by simp [r, finish, ← Functor.map_comp, pathSpace.map_ev])
  have h₃ : φ.toBase ≫ s = hoPullback.map a b c hf hg ≫ ψ.toBase :=
    hoPullback.hom_ext (by simp [s, toBase]) (by simp [s, toBase])
      (by simp [s, toBase, ← Functor.map_comp, hb])
  let y := φ.startEquiv.symm (SSet.mapπ₀ φ.toBase x)
  have hy : SSet.mapπ₀ r y = ψ.startEquiv.symm (SSet.mapπ₀ ψ.toBase
      (SSet.mapπ₀ (hoPullback.map a b c hf hg) x)) := by
    refine (Equiv.eq_symm_apply _).2 ?_
    refine (SSet.mapπ₀_comp_apply r ψ.start y).symm.trans ((congrArg (fun q => SSet.mapπ₀ q y)
      h₁).trans ((SSet.mapπ₀_comp_apply φ.start s y).trans ?_))
    refine (congrArg (SSet.mapπ₀ s) (φ.startEquiv.apply_symm_apply _)).trans ?_
    exact (SSet.mapπ₀_comp_apply _ _ x).symm.trans ((congrArg (fun q => SSet.mapπ₀ q x) h₃).trans
      (SSet.mapπ₀_comp_apply _ _ x))
  refine (SSet.mapπ₀_comp_apply _ _ y).symm.trans ((congrArg (fun q => SSet.mapπ₀ q y)
    h₂.symm).trans ((SSet.mapπ₀_comp_apply _ _ y).trans (congrArg (SSet.mapπ₀ ψ.finish) hy)))

end HoCospanMap

variable {W V V' X U : SSet.{u}} [SSet.KanComplex W] [SSet.KanComplex V] [SSet.KanComplex V']
  [SSet.KanComplex X] [SSet.KanComplex U]

/-- **A map of homotopy fibre products along a homotopy is a weak equivalence.** -/
theorem isWeakEquivalence_of_hoPullback_homotopy {z : W ⟶ V} {c : V ⟶ V'} {f : X ⟶ V'} {g : U ⟶ V'}
    {a : W ⟶ X} {b : W ⟶ U} (hc : IsWeakEquivalence c) (ha : IsWeakEquivalence a)
    (hb : IsWeakEquivalence b) {H : W ⊗ Δ[1] ⟶ V'} (h₀ : ι₀ ≫ H = z ≫ c) (h₁ : ι₁ ≫ H = a ≫ f)
    (h₁' : ι₁ ≫ H = b ≫ g) {L : hoPullback z z ⊗ Δ[1] ⟶ pathSpace V'}
    (hL₀ : L ≫ pathSpace.ev V' 0 = hoPullback.fst z z ▷ Δ[1] ≫ H)
    (hL₁ : L ≫ pathSpace.ev V' 1 = hoPullback.snd z z ▷ Δ[1] ≫ H)
    (hι₀ : ι₀ ≫ L = hoPullback.path z z ≫ (ihom Δ[1]).map c)
    (φ : hoPullback z z ⟶ hoPullback f g) (hι₁ : ι₁ ≫ L = φ ≫ hoPullback.path f g)
    (hφ₁ : φ ≫ hoPullback.fst f g = hoPullback.fst z z ≫ a)
    (hφ₂ : φ ≫ hoPullback.snd f g = hoPullback.snd z z ≫ b) : IsWeakEquivalence φ := by
  -- the ends of a homotopy, seen as a family of paths
  have ev₀ {K Z : SSet.{u}} (G : K ⊗ Δ[1] ⟶ Z) :
      curry ((β_ _ _).hom ≫ G) ≫ pathSpace.ev Z 0 = ι₀ ≫ G := by
    rw [pathSpace.comp_ev, uncurry_curry, ← Category.assoc]
    exact congrArg (· ≫ G) (CartesianMonoidalCategory.hom_ext _ _ rfl rfl)
  have ev₁ {K Z : SSet.{u}} (G : K ⊗ Δ[1] ⟶ Z) :
      curry ((β_ _ _).hom ≫ G) ≫ pathSpace.ev Z 1 = ι₁ ≫ G := by
    rw [pathSpace.comp_ev, uncurry_curry, ← Category.assoc]
    exact congrArg (· ≫ G) (CartesianMonoidalCategory.hom_ext _ _ rfl rfl)
  let k : W ⟶ pathSpace V' := curry ((β_ _ _).hom ≫ H)
  let M : hoPullback z z ⟶ pathSpace (pathSpace V') := curry ((β_ _ _).hom ≫ L)
  have hM {i : Fin 2} {r : hoPullback z z ⟶ W} (h : L ≫ pathSpace.ev V' i = r ▷ Δ[1] ≫ H) :
      (M ≫ pathSpace.flip V') ≫ pathSpace.ev (pathSpace V') i = r ≫ k := by
    rw [Category.assoc, pathSpace.flip_ev, ← curry_natural_right, Category.assoc, h,
      ← BraidedCategory.braiding_naturality_right_assoc, curry_natural_left]
  have := kanComplex_pathSpace V'
  have := kanComplex_hoPullback z z
  -- the paths that the homotopy sweeps out
  let s : hoPullback z z ⟶ hoPullback k k := hoPullback.mk (hoPullback.fst z z)
    (hoPullback.snd z z) (M ≫ pathSpace.flip V') (hM hL₀).symm (hM hL₁).symm
  have hs : IsWeakEquivalence s := by
    refine (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (f := k) (g := k)
      (f' := z ≫ c) (g' := z ≫ c) (isWeakEquivalence_id W) (isWeakEquivalence_id W)
      (isWeakEquivalence_pathSpace_ev V' 0) (by rw [ev₀, h₀, Category.id_comp])
      (by rw [ev₀, h₀, Category.id_comp])).of_comp_right ?_
    have := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (f := z) (g := z)
      (f' := z ≫ c) (g' := z ≫ c) (isWeakEquivalence_id W) (isWeakEquivalence_id W) hc
      (Category.id_comp _).symm (Category.id_comp _).symm
    refine (congrArg IsWeakEquivalence (hoPullback.hom_ext ?_ ?_ ?_)).mp this
    · simp [s]
    · simp [s]
    · rw [hoPullback.map_path, Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc,
        Category.assoc, pathSpace.flip_map_ev, ev₀, hι₀]
  have := hs.comp (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (f := k) (g := k)
    (f' := f) (g' := g) ha hb (isWeakEquivalence_pathSpace_ev V' 1) ((ev₁ H).trans h₁)
    ((ev₁ H).trans h₁'))
  refine (congrArg IsWeakEquivalence (hoPullback.hom_ext ?_ ?_ ?_)).mp this
  · simp [s, hφ₁]
  · simp [s, hφ₂]
  · rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc, Category.assoc,
      pathSpace.flip_map_ev, ev₁, hι₁]

end HigherCat
