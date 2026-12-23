import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.UniversalMapFactor

/-!
# Points of the target of a universal map

If `η : T ⟶ W` is universal among maps to left fibrations with a property and a set of points of
`W`, closed under paths in the fibres, contains the image of `η` and spans a left fibration with
the property, then it contains every point.  For stackifications: a property of points that is
local and holds for the points of a prestack holds for all points of its stackification.

## Main result

* `SSet.IsUniversalMapTo.mem`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat

noncomputable section

namespace SSet

variable {B : SSet.{u}} [Quasicategory B]

/-- A set of points of the target of a universal map that contains the image and spans a left
fibration with the property is everything. -/
theorem IsUniversalMapTo.mem {Pr : ObjectProperty (Over B)} {T W : Over B} {η : T ⟶ W}
    (hη : IsUniversalMapTo Pr η) (S : Set (W.left _⦋0⦌))
    (hclosed : ∀ (z : B _⦋0⦌) (l : Δ[1] ⟶ W.left), l ≫ W.hom = SSet.const z →
      (l.app _ (stdSimplex.obj₀Equiv.symm 0) ∈ S ↔ l.app _ (stdSimplex.obj₀Equiv.symm 1) ∈ S))
    (hfib : leftFibrations ((fullSubcomplex W.left S).ι ≫ W.hom))
    (hPr : Pr (Over.mk ((fullSubcomplex W.left S).ι ≫ W.hom)))
    (hT : ∀ t : T.left _⦋0⦌, η.left.app _ t ∈ S) (x : W.left _⦋0⦌) : x ∈ S := by
  let W₀ : Over B := Over.mk ((fullSubcomplex W.left S).ι ≫ W.hom)
  let f : T ⟶ W₀ := Over.homMk (Subcomplex.lift η.left (by
      rintro m _ ⟨y, rfl⟩ v
      rw [← NatTrans.naturality_apply]
      exact hT _))
    (Over.w η)
  let incl : W₀ ⟶ W := Over.homMk (fullSubcomplex W.left S).ι rfl
  have hfη : f ≫ incl = η := rfl
  obtain ⟨F, -, h, h₀, h₁, hh, -⟩ :=
    (hη.2.2 W₀ hfib hPr).exists_comp_areNaturallyEquivalentOver hfib f
  have hl : IsEquivalence (mapOver.precomp η.left (Over.w η) W.hom) :=
    (isLocalAlong_iff_isEquivalence_precomp η W).1 (hη.2.2 W hη.1 hη.2.1)
  obtain ⟨-, -, G, ⟨K, hK₀, hK₁, -⟩, -⟩ := hl
  -- paths of maps over the base give paths in the fibre over the image of `x`
  let at' : (mapOver W.hom W.hom : SSet.{u}) ⟶ W.left :=
    lift (SSet.const x) (𝟙 _) ≫ mapOver.ev W.hom W.hom
  have hat : ∀ l : Δ[1] ⟶ mapOver W.hom W.hom,
      (l ≫ at') ≫ W.hom = SSet.const (W.hom.app _ x) := fun l => by
    simp only [at', Category.assoc, mapOver.ev_comp, lift_fst_assoc, SSet.const_comp,
      SSet.comp_const]
  have step : ∀ l : Δ[1] ⟶ mapOver W.hom W.hom,
      at'.app _ (l.app _ (stdSimplex.obj₀Equiv.symm 0)) ∈ S ↔
        at'.app _ (l.app _ (stdSimplex.obj₀Equiv.symm 1)) ∈ S := fun l =>
    hclosed _ (l ≫ at') (hat l)
  -- the identity and the retraction, as points of the maps over the base
  let pid : (Δ[0] : SSet.{u}) ⟶ mapOver W.hom W.hom := mapOver.curry _ _ (fst _ _) rfl
  let pF : (Δ[0] : SSet.{u}) ⟶ mapOver W.hom W.hom :=
    mapOver.curry _ _ (fst _ _ ≫ (F ≫ incl).left) (by rw [Category.assoc, Over.w (F ≫ incl)])
  let p := mapOver.precomp η.left (Over.w η) W.hom
  have hev : ∀ v : (Δ[0] : SSet.{u}) ⟶ mapOver W.hom W.hom,
      v ≫ at' = lift (SSet.const x) (𝟙 _) ≫ (W.left ◁ v) ≫ mapOver.ev W.hom W.hom := fun v => by
    simp only [at', ← Category.assoc]
    exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  have hid : pid ≫ at' = SSet.const x := by
    rw [hev, mapOver.whiskerLeft_curry_ev, lift_fst]
  have hF : pF ≫ at' = SSet.const ((F ≫ incl).left.app _ x) := by
    rw [hev, mapOver.whiskerLeft_curry_ev, lift_fst_assoc, SSet.const_comp]
  let path : Δ[1] ⟶ mapOver T.hom W.hom :=
    mapOver.curry _ _ (h ≫ incl.left) (by
      refine (Category.assoc _ _ _).trans ((congrArg (h ≫ ·) (Over.w incl)).trans ?_)
      refine hh.trans ?_
      exact congrArg (fst _ _ ≫ ·) (Over.w (η ≫ F)))
  let pt : ∀ Z : SSet.{u}, Z ⟶ Δ[0] := fun Z => stdSimplex.isTerminalObj₀.from Z
  let e₀ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let e₁ : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  have hends : ∀ (e : Fin 2), T.left ◁ (SSet.const (stdSimplex.obj₀Equiv.symm e) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) = fst _ _ ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm e)) :=
    fun e => CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have hpath₀ : e₀ ≫ path = pF ≫ p := by
    refine mapOver.hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, whiskerRight_fst_assoc, hends,
      Category.assoc]
    refine congrArg (fst _ _ ≫ ·) ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ incl.left) h₀)
  have hpath₁ : e₁ ≫ path = pid ≫ p := by
    refine mapOver.hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, whiskerRight_fst, hends,
      Category.assoc]
    refine congrArg (fst _ _ ≫ ·) ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ incl.left) h₁).trans rfl)
  let track : ((Δ[0] : SSet.{u}) ⟶ mapOver W.hom W.hom) → (Δ[1] ⟶ mapOver W.hom W.hom) :=
    fun v => lift (pt Δ[1] ≫ v) (𝟙 _) ≫ K
  have htrack₀ : ∀ v, e₀ ≫ track v = v := fun v => by
    have : e₀ ≫ lift (pt Δ[1] ≫ v) (𝟙 _) = v ≫ ι₀ :=
      CartesianMonoidalCategory.hom_ext _ _
        (by simp [reassoc_of% (show e₀ ≫ pt Δ[1] = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _)])
        (by simp [e₀])
    rw [reassoc_of% this, hK₀, Category.comp_id]
  have htrack₁ : ∀ v, e₁ ≫ track v = v ≫ p ≫ G := fun v => by
    have : e₁ ≫ lift (pt Δ[1] ≫ v) (𝟙 _) = v ≫ ι₁ :=
      CartesianMonoidalCategory.hom_ext _ _
        (by simp [reassoc_of% (show e₁ ≫ pt Δ[1] = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _)])
        (by simp [e₁])
    rw [reassoc_of% this, hK₁]
  -- evaluation of the ends
  have value : ∀ (l : Δ[1] ⟶ mapOver W.hom W.hom) (e : Fin 2),
      (SSet.const (at'.app _ (l.app _ (stdSimplex.obj₀Equiv.symm e))) :
          (Δ[0] : SSet.{u}) ⟶ W.left) =
        (SSet.const (stdSimplex.obj₀Equiv.symm e) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ l ≫ at' :=
    fun l e => (SSet.const_comp _ (l ≫ at')).symm
  have val : ∀ {a b : W.left _⦋0⦌},
      (SSet.const a : (Δ[0] : SSet.{u}) ⟶ W.left) = SSet.const b → a = b := fun e => by
    simpa [yonedaEquiv_const] using congrArg yonedaEquiv e
  have m₀ : (F ≫ incl).left.app _ x ∈ S := by
    have := (F.left.app _ x).2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at this
    exact this
  have q₀ : at'.app _ ((track pF).app _ (stdSimplex.obj₀Equiv.symm 0)) ∈ S := by
    rw [val (show _ = SSet.const ((F ≫ incl).left.app _ x) from
      (value _ 0).trans (by rw [← Category.assoc, htrack₀, hF]))]
    exact m₀
  have q₁ := (step _).1 q₀
  have q₂ : at'.app _ ((path ≫ G).app _ (stdSimplex.obj₀Equiv.symm 0)) ∈ S := by
    refine Eq.mp (congrArg (· ∈ S) (val ?_)) q₁
    rw [value, value, ← Category.assoc e₁, htrack₁, ← Category.assoc e₀ (path ≫ G),
      ← Category.assoc e₀, hpath₀]
    simp only [Category.assoc]
  have q₃ := (step _).1 q₂
  have q₄ : at'.app _ ((track pid).app _ (stdSimplex.obj₀Equiv.symm 1)) ∈ S := by
    refine Eq.mp (congrArg (· ∈ S) (val ?_)) q₃
    rw [value, value, ← Category.assoc e₁ (path ≫ G), ← Category.assoc e₁, hpath₁,
      ← Category.assoc e₁, htrack₁]
    simp only [Category.assoc]
  have q₅ := (step _).2 q₄
  exact (val ((value _ 0).trans (by rw [← Category.assoc, htrack₀, hid]))) ▸ q₅

end SSet
