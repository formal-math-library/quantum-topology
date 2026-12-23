/-
The diagonal of a cartesian sharp map of simplicial spaces is sharp.
-/
import Canon.Lemmas.AdditionalLemmas.PBordSegal.SharpPullback
import Canon.Lemmas.HigherCat.HomotopyPullbackComparison
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.SimplexChains

/-!
# Diagonals of cartesian maps

A map `p : E ⟶ B` of simplicial spaces is cartesian if its naturality squares are homotopy fibre
products. Let it be sharp in each degree. Over an `n`-simplex of the diagonal of `B`, the part of
the diagonal of `E` is weakly equivalent to a part of `E` in degree `n`: both are values of chains
of simplices, which agree as `p` is cartesian. So the diagonal of `p` is sharp.

## Main results

* `FurtherProofs.SimplicialSpaces.isSharp_diag_map`: the diagonal is sharp.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
open CobordismProgram.Bisimplicial SatakeTheory.AnimatedEquivalence
open Published2.SharpMap (IsSharp fibreProduct isPullback_fibreProduct)
open CobordismSingularities.Pullback AdditionalLemmas.PBordSegal

namespace FurtherProofs.SimplicialSpaces

section Cartesian

variable {E B : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (p : E ⟶ B)

/-- The action of a structure map on fibre products. -/
def fibreMap {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a') {K : SSet.{u}} (f : K ⟶ B.obj a) :
    (fibreProduct (p.app a) f : SSet.{u}) ⟶ (fibreProduct (p.app a') (f ≫ B.map θ) : SSet.{u}) :=
  SSet.Subcomplex.lift ((fibreProduct _ _).ι ≫ E.map θ ▷ K) (by
    rintro l - ⟨⟨⟨e, t⟩, h⟩, rfl⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality θ) l) e).trans
      (congrArg ((B.map θ).app l) (show (p.app a).app l e = f.app l t from h)))

variable {p} (hs : ∀ a, IsSharp (p.app a)) (hp : ∀ {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a'),
  IsHomotopyPullback (E.map θ) (p.app a) (p.app a') (B.map θ))

include hs hp

/-- The structure maps of a cartesian sharp map are weak equivalences on fibre products. -/
theorem isWeakEquivalence_fibreMap {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a') {K : SSet.{u}}
    (f : K ⟶ B.obj a) : IsWeakEquivalence (fibreMap p θ f) := by
  have sq {a : SimplexCategoryᵒᵖ} (f : K ⟶ B.obj a) := (isHomotopyPullback_flip_iff _ _ _ _).1
    (isHomotopyPullback_of_isSharp (hs a) (isPullback_fibreProduct (p.app a) f).flip)
  have hid (Z : SSet.{u}) := isWeakEquivalence_id Z
  exact ((isHomotopyPullback_paste_iff (hp θ) (sq f).w).1 (sq f)).isWeakEquivalence_of_map
    (sq (f ≫ B.map θ)) (hid _) (hid _) (hid _) (Category.comp_id _) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

end Cartesian

section Diagonal

open Simplices

variable {E B : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {n : ℕ}

/-- The dimensions of the simplices. -/
abbrev dims (n : ℕ) : Simplices.{u} n ⥤ SimplexCategory := ULiftHom.down ⋙ Over.forget _

variable (E) in
/-- The faces of the values in degree `n`. -/
def faces (n : ℕ) :
    (Functor.const (Simplices.{u} n)ᵒᵖ).obj (E.obj (op ⦋n⦌)) ⟶ (dims n).op ⋙ E where
  app a := E.map a.unop.hom.op
  naturality a b f := by
    refine (Category.id_comp _).trans (Eq.trans ?_ (E.map_comp _ _))
    exact congrArg (fun g => E.map (Quiver.Hom.op g)) (Over.w f.unop.down).symm

variable (p : E ⟶ B) (x : Δ[n] ⟶ B.obj (op ⦋n⦌)) {σ : Δ[n] ⟶ diag.obj B}
  (hσ : ∀ l (y : (Δ[n] : SSet.{u}).obj l),
    (B.map (SSet.stdSimplex.objEquiv y).op).app l (x.app l y) = σ.app l y)

/-- The part over a simplex of the top degree maps to the diagonal part. -/
def toDiagonalPart : (fibreProduct (p.app (op ⦋n⦌)) x : SSet.{u}) ⟶
    (fibreProduct (diag.map p) σ : SSet.{u}) where
  app l := ↾fun z => ⟨((E.map (SSet.stdSimplex.objEquiv z.1.2).op).app l z.1.1, z.1.2), by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (p.naturality (SSet.stdSimplex.objEquiv z.1.2).op) l) z.1.1).trans ?_
    exact (congrArg ((B.map (SSet.stdSimplex.objEquiv z.1.2).op).app l) z.2).trans (hσ l z.1.2)⟩
  naturality l l' f := by
    ext z
    refine Subtype.ext (Prod.ext ?_ rfl)
    let g : op ⦋n⦌ ⟶ l := (SSet.stdSimplex.objEquiv z.1.2).op
    exact (NatTrans.naturality_apply (E.map (g ≫ f)) f z.1.1).trans (congrArg ((E.obj l').map f)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (E.map_comp g f) l) z.1.1))

/-- The pairs over the top degree. -/
def evalTop : bar ((Functor.const (Simplices.{u} n)ᵒᵖ).map (p.app (op ⦋n⦌)))
      ((Functor.const (Simplices.{u} n)ᵒᵖ).map x) ⟶
    (Functor.const _).obj (fibreProduct (p.app (op ⦋n⦌)) x : SSet.{u}) where
  app j := sigmaDesc fun c => SSet.Subcomplex.lift
    ((fibreProduct _ _).ι ≫ _ ◁ SSet.stdSimplex.map (c.obj 0).hom) (by
      rintro l - ⟨z, rfl⟩
      exact z.2)
  naturality j j' θ := by
    ext l ⟨c, z⟩
    refine Subtype.ext (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective ?_))
    exact (Category.assoc _ _ _).trans (congrArg (SSet.stdSimplex.objEquiv z.1.2 ≫ ·)
      (Over.w (firstMap θ c).down))

/-- The pairs over all degrees. -/
def evalDiagonal : bar (Functor.whiskerLeft (dims n).op p)
      ((Functor.const (Simplices.{u} n)ᵒᵖ).map x ≫ faces B n) ⟶
    (Functor.const _).obj (fibreProduct (diag.map p) σ : SSet.{u}) where
  app j := sigmaDesc fun c =>
    { app := fun l => ↾fun z =>
        ⟨((E.map (SSet.stdSimplex.objEquiv z.1.2 ≫ (dims n).map (total c)).op).app l z.1.1,
          (SSet.stdSimplex.map (c.obj 0).hom).app l z.1.2), by
          let t := (SSet.stdSimplex.map (c.obj 0).hom).app l z.1.2
          let g := (SSet.stdSimplex.objEquiv z.1.2 ≫ (dims n).map (total c)).op
          refine (ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality g) l) z.1.1).trans ?_
          refine (congrArg ((B.map g).app l) z.2).trans (Eq.trans ?_ (hσ l t))
          refine (ConcreteCategory.congr_hom (NatTrans.congr_app
            (B.map_comp (c.obj (Fin.last _)).hom.op g) l) (x.app l t)).symm.trans ?_
          refine congrArg (fun h => (B.map (Quiver.Hom.op h)).app l (x.app l t)) ?_
          exact (Category.assoc _ _ _).trans (congrArg (SSet.stdSimplex.objEquiv z.1.2 ≫ ·)
            (Over.w (total c).down))⟩
      naturality := fun l l' f => by
        ext z
        refine Subtype.ext (Prod.ext ?_ rfl)
        let g := (SSet.stdSimplex.objEquiv z.1.2 ≫ (dims n).map (total c)).op
        exact (NatTrans.naturality_apply (E.map (g ≫ f)) f z.1.1).trans (congrArg
          ((E.obj l').map f) (ConcreteCategory.congr_hom (NatTrans.congr_app (E.map_comp g f) l)
            z.1.1)) }
  naturality j j' θ := by
    ext l ⟨c, z⟩
    refine Subtype.ext (Prod.ext ?_ (SSet.stdSimplex.objEquiv.injective ?_))
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (E.map_comp
        ((dims n).map (lastMap θ c)).op (SSet.stdSimplex.objEquiv ((SSet.stdSimplex.map
          ((dims n).map (firstMap θ c))).app l z.1.2) ≫ (dims n).map (total (pullChain θ c))).op)
            l) z.1.1).symm.trans ?_
      refine congrArg (fun h => (E.map (Quiver.Hom.op h)).app l z.1.1) ?_
      have h : (dims n).map (total c) = ((dims n).map (firstMap θ c) ≫
          (dims n).map (total (pullChain θ c))) ≫ (dims n).map (lastMap θ c) := by
        rw [← (dims n).map_comp, ← (dims n).map_comp]
        refine congrArg (dims n).map ?_
        exact (c.map_comp (homOfLE _ ≫ homOfLE _) (homOfLE _)).trans
          (congrArg (· ≫ lastMap θ c) (c.map_comp (homOfLE _) (homOfLE _)))
      rw [h]
      rfl
    · exact (Category.assoc _ _ _).trans (congrArg (SSet.stdSimplex.objEquiv z.1.2 ≫ ·)
        (Over.w (firstMap θ c).down))

/-- The pairs over the top degree are the part over the simplex, up to weak equivalence. -/
theorem isWeakEquivalence_diag_evalTop : IsWeakEquivalence (diag.map (evalTop p x)) := by
  refine isWeakEquivalence_diag_of_fibres _ fun l y => ⟨SSet.stdSimplex.objEquiv y.1.2, y.1.1,
    y.2, fun j c z => ⟨?_, ?_⟩⟩
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨e, h⟩
    exact Subtype.ext (Prod.ext h (SSet.stdSimplex.objEquiv.injective e))

/-- The pairs over all degrees are the diagonal part, up to weak equivalence. -/
theorem isWeakEquivalence_diag_evalDiagonal :
    IsWeakEquivalence (diag.map (evalDiagonal p x hσ)) := by
  refine isWeakEquivalence_diag_of_fibres _ fun l y => ⟨SSet.stdSimplex.objEquiv y.1.2, y.1.1,
    y.2.trans (hσ l y.1.2).symm, fun j c z => ⟨?_, ?_⟩⟩
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨e, h⟩
    exact Subtype.ext (Prod.ext h (SSet.stdSimplex.objEquiv.injective e))

variable (hs : ∀ a, IsSharp (p.app a)) (hp : ∀ {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a'),
  IsHomotopyPullback (E.map θ) (p.app a) (p.app a') (B.map θ))

include hs hp

/-- The part over a simplex of the top degree is the diagonal part. -/
theorem isWeakEquivalence_toDiagonalPart : IsWeakEquivalence (toDiagonalPart p x hσ) := by
  have h : (Functor.const (Simplices.{u} n)ᵒᵖ).map (p.app (op ⦋n⦌)) ≫ faces B n =
      faces E n ≫ Functor.whiskerLeft (dims n).op p :=
    NatTrans.ext (funext fun a => (p.naturality a.unop.hom.op).symm)
  have key : diag.map (barChange h rfl) ≫ diag.map (evalDiagonal p x hσ) =
      diag.map (evalTop p x) ≫ toDiagonalPart p x hσ := by
    ext l ⟨c, z⟩
    refine Subtype.ext (Prod.ext ?_ rfl)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (E.map_comp (c.obj (Fin.last _)).hom.op
      (SSet.stdSimplex.objEquiv z.1.2 ≫ (dims n).map (total c)).op) l) z.1.1).symm.trans ?_
    refine congrArg (fun h => (E.map (Quiver.Hom.op h)).app l z.1.1) ?_
    exact (Category.assoc _ _ _).trans (congrArg (SSet.stdSimplex.objEquiv z.1.2 ≫ ·)
      (Over.w (total c).down))
  refine (isWeakEquivalence_diag_evalTop p x).of_comp_left ?_
  rw [← key]
  refine (isWeakEquivalence_diag_barChange h rfl fun a b => ?_).comp
    (isWeakEquivalence_diag_evalDiagonal p x hσ)
  exact isWeakEquivalence_fibreMap hs hp b.hom.op (SSet.stdSimplex.map a.hom ≫ x)

end Diagonal

/-- The fibre product along a map to the base. -/
def fibreProductMap {X B L L' : SSet.{u}} (q : X ⟶ B) (f : L ⟶ B) (v : L' ⟶ L) :
    (fibreProduct q (v ≫ f) : SSet.{u}) ⟶ (fibreProduct q f : SSet.{u}) :=
  SSet.Subcomplex.lift ((fibreProduct _ _).ι ≫ X ◁ v) (by
    rintro l - ⟨z, rfl⟩
    exact z.2)

/-- **The diagonal of a cartesian sharp map is sharp**: if a map of simplicial spaces is sharp in
each degree and its naturality squares are homotopy fibre products, its diagonal is sharp. -/
theorem isSharp_diag_map {E B : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {p : E ⟶ B}
    (hs : ∀ a, IsSharp (p.app a)) (hp : ∀ {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a'),
      IsHomotopyPullback (E.map θ) (p.app a) (p.app a') (B.map θ)) : IsSharp (diag.map p) := by
  refine isSharp_of_vertex fun n σ v F T t ρ k r sq sq' => ?_
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.map_surjective v
  let x : Δ[n] ⟶ B.obj (op ⦋n⦌) := SSet.yonedaEquiv.symm
    (show (B.obj (op ⦋n⦌)).obj (op ⦋n⦌) from SSet.yonedaEquiv (X := diag.obj B) σ)
  have hσ (l : SimplexCategoryᵒᵖ) (y : (Δ[n] : SSet.{u}).obj l) :
      (B.map (SSet.stdSimplex.objEquiv y).op).app l (x.app l y) = σ.app l y := by
    have hy : y = (Δ[n] : SSet.{u}).map (SSet.stdSimplex.objEquiv y).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 _)) :=
      SSet.stdSimplex.objEquiv.injective (Category.comp_id _).symm
    conv_rhs => rw [hy, NatTrans.naturality_apply σ]
    exact (NatTrans.naturality_apply (B.map (SSet.stdSimplex.objEquiv y).op)
      (SSet.stdSimplex.objEquiv y).op (SSet.yonedaEquiv σ))
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.stdSimplex.map θ
  have hσ₀ (l : SimplexCategoryᵒᵖ) (y : (Δ[0] : SSet.{u}).obj l) :
      (B.map (SSet.stdSimplex.objEquiv y).op).app l ((v ≫ x ≫ B.map θ.op).app l y) =
        (v ≫ σ).app l y := by
    refine Eq.trans ?_ (hσ l (v.app l y))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (B.map_comp θ.op (SSet.stdSimplex.objEquiv y).op) l) (x.app l (v.app l y))).symm
  have hv : IsWeakEquivalence v := Published2.SharpMap.isWeakEquivalence_vertex_of_fibration
    (q := 𝟙 (Δ[n] : SSet.{u})) (b := 𝟙 _) (v := v)
      (IsPullback.of_vert_isIso (fst := 𝟙 _) (snd := 𝟙 _) ⟨rfl⟩)
      (IsPullback.of_vert_isIso (snd := 𝟙 _) ⟨(Category.comp_id v).trans (Category.id_comp v).symm⟩)
  have h₁ : IsWeakEquivalence (fibreProductMap (p.app (op ⦋n⦌)) x v) :=
    isWeakEquivalence_of_isSharp (hs _) hv (isPullback_fibreProduct _ x)
      (IsPullback.of_right (isPullback_fibreProduct _ (v ≫ x)) rfl (isPullback_fibreProduct _ x))
  have key : IsWeakEquivalence (fibreProductMap (diag.map p) σ v) := by
    have h₂ := (isWeakEquivalence_fibreMap hs hp θ.op (v ≫ x)).comp
      (isWeakEquivalence_toDiagonalPart p (v ≫ x ≫ B.map θ.op) hσ₀ hs hp)
    have e : (fibreMap p θ.op (v ≫ x) ≫ toDiagonalPart p (v ≫ x ≫ B.map θ.op) hσ₀) ≫
        fibreProductMap (diag.map p) σ v =
          fibreProductMap (p.app (op ⦋n⦌)) x v ≫ toDiagonalPart p x hσ := by
      ext l z
      refine Subtype.ext (Prod.ext ?_ rfl)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (E.map_comp θ.op (SSet.stdSimplex.objEquiv z.1.2).op) l) z.1.1).symm
    exact h₂.of_comp_left (e ▸ h₁.comp (isWeakEquivalence_toDiagonalPart p x hσ hs hp))
  let e₀ := (isPullback_fibreProduct (diag.map p) σ).isoIsPullback _ _ sq
  let e₁ := (isPullback_fibreProduct (diag.map p) (v ≫ σ)).isoIsPullback _ _ (sq'.paste_horiz sq)
  have he : e₁.hom ≫ k = fibreProductMap (diag.map p) σ v ≫ e₀.hom := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, IsPullback.isoIsPullback_hom_fst,
        IsPullback.isoIsPullback_hom_fst]
      rfl
    · rw [Category.assoc, Category.assoc, IsPullback.isoIsPullback_hom_snd, sq'.w,
        IsPullback.isoIsPullback_hom_snd_assoc]
      rfl
  exact (isWeakEquivalence_of_isIso e₁.hom).of_comp_left
    (he ▸ key.comp (isWeakEquivalence_of_isIso e₀.hom))

end FurtherProofs.SimplicialSpaces
