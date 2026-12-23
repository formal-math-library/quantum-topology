/-
Evaluation of the points of a homotopy fibre on a family of cells.
-/
import Canon.Lemmas.CobordismLow.Equivariant.PathAction
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Connected
import Canon.Lemmas.HigherCat.CoherentPairing
import Canon.HigherCat.MonoidalFunAction
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.HomotopyFiberProduct

/-!
# A homotopy fibre evaluated on a family of cells

Let `q : W ⟶ R` be a restriction, `e : W × S ⟶ E` evaluation on a family of cells and
`p : R × S ⟶ B` evaluation on their boundaries, so that `e` followed by `bd : E ⟶ B` is `p` after
`q`. A point of the homotopy fibre of `q` over `r` gives, for every `s`, a cell together with a
path from its boundary to `p (r, s)`. When moving a point by an element of a simplicial group
has the effect of exchanging one cell for another, the orbit of a point, evaluated at one cell,
is the point evaluated on the moved cells; a homotopy of these to a constant gives one of cells
whose boundary is the value of `r` on the homotopy.

* `FusionFieldTheory.RotationSphere.pair_precomp`, `precomp_pair`: the two evaluations commute
  with restriction when they are those of coherent transformations along pairings.
* `FusionFieldTheory.RotationSphere.pair_app_translate`: translating a coherent transformation
  moves the cells on which it is evaluated.
* `FusionFieldTheory.RotationSphere.pathPair`: paths times parameters, read along a map.
* `FusionFieldTheory.RotationSphere.fibreFamily`: the evaluation of a homotopy fibre.
* `FusionFieldTheory.RotationSphere.exists_homotopy_orbit_fibreFamily`: the orbit loop along a
  contraction of the cells.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace FusionFieldTheory.RotationSphere

section Pairing

variable {D : Type} [SmallCategory D] {F F' F'' C : D ⥤ SSet.{u}} {S : SSet.{u}}

/-- Restriction along a map of sources after evaluation along a pairing is evaluation along the
restricted pairing. -/
theorem pair_precomp (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f) (γ : F'' ⟶ F)
    (ι' : ∀ d, F''.obj d ⊗ S ⟶ F'.obj d)
    (hι' : ∀ (d d' : D) (f : d ⟶ d'), F''.map f ▷ S ≫ ι' d' = ι' d ≫ F'.map f)
    (h : ∀ d, γ.app d ▷ S ≫ ι d = ι' d) :
    coherentNat.pair ι hι C ≫ coherentNat.precomp γ C = coherentNat.pair ι' hι' C := by
  refine NatTrans.ext (funext fun c => ?_)
  ext x
  refine Subtype.ext (funext fun n => funext fun σ => ?_)
  have t : γ.app σ.left ▷ (Δ[n] ⊗ _) ≫
      pairTwist S Δ[n] (ι σ.left) (SSet.yonedaEquiv.symm x.2) =
      pairTwist S Δ[n] (ι' σ.left) (SSet.yonedaEquiv.symm x.2) := by
    refine NatTrans.ext (funext fun k => ?_)
    ext y
    refine Prod.ext (congrArg (fun ψ : _ ⊗ S ⟶ F'.obj σ.left =>
      ψ.app k (y.1, (SSet.yonedaEquiv.symm x.2).app k y.2.2)) (h σ.left)) rfl
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.1.1 n σ) t)

/-- Evaluation along a pairing after restriction along a map of sources is evaluation along the
composite pairing. -/
theorem precomp_pair (ι : ∀ d, F''.obj d ⊗ S ⟶ F.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F''.map f ▷ S ≫ ι d' = ι d ≫ F.map f) (β : F ⟶ F')
    (ι' : ∀ d, F''.obj d ⊗ S ⟶ F'.obj d)
    (hι' : ∀ (d d' : D) (f : d ⟶ d'), F''.map f ▷ S ≫ ι' d' = ι' d ≫ F'.map f)
    (h : ∀ d, ι d ≫ β.app d = ι' d) :
    coherentNat.precomp β C ▷ S ≫ coherentNat.pair ι hι C = coherentNat.pair ι' hι' C := by
  refine NatTrans.ext (funext fun c => ?_)
  ext x
  refine Subtype.ext (funext fun n => funext fun σ => ?_)
  have t : pairTwist S Δ[n] (ι σ.left) (SSet.yonedaEquiv.symm x.2) ≫
      β.app σ.left ▷ (Δ[n] ⊗ _) =
      pairTwist S Δ[n] (ι' σ.left) (SSet.yonedaEquiv.symm x.2) := by
    refine NatTrans.ext (funext fun k => ?_)
    ext y
    refine Prod.ext (congrArg (fun ψ : _ ⊗ S ⟶ F'.obj σ.left =>
      ψ.app k (y.1, (SSet.yonedaEquiv.symm x.2).app k y.2.2)) (h σ.left)) rfl
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.1.1 n σ) t)

/-- **Translation moves the cells**: if the inverse of `g` takes the values of a pairing at `s`
to those at `s'`, a transformation translated by `g` has at `s` the evaluation of the untranslated
one at `s'`. -/
theorem pair_app_translate (G : SSet.{u}) [GrpObj G] [∀ d, ModObj G (F'.obj d)]
    [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F'.map f)] (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f)
    {Δ : SimplexCategoryᵒᵖ} (g : G.obj Δ) (s s' : S.obj Δ)
    (h : ∀ (d : D) (c : SimplexCategoryᵒᵖ) (b : Δ ⟶ c) (x : (F.obj d).obj c),
      smulApp G (F'.obj d) (invApp G (G.map b g)) ((ι d).app c (x, S.map b s)) =
        (ι d).app c (x, S.map b s'))
    (φ : (coherentNat F' C).obj Δ) :
    letI := coherentNat.modObj G F' C
    (coherentNat.pair ι hι C).app Δ (smulApp G (coherentNat F' C) g φ, s) =
      (coherentNat.pair ι hι C).app Δ (φ, s') := by
  refine Subtype.ext (funext fun n => funext fun σ => ?_)
  have t : pairTwist S Δ[n] (ι σ.left) (SSet.yonedaEquiv.symm s) ≫
      actionTwist G (F'.obj σ.left) Δ[n] (SSet.yonedaEquiv.symm g) =
      pairTwist S Δ[n] (ι σ.left) (SSet.yonedaEquiv.symm s') := by
    refine NatTrans.ext (funext fun c => ?_)
    ext x
    exact Prod.ext (h σ.left c (SSet.stdSimplex.objEquiv x.2.2).op x.1) rfl
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ.1 n σ) t)

end Pairing

section PathPair

variable {X Y S : SSet.{u}}

/-- A family of paths in `X` and a family of parameters give the paths of their values under a
map `p : X × S ⟶ Y`, the parameters being constant along the paths. -/
noncomputable def pathPair (p : X ⊗ S ⟶ Y) : pathSpace X ⊗ S ⟶ pathSpace Y :=
  MonoidalClosed.curry ((α_ Δ[1] (pathSpace X) S).inv ≫ (ihom.ev Δ[1]).app X ▷ S ≫ p)

/-- The ends of the paths of values are the values at the ends. -/
@[reassoc]
theorem pathPair_ev (p : X ⊗ S ⟶ Y) (i : Fin 2) :
    pathPair p ≫ pathSpace.ev Y i = pathSpace.ev X i ▷ S ≫ p := by
  rw [pathSpace.comp_ev, pathPair, MonoidalClosed.uncurry_curry]
  simp only [← Category.assoc]
  congr 1

/-- The value of a path of values at a time is the value of the path there. -/
theorem pathPair_app_app (p : X ⊗ S ⟶ Y) {n c : SimplexCategoryᵒᵖ} (γ : (pathSpace X).obj n)
    (s : S.obj n) (b : n ⟶ c) (t : (Δ[1] : SSet.{u}).obj c) :
    ((pathPair p).app n (γ, s)).app c b t = p.app c (γ.app c b t, S.map b s) := by
  change p.app c ((((pathSpace X).map b γ).app c (𝟙 c) t), S.map b s) = _
  congr 2
  exact congrArg (fun b' => γ.app c b' t) (Category.comp_id b)

end PathPair

section Family

variable {W R E B S : SSet.{u}} (q : W ⟶ R) (r : R _⦋0⦌) (e : W ⊗ S ⟶ E) (p : R ⊗ S ⟶ B)
  (bd : E ⟶ B) (h : e ≫ bd = q ▷ S ≫ p)

/-- The values of the base point on the boundaries of the cells. -/
def boundaryFamily : S ⟶ B := lift (SSet.const r) (𝟙 S) ≫ p

/-- The evaluation of the homotopy fibre of `q` over `r` on a family of cells: a cell of `E`
with a path from its boundary to the value of `r` on the boundary of the parameter. -/
noncomputable def fibreFamily :
    hoPullback q (SSet.const r : Δ[0] ⟶ R) ⊗ S ⟶ hoPullback bd (𝟙 B) :=
  hoPullback.mk (hoPullback.fst _ _ ▷ S ≫ e) (snd _ S ≫ boundaryFamily r p)
    (hoPullback.path _ _ ▷ S ≫ pathPair p)
    (by
      rw [Category.assoc, Category.assoc, h, pathPair_ev, ← comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc, hoPullback.condition₀])
    (by
      rw [Category.comp_id, Category.assoc, pathPair_ev, ← comp_whiskerRight_assoc,
        ← hoPullback.condition₁, boundaryFamily, ← Category.assoc]
      congr 1)

/-- The boundary of the evaluated cell ends at the value of the base point. -/
theorem fibreFamily_snd :
    fibreFamily q r e p bd h ≫ hoPullback.snd bd (𝟙 B) = snd _ S ≫ boundaryFamily r p :=
  hoPullback.mk_snd _ _ _ _ _

/-- The cell of an evaluated point is the evaluation of the underlying point. -/
theorem fibreFamily_fst :
    fibreFamily q r e p bd h ≫ hoPullback.fst bd (𝟙 B) = hoPullback.fst _ _ ▷ S ≫ e :=
  hoPullback.mk_fst _ _ _ _ _

variable {G : SSet.{u}} [GrpObj G] [ModObj G W] [ModObj G R]
  [ModObj G (hoPullback q (SSet.const r : Δ[0] ⟶ R))]
  [IsModHom G (hoPullback.fst q (SSet.const r : Δ[0] ⟶ R))]
  (hpath : letI := CobordismLow.pathModObj G R
    IsModHom G (hoPullback.path q (SSet.const r : Δ[0] ⟶ R)))
  (hr : ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c),
    smulApp G R g (R.map (c.unop.const ⦋0⦌ 0).op r) = R.map (c.unop.const ⦋0⦌ 0).op r)

include hpath hr

/-- If moving by `g` exchanges the cell `s` for `s'` in both evaluations, it does so in the
evaluation of the fibre. -/
theorem fibreFamily_app_smulApp {c : SimplexCategoryᵒᵖ} (g : G.obj c) (s s' : S.obj c)
    (he : ∀ w : W.obj c, e.app c (smulApp G W g w, s) = e.app c (w, s'))
    (hp : ∀ (c' : SimplexCategoryᵒᵖ) (b : c ⟶ c') (x : R.obj c'),
      p.app c' (smulApp G R (G.map b g) x, S.map b s) = p.app c' (x, S.map b s'))
    (z : (hoPullback q (SSet.const r : Δ[0] ⟶ R)).obj c) :
    (fibreFamily q r e p bd h).app c (smulApp G _ g z, s) =
      (fibreFamily q r e p bd h).app c (z, s') := by
  let _ := CobordismLow.pathModObj G R
  have := hpath
  refine CobordismLow.pullback_app_ext _ _ (n := c.unop) (Prod.ext ?_ ?_) ?_
  · have e1 := fibreFamily_fst q r e p bd h
    refine (congrArg (fun ψ => ψ.app c (smulApp G _ g z, s)) e1).trans
      (Eq.trans ?_ (congrArg (fun ψ => ψ.app c (z, s')) e1).symm)
    refine (congrArg (fun w => e.app c (w, s)) ?_).trans (he _)
    exact (isModHom_iff_smulApp G _ _ (hoPullback.fst _ _)).1 inferInstance c g z
  · have e2 := fibreFamily_snd q r e p bd h
    refine (congrArg (fun ψ => ψ.app c (smulApp G _ g z, s)) e2).trans
      (Eq.trans ?_ (congrArg (fun ψ => ψ.app c (z, s')) e2).symm)
    have := hp c (𝟙 c) (R.map (c.unop.const ⦋0⦌ 0).op r)
    simp only [Functor.map_id_apply] at this
    rw [hr] at this
    exact this
  · have e3 : fibreFamily q r e p bd h ≫ hoPullback.path bd (𝟙 B) =
        hoPullback.path _ _ ▷ S ≫ pathPair p := hoPullback.mk_path _ _ _ _ _
    refine (congrArg (fun ψ => ψ.app c (smulApp G _ g z, s)) e3).trans
      (Eq.trans ?_ (congrArg (fun ψ => ψ.app c (z, s')) e3).symm)
    refine (congrArg (fun γ => (pathPair p).app c (γ, s))
      ((isModHom_iff_smulApp G _ _ (hoPullback.path _ _)).1 inferInstance c g z)).trans ?_
    refine Functor.HomObj.ext (funext fun c' => funext fun b => ?_)
    ext t
    exact (pathPair_app_app p _ _ b t).trans
      ((hp c' b _).trans (pathPair_app_app p _ _ b t).symm)

variable {K : SSet.{u}} (γ : K ⟶ G) (σ σ' : K ⟶ S)
  (he : ∀ (c : SimplexCategoryᵒᵖ) (x : K.obj c) (w : W.obj c),
    e.app c (smulApp G W (γ.app c x) w, σ.app c x) = e.app c (w, σ'.app c x))
  (hp : ∀ (c : SimplexCategoryᵒᵖ) (x : K.obj c) (y : R.obj c),
    p.app c (smulApp G R (γ.app c x) y, σ.app c x) = p.app c (y, σ'.app c x))

include he hp

/-- The orbit of a point of the fibre, evaluated on cells, is the point evaluated on the moved
cells. -/
theorem orbit_fibreFamily (z : (hoPullback q (SSet.const r : Δ[0] ⟶ R)) _⦋0⦌) :
    lift (γ ≫ orbitAt G z) σ ≫ fibreFamily q r e p bd h =
      lift (SSet.const z) σ' ≫ fibreFamily q r e p bd h := by
  refine NatTrans.ext (funext fun c => ?_)
  ext x
  refine fibreFamily_app_smulApp q r e p bd h hpath hr (γ.app c x) _ _ (he c x) ?_ _
  intro c' b y
  have := hp c' (K.map b x) y
  rwa [NatTrans.naturality_apply, NatTrans.naturality_apply, NatTrans.naturality_apply] at this

/-- **The orbit loop along a contraction of the cells.** A homotopy from the moved cells to a
constant gives one from the evaluated orbit of every point of the fibre to a constant, whose
boundary follows the values of the base point on the homotopy. -/
theorem exists_homotopy_orbit_fibreFamily
    (z : (hoPullback q (SSet.const r : Δ[0] ⟶ R)) _⦋0⦌) (s' : S _⦋0⦌) (H : K ⊗ Δ[1] ⟶ S)
    (h₀ : SSet.ι₀ ≫ H = σ') (h₁ : SSet.ι₁ ≫ H = SSet.const s') :
    ∃ L : K ⊗ Δ[1] ⟶ hoPullback bd (𝟙 B),
      SSet.ι₀ ≫ L = lift (γ ≫ orbitAt G z) σ ≫ fibreFamily q r e p bd h ∧
      SSet.ι₁ ≫ L = SSet.const ((fibreFamily q r e p bd h).app (op ⦋0⦌) (z, s')) ∧
      L ≫ hoPullback.snd bd (𝟙 B) = H ≫ boundaryFamily r p := by
  refine ⟨lift (SSet.const z) H ≫ fibreFamily q r e p bd h, ?_, ?_, ?_⟩
  · rw [orbit_fibreFamily q r e p bd h hpath hr γ σ σ' he hp, ← Category.assoc, comp_lift,
      SSet.comp_const, h₀]
  · rw [← Category.assoc, comp_lift, SSet.comp_const, h₁]
    refine Eq.trans ?_ (SSet.const_comp (X := K) (z, s') (fibreFamily q r e p bd h))
    rfl
  · rw [Category.assoc, fibreFamily_snd, ← Category.assoc, lift_snd]

end Family

end FusionFieldTheory.RotationSphere
