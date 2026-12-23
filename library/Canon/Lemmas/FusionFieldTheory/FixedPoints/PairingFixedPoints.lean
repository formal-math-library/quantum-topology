/-
Fixed points given by equivariant pairings.
-/
import Canon.Lemmas.HigherCat.CoherentPairing

/-!
# Fixed points given by equivariant pairings

A pairing of a diagram with a space `S` restricts a coherent transformation to a map from `S`.
When a group acts on `S` and on the transformations and this map is equivariant, as for a
pairing which does not change when both arguments are moved, it is a vertex of the equivariant
maps: for the universal space, a homotopy fixed point. Pairings joined by an equivariant homotopy
give vertices in one component, and a pairing which ignores `S` gives the constant map at a
restriction.

* `FusionFieldTheory.restrict_smulApp_of_invariant`: invariant pairings restrict equivariantly.
* `FusionFieldTheory.pairingFixedPoint`: the equivariant map of a pairing.
* `FusionFieldTheory.eq_pairingFixedPoint`: a map with its values is it.
* `FusionFieldTheory.π₀_mk_pairingFixedPoint_eq`: homotopic pairings.
* `FusionFieldTheory.pairingFixedPoint_of_constant`: pairings which ignore the space.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace FusionFieldTheory

section Invariant

variable {D : Type} [SmallCategory D] {H : SSet.{u}} [GrpObj H] {F F' : D ⥤ SSet.{u}}
  [∀ d, ModObj H (F.obj d)] [∀ (d d' : D) (f : d ⟶ d'), IsModHom H (F.map f)]
  {G S : SSet.{u}} [MonObj G] [ModObj G S] {C : D ⥤ SSet.{u}}

/-- **Invariant pairings restrict equivariantly**: when moving `S` by `g` and the diagram by the
image of `g` in `H` changes no value of a pairing, the restriction at `g • s` is the translate by
that image of the one at `s`. -/
theorem restrict_smulApp_of_invariant (χ : G ⟶ H) (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f)
    (hinv : ∀ (d : D) (c : SimplexCategoryᵒᵖ) (g : G.obj c) (x : (F.obj d).obj c) (s : S.obj c),
      (ι d).app c (smulApp H (F.obj d) (χ.app c g) x, smulApp G S g s) = (ι d).app c (x, s))
    (W : (coherentNat F' C) _⦋0⦌) (c : SimplexCategoryᵒᵖ) (g : G.obj c) (s : S.obj c) :
    letI := coherentNat.modObj H F C
    (coherentNat.restrict ι hι W).app c (smulApp G S g s) =
      smulApp H (coherentNat F C) (χ.app c g) ((coherentNat.restrict ι hι W).app c s) := by
  refine Subtype.ext (funext fun n => funext fun σ => ?_)
  refine (congrArg (· ≫ ((coherentNat F' C).map (c.unop.const ⦋0⦌ 0).op W).1 n σ) ?_).trans
    (Category.assoc _ _ _)
  refine NatTrans.ext (funext fun k => ?_)
  ext y
  let b : c ⟶ k := (SSet.stdSimplex.objEquiv y.2.2).op
  refine Prod.ext ?_ rfl
  change (ι σ.left).app k (y.1, S.map b (smulApp G S g s)) =
    (ι σ.left).app k (smulApp H (F.obj σ.left) (invApp H (H.map b (χ.app c g))) y.1, S.map b s)
  rw [map_smulApp G S b g s, ← NatTrans.naturality_apply χ b g, ← hinv σ.left k (G.map b g)
      (smulApp H (F.obj σ.left) (invApp H (χ.app k (G.map b g))) y.1) (S.map b s),
    ← mulApp_smulApp, mulApp_invApp, oneApp_smulApp]

end Invariant

variable {D : Type} [SmallCategory D] (G : SSet.{u}) [MonObj G] {F F' : D ⥤ SSet.{u}}
  {S : SSet.{u}} [ModObj G S] {C : D ⥤ SSet.{u}} [ModObj G (coherentNat F C)]

/-- The equivariant map which an equivariant pairing gives to a coherent transformation. -/
def pairingFixedPoint (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f)
    (W : (coherentNat F' C) _⦋0⦌) (hW : IsModHom G (coherentNat.restrict ι hι W)) :
    (equivariantHom G S (coherentNat F C)).toSSet _⦋0⦌ :=
  ⟨Functor.HomObj.ofNatTrans (coherentNat.restrict ι hι W),
    (ofNatTrans_mem_equivariantHom_iff G S _ _ _).2 hW⟩

/-- A vertex of the equivariant maps whose values are those of the restriction along an
equivariant pairing is the one of the pairing. -/
theorem eq_pairingFixedPoint (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f)
    (W : (coherentNat F' C) _⦋0⦌) (hW : IsModHom G (coherentNat.restrict ι hι W))
    (a : (equivariantHom G S (coherentNat F C)).toSSet _⦋0⦌)
    (h : ∀ (c : SimplexCategoryᵒᵖ) (b : op ⦋0⦌ ⟶ c) (s : S.obj c),
      a.1.app c b s = (coherentNat.restrict ι hι W).app c s) :
    a = pairingFixedPoint G ι hι W hW := by
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext s
  exact h c b s

/-- **Homotopic pairings give equivariant maps in one component**, when the homotopy restricts
to an equivariant one. -/
theorem π₀_mk_pairingFixedPoint_eq (ι₀ ι₁ : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι₀ : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι₀ d' = ι₀ d ≫ F'.map f)
    (hι₁ : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι₁ d' = ι₁ d ≫ F'.map f)
    (W : (coherentNat F' C) _⦋0⦌)
    (hW₀ : IsModHom G (coherentNat.restrict ι₀ hι₀ W))
    (hW₁ : IsModHom G (coherentNat.restrict ι₁ hι₁ W))
    (ι : ∀ d, F.obj d ⊗ (S ⊗ Δ[1]) ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ (S ⊗ Δ[1]) ≫ ι d' = ι d ≫ F'.map f)
    (hW : ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c) (s : S.obj c)
      (t : (Δ[1] : SSet.{u}).obj c), (coherentNat.restrict ι hι W).app c (smulApp G S g s, t) =
        smulApp G (coherentNat F C) g ((coherentNat.restrict ι hι W).app c (s, t)))
    (h₀ : ∀ d, F.obj d ◁ SSet.ι₀ ≫ ι d = ι₀ d) (h₁ : ∀ d, F.obj d ◁ SSet.ι₁ ≫ ι d = ι₁ d) :
    SSet.π₀.mk (pairingFixedPoint G ι₀ hι₀ W hW₀) =
      SSet.π₀.mk (pairingFixedPoint G ι₁ hι₁ W hW₁) := by
  let φ := coherentNat.restrict (S := S ⊗ Δ[1]) ι hι W
  let e : (equivariantHom G S (coherentNat F C)).toSSet _⦋1⦌ :=
    ⟨ihomSimplex S (coherentNat F C) φ, fun c b g s => by
      rw [ihomSimplex_app, ihomSimplex_app]
      exact hW c g s _⟩
  have key : ∀ (κ : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
      (hκ : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ κ d' = κ d ≫ F'.map f)
      (i : S ⟶ S ⊗ Δ[1]) (_ : ∀ d, F.obj d ◁ i ≫ ι d = κ d) (c : SimplexCategoryᵒᵖ)
      (s : S.obj c), φ.app c (i.app c s) = (coherentNat.restrict κ hκ W).app c s := by
    intro κ hκ i hi c s
    refine Subtype.ext (funext fun n => funext fun σ => ?_)
    refine congrArg (· ≫ ((coherentNat F' C).map (c.unop.const ⦋0⦌ 0).op W).1 n σ) ?_
    refine NatTrans.ext (funext fun k => ?_)
    ext y
    refine Prod.ext ?_ rfl
    refine Eq.trans ?_ (congrArg (fun ψ : _ ⊗ S ⟶ F'.obj σ.left =>
      ψ.app k (y.1, (SSet.yonedaEquiv.symm s).app k y.2.2)) (hi σ.left))
    exact congrArg (fun t => (ι σ.left).app k (y.1, t))
      (congrArg (fun ψ : (SSet.stdSimplex.obj c.unop) ⟶ S ⊗ Δ[1] => ψ.app k y.2.2)
        (SSet.yonedaEquiv_symm_comp s i).symm)
  refine SSet.π₀.sound (SSet.Edge.mk (X := (equivariantHom G S (coherentNat F C)).toSSet) e
    ?_ ?_)
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext s
    refine (ihomSimplex_app S (coherentNat F C) φ c _ s).trans ?_
    refine Eq.trans ?_ (key ι₀ hι₀ SSet.ι₀ h₀ c s)
    refine congrArg (φ.app c) (Prod.ext (SSet.ι₀_app_fst s).symm ?_)
    change _ = (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)).app c s
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    have : (b.unop.toOrderHom i : Fin 1) = 0 := Subsingleton.elim (α := Fin 1) _ _
    simp [this]
    rfl
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext s
    refine (ihomSimplex_app S (coherentNat F C) φ c _ s).trans ?_
    refine Eq.trans ?_ (key ι₁ hι₁ SSet.ι₁ h₁ c s)
    refine congrArg (φ.app c) (Prod.ext (SSet.ι₁_app_fst s).symm ?_)
    change _ = (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)).app c s
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    have : (b.unop.toOrderHom i : Fin 1) = 0 := Subsingleton.elim (α := Fin 1) _ _
    simp [this]
    rfl

/-- A pairing which ignores the space gives the constant map at the restriction. -/
theorem pairingFixedPoint_of_constant (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
    (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f)
    (W : (coherentNat F' C) _⦋0⦌) (hW : IsModHom G (coherentNat.restrict ι hι W))
    (β : F ⟶ F') (h : ∀ d, fst (F.obj d) S ≫ β.app d = ι d) :
    (pairingFixedPoint G ι hι W hW).1 =
      Functor.HomObj.ofNatTrans (SSet.const ((coherentNat.precomp β C).app (op ⦋0⦌) W)) := by
  refine congrArg Functor.HomObj.ofNatTrans ?_
  ext c s
  change _ = (coherentNat F C).map (c.unop.const ⦋0⦌ 0).op
    ((coherentNat.precomp β C).app (op ⦋0⦌) W)
  rw [← NatTrans.naturality_apply]
  refine Subtype.ext (funext fun n => funext fun σ => ?_)
  refine congrArg (· ≫ ((coherentNat F' C).map (c.unop.const ⦋0⦌ 0).op W).1 n σ) ?_
  refine NatTrans.ext (funext fun k => ?_)
  ext y
  refine Prod.ext ?_ rfl
  exact (congrArg (fun ψ : _ ⊗ S ⟶ F'.obj σ.left =>
    ψ.app k (y.1, (SSet.yonedaEquiv.symm s).app k y.2.2)) (h σ.left)).symm

end FusionFieldTheory
