/-
Finite sets as conformal nets, defects and sectors.
-/
import Canon.FieldTheoryResults.ConformalNets.Operations
import Canon.Lemmas.FurtherNotions.ConformalNets.PointIdentity
import Canon.Lemmas.FurtherNotions.ConformalNets.PointIso
import Canon.Lemmas.FurtherNotions.ConformalNets.SetNet
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.CanonicalUnitary
import Canon.Lemmas.VonNeumann.EllTwoReindex

/-!
# Finite sets as conformal nets, defects and sectors

The functions on a finite set are a finite conformal net. A finite set over two others gives a
defect between their nets, a bijection over them an isomorphism of defects, and a finite set over
two such defects a sector. The fusion of two such defects has the functions on the fibre product,
and the standard form of the functions on a set is `ℓ²` of it.

## Main definitions

* `FurtherNotions.ConformalNets.setDefect`, `FurtherNotions.ConformalNets.setSector`: the defects and the
  sectors.
* `FurtherNotions.ConformalNets.setHom`: the isomorphisms of defects.
* `FurtherNotions.ConformalNets.Fibre`: fibre products.

## Main results

* `FurtherNotions.ConformalNets.exists_compIso`: fusion is the fibre product.
* `FurtherNotions.ConformalNets.exists_standardIso`: canonical unitaries are permutations.
-/

open CategoryTheory VonNeumannAlgebra GroupVonNeumann ConformalNet FieldTheoryResults.ConformalNets
open scoped ComplexOrder

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {X Y Z S S' T : Type} [DecidableEq X] [Finite X] [DecidableEq Y] [Finite Y]
  [DecidableEq Z] [Finite Z] [DecidableEq S] [Finite S] [DecidableEq S'] [Finite S']
  [DecidableEq T] [Finite T]

/-- The square-summable functions on a countable set form a separable space. -/
theorem separableSpace_groupL2 {W : Type} [Countable W] :
    TopologicalSpace.SeparableSpace (GroupL2 W) := by
  classical
  exact (isConformal_constantNet (ι := W)).separable ⟨0, 1, one_pos⟩

/-- The functions on a finite set over two others, as a defect between their nets. -/
def setDefect (w : S → X) (k : S → Y) : Defect (setNet X) (setNet Y) :=
  ⟨functionDefect (fun s => constantPoint (w s)) fun s => constantPoint (k s),
    isDefect_functionDefect _ _, fun _ => separableSpace_groupL2⟩

/-- The points of this defect. -/
def setPoint (w : S → X) (k : S → Y) : S → DefectPoint (setDefect w k).net :=
  functionPoint (fun s => constantPoint (w s)) fun s => constantPoint (k s)

/-- They identify its algebras with functions. -/
theorem isPointDefect_setPoint (w : S → X) (k : S → Y) : IsPointDefect (setPoint w k) :=
  isPointDefect_functionPoint _ _

/-- The functions on a finite set over two defects, as a sector between them. -/
def setSector {W : Type} [Finite W] {w : S → X} {k : S → Y} {w' : S' → X} {k' : S' → Y}
    (p : W → S) (q : W → S') (hw : ∀ i, w (p i) = w' (q i)) (hk : ∀ i, k (p i) = k' (q i)) :
    DefectSector (setDefect w k) (setDefect w' k') :=
  ⟨pointSector (fun i => setPoint w k (p i)) (fun i => setPoint w' k' (q i))
    (fun i => congrArg constantPoint (hw i)) fun i => congrArg constantPoint (hk i),
    separableSpace_groupL2⟩

section Maps

variable {w : S → X} {k : S → Y} {w' : S' → X} {k' : S' → Y} (σ : S ≃ S')
  (hw : ∀ s, w' (σ s) = w s) (hk : ∀ s, k' (σ s) = k s)

/-- A bijection over two finite sets, as an isomorphism of defects over identities. -/
def setHom : (⟨_, _, setDefect w k⟩ : DefectObj) ⟶ ⟨_, _, setDefect w' k'⟩ :=
  let i := pointIso (isPointDefect_setPoint w k) σ.symm (a := fun s => constantPoint (w' s))
    (b := fun s => constantPoint (k' s))
    (fun s => congrArg constantPoint ((hw _).symm.trans (congrArg w' (σ.apply_symm_apply s))))
    fun s => congrArg constantPoint ((hk _).symm.trans (congrArg k' (σ.apply_symm_apply s)))
  (⟨NetIso.id _, NetIso.id _, ⟨i.hom, i.bijective, i.natural, i.natural_white, i.natural_black⟩⟩ :
    DefectHom ⟨_, _, setDefect w k⟩ ⟨_, _, setDefect w' k'⟩)

/-- It carries a function to the one with the same values. -/
theorem character_setHom (I : BiInterval) (x : ((setDefect w k).net.alg I).Elements) (s : S') :
    (setPoint w' k' s).character I ((DefectHom.iso (setHom σ hw hk)).hom I x) =
      (setPoint w k (σ.symm s)).character I x :=
  value_restrictDefect _ I x s

end Maps

/-! ### Fusion of defects -/

/-- The fibre product of two sets over a third. -/
abbrev Fibre (k : S → Y) (v : T → Y) : Type := {p : S × T // k p.1 = v p.2}

/-- Bijections over the third set act on the fibre product. -/
def Fibre.congr {k : S → Y} {v : T → Y} (σ : S ≃ S) (τ : T ≃ T) (hk : ∀ s, k (σ s) = k s)
    (hv : ∀ t, v (τ t) = v t) : Fibre k v ≃ Fibre k v :=
  (σ.prodCongr τ).subtypeEquiv fun p => by simp [hk, hv]

/-- The fibre product of two finite sets over the middle one, as a defect. -/
def fibreDefect (w : S → X) (k : S → Y) (v : T → Y) (l : T → Z) : Defect (setNet X) (setNet Z) :=
  setDefect (fun p : Fibre k v => w p.1.1) fun p => l p.1.2

/-- Its points. -/
def fibrePoint (w : S → X) (k : S → Y) (v : T → Y) (l : T → Z) :
    Fibre k v → DefectPoint (fibreDefect w k v l).net :=
  setPoint (fun p : Fibre k v => w p.1.1) fun p => l p.1.2

section Fibre

variable {w : S → X} {k : S → Y} {v : T → Y} {l : T → Z} (σ : S ≃ S) (τ : T ≃ T)
  (hw : ∀ s, w (σ s) = w s) (hk : ∀ s, k (σ s) = k s) (hv : ∀ t, v (τ t) = v t)
  (hl : ∀ t, l (τ t) = l t)

/-- A pair of bijections as an automorphism of the fibre product. -/
def fibreHom : (⟨_, _, fibreDefect w k v l⟩ : DefectObj) ⟶ ⟨_, _, fibreDefect w k v l⟩ :=
  setHom (Fibre.congr σ τ hk hv) (fun p => hw p.1.1) fun p => hl p.1.2

omit [DecidableEq Y] [Finite Y] in
/-- It carries a function to the one with the same values. -/
theorem character_fibreHom (I : BiInterval) (x : ((fibreDefect w k v l).net.alg I).Elements)
    (r : Fibre k v) : (fibrePoint w k v l r).character I
      ((DefectHom.iso (fibreHom σ τ hw hk hv hl)).hom I x) =
        (fibrePoint w k v l ((Fibre.congr σ τ hk hv).symm r)).character I x :=
  character_setHom (w := fun p : Fibre k v => w p.1.1) (k := fun p => l p.1.2)
    (w' := fun p : Fibre k v => w p.1.1) (k' := fun p => l p.1.2) (Fibre.congr σ τ hk hv)
    (fun p => hw p.1.1) (fun p => hl p.1.2) I x r

end Fibre

/-- **The fusion of two finite sets is their fibre product**, and the fusion of two bijections is
their product. -/
theorem exists_compIso (O : Operations) (w : S → X) (k : S → Y) (v : T → Y) (l : T → Z) :
    ∃ κ : DefectIsoOver (NetIso.id _) (NetIso.id _) (O.comp (setDefect w k) (setDefect v l)).net
        (fibreDefect w k v l).net,
      ∀ (σ : S ≃ S) (τ : T ≃ T) (hw : ∀ s, w (σ s) = w s) (hk : ∀ s, k (σ s) = k s)
        (hv : ∀ t, v (τ t) = v t) (hl : ∀ t, l (τ t) = l t) κ',
        IsFusedIso (O.fusion _ _) (O.fusion _ _) (DefectHom.iso (setHom σ hw hk))
            (DefectHom.iso (setHom τ hv hl)) κ' →
          ∀ I x, κ.hom I (κ'.hom I x) =
            (DefectHom.iso (fibreHom σ τ hw hk hv hl)).hom I (κ.hom I x) := by
  let φ := O.fusion (setDefect w k) (setDefect v l)
  let ψ : BicolouredNet.Fusion (setDefect w k).net (setDefect v l).net
      (fibreDefect w k v l).net :=
    functionFusion (isPointDefect_setPoint w k) (isPointDefect_setPoint v l)
      isPointNet_constantPoint (fun _ => rfl) (fun _ => rfl) (isFibreProduct_subtype k v)
      (fun _ => rfl) fun _ => rfl
  obtain ⟨κ, hκ, -⟩ := existsUnique_fusedIso (setNet Y).isConformal φ ψ
    (DefectIsoOver.id (setDefect w k).net) (DefectIsoOver.id (setDefect v l).net)
  refine ⟨κ, fun σ τ hw hk hv hl κ' hκ' I x => ?_⟩
  let θ := (DefectHom.iso (fibreHom σ τ hw hk hv hl)).hom I
  have hd := (isPointDefect_setPoint (fun p : Fibre k v => w p.1.1) fun p => l p.1.2).coordinates I
  have hθ := character_fibreHom σ τ hw hk hv hl I
  have e : (κ.hom I).comp (κ'.hom I) = θ.comp (κ.hom I) := by
    refine φ.hom_ext (fun x => ?_) fun y => ?_
    · refine (congrArg (κ.hom I).toStarAlgHom ((hκ' I).1 x)).trans (((hκ I).1 _).trans
        (Eq.trans (hd.ext fun r => ?_) (congrArg θ.toStarAlgHom ((hκ I).1 x)).symm))
      exact ((value_restrictDefect _ I.leftPart _ r).trans (character_setHom σ hw hk _ x _)).trans
        ((hθ (ψ.left I x) r).trans (value_restrictDefect _ I.leftPart x _)).symm
    · refine (congrArg (κ.hom I).toStarAlgHom ((hκ' I).2 y)).trans (((hκ I).2 _).trans
        (Eq.trans (hd.ext fun r => ?_) (congrArg θ.toStarAlgHom ((hκ I).2 y)).symm))
      exact ((value_restrictDefect _ I.rightPart _ r).trans (character_setHom τ hv hl _ y _)).trans
        ((hθ (ψ.right I y) r).trans (value_restrictDefect _ I.rightPart y _)).symm
  exact congrArg (fun f : NormalStarAlgHom _ _ => f x) e

/-! ### Vacuum sectors -/

/-- The standard form `ℓ²(S)` of the functions on a finite set. -/
def setStandard (w : S → X) (k : S → Y) (I : BiInterval) :
    StandardForm ((setDefect w k).net.alg I).alg :=
  ((isPointDefect_setPoint w k).coordinates I).standard

/-- The permutation of coordinates is the canonical unitary over a bijection. -/
theorem isCanonicalUnitary_lpReindex (w : S → X) (k : S → Y) (σ : S ≃ S) (hw : ∀ s, w (σ s) = w s)
    (hk : ∀ s, k (σ s) = k s) (I : BiInterval) :
    IsCanonicalUnitary (setStandard w k I) (setStandard w k I)
      ((DefectHom.iso (setHom σ hw hk)).hom I) (lpReindex σ) := by
  refine ⟨fun x (v : GroupL2 S) => lp.ext (funext fun s => ?_), fun (v : GroupL2 S) =>
    ⟨fun h s => h _, fun h s => ?_⟩⟩
  · exact (multiply_apply _ x v _).trans (Eq.trans (congrArg (· * v (σ.symm s))
      (character_setHom σ hw hk I x s).symm) (multiply_apply _ _ (lpReindex σ v) s).symm)
  · have h1 : (0 : ℂ) ≤ (v (σ.symm (σ s)) : ℂ) := h (σ s)
    exact h1.trans_eq (congrArg (fun t => (v t : ℂ)) (σ.symm_apply_apply s))

/-- **The standard form of the functions on a finite set** is `ℓ²` of it, and the canonical
unitaries over bijections permute the points. -/
theorem exists_standardIso {w : S → X} {k : S → Y} {I : BiInterval}
    (F : StandardForm ((setDefect w k).net.alg I).alg) :
    ∃ U : F.space ≃ₗᵢ[ℂ] GroupL2 S, ∀ (σ : S ≃ S) (hw : ∀ s, w (σ s) = w s)
      (hk : ∀ s, k (σ s) = k s) (W : F.space ≃ₗᵢ[ℂ] F.space),
      IsCanonicalUnitary F F ((DefectHom.iso (setHom σ hw hk)).hom I) W →
        ∀ v, U (W v) = lpReindex σ (U v) := by
  obtain ⟨U, hU⟩ := exists_isCanonicalUnitary F (setStandard w k I) (NormalStarAlgHom.id _)
    Function.bijective_id
  refine ⟨U, fun σ hw hk W hW v => ?_⟩
  have key : W.trans U = U.trans (lpReindex σ) :=
    (hW.trans hU).unique ((DefectHom.iso (setHom σ hw hk)).bijective I)
      (hU.trans (isCanonicalUnitary_lpReindex w k σ hw hk I))
  exact congrArg (fun T : F.space ≃ₗᵢ[ℂ] GroupL2 S => T v) key

end FurtherNotions.ConformalNets
