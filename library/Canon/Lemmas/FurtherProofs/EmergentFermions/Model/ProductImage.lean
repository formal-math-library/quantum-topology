import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.CrossedCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.HomomorphismValues
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PullbackHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.StrictPair

/-!
# Products of half-braidings along homomorphisms of data

The squares of a composite half-braiding along a homomorphism of data have the product of the values
of the squares of its factors, up to the scalars of the associators. So the cells of a product lie
over those of another one if their values fit.

## Main results

* `FurtherProofs.EmergentFermions.FermionDatum.Hom.value_tensorBraidSquares`
* `FurtherProofs.EmergentFermions.FermionDatum.Hom.exists_cellsOver_strictMul`
-/

universe v u

open CategoryTheory MonoidalCategory Limits HigherFusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData

noncomputable section

namespace FurtherProofs.EmergentFermions

namespace FermionDatum.Hom

open StepDelooping FermionDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  (P : LineCrossing F) {d d' : FermionDatum} (E : d.Hom d') [TensorCat.IsFusion ℂ M]
  [InverseLines P d.cochain] [InverseLines P d'.cochain]

section Squares

variable {A B C : FermionDelooping F d.involution} {A' B' C' : FermionDelooping F d'.involution}
  (X : A' ⟶ (E.homData P).obj A) (Y : B' ⟶ (E.homData P).obj B) (Z : C' ⟶ (E.homData P).obj C)
  [IsLine X] [IsLine Y] [IsLine Z]

theorem value_ωInvSquareAt : Value (ωInvSquareAt X Y Z).hom
    (sign ((IsLine.charge X + IsLine.charge Y + IsLine.charge Z) *
        d'.cochain.charge A'.elt B'.elt C'.elt + d'.cochain.twist A'.elt B'.elt * IsLine.charge Z +
          E.cochain.charge A.elt B.elt * IsLine.charge Z) * E.scalar A.elt B.elt C.elt) := by
  have := TensorCat.IsFusion.simple_unit ℂ M
  have h₀ : ¬ IsZero (𝟙_ M) := Simple.not_isZero _
  obtain ⟨_, z, hz⟩ := Value.exists_units (ωInvSquareAt X Y Z)
  have h := (Value.eq_iff h₀ (((InverseLines.value_unit A' B' C').whiskerRight _).comp
    (E.value_compOver P (E.value_ωSquareAt P h₀) hz)) ((E.value_idOver P _).comp
      ((E.value_map₂ P (InverseLines.value_unit A B C)).whiskerLeft _))).1 overCell_assocUnit
  refine hz.congr ?_
  have h₁ := (E.scalar A.elt B.elt C.elt).inv_mul
  generalize (_ + _ + _ : ZMod 2) = s at h ⊢
  have h₂ := sign_mul_self s
  linear_combination (sign s * E.scalar A.elt B.elt C.elt : ℂ) * h -
    z * (sign s * sign s * h₁ + h₂)

variable {X Y Z} {hA : BraidFamily (tensorAssociator P d.cochain) A}
  {hD : BraidFamily (tensorAssociator P d'.cochain) A'}
  {kA : BraidFamily (tensorAssociator P d.cochain) B}
  {kD : BraidFamily (tensorAssociator P d'.cochain) B'} [∀ k, IsLine (hA k)] [∀ k, IsLine (hD k)]
  [∀ k, IsLine (kA k)] [∀ k, IsLine (kD k)] {sq : BraidSquares (E.homData P) X hA hD}
  {sk : BraidSquares (E.homData P) Y kA kD}

/-- The values of the squares of a composite half-braiding. -/
theorem value_tensorBraidSquares (hX : IsLine.charge X = 0) (hY : IsLine.charge Y = 0)
    (hA₀ : ∀ k, IsLine.charge (hA k) = 0) (kA₀ : ∀ k, IsLine.charge (kA k) = 0) {a b : ℂ}
    (ha : Value (sq Z).hom a) (hb : Value (sk Z).hom b) :
    Value (tensorBraidSquares sq sk Z).hom (sign (IsLine.charge Z *
      (d'.cochain.charge A'.elt B'.elt C'.elt + d'.cochain.twist A'.elt B'.elt +
        E.cochain.charge A.elt B.elt + d'.cochain.charge A'.elt C'.elt B'.elt +
          d'.cochain.charge C'.elt A'.elt B'.elt)) *
      ((E.scalar A.elt B.elt C.elt)⁻¹ * E.scalar A.elt C.elt B.elt *
        (E.scalar C.elt A.elt B.elt)⁻¹ : ℂˣ) * (a * b)) := by
  have := TensorCat.IsFusion.simple_unit ℂ M
  have h₀ : ¬ IsZero (𝟙_ M) := Simple.not_isZero _
  have h := E.value_compOver P (E.value_ωSquareAt P h₀ (X := X) (Y := Y) (Z := Z))
    (E.value_compOver P (E.value_tensorSquare P h₀ (E.value_idOver P X) hb)
      (E.value_compOver P (E.value_ωInvSquareAt P X Z Y)
        (E.value_compOver P (E.value_tensorSquare P h₀ ha (E.value_idOver P Y))
          (E.value_ωSquareAt P h₀ (X := Z) (Y := X) (Z := Y)))))
  refine Value.congr h ?_
  have h₁ (z a b c e f : ZMod 2) : z * (a + b + c + e + f) =
    z * a + b * z + c * z + z * e + z * f := by ring
  simp only [hX, hY, hA₀, kA₀, charge_id, zero_mul, mul_zero, add_zero, zero_add, sign_zero,
    one_mul, mul_one, h₁, sign_add, Units.val_mul]
  ring

end Squares

/-- **Products of half-braidings along homomorphisms of data.** The cells of a product lie over
those of another one if their values fit. -/
theorem exists_cellsOver_strictMul (hF : F.IsIsing) {u v t : d.group} {u' v' t' : d'.group}
    {X : BraidingCells (tensorAssociator P d.cochain) ⟨u⟩}
    {Y : BraidingCells (tensorAssociator P d.cochain) ⟨v⟩}
    {Z : BraidingCells (tensorAssociator P d.cochain) ⟨t⟩}
    {X' : BraidingCells (tensorAssociator P d'.cochain) ⟨u'⟩}
    {Y' : BraidingCells (tensorAssociator P d'.cochain) ⟨v'⟩}
    {Z' : BraidingCells (tensorAssociator P d'.cochain) ⟨t'⟩}
    [∀ k, IsLine (X.app k)] [∀ k, IsLine (Y.app k)] [∀ k, IsLine (Z.app k)]
    [∀ k, IsLine (X'.app k)] [∀ k, IsLine (Y'.app k)] [∀ k, IsLine (Z'.app k)]
    (hX : ∀ k, IsLine.charge (X.app k) = 0) (hY : ∀ k, IsLine.charge (Y.app k) = 0)
    (h : u * v = t) (h' : u' * v' = t') (hE : E.cochain.charge u v = 0)
    {I : X.ImageData (E.homData P) X'} {J : Y.ImageData (E.homData P) Y'}
    {L : Z.ImageData (E.homData P) Z'} [IsLine I.hom] [IsLine J.hom] [IsLine L.hom]
    (hI : IsLine.charge I.hom = 0) (hJ : IsLine.charge J.hom = 0) (hL : IsLine.charge L.hom = 0)
    {γ : CellOver (tensorAssociator P d.cochain) (tensorFamily X.app Y.app) Z.app (strictMul P h)}
    {δ : CellOver (tensorAssociator P d'.cochain) (tensorFamily X'.app Y'.app) Z'.app
      (strictMul P h')} {a b l : ZMod 2 → d'.group → ℂ} {g : d'.group → ℂ}
    (hγ : ∀ k, Value (γ k).hom 1) (hδ : ∀ k, Value (δ k).hom (g k.elt))
    (ha : ∀ {z x} (i : z ⟶ (E.homData P).obj x) [IsLine i],
      Value (I.squares i).hom (a (IsLine.charge i) z.elt))
    (hb : ∀ {z x} (i : z ⟶ (E.homData P).obj x) [IsLine i],
      Value (J.squares i).hom (b (IsLine.charge i) z.elt))
    (hl : ∀ {z x} (i : z ⟶ (E.homData P).obj x) [IsLine i],
      Value (L.squares i).hom (l (IsLine.charge i) z.elt))
    (hg : ∀ e k, g (E.map k) * (sign (e * (d'.cochain.charge u' v' (E.map k) +
      d'.cochain.twist u' v' + d'.cochain.charge u' (E.map k) v' +
        d'.cochain.charge (E.map k) u' v')) * ((E.scalar u v k)⁻¹ * E.scalar u k v *
          (E.scalar k u v)⁻¹ : ℂˣ) * (a e (E.map k) * b e (E.map k))) = l e (E.map k)) :
    ∃ n : strictMul P h' ≫ L.hom ≅
        (E.homData P).tensorEnd I.hom J.hom ≫ (E.homData P).map (strictMul P h),
      CellsOver (tensorBraidSquares I.squares J.squares) L.squares n γ δ := by
  have := TensorCat.IsFusion.simple_unit ℂ M
  have h₀ : ¬ IsZero (𝟙_ M) := Simple.not_isZero _
  let n : strictMul P h' ≫ L.hom ≅
      (E.homData P).tensorEnd I.hom J.hom ≫ (E.homData P).map (strictMul P h) :=
    lineIso (by simp [hI, hJ, hL, hE]) 1
  have hn : Value n.hom 1 := value_lineIso _ 1
  refine ⟨n, fun z x i hi => ?_⟩
  obtain ⟨_⟩ := nonempty_isLine hF d'.ne_one hi
  have hz : E.map x.elt = z.elt := (Value.elt_eq h₀ i :)
  refine (Value.eq_iff h₀ (((hδ z).whiskerRight _).comp (E.value_compOver P
    (E.value_tensorBraidSquares P hI hJ hX hY (ha i) (hb i))
      (E.value_tensorSquare P h₀ (E.value_idOver P _) hn)))
    ((E.value_compOver P (E.value_tensorSquare P h₀ hn (E.value_idOver P _)) (hl i)).comp
      ((E.value_map₂ P (hγ x)).whiskerLeft _))).2 ?_
  have h₁ := hg (IsLine.charge i) x.elt
  rw [hz] at h₁
  simpa [hI, hJ, hL, hE] using h₁

/-- A homomorphism of data with trivial cochains takes products of strict half-braidings to such
products. -/
theorem exists_cellsOver_strictMulCell (hF : F.IsIsing) (hr : E.cochain = .trivial _)
    (hS : E.scalar = 1) {u v t : d.group} {u' v' t' : d'.group} {hu : d.cochain.IsTrivialAt u}
    {hv : d.cochain.IsTrivialAt v} {ht : d.cochain.IsTrivialAt t} {hu' : d'.cochain.IsTrivialAt u'}
    {hv' : d'.cochain.IsTrivialAt v'} {ht' : d'.cochain.IsTrivialAt t'} (h : u * v = t)
    (h' : u' * v' = t') {I : (strictCells P hu).ImageData (E.homData P) (strictCells P hu')}
    {J : (strictCells P hv).ImageData (E.homData P) (strictCells P hv')}
    {L : (strictCells P ht).ImageData (E.homData P) (strictCells P ht')} [IsLine I.hom]
    [IsLine J.hom] [IsLine L.hom] (hI₀ : IsLine.charge I.hom = 0) (hJ₀ : IsLine.charge J.hom = 0)
    (hL₀ : IsLine.charge L.hom = 0)
    (hI : ∀ {z x} (i : z ⟶ (E.homData P).obj x) [IsLine i], Value (I.squares i).hom 1)
    (hJ : ∀ {z x} (i : z ⟶ (E.homData P).obj x) [IsLine i], Value (J.squares i).hom 1)
    (hL : ∀ {z x} (i : z ⟶ (E.homData P).obj x) [IsLine i], Value (L.squares i).hom 1) :
    ∃ n : strictMul P h' ≫ L.hom ≅
        (E.homData P).tensorEnd I.hom J.hom ≫ (E.homData P).map (strictMul P h),
      CellsOver (tensorBraidSquares I.squares J.squares) L.squares n (strictMulCell P hu hv ht h)
        (strictMulCell P hu' hv' ht' h') :=
  E.exists_cellsOver_strictMul P hF (fun _ => rfl) (fun _ => rfl) h h' (by rw [hr]; rfl) hI₀ hJ₀ hL₀
    (a := 1) (b := 1) (l := 1) (g := 1) (fun _ => value_lineIso _ 1) (fun _ => value_lineIso _ 1)
    hI hJ hL fun e k => by simp [hS, hu'.left, hv'.right, hu'.twist_left]

end FermionDatum.Hom

end FurtherProofs.EmergentFermions
