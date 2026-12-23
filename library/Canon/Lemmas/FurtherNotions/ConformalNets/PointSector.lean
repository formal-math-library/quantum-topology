/-
Sectors of functions on sets of points.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.DiagonalBimodule

/-!
# Sectors of functions

A point of a net or of a defect is a family of normal characters of its algebras that is compatible
with all embeddings. A set `W` of pairs of points of two defects that agree on both sides gives a
sector, `ℓ²(W)` with the action by multiplication. When the points of the middle defect identify its
algebras with functions, vertical fusion of such sectors is the fibre product over these points, and
the sector of all points is the vacuum sector.

## Main definitions

* `FurtherNotions.ConformalNets.NetPoint`, `FurtherNotions.ConformalNets.DefectPoint`: points.
* `FurtherNotions.ConformalNets.pointSector`: the sector of a set of pairs of points.
* `FurtherNotions.ConformalNets.IsPointNet`, `FurtherNotions.ConformalNets.IsPointDefect`: nets and defects
  of functions.

## Main results

* `FurtherNotions.ConformalNets.isVacuum_pointSector`: the vacuum sector.
* `FurtherNotions.ConformalNets.isVerticalFusion_of_coordinates`: vertical fusion of functions.
-/

open VonNeumannAlgebra GroupVonNeumann ConformalNet
open ConformalNet.BiInterval (standard isUpper_standard isLower_standard_reverse)

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B C : Net}

/-- A point of a net: normal characters of all its algebras, compatible with all embeddings. -/
structure NetPoint (A : Net) where
  /-- The characters. -/
  character : ∀ I, (A.alg I).Elements →⋆ₐ[ℂ] ℂ
  /-- They are normal. -/
  normal : ∀ I, IsNormalCharacter (character I)
  /-- They are compatible with embeddings. -/
  natural : ∀ {I J : Interval} (f : Interval.Emb I J) x, character J (A.map f x) = character I x

/-- A point of a bicoloured net: compatible normal characters, with the points of the two nets
that they induce. -/
structure DefectPoint (D : BicolouredNet A B) where
  /-- The characters. -/
  character : ∀ I, (D.alg I).Elements →⋆ₐ[ℂ] ℂ
  /-- The point on the white side. -/
  white : NetPoint A
  /-- The point on the black side. -/
  black : NetPoint B
  /-- The characters are normal. -/
  normal : ∀ I, IsNormalCharacter (character I)
  /-- They are compatible with embeddings. -/
  natural : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x,
    character J (D.map f x) = character I x
  /-- They restrict to the white side. -/
  natural_white : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I) x,
    character I (D.white g x) = white.character K x
  /-- They restrict to the black side. -/
  natural_black : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I) x,
    character I (D.black g x) = black.character K x

/-- A point of a net is one of its identity defect. -/
def NetPoint.identity (a : NetPoint A) : DefectPoint (BicolouredNet.identity A) where
  character I := a.character I.oriented
  white := a
  black := a
  normal _ := a.normal _
  natural f x := a.natural f.oriented x
  natural_white _ x := a.natural _ x
  natural_black _ x := a.natural _ x

/-- Multiplications by equal values are equal. -/
theorem multiply_congr {M N : VonNeumannAlgCat.{0}} {W : Type} {χ : W → (M.Elements →⋆ₐ[ℂ] ℂ)}
    {ψ : W → (N.Elements →⋆ₐ[ℂ] ℂ)} {x : M.Elements} {y : N.Elements}
    (h : ∀ w, χ w x = ψ w y) : multiply χ x = multiply ψ y :=
  ContinuousLinearMap.ext fun v => lp.ext (funext fun w => by
    rw [multiply_apply, multiply_apply, h])

section Bimodules

variable {M N : VonNeumannAlgCat.{0}} {W : Type}

/-- The coordinates of a bimodule on which two algebras act by multiplication. -/
def diagonalCoordinates (χ : W → (M.Elements →⋆ₐ[ℂ] ℂ)) (ψ : W → (N.Elements →⋆ₐ[ℂ] ℂ))
    (hχ : ∀ w, IsNormalCharacter (χ w)) (hψ : ∀ w, IsNormalCharacter (ψ w)) :
    BimoduleCoordinates (diagonalBimodule χ ψ hχ hψ) W where
  unitary := LinearIsometryEquiv.refl ℂ (GroupL2 W)
  left := χ
  right := ψ
  left_normal := hχ
  right_normal := hψ
  left_apply _ _ := rfl
  right_apply _ _ := rfl

/-- Bimodules with the same characters are unitarily equivalent. -/
theorem BimoduleCoordinates.isUnitarilyEquivalent {X Y : Bimodule M.alg N.alg}
    (c : BimoduleCoordinates X W) (c' : BimoduleCoordinates Y W) (hl : c.left = c'.left)
    (hr : c.right = c'.right) : X.IsUnitarilyEquivalent Y := by
  refine ⟨c.unitary.trans c'.unitary.symm, fun x v => c'.unitary.injective ?_,
    fun y v => c'.unitary.injective ?_⟩
  · simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
      c.left_apply, c'.left_apply, hl]
  · simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
      c.right_apply, c'.right_apply, hr]

end Bimodules

variable {D E F : BicolouredNet A B} {W : Type}

/-- The sector `ℓ²(W)` of a family of pairs of points that agree on both sides. -/
def pointSector (d : W → DefectPoint D) (e : W → DefectPoint E)
    (hw : ∀ w, (d w).white = (e w).white) (hb : ∀ w, (d w).black = (e w).black) :
    Sector D E where
  space := GroupL2 W
  white J _ := multiply fun w => (d w).white.character J
  black J _ := multiply fun w => (d w).black.character J
  upper I _ := multiply fun w => (d w).character I
  lower I _ := multiply fun w => (e w).character I
  white_normal _ _ := isNormalMap_multiply fun w => (d w).white.normal _
  black_normal _ _ := isNormalMap_multiply fun w => (d w).black.normal _
  upper_normal _ _ := isNormalMap_multiply fun w => (d w).normal _
  lower_normal _ _ := isNormalMap_multiply fun w => (e w).normal _
  white_incl _ _ _ _ x := multiply_congr fun w => (d w).white.natural _ x
  black_incl _ _ _ _ x := multiply_congr fun w => (d w).black.natural _ x
  upper_incl _ _ _ _ x := multiply_congr fun w => (d w).natural _ x
  lower_incl _ _ _ _ x := multiply_congr fun w => (e w).natural _ x
  upper_white _ _ _ x := multiply_congr fun w => (d w).natural_white _ x
  upper_black _ _ _ x := multiply_congr fun w => (d w).natural_black _ x
  lower_white _ _ _ x := multiply_congr fun w => by rw [(e w).natural_white, hw]
  lower_black _ _ _ x := multiply_congr fun w => by rw [(e w).natural_black, hb]
  white_white_comm _ _ _ := multiply_comm _ _
  black_black_comm _ _ _ := multiply_comm _ _
  white_black_comm _ _ := multiply_comm _ _
  white_upper_comm _ _ _ := multiply_comm _ _
  black_upper_comm _ _ _ := multiply_comm _ _
  white_lower_comm _ _ _ := multiply_comm _ _
  black_lower_comm _ _ _ := multiply_comm _ _
  upper_lower_comm _ _ _ _ := multiply_comm _ _

/-- The two halves act on the sector of a family of points by multiplication. -/
def pointCoordinates (d : W → DefectPoint D) (e : W → DefectPoint E)
    (hw : ∀ w, (d w).white = (e w).white) (hb : ∀ w, (d w).black = (e w).black) :
    BimoduleCoordinates (pointSector d e hw hb).toBimodule W where
  unitary := LinearIsometryEquiv.refl ℂ (GroupL2 W)
  left w := (d w).character standard
  right w := (e w).character standard
  left_normal _ := (d _).normal _
  right_normal _ := (e _).normal _
  left_apply _ _ := rfl
  right_apply y v := congrArg (fun T : GroupL2 W →L[ℂ] GroupL2 W => T v)
    (multiply_congr fun w => (e w).natural standard.flip y)

/-- The points `d` identify the algebras of a bicoloured net with functions. -/
structure IsPointDefect {S : Type} (d : S → DefectPoint D) : Prop where
  /-- They do so on every interval. -/
  coordinates : ∀ I, IsCoordinates fun s => (d s).character I

/-- The points `a` identify the algebras of a net with functions. -/
structure IsPointNet {X : Type} (a : X → NetPoint A) : Prop where
  /-- They do so on every interval. -/
  coordinates : ∀ I, IsCoordinates fun k => (a k).character I

/-- A net of functions has an identity defect of functions. -/
theorem IsPointNet.identity {X : Type} {a : X → NetPoint A} (h : IsPointNet a) :
    IsPointDefect fun k => (a k).identity :=
  ⟨fun I => h.coordinates I.oriented⟩

/-- The sector of all points is a vacuum sector. -/
theorem isVacuum_pointSector {S : Type} {d : S → DefectPoint D} (hd : IsPointDefect d) :
    (pointSector d d (fun _ => rfl) fun _ => rfl).IsVacuum :=
  ⟨(hd.coordinates standard).standard, LinearIsometryEquiv.refl ℂ (GroupL2 S), fun _ _ => rfl,
    fun y v => (congrArg (fun T : GroupL2 S →L[ℂ] GroupL2 S => T v)
      (multiply_congr fun s => (d s).natural standard.flip y)).symm⟩

/-- **Vertical fusion of functions** is the fibre product over the points of the middle defect. -/
theorem isVerticalFusion_of_coordinates {S W' R : Type} {s : S → DefectPoint E}
    (hs : IsPointDefect s) {H : Sector D E} {K : Sector E F} {L : Sector D F}
    (c₁ : BimoduleCoordinates H.toBimodule W) (c₂ : BimoduleCoordinates K.toBimodule W')
    (c : BimoduleCoordinates L.toBimodule R) {j : W → S} {j' : W' → S} {p : R → W} {q : R → W'}
    (hR : IsFibreProduct j j' p q) (hj : ∀ w, c₁.right w = (s (j w)).character standard)
    (hj' : ∀ w, c₂.left w = (s (j' w)).character standard) (hl : ∀ r, c.left r = c₁.left (p r))
    (hr : ∀ r, c.right r = c₂.right (q r)) : Sector.IsVerticalFusion H K L := by
  let P := fibreProduct (hs.coordinates standard) c₁ c₂ hj hj' hR
  let cP : BimoduleCoordinates P.toBimodule R :=
    diagonalCoordinates _ _ (fun _ => c₁.left_normal _) fun _ => c₂.right_normal _
  exact ⟨_, P, cP.isUnitarilyEquivalent c (funext fun r => (hl r).symm)
    (funext fun r => (hr r).symm)⟩

/-! ### Defects of functions -/

section Functions

variable {M : VonNeumannAlgCat.{0}} {R : Type} [DecidableEq R]

/-- The values at the points identify the diagonal operators with functions. -/
theorem isCoordinates_value : IsCoordinates (SubsetNet.value : R → _) where
  normal k x := (SubsetNet.tendsto_value k x).mono_left inf_le_left
  ext h := SubsetNet.ext_entry h
  exists_eq c C hc := (SubsetNet.exists_element c C hc).imp fun _ h => h.1

/-- The function of an element on a set of normal characters. -/
def evaluate (ψ : R → (M.Elements →⋆ₐ[ℂ] ℂ)) (hψ : ∀ r, IsNormalCharacter (ψ r)) :
    NormalStarAlgHom M.alg (SubsetNet.alg R).alg where
  toStarAlgHom := (multiply ψ).codRestrict (SubsetNet.alg R).alg.toStarSubalgebra fun x =>
    DiagonalOperators.mem_diagonal_iff.2 ⟨fun r => ψ r x, fun r =>
      lp.ext (funext fun k => by
        rw [multiply_apply]
        show _ = ψ r x * (lp.single 2 r (1 : ℂ) : lp (fun _ : R => ℂ) 2) k
        by_cases hk : k = r
        · rw [hk]
        · rw [lp.single_apply_ne _ _ _ hk, mul_zero, mul_zero])⟩
  isNormal := isNormalMap_multiply hψ

/-- Its values. -/
theorem value_evaluate (ψ : R → (M.Elements →⋆ₐ[ℂ] ℂ)) (hψ : ∀ r, IsNormalCharacter (ψ r))
    (x : M.Elements) (r : R) : SubsetNet.value r (evaluate ψ hψ x) = ψ r x := by
  show multiply ψ x (lp.single 2 r (1 : ℂ)) r = _
  rw [multiply_apply]
  simp

end Functions

end FurtherNotions.ConformalNets
