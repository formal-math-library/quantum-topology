/-
Fusion of defects and sectors of functions.
-/
import Canon.ConformalNet.Fusion
import Canon.Lemmas.FurtherNotions.ConformalNets.PointSector

/-!
# Fusion of defects and sectors of functions

A set `R` with a point of each of two nets for every element gives a defect between the nets, the
bounded functions on `R`. When the net in the middle consists of functions, the fusion of two such
defects is the defect of the fibre product over the set of its points, and the horizontal fusion of
two sectors of functions is the sector of the fibre product.

## Main definitions

* `FurtherNotions.ConformalNets.functionDefect`: the defect of the functions on a set.
* `FurtherNotions.ConformalNets.functionFusion`: its fusion with another one.

## Main results

* `FurtherNotions.ConformalNets.isHorizontalFusion_pointSector`: horizontal fusion of functions.
-/

open VonNeumannAlgebra GroupVonNeumann ConformalNet
open ConformalNet.BiInterval (standard isUpper_standard isLower_standard_reverse)

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B C : Net}

/-- A homomorphism into a commutative algebra is also an antihomomorphism. -/
theorem isOrientedHom_of_comm {M N : VonNeumannAlgCat.{0}} (φ : NormalStarAlgHom M.alg N.alg)
    (hN : ∀ x y : N.Elements, x * y = y * x) (p : Prop) :
    IsOrientedHom (M := M) (N := N) p φ.toStarAlgHom.toAlgHom.toLinearMap where
  map_one := map_one φ.toStarAlgHom
  map_star := map_star φ.toStarAlgHom
  map_mul _ := map_mul φ.toStarAlgHom
  map_mul_rev _ x y := (map_mul φ.toStarAlgHom x y).trans (hN _ _)
  normal := φ.isNormal

section Functions

variable {R : Type} [DecidableEq R]

/-- The map of a net into functions on a set of its points. -/
def restrict (a : R → NetPoint A) (K : Interval) :
    (A.alg K).Elements →ₗ[ℂ] (SubsetNet.alg R).Elements :=
  (evaluate (fun r => (a r).character K) fun r => (a r).normal K).toStarAlgHom.toAlgHom.toLinearMap

/-- Its values. -/
theorem value_restrict (a : R → NetPoint A) (K : Interval) (x : (A.alg K).Elements) (r : R) :
    SubsetNet.value r (restrict a K x) = (a r).character K x :=
  value_evaluate _ (fun r => (a r).normal K) x r

/-- It is compatible with embeddings. -/
theorem restrict_map (a : R → NetPoint A) {K L : Interval} (f : Interval.Emb K L)
    (x : (A.alg K).Elements) : restrict a L (A.map f x) = restrict a K x :=
  isCoordinates_value.ext fun r => by rw [value_restrict, value_restrict, (a r).natural]

/-- The bicoloured net of the functions on `R`, over a family of points of the two nets. -/
def functionDefect (a : R → NetPoint A) (b : R → NetPoint B) : BicolouredNet A B where
  alg _ := SubsetNet.alg R
  map _ := LinearMap.id
  white {K _} _ := restrict a K
  black {K _} _ := restrict b K
  map_oriented _ := isOrientedHom_of_comm (NormalStarAlgHom.id _) isCoordinates_value.comm _
  white_oriented _ := isOrientedHom_of_comm _ isCoordinates_value.comm _
  black_oriented _ := isOrientedHom_of_comm _ isCoordinates_value.comm _
  map_injective _ _ _ h := h
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  white_comp _ f x := (restrict_map a f x).symm
  black_comp _ f x := (restrict_map b f x).symm
  map_white _ _ _ := rfl
  map_black _ _ _ := rfl

/-- The points of a bicoloured net of functions. -/
def functionPoint (a : R → NetPoint A) (b : R → NetPoint B) (r : R) :
    DefectPoint (functionDefect a b) where
  character _ := SubsetNet.value r
  white := a r
  black := b r
  normal _ := isCoordinates_value.normal r
  natural _ _ := rfl
  natural_white _ x := value_restrict a _ x r
  natural_black _ x := value_restrict b _ x r

/-- They identify its algebras with functions. -/
theorem isPointDefect_functionPoint (a : R → NetPoint A) (b : R → NetPoint B) :
    IsPointDefect (functionPoint a b) :=
  ⟨fun _ => isCoordinates_value⟩

section Components

variable {S T : Type} {M N : VonNeumannAlgCat.{0}} {χ : S → (M.Elements →⋆ₐ[ℂ] ℂ)}
  {ψ : T → (N.Elements →⋆ₐ[ℂ] ℂ)} (hχ : IsCoordinates χ) (hψ : IsCoordinates ψ) {p : R → S}
  {q : R → T} (hpq : ∀ r s, p r = p s → q r = q s → r = s)

include hχ hψ hpq

/-- The projection to a point is the product of a function of each component. -/
theorem exists_coordProj_eq (r : R) : ∃ x y, DiagonalOperators.coordProj R r =
    multiply (fun r => χ (p r)) x * multiply (fun r => ψ (q r)) y := by
  obtain ⟨x, hx⟩ := hχ.exists_eq (fun s => delta (p r) s) 1 fun s =>
    (lp.norm_apply_le_norm two_ne_zero _ s).trans (norm_delta _).le
  obtain ⟨y, hy⟩ := hψ.exists_eq (fun t => delta (q r) t) 1 fun t =>
    (lp.norm_apply_le_norm two_ne_zero _ t).trans (norm_delta _).le
  refine ⟨x, y, ContinuousLinearMap.ext fun v => lp.ext (funext fun s => ?_)⟩
  rw [DiagonalOperators.coordProj_apply]
  show v r * (lp.single 2 r (1 : ℂ) : lp (fun _ : R => ℂ) 2) s =
    multiply (fun r => χ (p r)) x (multiply (fun r => ψ (q r)) y v) s
  rw [multiply_apply, multiply_apply, hx, hy]
  by_cases hs : s = r
  · rw [hs, delta_apply_self, delta_apply_self, lp.single_apply_self, mul_one, one_mul, one_mul]
  · rw [lp.single_apply_ne _ _ _ hs, mul_zero]
    by_cases hp : p s = p r
    · rw [delta_apply_ne fun hq => hs (hpq s r hp hq), zero_mul, mul_zero]
    · rw [delta_apply_ne hp, zero_mul]

/-- **Functions on a fibre product are generated by functions of the two components.** -/
theorem isGeneratedBy_functions :
    (SubsetNet.alg R).alg.IsGeneratedBy
      (Set.range (fun x => (evaluate (fun r => χ (p r)) (fun _ => hχ.normal _) x).1) ∪
        Set.range fun y => (evaluate (fun r => ψ (q r)) (fun _ => hψ.normal _) y).1) := by
  refine ⟨Set.union_subset (Set.range_subset_iff.2 fun x => (evaluate _ _ x).2)
    (Set.range_subset_iff.2 fun y => (evaluate _ _ y).2), fun Q hQ z hz => ?_⟩
  have hproj : ∀ r, DiagonalOperators.coordProj R r ∈ Q := fun r => by
    obtain ⟨x, y, h⟩ := exists_coordProj_eq hχ hψ hpq r
    rw [h]
    exact mul_mem (hQ (Or.inl ⟨x, rfl⟩)) (hQ (Or.inr ⟨y, rfl⟩))
  rw [← Q.commutant_commutant]
  exact mem_commutant_iff.2 fun y hy => DiagonalOperators.mul_comm_of_mem_diagonal
    (DiagonalOperators.mem_diagonal_iff_commute.2 fun r => mem_commutant_iff.1 hy _ (hproj r)) hz

end Components

end Functions

/-- A point of the fusion of two defects lies over a point of each. -/
structure IsFusionPoint {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}
    (φ : BicolouredNet.Fusion D E F) (d : DefectPoint D) (e : DefectPoint E) (f : DefectPoint F) :
    Prop where
  /-- It restricts to the point of the first. -/
  left : ∀ I x, f.character I (φ.left I x) = d.character I.leftPart x
  /-- It restricts to the point of the second. -/
  right : ∀ I y, f.character I (φ.right I y) = e.character I.rightPart y

namespace IsFusionPoint

variable {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}
  {φ : BicolouredNet.Fusion D E F} {d : DefectPoint D} {e : DefectPoint E} {f : DefectPoint F}
  {J : Interval}

/-- On the white half it is the white point of the first. -/
theorem white (h : IsFusionPoint φ d e f) (hJ : J.IsWhite) (x : (A.alg J).Elements) :
    f.white.character J x = d.white.character J x := by
  let I : BiInterval := ⟨⟨J.lo, 1, (J.lt.trans hJ.2).trans one_pos⟩, J.lt.trans hJ.2, one_pos, true⟩
  let g : BiInterval.WhiteEmb J I := .incl le_rfl hJ.2
  let g' : BiInterval.WhiteEmb J I.leftPart := .incl le_rfl hJ.2
  rw [← f.natural_white g, ← φ.left_white g g' fun _ => rfl, h.left, d.natural_white]

/-- On the black half it is the black point of the second. -/
theorem black (h : IsFusionPoint φ d e f) (hJ : J.IsBlack) (y : (C.alg J).Elements) :
    f.black.character J y = e.black.character J y := by
  let I : BiInterval := ⟨⟨-1, J.hi, (neg_one_lt_zero.trans hJ.1).trans J.lt⟩, neg_one_lt_zero,
    hJ.1.trans J.lt, true⟩
  let g : BiInterval.BlackEmb J I := .incl hJ.1 le_rfl
  let g' : BiInterval.BlackEmb J I.rightPart := .incl hJ.1 le_rfl
  rw [← f.natural_black g, ← φ.right_black g g' fun _ => rfl, h.right, e.natural_black]

end IsFusionPoint

section Horizontal

variable {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C} {W W' Y R : Type}

/-- A sector of functions as the first factor of a horizontal fusion. -/
def firstCoordinates (d : W → DefectPoint D₁) (e : W → DefectPoint E₁)
    (hw : ∀ w, (d w).white = (e w).white) (hb : ∀ w, (d w).black = (e w).black) :
    BimoduleCoordinates (pointSector d e hw hb).firstBimodule W where
  unitary := LinearIsometryEquiv.refl ℂ (GroupL2 W)
  left w := (d w).character standard.leftPart
  right w := (d w).black.character gluingInterval
  left_normal _ := (d _).normal _
  right_normal _ := (d _).black.normal _
  left_apply _ _ := rfl
  right_apply y v := congrArg (fun T : GroupL2 W →L[ℂ] GroupL2 W => T v)
    (multiply_congr fun w => (d w).black.natural toGluingBlack y)

/-- A sector of functions as the second factor of a horizontal fusion. -/
def secondCoordinates (d : W → DefectPoint D₂) (e : W → DefectPoint E₂)
    (hw : ∀ w, (d w).white = (e w).white) (hb : ∀ w, (d w).black = (e w).black) :
    BimoduleCoordinates (pointSector d e hw hb).secondBimodule W where
  unitary := LinearIsometryEquiv.refl ℂ (GroupL2 W)
  left w := (d w).white.character gluingInterval
  right w := (e w).character standard.rightPart
  left_normal _ := (d _).white.normal _
  right_normal _ := (e _).normal _
  left_apply y v := congrArg (fun T : GroupL2 W →L[ℂ] GroupL2 W => T v)
    (multiply_congr fun w => (d w).white.natural toGluingWhite y)
  right_apply y v := congrArg (fun T : GroupL2 W →L[ℂ] GroupL2 W => T v)
    (multiply_congr fun w => (e w).natural standard.rightPart.flip y)

variable {b : Y → NetPoint B} (hB : IsPointNet b) {d₁ : W → DefectPoint D₁}
  {e₁ : W → DefectPoint E₁} (hw₁ : ∀ w, (d₁ w).white = (e₁ w).white)
  (hb₁ : ∀ w, (d₁ w).black = (e₁ w).black) {d₂ : W' → DefectPoint D₂} {e₂ : W' → DefectPoint E₂}
  (hw₂ : ∀ w, (d₂ w).white = (e₂ w).white) (hb₂ : ∀ w, (d₂ w).black = (e₂ w).black)
  {j : W → Y} {j' : W' → Y} {p : R → W} {q : R → W'} (hj : ∀ w, (d₁ w).black = b (j w))
  (hj' : ∀ w, (d₂ w).white = b (j' w)) (hR : IsFibreProduct j j' p q)

/-- The gluing of two sectors of functions. -/
def pointGluing : Sector.Gluing (pointSector d₁ e₁ hw₁ hb₁) (pointSector d₂ e₂ hw₂ hb₂) where
  std := (hB.coordinates gluingInterval).standard
  product := fibreProduct (hB.coordinates gluingInterval) (firstCoordinates d₁ e₁ hw₁ hb₁)
    (secondCoordinates d₂ e₂ hw₂ hb₂) (fun w => by
      show (d₁ w).black.character gluingInterval = _
      rw [hj]) (fun w => by
      show (d₂ w).white.character gluingInterval = _
      rw [hj']) hR

/-- Multiplication on the first factor of a gluing. -/
theorem actsOnFirst_pointGluing {a : GroupL2 W →L[ℂ] GroupL2 W} {T : GroupL2 R →L[ℂ] GroupL2 R}
    {t : W → ℂ} (ha : ∀ v w, a v w = t w * v w) (hT : ∀ v r, T v r = t (p r) * v r) :
    (pointGluing hB hw₁ hb₁ hw₂ hb₂ hj hj' hR).ActsOnFirst a T := fun ξ ξ' η hξ =>
  lp.ext (funext fun r => by
    have h : ∀ w, coefficient (hB.coordinates gluingInterval) (firstCoordinates d₁ e₁ hw₁ hb₁) j
        ξ' w = t w * coefficient (hB.coordinates gluingInterval)
          (firstCoordinates d₁ e₁ hw₁ hb₁) j ξ w := fun w =>
      (congrArg (fun S : GroupL2 Y →L[ℂ] GroupL2 W => S (delta (j w)) w) hξ).trans (ha _ _)
    exact (hT _ r).trans ((mul_assoc _ _ _).symm.trans
      (congrArg (· * (show GroupL2 W' from η) (q r)) (h (p r)).symm)))

/-- Multiplication on the second factor of a gluing. -/
theorem actsOnSecond_pointGluing {a : GroupL2 W' →L[ℂ] GroupL2 W'}
    {T : GroupL2 R →L[ℂ] GroupL2 R} {t : W' → ℂ} (ha : ∀ v w, a v w = t w * v w)
    (hT : ∀ v r, T v r = t (q r) * v r) :
    (pointGluing hB hw₁ hb₁ hw₂ hb₂ hj hj' hR).ActsOnSecond a T := fun ξ η =>
  lp.ext (funext fun r => (hT _ r).trans ((mul_left_comm _ _ _).trans
    (congrArg (coefficient (hB.coordinates gluingInterval) (firstCoordinates d₁ e₁ hw₁ hb₁) j
      ξ (p r) * ·) (ha η (q r)).symm)))

include hB hj hj' hR in
/-- **Horizontal fusion of functions** is the fibre product over the points of the middle net. -/
theorem isHorizontalFusion_pointSector {F₁ F₂ : BicolouredNet A C}
    {φ : BicolouredNet.Fusion D₁ D₂ F₁} {ψ : BicolouredNet.Fusion E₁ E₂ F₂}
    {f₁ : R → DefectPoint F₁} {f₂ : R → DefectPoint F₂}
    (h₁ : ∀ r, IsFusionPoint φ (d₁ (p r)) (d₂ (q r)) (f₁ r))
    (h₂ : ∀ r, IsFusionPoint ψ (e₁ (p r)) (e₂ (q r)) (f₂ r))
    (hw : ∀ r, (f₁ r).white = (f₂ r).white) (hb : ∀ r, (f₁ r).black = (f₂ r).black) :
    Sector.IsHorizontalFusion φ ψ (pointSector d₁ e₁ hw₁ hb₁) (pointSector d₂ e₂ hw₂ hb₂)
      (pointSector f₁ f₂ hw hb) := by
  have first : ∀ {M : VonNeumannAlgCat.{0}} {N : VonNeumannAlgCat.{0}}
      (χ : W → (M.Elements →⋆ₐ[ℂ] ℂ)) (ω : R → (N.Elements →⋆ₐ[ℂ] ℂ)) (x y),
      (∀ r, ω r y = χ (p r) x) → (pointGluing hB hw₁ hb₁ hw₂ hb₂ hj hj' hR).ActsOnFirst
        (multiply χ x) (multiply ω y) := fun χ ω x y h =>
    actsOnFirst_pointGluing hB hw₁ hb₁ hw₂ hb₂ hj hj' hR (fun v w => multiply_apply χ x v w)
      fun v r => (multiply_apply ω y v r).trans (congrArg (· * v r) (h r))
  have second : ∀ {M : VonNeumannAlgCat.{0}} {N : VonNeumannAlgCat.{0}}
      (χ : W' → (M.Elements →⋆ₐ[ℂ] ℂ)) (ω : R → (N.Elements →⋆ₐ[ℂ] ℂ)) (x y),
      (∀ r, ω r y = χ (q r) x) → (pointGluing hB hw₁ hb₁ hw₂ hb₂ hj hj' hR).ActsOnSecond
        (multiply χ x) (multiply ω y) := fun χ ω x y h =>
    actsOnSecond_pointGluing hB hw₁ hb₁ hw₂ hb₂ hj hj' hR (fun v w => multiply_apply χ x v w)
      fun v r => (multiply_apply ω y v r).trans (congrArg (· * v r) (h r))
  exact ⟨pointGluing hB hw₁ hb₁ hw₂ hb₂ hj hj' hR, LinearIsometryEquiv.refl ℂ (GroupL2 R),
    fun J hJ x => first _ _ _ _ fun r => (h₁ r).white hJ x,
    fun J hJ y => second _ _ _ _ fun r => (h₁ r).black hJ y,
    fun I hI x => first _ _ _ _ fun r => (h₁ r).left I x,
    fun I hI y => second _ _ _ _ fun r => (h₁ r).right I y,
    fun I hI x => first _ _ _ _ fun r => (h₂ r).left I x,
    fun I hI y => second _ _ _ _ fun r => (h₂ r).right I y⟩

end Horizontal

section Restrict

variable {D : BicolouredNet A B} {R : Type} [DecidableEq R]

/-- The map of a bicoloured net into functions on a set of its points. -/
def restrictDefect (d : R → DefectPoint D) (I : BiInterval) :
    NormalStarAlgHom (D.alg I).alg (SubsetNet.alg R).alg :=
  evaluate (fun r => (d r).character I) fun r => (d r).normal I

/-- Its values. -/
theorem value_restrictDefect (d : R → DefectPoint D) (I : BiInterval) (x : (D.alg I).Elements)
    (r : R) : SubsetNet.value r (restrictDefect d I x) = (d r).character I x :=
  value_evaluate _ (fun r => (d r).normal I) x r

/-- It is compatible with embeddings. -/
theorem restrictDefect_map (d : R → DefectPoint D) {I J : BiInterval} (f : BiInterval.Emb I J)
    (x : (D.alg I).Elements) : restrictDefect d J (D.map f x) = restrictDefect d I x :=
  isCoordinates_value.ext fun r => by
    rw [value_restrictDefect, value_restrictDefect, (d r).natural]

/-- It is compatible with white intervals. -/
theorem restrictDefect_white {d : R → DefectPoint D} {a : R → NetPoint A}
    (ha : ∀ r, (d r).white = a r) {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I)
    (x : (A.alg K).Elements) : restrictDefect d I (D.white g x) = restrict a K x :=
  isCoordinates_value.ext fun r => by
    rw [value_restrictDefect, value_restrict, (d r).natural_white, ha]

/-- It is compatible with black intervals. -/
theorem restrictDefect_black {d : R → DefectPoint D} {b : R → NetPoint B}
    (hb : ∀ r, (d r).black = b r) {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I)
    (x : (B.alg K).Elements) : restrictDefect d I (D.black g x) = restrict b K x :=
  isCoordinates_value.ext fun r => by
    rw [value_restrictDefect, value_restrict, (d r).natural_black, hb]

end Restrict

section Fusion

variable {D : BicolouredNet A B} {E : BicolouredNet B C} {S T Y R : Type} [DecidableEq R]
  {d : S → DefectPoint D} (hD : IsPointDefect d) {e : T → DefectPoint E} (hE : IsPointDefect e)
  {b : Y → NetPoint B} (hB : IsPointNet b) {j : S → Y} {j' : T → Y} {p : R → S} {q : R → T}
  (hj : ∀ s, (d s).black = b (j s)) (hj' : ∀ t, (e t).white = b (j' t))
  (hR : IsFibreProduct j j' p q) {a : R → NetPoint A} {c : R → NetPoint C}
  (ha : ∀ r, (d (p r)).white = a r) (hc : ∀ r, (e (q r)).black = c r)

/-- **The fusion of two defects of functions** consists of the functions on the fibre product. -/
def functionFusion : BicolouredNet.Fusion D E (functionDefect a c) where
  left I := restrictDefect (fun r => d (p r)) I.leftPart
  right I := restrictDefect (fun r => e (q r)) I.rightPart
  left_natural _ f' _ x := restrictDefect_map _ f' x
  right_natural _ f' _ x := restrictDefect_map _ f' x
  left_white _ g' _ x := restrictDefect_white ha g' x
  right_black _ g' _ x := restrictDefect_black hc g' x
  generate I := isGeneratedBy_functions (hD.coordinates I.leftPart) (hE.coordinates I.rightPart)
    hR.ext
  realised := by
    refine ⟨_, _, isVacuum_pointSector hD, isVacuum_pointSector hE,
      pointGluing hB _ _ _ _ hj hj' hR, multiply SubsetNet.value,
      isCoordinates_value.standard.rep_injective, isNormalMap_multiply isCoordinates_value.normal,
      fun x => ?_, fun y => ?_⟩
    · exact actsOnFirst_pointGluing hB _ _ _ _ hj hj' hR (fun v w => multiply_apply _ x v w)
        fun v r => (multiply_apply _ _ v r).trans
          (congrArg (· * v r) (value_restrictDefect (fun r => d (p r)) _ x r))
    · exact actsOnSecond_pointGluing hB _ _ _ _ hj hj' hR (fun v w => multiply_apply _ y v w)
        fun v r => (multiply_apply _ _ v r).trans
          (congrArg (· * v r) (value_restrictDefect (fun r => e (q r)) _ y r))

end Fusion

end FurtherNotions.ConformalNets
