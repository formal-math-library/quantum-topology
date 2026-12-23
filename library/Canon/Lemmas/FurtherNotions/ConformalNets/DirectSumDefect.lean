/-
The direct sum of two defects is a defect.
-/
import Canon.ConformalNet.Defect
import Canon.Lemmas.FurtherNotions.VonNeumann.DirectSum

/-!
# Direct sums of defects

The direct sum of two functors on bicoloured intervals that extend the same two nets is formed
interval by interval. It satisfies the axioms of a defect when the two functors do.

## Main results

* `FurtherNotions.ConformalNets.isDefect_sumDefect`: the direct sum of two defects is a defect.
-/

open VonNeumannAlgebra ConformalNet FurtherNotions.DirectSum
open TomitaTakesaki.BlockSum hiding diagHom

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The direct sum of two von Neumann algebras with their spaces. -/
def sumCat (M N : VonNeumannAlgCat.{0}) : VonNeumannAlgCat.{0} :=
  ⟨Column M.space N.space, sumAlgebra M.alg N.alg⟩

/-- The first component of an element of the direct sum. -/
def first (M N : VonNeumannAlgCat.{0}) : (sumCat M N).Elements →⋆ₐ[ℂ] M.Elements :=
  firstHom M.alg N.alg

/-- The second component of an element of the direct sum. -/
def second (M N : VonNeumannAlgCat.{0}) : (sumCat M N).Elements →⋆ₐ[ℂ] N.Elements :=
  secondHom M.alg N.alg

variable {L M N M' N' : VonNeumannAlgCat.{0}}

/-- A pair of linear maps, as a linear map into the direct sum. -/
def pairMap (φ : L.Elements →ₗ[ℂ] M.Elements) (ψ : L.Elements →ₗ[ℂ] N.Elements) :
    L.Elements →ₗ[ℂ] (sumCat M N).Elements where
  toFun x := sumEquiv M.alg N.alg (φ x, ψ x)
  map_add' x y := by
    rw [map_add, map_add]
    exact map_add (sumEquiv M.alg N.alg) (φ x, ψ x) (φ y, ψ y)
  map_smul' c x := by
    rw [map_smul, map_smul]
    exact map_smul (sumEquiv M.alg N.alg) c (φ x, ψ x)

/-- The first component of a pair of maps. -/
@[simp] theorem first_pairMap (φ : L.Elements →ₗ[ℂ] M.Elements)
    (ψ : L.Elements →ₗ[ℂ] N.Elements) (x : L.Elements) : first M N (pairMap φ ψ x) = φ x :=
  firstHom_sumEquiv _

/-- The second component of a pair of maps. -/
@[simp] theorem second_pairMap (φ : L.Elements →ₗ[ℂ] M.Elements)
    (ψ : L.Elements →ₗ[ℂ] N.Elements) (x : L.Elements) : second M N (pairMap φ ψ x) = ψ x :=
  secondHom_sumEquiv _

/-- An element of the direct sum is determined by its components. -/
theorem ext_sumCat {y z : (sumCat M N).Elements} (h₁ : first M N y = first M N z)
    (h₂ : second M N y = second M N z) : y = z := sum_ext h₁ h₂

/-- A pair of homomorphisms, or of antihomomorphisms, is one. -/
theorem isOrientedHom_pairMap {p : Prop} {φ : L.Elements →ₗ[ℂ] M.Elements}
    {ψ : L.Elements →ₗ[ℂ] N.Elements} (h : IsOrientedHom p φ) (h' : IsOrientedHom p ψ) :
    IsOrientedHom p (pairMap φ ψ) where
  map_one := ext_sumCat (by simpa using h.map_one) (by simpa using h'.map_one)
  map_star x := ext_sumCat (by simpa [map_star] using h.map_star x)
    (by simpa [map_star] using h'.map_star x)
  map_mul hp x y := ext_sumCat (by simpa using h.map_mul hp x y)
    (by simpa using h'.map_mul hp x y)
  map_mul_rev hp x y := ext_sumCat (by simpa using h.map_mul_rev hp x y)
    (by simpa using h'.map_mul_rev hp x y)
  normal := isNormalMap_diagHom h.normal h'.normal

/-- A homomorphism or antihomomorphism after the passage to the first component. -/
theorem isOrientedHom_comp_first {p : Prop} {φ : M.Elements →ₗ[ℂ] M'.Elements}
    (h : IsOrientedHom p φ) : IsOrientedHom p (φ ∘ₗ (first M N).toAlgHom.toLinearMap) where
  map_one := (congrArg φ (map_one (first M N))).trans h.map_one
  map_star x := (congrArg φ (map_star (first M N) x)).trans (h.map_star _)
  map_mul hp x y := (congrArg φ (map_mul (first M N) x y)).trans (h.map_mul hp _ _)
  map_mul_rev hp x y := (congrArg φ (map_mul (first M N) x y)).trans (h.map_mul_rev hp _ _)
  normal := h.normal.comp_map isNormalMap_firstHom

/-- A homomorphism or antihomomorphism after the passage to the second component. -/
theorem isOrientedHom_comp_second {p : Prop} {φ : N.Elements →ₗ[ℂ] M'.Elements}
    (h : IsOrientedHom p φ) : IsOrientedHom p (φ ∘ₗ (second M N).toAlgHom.toLinearMap) where
  map_one := (congrArg φ (map_one (second M N))).trans h.map_one
  map_star x := (congrArg φ (map_star (second M N) x)).trans (h.map_star _)
  map_mul hp x y := (congrArg φ (map_mul (second M N) x y)).trans (h.map_mul hp _ _)
  map_mul_rev hp x y := (congrArg φ (map_mul (second M N) x y)).trans (h.map_mul_rev hp _ _)
  normal := h.normal.comp_map isNormalMap_secondHom

variable {A B : Net} (D E : BicolouredNet A B)

/-- The direct sum of two functors on bicoloured intervals that extend the same two nets. -/
def sumDefect : BicolouredNet A B where
  alg I := sumCat (D.alg I) (E.alg I)
  map f := pairMap (D.map f ∘ₗ (first _ _).toAlgHom.toLinearMap)
    (E.map f ∘ₗ (second _ _).toAlgHom.toLinearMap)
  white g := pairMap (D.white g) (E.white g)
  black g := pairMap (D.black g) (E.black g)
  map_oriented f := isOrientedHom_pairMap (isOrientedHom_comp_first (D.map_oriented f))
    (isOrientedHom_comp_second (E.map_oriented f))
  white_oriented g := isOrientedHom_pairMap (D.white_oriented g) (E.white_oriented g)
  black_oriented g := isOrientedHom_pairMap (D.black_oriented g) (E.black_oriented g)
  map_injective f x y h := ext_sumCat
    (D.map_injective f (by simpa using congrArg (first _ _) h))
    (E.map_injective f (by simpa using congrArg (second _ _) h))
  map_id I x := ext_sumCat (by simp [D.map_id]) (by simp [E.map_id])
  map_comp g f x := ext_sumCat (by simp [D.map_comp]) (by simp [E.map_comp])
  white_comp g f x := ext_sumCat (by simp [D.white_comp]) (by simp [E.white_comp])
  black_comp g f x := ext_sumCat (by simp [D.black_comp]) (by simp [E.black_comp])
  map_white f g x := ext_sumCat (by simp [D.map_white]) (by simp [E.map_white])
  map_black f g x := ext_sumCat (by simp [D.map_black]) (by simp [E.map_black])

/-- The projection to the first summand. -/
def toFirst (I : BiInterval) : ((sumDefect D E).alg I).Elements →⋆ₐ[ℂ] (D.alg I).Elements :=
  first _ _

/-- The projection to the second summand. -/
def toSecond (I : BiInterval) : ((sumDefect D E).alg I).Elements →⋆ₐ[ℂ] (E.alg I).Elements :=
  second _ _

/-- The two projections identify the algebras of the direct sum with the products. -/
theorem bijective_toFirst_toSecond (I : BiInterval) :
    Function.Bijective fun x => (toFirst D E I x, toSecond D E I x) :=
  (sumEquiv (D.alg I).alg (E.alg I).alg).symm.bijective

variable {D E} {K : Interval} {I J : BiInterval}

/-- An element of the direct sum is determined by its projections. -/
theorem ext_sumDefect {x y : ((sumDefect D E).alg I).Elements}
    (h₁ : toFirst D E I x = toFirst D E I y) (h₂ : toSecond D E I x = toSecond D E I y) : x = y :=
  ext_sumCat h₁ h₂

/-- The first projection is natural. -/
@[simp] theorem toFirst_map (f : BiInterval.Emb I J) (x : ((sumDefect D E).alg I).Elements) :
    toFirst D E J ((sumDefect D E).map f x) = D.map f (toFirst D E I x) := first_pairMap _ _ _

/-- The second projection is natural. -/
@[simp] theorem toSecond_map (f : BiInterval.Emb I J) (x : ((sumDefect D E).alg I).Elements) :
    toSecond D E J ((sumDefect D E).map f x) = E.map f (toSecond D E I x) := second_pairMap _ _ _

/-- The first projection on white intervals. -/
@[simp] theorem toFirst_white (g : BiInterval.WhiteEmb K I) (x : (A.alg K).Elements) :
    toFirst D E I ((sumDefect D E).white g x) = D.white g x := first_pairMap _ _ _

/-- The second projection on white intervals. -/
@[simp] theorem toSecond_white (g : BiInterval.WhiteEmb K I) (x : (A.alg K).Elements) :
    toSecond D E I ((sumDefect D E).white g x) = E.white g x := second_pairMap _ _ _

/-- The first projection on black intervals. -/
@[simp] theorem toFirst_black (g : BiInterval.BlackEmb K I) (x : (B.alg K).Elements) :
    toFirst D E I ((sumDefect D E).black g x) = D.black g x := first_pairMap _ _ _

/-- The second projection on black intervals. -/
@[simp] theorem toSecond_black (g : BiInterval.BlackEmb K I) (x : (B.alg K).Elements) :
    toSecond D E I ((sumDefect D E).black g x) = E.black g x := second_pairMap _ _ _

/-- Strong additivity of a direct sum, in terms of the components. -/
theorem isGeneratedBy_sumDefect {Y : Type} (f : BiInterval.Emb I J)
    (φ : Y → ((sumDefect D E).alg J).Elements)
    (h : (D.alg J).alg.IsGeneratedBy (Set.range (fun x => (D.map f x).1) ∪
      Set.range fun y => (toFirst D E J (φ y)).1))
    (h' : (E.alg J).alg.IsGeneratedBy (Set.range (fun x => (E.map f x).1) ∪
      Set.range fun y => (toSecond D E J (φ y)).1)) :
    ((sumDefect D E).alg J).alg.IsGeneratedBy
      (Set.range (fun x => ((sumDefect D E).map f x).1) ∪ Set.range fun y => (φ y).1) := by
  have hm : ∀ (x : (D.alg I).Elements) (y : (E.alg I).Elements),
      ((sumDefect D E).map f (sumEquiv _ _ (x, y))).1 = diagHom _ _ (D.map f x, E.map f y) :=
    fun x y => congrArg (diagHom _ _) (Prod.ext
      (congrArg (fun z => (D.map f z).1) (firstHom_sumEquiv (x, y)))
      (congrArg (fun z => (E.map f z).1) (secondHom_sumEquiv (x, y))))
  refine isGeneratedBy_sumAlgebra h h' ?_ (Or.inl ⟨sumEquiv _ _ (1, 0), ?_⟩) ?_ ?_
  · exact Set.union_subset (Set.range_subset_iff.2 fun x => ((sumDefect D E).map f x).2)
      (Set.range_subset_iff.2 fun y => (φ y).2)
  · exact (hm 1 0).trans (congrArg (diagHom _ _)
      (Prod.ext (congrArg Subtype.val (D.map_oriented f).map_one)
        (congrArg Subtype.val (map_zero (E.map f)))))
  · rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact ⟨_, Or.inl ⟨_, hm x 0⟩⟩
    · exact ⟨_, Or.inr ⟨y, (diagHom_components (φ y)).symm⟩⟩
  · rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact ⟨_, Or.inl ⟨_, hm 0 x⟩⟩
    · exact ⟨_, Or.inr ⟨y, (diagHom_components (φ y)).symm⟩⟩

/-- The vacuum sector axiom of a direct sum. -/
theorem extendsToDouble_pairMap {J K : Interval} {φ : (A.alg J).Elements →ₗ[ℂ] M.Elements}
    {ψ : (A.alg J).Elements →ₗ[ℂ] N.Elements} {s t : Interval.Emb J K}
    (h : A.ExtendsToDouble M φ s t) (h' : A.ExtendsToDouble N ψ s t) :
    A.ExtendsToDouble (sumCat M N) (pairMap φ ψ) s t := by
  obtain ⟨S, Φ, hΦ, hs, ht⟩ := h
  obtain ⟨T, Ψ, hΨ, hs', ht'⟩ := h'
  refine ⟨sumStandardForm S T, (diagHom _ _).comp (Φ.prod Ψ), isNormalMap_diagHom hΦ hΨ,
    fun x => congrArg (diagHom _ _) (Prod.ext ?_ ?_),
    fun x => congrArg (diagHom _ _) (Prod.ext ?_ ?_)⟩
  · exact (hs x).trans (congrArg S.rep (first_pairMap φ ψ x).symm)
  · exact (hs' x).trans (congrArg T.rep (second_pairMap φ ψ x).symm)
  · exact (ht x).trans (congrArg (fun y => (S.right y).unop) (first_pairMap φ ψ x).symm)
  · exact (ht' x).trans (congrArg (fun y => (T.right y).unop) (second_pairMap φ ψ x).symm)

/-- **The direct sum of two defects is a defect.** -/
theorem isDefect_sumDefect (hD : D.IsDefect) (hE : E.IsDefect) : (sumDefect D E).IsDefect where
  locality_white f g hd x y := ext_sumDefect
    (by simpa using hD.locality_white f g hd _ y) (by simpa using hE.locality_white f g hd _ y)
  locality_black f g hd x y := ext_sumDefect
    (by simpa using hD.locality_black f g hd _ y) (by simpa using hE.locality_black f g hd _ y)
  locality_white_white f g hd x y := ext_sumDefect
    (by simpa using hD.locality_white_white f g hd x y)
    (by simpa using hE.locality_white_white f g hd x y)
  locality_black_black f g hd x y := ext_sumDefect
    (by simpa using hD.locality_black_black f g hd x y)
    (by simpa using hE.locality_black_black f g hd x y)
  locality_white_black f g x y := ext_sumDefect
    (by simpa using hD.locality_white_black f g x y)
    (by simpa using hE.locality_white_black f g x y)
  additivity {_ J _} f g hc := by
    refine isGeneratedBy_sumDefect f _ ?_ ?_
    · have h := Function.Surjective.range_comp
        (fun x => ((bijective_toFirst_toSecond D E J).2 (x, 0)).imp fun _ => congrArg Prod.fst)
        fun x => (D.map g x).1
      simpa [← h, Function.comp_def] using hD.additivity f g hc
    · have h := Function.Surjective.range_comp
        (fun x => ((bijective_toFirst_toSecond D E J).2 (0, x)).imp fun _ => congrArg Prod.snd)
        fun x => (E.map g x).1
      simpa [← h, Function.comp_def] using hE.additivity f g hc
  additivity_white f g hc := isGeneratedBy_sumDefect f _
    (by simpa using hD.additivity_white f g hc) (by simpa using hE.additivity_white f g hc)
  additivity_black f g hc := isGeneratedBy_sumDefect f _
    (by simpa using hD.additivity_black f g hc) (by simpa using hE.additivity_black f g hc)
  vacuumSectorLo I _ h h' hI := extendsToDouble_pairMap (hD.vacuumSectorLo I h h' hI)
    (hE.vacuumSectorLo I h h' hI)
  vacuumSectorHi I _ h h' hI := extendsToDouble_pairMap (hD.vacuumSectorHi I h h' hI)
    (hE.vacuumSectorHi I h h' hI)

end FurtherNotions.ConformalNets
