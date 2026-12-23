/-
A symmetric monoidal 3-category in which the unit has endomorphisms with 2-morphisms one way only.
-/
import Canon.HigherCat.Extension
import Canon.HigherCat.HoCat
import Canon.Lemmas.CobordismProgram.MonotoneSquareAdjoint
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.ExtensionFoldSegal
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.PrTensor.UnitValue
import Canon.TensorCat.TC.Presentation

/-!
# One-way 2-morphisms at the unit

The 2-category of the unit and the object `Z` whose 2-morphisms go up, with only identity
3-morphisms, is symmetric monoidal. Its 1-morphisms from the unit to itself are the idempotent
through `Z` and the identity, and there is a 2-morphism from the first to the second and none
back. So the morphisms from the identity into an endomorphism and those out of it differ.

## Main definitions and results

* `HigherFusion.DirectedUnit.gamma`: the functor from Segal's category.
* `HigherFusion.DirectedUnit.unit`, `HigherFusion.DirectedUnit.idempotent`: the unit and the
  idempotent.
* `HigherFusion.DirectedUnit.isEmpty_idHom_idempotent`,
  `HigherFusion.DirectedUnit.nonempty_to_idHom`: the 2-morphisms.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion.DirectedUnit

/-- The functor from Segal's category. -/
def gamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  monotoneSquareGamma true ⋙ extensionFunctor 2

theorem hasConstantPaths_gamma (m : SegalGamma) (K) : HasConstantPaths ((gamma.obj m).obj K) :=
  hasConstantPaths_discrete _

/-- The functor is a symmetric monoidal 3-fold Segal space. -/
theorem isSymmetricMonoidal_gamma : IsSymmetricMonoidal gamma :=
  ⟨fun m => isNFoldSegal_extension (fun _ => discrete_kanComplex _)
      ((isSymmetricMonoidal_monotoneSquareGamma true).1 m),
    fun m k => (isSymmetricMonoidal_monotoneSquareGamma true).2 m
      (op ((initFunctor 2).obj k.unop))⟩

/-- The 3-uple simplicial space. -/
abbrev space : NUpleSimplicialSpace.{0} 3 := gamma.obj (1 : ℕ)

/-- The diagram of a cell. -/
def diagram {i j : ℕ} (s : MonoidChain (monotoneSquares true i j) 1) : ZeroLineSquare i j :=
  (s.1 0 1).1

theorem diagram_ext {i j : ℕ} {s t : MonoidChain (monotoneSquares true i j) 1}
    (h : ∀ a b u v, (diagram s).val a b u v = (diagram t).val a b u v) : s = t :=
  MonoidChain.ext_one (Subtype.ext (ZeroLineSquare.ext
    (funext fun a => funext fun b => funext fun u => funext fun v => h a b u v)))

/-- The empty product. -/
def emptyProduct : (gamma.obj (0 : ℕ)).Obj :=
  (MonoidChain.ofList [] 0 : MonoidChain (monotoneSquares true 0 0) 0)

/-- The unit object. -/
def unit : space.Obj :=
  objMap (gamma.map (SegalGamma.unitHom (1 : ℕ))) emptyProduct

theorem isUnitObj_unit : TensorCat.IsUnitObj gamma unit :=
  ⟨isSymmetricMonoidal_gamma, emptyProduct, isEquivalentObj_self _ _⟩

/-- The truth value of an object. -/
def truth (x : space.Obj) : Bool :=
  (diagram (show MonoidChain (monotoneSquares true 0 0) 1 from x)).val 0 0 0 0

theorem truth_unit : truth unit = true := by
  decide +kernel

/-- The cell of a 1-morphism. -/
def cell {x y : space.Obj} (w : (space.homSpace x y).Obj) :
    MonoidChain (monotoneSquares true 1 0) 1 :=
  objMap (homSpaceArrow space x y) w

/-- The value of a 1-morphism. -/
def value {x y : space.Obj} (w : (space.homSpace x y).Obj) : Bool :=
  (diagram (cell w)).val 0 1 0 0

theorem value_idHom (x : space.Obj) : value (space.idHom x) = truth x := by
  rw [value, cell, objMap_homSpaceArrow_idHom]
  rfl

/-- The ends of a 1-morphism. -/
theorem cell_ends {x y : space.Obj} (w : (space.homSpace x y).Obj) :
    (diagram (cell w)).val 0 0 0 0 = truth x ∧ (diagram (cell w)).val 1 1 0 0 = truth y := by
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) w)
    (((hasConstantPaths_gamma _ _).tensor (hasConstantPaths_gamma _ _)).hoPullback_condition
      ((lift (space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 2)))
      ((lift (space.objPoint x) (space.objPoint y)).app (op (zeroIndex 2))))
  exact ⟨congrArg (fun p : _ × _ => truth p.1) h, congrArg (fun p : _ × _ => truth p.2) h⟩

/-- The idempotent through `Z`, as a cell. -/
def idempotentCell : MonoidChain (monotoneSquares true 1 0) 1 :=
  MonoidChain.ofList [⟨ZeroLineSquare.ofChain 0 (ZeroLineChain.alternating 1 true true false),
    monotoneSquares.mem_zero _⟩] 1

theorem exists_idempotent :
    ∃ w : (space.homSpace unit unit).Obj, cell w = idempotentCell := by
  obtain ⟨w, hw⟩ := hoPullback.exists_fst_app_eq
    ((lift (space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 2)))
    ((lift (space.objPoint unit) (space.objPoint unit)).app (op (zeroIndex 2)))
    idempotentCell (Prod.ext (diagram_ext (by decide +kernel)) (diagram_ext (by decide +kernel)))
  exact ⟨w, hw⟩

/-- The idempotent through `Z`. -/
def idempotent : (space.homSpace unit unit).Obj :=
  exists_idempotent.choose

theorem value_idempotent : value idempotent = false := by
  rw [value, idempotent, exists_idempotent.choose_spec]
  decide +kernel

/-- The cell of a cell of a space of 1-morphisms at any level. -/
def level {x y : space.Obj} (K : (Fin 2 → SimplexCategory)ᵒᵖ)
    (r : ((space.homSpace x y).obj K) _⦋0⦌) :
    MonoidChain (monotoneSquares true 1 (K.unop 0).len) 1 :=
  ((homSpaceArrow space x y).app K).app (op ⦋0⦌) r

theorem diagram_map {x y : space.Obj} {K K' : (Fin 2 → SimplexCategory)ᵒᵖ} (θ : K ⟶ K')
    (r : ((space.homSpace x y).obj K) _⦋0⦌) (a b : Fin 2) (u v : Fin ((K'.unop 0).len + 1)) :
    (diagram (level K' (((space.homSpace x y).map θ).app (op ⦋0⦌) r))).val a b u v =
      (diagram (level K r)).val a b ((θ.unop 0).toOrderHom u) ((θ.unop 0).toOrderHom v) :=
  congrArg (fun c => (diagram (show MonoidChain (monotoneSquares true 1 (K'.unop 0).len) 1 from
      c)).val a b u v)
    (congrArg (fun φ => φ.app (op ⦋0⦌) r) ((homSpaceArrow space x y).naturality θ))

/-- The cell of a degenerate image of a 1-morphism. -/
theorem diagram_objPoint {x y : space.Obj} (f : (space.homSpace x y).Obj)
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) (a b : Fin 2)
    (u v : Fin (((consFunctor 1).obj (⦋0⦌, K.unop) 0).len + 1)) :
    (diagram (level (op ((consFunctor 1).obj (⦋0⦌, K.unop)))
      ((((space.homSpace x y).objPoint f).app K).app (op ⦋0⦌) pointVertex))).val a b u v =
      (diagram (cell f)).val a b 0 0 := by
  have e : (((space.homSpace x y).objPoint f).app K).app (op ⦋0⦌) pointVertex =
      ((space.homSpace x y).map (toZero ((consFunctor 1).obj (⦋0⦌, K.unop))).op).app
          (op ⦋0⦌) f := by
    simp [objPoint, SSet.const, show (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 _ from
      Subsingleton.elim _ _]
    rfl
  rw [e]
  exact (diagram_map (toZero ((consFunctor 1).obj (⦋0⦌, K.unop))).op f a b u v).trans
    (congrArg₂ (fun i j => (diagram (cell f)).val a b i j) (Fin.fin_one_eq_zero _)
      (Fin.fin_one_eq_zero _))

/-- The ends of a 2-morphism, in cells. -/
theorem twoCell_ends {x y : space.Obj} {f g : (space.homSpace x y).Obj}
    (t : ((space.homSpace x y).homSpace f g).Obj) :
    ∃ s : MonoidChain (monotoneSquares true 1 1) 1,
      (diagram s).val 0 1 0 0 = value f ∧ (diagram s).val 0 1 1 1 = value g := by
  let H := space.homSpace x y
  have hH : ∀ K, HasConstantPaths (H.obj K) := fun K =>
    hasConstantPaths_homSpace space (hasConstantPaths_gamma _) x y K
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) t)
    (((hH _).tensor (hH _)).hoPullback_condition
      ((lift (H.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (H.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 1)))
      ((lift (H.objPoint f) (H.objPoint g)).app (op (zeroIndex 1))))
  let r := objMap (homSpaceArrow H f g) t
  refine ⟨level (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))) r, ?_, ?_⟩
  · exact (diagram_map (((consFunctor 1).map (X := (⦋0⦌, zeroIndex 1)) (Y := (⦋1⦌, zeroIndex 1))
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, 𝟙 _))).op r 0 1 0 0).symm.trans
      ((congrArg (fun p : _ × _ =>
        (diagram (level (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))) p.1)).val 0 1 0 0) h).trans
        (diagram_objPoint f (op (zeroIndex 1)) 0 1 0 0))
  · exact (diagram_map (((consFunctor 1).map (X := (⦋0⦌, zeroIndex 1)) (Y := (⦋1⦌, zeroIndex 1))
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, 𝟙 _))).op r 0 1 0 0).symm.trans
      ((congrArg (fun p : _ × _ =>
        (diagram (level (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))) p.2)).val 0 1 0 0) h).trans
        (diagram_objPoint g (op (zeroIndex 1)) 0 1 0 0))

/-- There is no 2-morphism from the identity of the unit to the idempotent. -/
theorem isEmpty_idHom_idempotent :
    IsEmpty ((space.homSpace unit unit).homSpace (space.idHom unit) idempotent).Obj := by
  refine ⟨fun t => ?_⟩
  obtain ⟨s, h₀, h₁⟩ := twoCell_ends t
  rw [value_idHom, truth_unit] at h₀
  rw [value_idempotent] at h₁
  have e := (s.1 0 1).2 0 1 0 1 (by decide)
  have a := (diagram s).and₂ 0 1 0 1 1 (by decide) le_rfl
  rw [h₁, Bool.and_false] at a
  change (diagram s).val 0 1 0 1 = (diagram s).val 0 1 0 0 at e
  rw [h₀] at e
  exact Bool.noConfusion (a.trans e)

/-- The chains of a pasting of a 1-morphism and the identity of its object. -/
def pastingChain (z f : Bool) (k : Fin 2) : ZeroLineChain 1 :=
  ZeroLineChain.alternating 1 z z (if k = 0 then f else z)

theorem pastingChain_ends (z f : Bool) : ∀ k a,
    (pastingChain z f k).val a a = (pastingChain z f 0).val a a := by
  revert z f
  decide +kernel

/-- The pasting of a 1-morphism and the identity of its object. -/
def pasting (z f : Bool) : ZeroLineSquare 1 1 :=
  ZeroLineSquare.ofChains (pastingChain z f) (pastingChain_ends z f)

theorem pasting_spec : ∀ z f : Bool, (z = false → f = false) →
    (∀ a b u v, u ≤ v → (pasting z f).val a b u v = (pasting z f).val a b u u) ∧
      (∀ a u v, (pasting z f).val a a u v = z) ∧
        (pasting z f).val 0 1 0 0 = f ∧ (pasting z f).val 1 0 0 0 = f ∧
          (pasting z f).val 0 1 1 1 = z ∧ (pasting z f).val 1 0 1 1 = z := by
  decide +kernel

/-- Every endomorphism of an object has a 2-morphism to the identity. -/
theorem nonempty_to_idHom {x : space.Obj} (w : (space.homSpace x x).Obj) :
    Nonempty ((space.homSpace x x).homSpace w (space.idHom x)).Obj := by
  let H := space.homSpace x x
  obtain ⟨e₀, e₁⟩ := cell_ends w
  have hle : truth x = false → value w = false := fun hx => by
    have a := (diagram (cell w)).and₁ 0 0 1 0 0 le_rfl (by decide)
    rw [e₀, hx, Bool.false_and] at a
    exact a.symm
  obtain ⟨hmem, hd, h₀, h₀', h₁, h₁'⟩ := pasting_spec (truth x) (value w) hle
  let s : MonoidChain (monotoneSquares true 1 1) 1 :=
    MonoidChain.ofList [⟨pasting (truth x) (value w), hmem⟩] 1
  have hs : diagram s = pasting (truth x) (value w) :=
    congrArg Subtype.val (MonoidChain.ofList_one_entry _)
  have side : ∀ (t : MonoidChain (monotoneSquares true 0 1) 1),
      (∀ u v, (diagram t).val 0 0 u v = truth x) →
      t = ((space.objPoint x).app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌)
        pointVertex := fun t ht => diagram_ext fun a b u v => by
    obtain rfl : a = 0 := Fin.fin_one_eq_zero a
    obtain rfl : b = 0 := Fin.fin_one_eq_zero b
    exact (ht u v).trans rfl
  obtain ⟨r, hr⟩ := hoPullback.exists_fst_app_eq
    ((lift (space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app
        (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))))
    ((lift (space.objPoint x) (space.objPoint x)).app
        (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))))
    s (Prod.ext
      (side _ fun u v => (congrArg (fun d => d.val 0 0 u v) hs).trans (hd 0 u v))
      (side _ fun u v => (congrArg (fun d => d.val 1 1 u v) hs).trans (hd 1 u v)))
  have inj := hoPullback.fst_app_injective
    (((hasConstantPaths_gamma _ _).tensor (hasConstantPaths_gamma _ _)))
    ((lift (space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app
        (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))))
    ((lift (space.objPoint x) (space.objPoint x)).app
        (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))))
  have id_val : ∀ a b, (diagram (cell (space.idHom x))).val a b 0 0 = truth x := fun a b => by
    rw [cell, objMap_homSpaceArrow_idHom]
    rfl
  have col : ∀ k : Fin 2, ∀ a b : Fin 2,
      (diagram (level (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)))
      ((H.map ((consFunctor 1).map (X := (⦋0⦌, zeroIndex 1)) (Y := (⦋1⦌, zeroIndex 1))
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ k, 𝟙 _)).op).app (op ⦋0⦌) r))).val a b 0 0 =
      (pasting (truth x) (value w)).val a b k k := fun k a b =>
    (diagram_map ((consFunctor 1).map (X := (⦋0⦌, zeroIndex 1)) (Y := (⦋1⦌, zeroIndex 1))
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ k, 𝟙 _)).op r a b 0 0).trans
      ((congrArg (fun c => (diagram (show MonoidChain (monotoneSquares true 1 1) 1 from c)).val
        a b k k) hr).trans (congrArg (fun d : ZeroLineSquare 1 1 => d.val a b k k) hs))
  obtain ⟨t, -⟩ := hoPullback.exists_fst_app_eq
    ((lift (H.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (H.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 1)))
    ((lift (H.objPoint w) (H.objPoint (space.idHom x))).app (op (zeroIndex 1)))
    r (Prod.ext
      (inj (diagram_ext fun a b u v => by
        obtain rfl : u = 0 := Fin.fin_one_eq_zero u
        obtain rfl : v = 0 := Fin.fin_one_eq_zero v
        refine (col 0 a b).trans (Eq.trans ?_ (diagram_objPoint w (op (zeroIndex 1)) a b 0 0).symm)
        fin_cases a <;> fin_cases b
        · exact (hd _ _ _).trans e₀.symm
        · exact h₀
        · exact h₀'.trans ((diagram (cell w)).symm₁ 0 1 0 0)
        · exact (hd _ _ _).trans e₁.symm))
      (inj (diagram_ext fun a b u v => by
        obtain rfl : u = 0 := Fin.fin_one_eq_zero u
        obtain rfl : v = 0 := Fin.fin_one_eq_zero v
        refine (col 1 a b).trans (Eq.trans ?_
          ((diagram_objPoint (space.idHom x) (op (zeroIndex 1)) a b 0 0).trans (id_val a b)).symm)
        fin_cases a <;> fin_cases b
        · exact hd _ _ _
        · exact h₁
        · exact h₁'
        · exact hd _ _ _)))
  exact ⟨t⟩

/-- The category of morphisms from the identity to the idempotent is empty. -/
theorem isEmpty_hoCat_idempotent :
    IsEmpty (hoCat ((space.homSpace unit unit).homSpace (space.idHom unit) idempotent)) := by
  have key : ∀ {X : NUpleSimplicialSpace.{0} 1}, IsEmpty X.Obj → IsEmpty (hoCat X) :=
    fun {X} h => ⟨fun z => h.false z.as⟩
  exact key isEmpty_idHom_idempotent

/-- The category of morphisms from an endomorphism to the identity is not empty. -/
theorem nonempty_hoCat_to_idHom {x : space.Obj} (w : (space.homSpace x x).Obj) :
    Nonempty (hoCat ((space.homSpace x x).homSpace w (space.idHom x))) := by
  have key : ∀ {X : NUpleSimplicialSpace.{0} 1}, Nonempty X.Obj → Nonempty (hoCat X) :=
    fun {X} h => h.map hoCat.mk
  exact key (nonempty_to_idHom w)

end HigherFusion.DirectedUnit

end
