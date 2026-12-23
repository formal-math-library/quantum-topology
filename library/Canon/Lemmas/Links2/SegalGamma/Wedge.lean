import Canon.Published2.SegalGamma.Wedge
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The universal property of the wedge of finite pointed sets

The wedge of a finite family of objects of Segal's category `Γ` is its coproduct.

## Main definitions

* `Published2.SegalGamma.wedgeIncl m i`: the inclusion of the member `m i` in the wedge.
* `Published2.SegalGamma.wedgeHomEquiv m n`: the universal property of the wedge.
* `Published2.SegalGamma.wedgeAdjunction k`: the wedge is left adjoint to the diagonal functor.
-/

open CategoryTheory HigherCat

namespace Published2.SegalGamma

variable {k : ℕ}

/-- The inclusion of the member `⟨m_i⟩` of a finite family of objects of `Γ` in the wedge of the
family: the base point goes to the base point, and the element number `y` of `⟨m_i⟩` goes to the
element number `m_1 + ⋯ + m_{i-1} + y` of the wedge. -/
def wedgeIncl (m : Fin k → SegalGamma) (i : Fin k) : m i ⟶ (wedge k).obj m :=
  SegalGamma.ofFun fun y => (finSigmaFinEquiv (n := m) ⟨i, y⟩).succ

/-- The universal property of the wedge in Segal's category `Γ`: a pointed map `f` out of the
wedge of `⟨m_1⟩, …, ⟨m_k⟩` is the same as a family of pointed maps out of the members, the
restrictions of `f` along the inclusions. -/
def wedgeHomEquiv (m : Fin k → SegalGamma) (n : SegalGamma) :
    ((wedge k).obj m ⟶ n) ≃ ∀ i, m i ⟶ n where
  toFun f i := wedgeIncl m i ≫ f
  invFun g := SegalGamma.ofFun fun x =>
    (g (finSigmaFinEquiv (n := m).symm x).1).hom.toFun (finSigmaFinEquiv (n := m).symm x).2.succ
  left_inv f := SegalGamma.hom_ext (Fin.cases f.hom.map_point.symm fun x =>
    congrArg (fun z => f.hom.toFun (Fin.succ z)) ((finSigmaFinEquiv (n := m)).apply_symm_apply x))
  right_inv g := funext fun i => SegalGamma.hom_ext (Fin.cases (g i).hom.map_point.symm fun y =>
    congrArg (fun p : Σ i, Fin (m i) => (g p.1).hom.toFun p.2.succ)
      ((finSigmaFinEquiv (n := m)).symm_apply_apply ⟨i, y⟩))

/-- The map out of the wedge given by a family of maps restricts to the members of the family. -/
@[reassoc (attr := simp)]
theorem wedgeIncl_comp_wedgeHomEquiv_symm (m : Fin k → SegalGamma) (n : SegalGamma)
    (g : ∀ i, m i ⟶ n) (i : Fin k) : wedgeIncl m i ≫ (wedgeHomEquiv m n).symm g = g i :=
  congrFun ((wedgeHomEquiv m n).apply_symm_apply g) i

/-- The inclusions of the members in the wedge are natural. -/
@[reassoc (attr := simp)]
theorem wedgeIncl_comp_map {m n : Fin k → SegalGamma} (f : m ⟶ n) (i : Fin k) :
    wedgeIncl m i ≫ (wedge k).map f = f i ≫ wedgeIncl n i :=
  SegalGamma.hom_ext <| Fin.cases
    (congrArg (wedgeIncl n i).hom.toFun (f i).hom.map_point).symm fun y =>
      congrArg (fun p : Σ i, Fin (m i) => (wedgeIncl n p.1).hom.toFun ((f p.1).hom.toFun p.2.succ))
        ((finSigmaFinEquiv (n := m)).symm_apply_apply ⟨i, y⟩)

/-- The wedge functor of Segal's category `Γ` is left adjoint to the diagonal functor, which sends
`⟨n⟩` to the constant family `⟨n⟩, …, ⟨n⟩`: the wedge of a family is its coproduct. -/
def wedgeAdjunction (k : ℕ) : wedge k ⊣ Functor.pi' fun _ : Fin k => 𝟭 SegalGamma :=
  Adjunction.mkOfHomEquiv
    { homEquiv := wedgeHomEquiv
      homEquiv_naturality_left_symm := fun {m m' n} f g =>
        (wedgeHomEquiv m n).injective <| funext fun i => by
          change wedgeIncl m i ≫ (wedgeHomEquiv m n).symm (fun i => f i ≫ g i) =
            wedgeIncl m i ≫ (wedge k).map f ≫ (wedgeHomEquiv m' n).symm g
          rw [wedgeIncl_comp_wedgeHomEquiv_symm, wedgeIncl_comp_map_assoc]
          exact congrArg (f i ≫ ·) (wedgeIncl_comp_wedgeHomEquiv_symm m' n g i).symm
      homEquiv_naturality_right := fun {m n n'} f g => funext fun i =>
        (Category.assoc (wedgeIncl m i) f g).symm }

end Published2.SegalGamma
