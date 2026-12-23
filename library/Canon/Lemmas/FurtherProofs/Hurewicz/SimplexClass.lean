/-
Classes of simplices in chains modulo boundaries.
-/
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# The class of a simplex

An `n`-simplex of a simplicial set has a class in the group of `n`-chains modulo boundaries.  The
homology in degree `n` is the subgroup of classes with boundary zero.
-/

open CategoryTheory Simplicial

namespace CoherentPoint

variable {K L : SSet.{0}} {n : ℕ}

/-- The class of an `n`-simplex in the group of `n`-chains modulo boundaries. -/
noncomputable def simplexClass (y : K _⦋n⦌) :
    (K.chainComplex (AddCommGrpCat.of ℤ)).opcycles n :=
  (K.chainComplex (AddCommGrpCat.of ℤ)).pOpcycles n
    ((K.ιChainComplex (R := AddCommGrpCat.of ℤ) y) (1 : ℤ))

/-- The value of a sum of maps of abelian groups. -/
theorem sum_zsmul_apply {A B : AddCommGrpCat.{0}} {ι : Type*} (s : Finset ι) (c : ι → ℤ)
    (f : ι → (A ⟶ B)) (a : A) : (∑ i ∈ s, c i • f i) a = ∑ i ∈ s, c i • f i a :=
  map_sum ((AddMonoidHom.eval a).comp
    (AddCommGrpCat.homAddEquiv (M := A) (N := B)).toAddMonoidHom) (fun i => c i • f i) s

/-- The boundary of a simplex as an element of the group of chains. -/
theorem d_ιChainComplex (z : K _⦋n + 1⦌) :
    (K.chainComplex (AddCommGrpCat.of ℤ)).d (n + 1) n
      ((K.ιChainComplex (R := AddCommGrpCat.of ℤ) z) (1 : ℤ)) =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          (K.ιChainComplex (R := AddCommGrpCat.of ℤ) (K.δ i z)) (1 : ℤ) :=
  (ConcreteCategory.congr_hom (K.ιChainComplex_d (R := AddCommGrpCat.of ℤ) z) (1 : ℤ)).trans
    (sum_zsmul_apply _ _ _ _)

/-- The alternating sum of the classes of the faces of a simplex is zero. -/
theorem sum_simplexClass (z : K _⦋n + 1⦌) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • simplexClass (K.δ i z) = 0 := by
  have h := congrArg ((K.chainComplex (AddCommGrpCat.of ℤ)).pOpcycles n) (d_ιChainComplex z)
  rw [map_sum] at h
  simp only [map_zsmul] at h
  refine h.symm.trans ?_
  exact ConcreteCategory.congr_hom
    ((K.chainComplex (AddCommGrpCat.of ℤ)).d_pOpcycles (n + 1) n) _

/-- The boundary of the class of a simplex. -/
theorem fromOpcycles_simplexClass (y : K _⦋n + 1⦌) :
    (K.chainComplex (AddCommGrpCat.of ℤ)).fromOpcycles (n + 1) n (simplexClass y) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (K.ιChainComplex (R := AddCommGrpCat.of ℤ) (K.δ i y)) (1 : ℤ) :=
  (ConcreteCategory.congr_hom
    ((K.chainComplex (AddCommGrpCat.of ℤ)).p_fromOpcycles (n + 1) n) _).trans (d_ιChainComplex y)

/-- The classes of simplices are natural. -/
theorem opcyclesMap_simplexClass (f : K ⟶ L) (y : K _⦋n⦌) :
    HomologicalComplex.opcyclesMap (SSet.chainComplexMap f (AddCommGrpCat.of ℤ)) n
      (simplexClass y) = simplexClass (f.app _ y) := by
  refine (ConcreteCategory.congr_hom (HomologicalComplex.p_opcyclesMap
    (SSet.chainComplexMap f (AddCommGrpCat.of ℤ)) n) _).trans ?_
  exact congrArg ((L.chainComplex (AddCommGrpCat.of ℤ)).pOpcycles n)
    (ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f _ _ f (AddCommGrpCat.of ℤ) y) (1 : ℤ))

/-- A function on simplices extends to the group of chains. -/
theorem exists_chain_hom {G : Type} [AddCommGroup G] (θ : K _⦋n⦌ → G) :
    ∃ φ : (K.chainComplex (AddCommGrpCat.of ℤ)).X n ⟶ AddCommGrpCat.of G,
      ∀ y, K.ιChainComplex y ≫ φ = AddCommGrpCat.ofHom (zmultiplesHom G (θ y)) :=
  let c : Limits.Cofan fun _ : K _⦋n⦌ => AddCommGrpCat.of ℤ :=
    Limits.Cofan.mk (AddCommGrpCat.of G) fun y => AddCommGrpCat.ofHom (zmultiplesHom G (θ y))
  ⟨(K.isColimitChainComplexXCofan (AddCommGrpCat.of ℤ) n).desc c, fun y =>
    (K.isColimitChainComplexXCofan (AddCommGrpCat.of ℤ) n).fac c ⟨y⟩⟩

/-- The value of the extended function at a simplex. -/
theorem chain_hom_apply {G : Type} [AddCommGroup G] {θ : K _⦋n⦌ → G}
    {φ : (K.chainComplex (AddCommGrpCat.of ℤ)).X n ⟶ AddCommGrpCat.of G}
    (hφ : ∀ y, K.ιChainComplex y ≫ φ = AddCommGrpCat.ofHom (zmultiplesHom G (θ y))) (y : K _⦋n⦌) :
    φ ((K.ιChainComplex (R := AddCommGrpCat.of ℤ) y) (1 : ℤ)) = θ y :=
  (ConcreteCategory.congr_hom (hφ y) (1 : ℤ)).trans (one_zsmul _)

/-- A function on simplices whose alternating sum over the faces of a simplex vanishes gives a map
on chains modulo boundaries. -/
theorem exists_opcycles_hom {G : Type} [AddCommGroup G] (θ : K _⦋n⦌ → G)
    (hθ : ∀ z : K _⦋n + 1⦌, ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • θ (K.δ i z) = 0) :
    ∃ Θ : (K.chainComplex (AddCommGrpCat.of ℤ)).opcycles n →+ G,
      ∀ y, Θ (simplexClass y) = θ y := by
  obtain ⟨φ, hφ⟩ := exists_chain_hom θ
  have hd : (K.chainComplex (AddCommGrpCat.of ℤ)).d (n + 1) n ≫ φ = 0 := by
    refine SSet.chainComplex_hom_ext fun z => ?_
    rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, Limits.comp_zero]
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext_int ?_)
    simp only [Preadditive.zsmul_comp, hφ]
    refine (sum_zsmul_apply _ _ _ _).trans (Eq.trans ?_ (hθ z))
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg _ (one_zsmul _)
  refine ⟨((K.chainComplex (AddCommGrpCat.of ℤ)).descOpcycles φ (n + 1) (by simp) hd).hom,
    fun y => ?_⟩
  refine (ConcreteCategory.congr_hom
    ((K.chainComplex (AddCommGrpCat.of ℤ)).p_descOpcycles φ (n + 1) (by simp) hd) _).trans ?_
  exact chain_hom_apply hφ y

/-- Maps on chains modulo boundaries are determined by the classes of simplices. -/
theorem opcycles_hom_ext {G : Type} [AddCommGroup G]
    {f g : (K.chainComplex (AddCommGrpCat.of ℤ)).opcycles n →+ G}
    (h : ∀ y, f (simplexClass y) = g (simplexClass y)) : f = g := by
  have h' : (K.chainComplex (AddCommGrpCat.of ℤ)).pOpcycles n ≫ AddCommGrpCat.ofHom f =
      (K.chainComplex (AddCommGrpCat.of ℤ)).pOpcycles n ≫ AddCommGrpCat.ofHom g :=
    SSet.chainComplex_hom_ext fun y => AddCommGrpCat.hom_ext (AddMonoidHom.ext_int (h y))
  exact congrArg AddCommGrpCat.Hom.hom ((cancel_epi _).1 h')

/-- A class with boundary zero is a homology class. -/
theorem exists_homology (x : (K.chainComplex (AddCommGrpCat.of ℤ)).opcycles (n + 1))
    (hx : (K.chainComplex (AddCommGrpCat.of ℤ)).fromOpcycles (n + 1) n x = 0) :
    ∃ h : (K.homology (AddCommGrpCat.of ℤ) (n + 1) : AddCommGrpCat.{0}),
      (K.chainComplex (AddCommGrpCat.of ℤ)).homologyι (n + 1) h = x := by
  have he : (ShortComplex.mk _ _ ((K.chainComplex (AddCommGrpCat.of ℤ)).homologyι_comp_fromOpcycles
      (n + 1) n)).Exact :=
    ShortComplex.exact_of_f_is_kernel _
      ((K.chainComplex (AddCommGrpCat.of ℤ)).homologyIsKernel (n + 1) n (by simp))
  exact (ShortComplex.ab_exact_iff _).1 he x hx

/-- A homology class is determined by its class modulo boundaries. -/
theorem homologyι_injective : Function.Injective
    ((K.chainComplex (AddCommGrpCat.of ℤ)).homologyι n) :=
  (AddCommGrpCat.mono_iff_injective _).1 inferInstance

/-- The boundary of a homology class is zero. -/
theorem fromOpcycles_homologyι
    (h : (K.homology (AddCommGrpCat.of ℤ) (n + 1) : AddCommGrpCat.{0})) :
    (K.chainComplex (AddCommGrpCat.of ℤ)).fromOpcycles (n + 1) n
      ((K.chainComplex (AddCommGrpCat.of ℤ)).homologyι (n + 1) h) = 0 :=
  ConcreteCategory.congr_hom
    ((K.chainComplex (AddCommGrpCat.of ℤ)).homologyι_comp_fromOpcycles (n + 1) n) h

end CoherentPoint
