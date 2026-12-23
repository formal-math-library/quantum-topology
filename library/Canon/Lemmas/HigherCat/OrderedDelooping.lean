import Canon.HigherCat.PastingComplex
import Canon.Lemmas.HigherCat.GammaMonoid

/-!
# Deloopings of ordered groups

An abelian group `M` with two submonoids `P` and `Q` gives a symmetric monoidal 2-category with
one object: its arrows are the elements of `P`, composed by addition, and there is one 2-morphism
from `a` to `b` when `b - a` lies in `Q`, and none otherwise. It is a test object for notions in
which the direction of a 2-morphism matters.

## Main definitions

* `HigherCat.orderedDelooping P Q`: this 2-category, as a functor from Segal's category to
  2-uple simplicial spaces.
* `HigherCat.orderedDelooping.ofHom R Q φ`: the functor given by a homomorphism `φ` on the
  delooping of `R` with only identity 2-morphisms.
-/

universe u

open CategoryTheory Opposite

namespace HigherCat

/-- Multiples by nonnegative integers stay in a submonoid. -/
theorem zsmul_mem_of_nonneg {M : Type*} [AddCommGroup M] (P : AddSubmonoid M) {c : ℤ} (hc : 0 ≤ c)
    {a : M} (ha : a ∈ P) : c • a ∈ P := by
  lift c to ℕ using hc
  rw [natCast_zsmul]
  exact P.nsmul_mem ha c

variable {M N : Type u} [AddCommGroup M] [AddCommGroup N]

/-- The cells of multi-index `(k₀, k₁)` of the delooping: `k₀` composable columns, each of them a
chain of `k₁` 2-morphisms between `k₁ + 1` arrows. -/
def orderedDelooping.cells (P Q : AddSubmonoid M) (k : Fin 2 → SimplexCategory) :
    AddSubmonoid (Fin (k 0).len → Fin ((k 1).len + 1) → M) where
  carrier := {s | ∀ e, (∀ j, s e j ∈ P) ∧ ∀ i j, i ≤ j → s e j - s e i ∈ Q}
  zero_mem' e := ⟨fun _ => P.zero_mem, fun i j _ => by simp⟩
  add_mem' {s t} hs ht e := ⟨fun j => P.add_mem ((hs e).1 j) ((ht e).1 j), fun i j hij => by
    simpa [add_sub_add_comm] using Q.add_mem ((hs e).2 i j hij) ((ht e).2 i j hij)⟩

namespace orderedDelooping

variable {P Q : AddSubmonoid M}

/-- The action of a morphism of multi-indices: the arrows between the images of the ends of a
column are composed. -/
def comap {k k' : Fin 2 → SimplexCategory} (θ : k ⟶ k') : cells P Q k' →+ cells P Q k where
  toFun s := ⟨fun e j => ∑ e', BasedComplex.edgeCoeff (θ 0).toOrderHom e e' •
      s.1 e' ((θ 1).toOrderHom j), fun e => ⟨fun j => sum_mem fun e' _ =>
        zsmul_mem_of_nonneg P (BasedComplex.edgeCoeff_nonneg _ e e') ((s.2 e').1 _),
      fun i j hij => by
        rw [← Finset.sum_sub_distrib]
        simp only [← smul_sub]
        exact sum_mem fun e' _ => zsmul_mem_of_nonneg Q (BasedComplex.edgeCoeff_nonneg _ e e')
          ((s.2 e').2 _ _ ((θ 1).toOrderHom.monotone hij))⟩⟩
  map_zero' := by
    ext e j
    simp
  map_add' s t := by
    ext e j
    simp [smul_add, Finset.sum_add_distrib]

/-- A composite of morphisms of multi-indices acts by the two actions in turn. -/
theorem comap_comp {k k' k'' : Fin 2 → SimplexCategory} (θ : k ⟶ k') (φ : k' ⟶ k'')
    (s : cells P Q k'') : comap (θ ≫ φ) s = comap θ (comap φ s) := by
  refine Subtype.ext (funext fun e => funext fun j => ?_)
  change ∑ e', BasedComplex.edgeCoeff ((φ 0).toOrderHom.comp (θ 0).toOrderHom) e e' • s.1 e' _ =
    ∑ e', BasedComplex.edgeCoeff (θ 0).toOrderHom e e' •
      ∑ e'', BasedComplex.edgeCoeff (φ 0).toOrderHom e' e'' • s.1 e'' _
  simp only [BasedComplex.edgeCoeff_comp, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

variable (P Q) in
/-- The cells of the delooping, as a diagram of monoids. -/
def diagram : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ AddCommMonCat.{u} where
  obj k := AddCommMonCat.of (cells P Q k.unop)
  map θ := AddCommMonCat.ofHom (comap θ.unop)
  map_id k := by
    refine AddCommMonCat.hom_ext (AddMonoidHom.ext fun s =>
      Subtype.ext (funext fun e => funext fun j => ?_))
    change ∑ e', BasedComplex.edgeCoeff (OrderHom.id : Fin _ →o Fin _) e e' • s.1 e' j = s.1 e j
    simp [BasedComplex.edgeCoeff_id, ite_smul]
  map_comp θ φ := AddCommMonCat.hom_ext (AddMonoidHom.ext fun s => comap_comp φ.unop θ.unop s)

end orderedDelooping

/-- The symmetric monoidal 2-category with one object, the elements of `P` as arrows and a
2-morphism from `a` to `b` exactly when `b - a` lies in `Q`. -/
def orderedDelooping (P Q : AddSubmonoid M) : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2 :=
  gammaMonoid.obj (orderedDelooping.diagram P Q)

namespace orderedDelooping

variable {R : AddSubmonoid N} {Q : AddSubmonoid M}

/-- The image under a homomorphism of a cell with only identity 2-morphisms. -/
def mapCells (R : AddSubmonoid N) (Q : AddSubmonoid M) (φ : N →+ M)
    (k : Fin 2 → SimplexCategory) : cells R ⊥ k →+ cells ⊤ Q k where
  toFun s := ⟨fun e j => φ (s.1 e j), fun e => ⟨fun _ => trivial, fun i j hij => by
    have h : s.1 e j - s.1 e i = 0 := (s.2 e).2 i j hij
    rw [← map_sub, h, map_zero]
    exact Q.zero_mem⟩⟩
  map_zero' := Subtype.ext (funext fun _ => funext fun _ => map_zero φ)
  map_add' _ _ := Subtype.ext (funext fun _ => funext fun _ => map_add φ _ _)

/-- The images of cells are natural in the multi-index. -/
theorem comap_mapCells (φ : N →+ M) {k k' : Fin 2 → SimplexCategory} (θ : k ⟶ k')
    (s : cells R ⊥ k') : comap θ (mapCells R Q φ k' s) = mapCells R Q φ k (comap θ s) := by
  refine Subtype.ext (funext fun e => funext fun j => ?_)
  change ∑ e', BasedComplex.edgeCoeff (θ 0).toOrderHom e e' • φ (s.1 e' _) =
    φ (∑ e', BasedComplex.edgeCoeff (θ 0).toOrderHom e e' • s.1 e' _)
  simp only [map_sum, map_zsmul]

/-- The functor given by a homomorphism. -/
def ofHom (R : AddSubmonoid N) (Q : AddSubmonoid M) (φ : N →+ M) :
    orderedDelooping R ⊥ ⟶ orderedDelooping ⊤ Q :=
  gammaMonoid.map
    { app := fun k => AddCommMonCat.ofHom (mapCells R Q φ k.unop)
      naturality := fun _ _ θ => AddCommMonCat.hom_ext (AddMonoidHom.ext fun s =>
        (comap_mapCells φ θ.unop s).symm) }

end orderedDelooping

end HigherCat
