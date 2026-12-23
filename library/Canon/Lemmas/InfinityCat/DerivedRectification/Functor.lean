import Canon.InfinityCat.DerivedCategory
import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement
import Canon.Lemmas.InfinityCat.DerivedRectification.FirstVertex
import Mathlib.CategoryTheory.Elements

/-!
# The rectification functor

The totalisation sends the category of simplices of the derived infinity-category to the category
of fibrant complexes and chain maps.  It sends the operators that fix first vertices to
quasi-isomorphisms.
-/

universe v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.DerivedRectification

open DGNerve EnrichedDGCategory

variable {A : Type u} [Category.{v} A] [Abelian A] {n l : ℕ}

/-- The map of totalisations to that of a simplex equal to a restriction. -/
def totalMap (σ : Simplex ℤ (ChainComplex A ℤ) n) (θ : Fin (l + 1) →o Fin (n + 1))
    (z : Simplex ℤ (ChainComplex A ℤ) l) (h : z = σ.map θ) : totalComplex σ ⟶ totalComplex z :=
  restrictTotal σ θ ≫ eqToHom (congrArg totalComplex h.symm)

/-- The map to a restriction is the restriction. -/
theorem totalMap_rfl (σ : Simplex ℤ (ChainComplex A ℤ) n) (θ : Fin (l + 1) →o Fin (n + 1)) :
    totalMap σ θ (σ.map θ) rfl = restrictTotal σ θ :=
  Category.comp_id _

/-- The map along the identity is the identity. -/
theorem totalMap_id (σ : Simplex ℤ (ChainComplex A ℤ) n) :
    totalMap σ OrderHom.id σ rfl = 𝟙 _ :=
  (totalMap_rfl σ OrderHom.id).trans (restrictTotal_id σ)

/-- The maps of totalisations compose. -/
theorem totalMap_comp (σ : Simplex ℤ (ChainComplex A ℤ) n) (θ : Fin (l + 1) →o Fin (n + 1))
    {z : Simplex ℤ (ChainComplex A ℤ) l} (h : z = σ.map θ) {l' : ℕ}
    (θ' : Fin (l' + 1) →o Fin (l + 1)) {z' : Simplex ℤ (ChainComplex A ℤ) l'}
    (h' : z' = z.map θ') (h'' : z' = σ.map (θ.comp θ')) :
    totalMap σ (θ.comp θ') z' h'' = totalMap σ θ z h ≫ totalMap z θ' z' h' := by
  subst h h'
  rw [totalMap_rfl, totalMap_rfl]
  exact (totalMap_rfl σ (θ.comp θ')).trans (restrictTotal_comp σ θ θ')

/-- The map along an operator that fixes the first vertex is a quasi-isomorphism. -/
theorem quasiIso_totalMap (σ : Simplex ℤ (ChainComplex A ℤ) n) (θ : Fin (l + 1) →o Fin (n + 1))
    {z : Simplex ℤ (ChainComplex A ℤ) l} (h : z = σ.map θ) (h₀ : θ 0 = 0) :
    QuasiIso (totalMap σ θ z h) := by
  subst h
  rw [totalMap_rfl]
  exact quasiIso_restrictTotal σ θ h₀

/-- The totalisation as a chain complex. -/
abbrev totalChain (σ : Simplex ℤ (ChainComplex A ℤ) n) : ChainComplex A ℤ :=
  (ChainComplex.cochainComplexEquivalence A).inverse.obj (totalComplex σ)

/-- The simplices of the derived infinity-category, as simplices of the nerve of all complexes. -/
abbrev underlyingSimplex (x : (derivedInfinityCategory A).Elements) :
    Simplex ℤ (ChainComplex A ℤ) x.1.unop.len :=
  x.2.1

/-- The vertices of a simplex of the derived infinity-category are fibrant. -/
theorem isFibrantComplex_obj (x : (derivedInfinityCategory A).Elements)
    (a : Fin (x.1.unop.len + 1)) : IsFibrantComplex A ((underlyingSimplex x).obj a) :=
  x.2.2 (SimplexCategory.const ⦋0⦌ x.1.unop a)

/-- The totalisation of a simplex of fibrant complexes is fibrant. -/
theorem isFibrantComplex_totalChain (σ : Simplex ℤ (ChainComplex A ℤ) n)
    (h : ∀ a, IsFibrantComplex A (σ.obj a)) : IsFibrantComplex A (totalChain σ) := by
  let e := ChainComplex.cochainComplexEquivalence A
  have hσ := fun a => (isFibrantComplex_iff_isKInjective (σ.obj a)).1 (h a)
  refine (isFibrantComplex_iff_rlp _).2 ((MorphismProperty.arrow_mk_iso_iff _
    (Arrow.isoMk (e.counitIso.app _) (Iso.refl _) ((isZero_zero _).eq_of_tgt _ _))).2
      ((CochainComplex.rlp_zero_iff_isKInjective _).2
        ⟨isKInjective_totalComplex σ (hσ 0).1, injective_totalX σ fun a p => (hσ a).2 p⟩))

variable (A) in
/-- The rectification: a simplex of the derived infinity-category goes to its totalisation. -/
def rectification :
    (derivedInfinityCategory A).Elements ⥤ (IsFibrantComplex A).FullSubcategory where
  obj x := ⟨totalChain (underlyingSimplex x),
    isFibrantComplex_totalChain _ (isFibrantComplex_obj x)⟩
  map {x y} f := ObjectProperty.homMk ((ChainComplex.cochainComplexEquivalence A).inverse.map
    (totalMap (underlyingSimplex x) f.1.unop.toOrderHom (underlyingSimplex y)
      (congrArg Subtype.val f.2).symm))
  map_id x := by
    refine ObjectProperty.hom_ext _ ?_
    exact (congrArg (ChainComplex.cochainComplexEquivalence A).inverse.map
      (totalMap_id (underlyingSimplex x))).trans (CategoryTheory.Functor.map_id _ _)
  map_comp {x y z} f g := by
    refine ObjectProperty.hom_ext _ ?_
    exact (congrArg (ChainComplex.cochainComplexEquivalence A).inverse.map
      (totalMap_comp (underlyingSimplex x) f.1.unop.toOrderHom
      (congrArg Subtype.val f.2).symm g.1.unop.toOrderHom (congrArg Subtype.val g.2).symm
      (congrArg Subtype.val (f ≫ g).2).symm)).trans (CategoryTheory.Functor.map_comp _ _ _)

/-- A chain map that becomes a quasi-isomorphism of cochain complexes after rectifying is one. -/
theorem quasiIso_inverse_map {K L : CochainComplex A ℤ} (g : K ⟶ L) [QuasiIso g] :
    QuasiIso ((ChainComplex.cochainComplexEquivalence A).inverse.map g) := by
  let e := ChainComplex.cochainComplexEquivalence A
  rw [← quasiIso_cochainComplexEquivalence_functor_map_iff]
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e.counitIso.app _) (e.counitIso.app _)
    (e.counitIso.hom.naturality _).symm)).2 inferInstance

/-- Operators that fix first vertices go to quasi-isomorphisms. -/
theorem quasiIso_rectification_map {x y : (derivedInfinityCategory A).Elements} (f : x ⟶ y)
    (h : f.1.unop.toOrderHom 0 = 0) : QuasiIso ((rectification A).map f).hom := by
  have := quasiIso_totalMap (underlyingSimplex x) f.1.unop.toOrderHom
    (z := underlyingSimplex y) (congrArg Subtype.val f.2).symm h
  exact quasiIso_inverse_map _

end InfinityCat.DerivedRectification
