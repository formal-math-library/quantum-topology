import Canon.Lemmas.GeometricCanonicalBasis.Comparison.SheafProduct
import Canon.Lemmas.GeometricCanonicalBasis.ProEtaleCover
import Canon.Lemmas.GeometricCanonicalBasis.Linear
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-!
# Lattices in `ℓ`-adic sheaves

Let `O` be the ring of integers of a finite extension of `ℚ_ℓ`. A lattice in a sheaf of
`ℚ̄_ℓ`-modules is a complete sheaf of submodules over the functions with values in `O` that gives
the sheaf back after extension of scalars. Finiteness theorems for cohomology are proved for
lattices.

## Main definitions

* `integerRing`: the ring of integers of a finite extension of `ℚ_ℓ`.
* `subringSheaf`: the sheaf of rings of the functions with values in a subring of `ℚ̄_ℓ`.
* `AdicLattice`: lattices in a sheaf of `ℚ̄_ℓ`-modules.
* `AdicLattice.sheaf`: a lattice as a sheaf of modules.
* `AdicLattice.IsReduction`: the reduction of a lattice modulo `ϖ`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable (ℓ) in
/-- The ring of integers of a finite extension of `ℚ_ℓ`. -/
def integerRing (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) : Subring (PadicAlgCl ℓ) where
  carrier := {x | x ∈ E ∧ ‖x‖ ≤ 1}
  mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, by
    rw [norm_mul]
    exact mul_le_one₀ hx.2 (norm_nonneg _) hy.2⟩
  one_mem' := ⟨one_mem _, norm_one.le⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1,
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx.2 hy.2)⟩
  zero_mem' := ⟨zero_mem _, norm_zero.trans_le zero_le_one⟩
  neg_mem' hx := ⟨neg_mem hx.1, (norm_neg _).trans_le hx.2⟩

variable (O : Subring (PadicAlgCl ℓ)) (X : Scheme.{u})

/-- The sections of the constant sheaf `ℚ̄_ℓ` with values in a subring. -/
def subringSections (U : X.ProEtᵒᵖ) : Subring ((coefficientPresheaf ℓ X).obj U) where
  carrier := {s | ∀ x, s.down.1 x ∈ O}
  mul_mem' hs ht x := mul_mem (hs x) (ht x)
  one_mem' _ := one_mem O
  add_mem' hs ht x := add_mem (hs x) (ht x)
  zero_mem' _ := zero_mem O
  neg_mem' hs x := neg_mem (hs x)

/-- The sections with values in a subring, as a presheaf of commutative rings. -/
def subringPresheaf : X.ProEtᵒᵖ ⥤ CommRingCat.{u + 1} where
  obj U := .of (subringSections O X U)
  map {U V} f := CommRingCat.ofHom (((coefficientPresheaf ℓ X).map f).hom.restrict _ _
    fun s hs x ↦ hs (f.unop.left x))

/-- The inclusion of the sections with values in a subring. -/
def subringPresheafι : subringPresheaf O X ⟶ coefficientPresheaf ℓ X where
  app U := CommRingCat.ofHom (subringSections O X U).subtype

variable {X} in
/-- A covering sieve has a member with a given point in its image. -/
theorem exists_mem_range_of_mem_topology {U : X.ProEt} {S : Sieve U}
    (hS : S ∈ Scheme.ProEt.topology X U) (x : U.left) :
    ∃ (V : X.ProEt) (f : V ⟶ U), S f ∧ x ∈ Set.range f.left := by
  obtain ⟨W, hW, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  have : CompactSpace (proEtOpen U W).left := isCompact_iff_compactSpace.1 hW.isCompact
  obtain ⟨n, T, f, hf, h⟩ := exists_finite_of_mem_topology
    ((Scheme.ProEt.topology X).pullback_stable (proEtOpenι U W) hS)
  obtain ⟨i, y, hy⟩ := h ⟨x, hx⟩
  exact ⟨T i, f i ≫ proEtOpenι U W, hf i, y, congrArg Subtype.val hy⟩

/-- The sections with values in a subring, as a sheaf of rings. -/
def subringSheaf : Sheaf (Scheme.ProEt.topology X) RingCat.{u + 1} where
  obj := subringPresheaf O X ⋙ forget₂ CommRingCat RingCat
  property := by
    refine (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget RingCat)).2 ?_
    rw [isSheaf_iff_isSheaf_of_type]
    let G : Subfunctor ((coefficientSheaf ℓ X).obj ⋙ forget RingCat) :=
      { obj U := (subringSections O X U : Set ((coefficientPresheaf ℓ X).obj U))
        map f s hs x := hs (f.unop.left x) }
    refine (G.isSheaf_iff ((isSheaf_iff_isSheaf_of_type _ _).1
      ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget RingCat)).1
        (coefficientSheaf ℓ X).property))).2 fun U s hs x ↦ ?_
    obtain ⟨V, f, hf, y, rfl⟩ := exists_mem_range_of_mem_topology hs x
    exact hf y

/-- The inclusion of the sections with values in a subring, as a morphism of sheaves of rings. -/
def subringSheafι : subringSheaf O X ⟶ coefficientSheaf ℓ X where
  hom := Functor.whiskerRight (subringPresheafι O X) (forget₂ CommRingCat RingCat)

variable {O X}

/-- The linear combinations of sections of a sheaf of `ℚ̄_ℓ`-modules with constant coefficients. -/
def constantCombination {L : AdicSheaf ℓ X} {U : X.ProEtᵒᵖ} {n : ℕ} (a : Fin n → PadicAlgCl ℓ)
    (t : Fin n → L.val.obj U) : L.val.obj U :=
  ∑ i, (show (coefficientSheaf ℓ X).obj.obj U from constantSection ℓ U (a i)) • t i

variable (O) in
/-- A lattice in a sheaf `L` of `ℚ̄_ℓ`-modules: a sheaf of submodules over the functions with values
in a ring `O` of integers with uniformizer `ϖ` that is `ϖ`-adically complete and whose tensor
product with `ℚ̄_ℓ` is `L`. -/
structure AdicLattice (ϖ : PadicAlgCl ℓ) (L : AdicSheaf ℓ X) where
  /-- The sections of the lattice. -/
  obj (U : X.ProEt) : AddSubgroup (L.val.obj (op U))
  map_mem {U V : X.ProEt} (f : V ⟶ U) {s : L.val.obj (op U)} (hs : s ∈ obj U) :
    L.val.map f.op s ∈ obj V
  smul_mem {U : X.ProEt} {a : (coefficientPresheaf ℓ X).obj (op U)} (ha : ∀ x, a.down.1 x ∈ O)
    {s : L.val.obj (op U)} (hs : s ∈ obj U) :
    (show (coefficientSheaf ℓ X).obj.obj (op U) from a) • s ∈ obj U
  mem_of_local {U : X.ProEt} {s : L.val.obj (op U)} {S : Sieve U}
    (hS : S ∈ Scheme.ProEt.topology X U)
    (h : ∀ ⦃V : X.ProEt⦄ (f : V ⟶ U), S f → L.val.map f.op s ∈ obj V) : s ∈ obj U
  exists_eq_combination {U : X.ProEt} (s : L.val.obj (op U)) : ∃ S ∈ Scheme.ProEt.topology X U,
    ∀ ⦃V : X.ProEt⦄ (f : V ⟶ U), S f → ∃ (n : ℕ) (a : Fin n → PadicAlgCl ℓ)
      (t : Fin n → L.val.obj (op V)), (∀ i, t i ∈ obj V) ∧
        L.val.map f.op s = constantCombination a t
  eq_zero_of_combination {U : X.ProEt} {n : ℕ} {a : Fin n → PadicAlgCl ℓ}
    (ha : LinearIndependent O a) {t : Fin n → L.val.obj (op U)} (ht : ∀ i, t i ∈ obj U)
    (h : constantCombination a t = 0) (i : Fin n) : t i = 0
  existsUnique {U : X.ProEt} {s : ℕ → L.val.obj (op U)} (hs : ∀ n, s n ∈ obj U) :
    ∃! t : ℕ → L.val.obj (op U), ∀ n, t n ∈ obj U ∧
      t n = s n + (scalarEnd ℓ ϖ L).val.app (op U) (t (n + 1))

namespace AdicLattice

variable {ϖ : PadicAlgCl ℓ} {L : AdicSheaf ℓ X} (L₀ : AdicLattice O ϖ L)

/-- A lattice as a family of submodules. -/
def submodule : ((SheafOfModules.restrictScalars (subringSheafι O X)).obj L).val.Submodule where
  obj U :=
    { toAddSubmonoid := (L₀.obj U.unop).toAddSubmonoid
      smul_mem' := fun (a : subringSections O X U) _ hs ↦ L₀.smul_mem (a := a.1) a.2 hs }
  map f _ hs := L₀.map_mem f.unop hs

/-- A lattice as a sheaf of modules over the functions with values in the ring of integers. -/
def sheaf : SheafOfModules.{u + 1} (subringSheaf O X) where
  val := L₀.submodule.toPresheafOfModules
  isSheaf := by
    refine (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)).2 ?_
    rw [isSheaf_iff_isSheaf_of_type]
    let G : Subfunctor (L.val.presheaf ⋙ forget AddCommGrpCat) :=
      { obj U := (L₀.obj U.unop : Set (L.val.obj U))
        map f s hs := L₀.map_mem f.unop hs }
    exact (G.isSheaf_iff ((isSheaf_iff_isSheaf_of_type _ _).1
      ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)).1 L.isSheaf))).2
        fun U s hs ↦ L₀.mem_of_local hs fun _ f hf ↦ hf

/-- An abelian sheaf `G` is the reduction of a lattice modulo `ϖ`: the homomorphisms `π` to its
sections have the multiples of `ϖ` as kernel, and every section of `G` is locally in the image. -/
structure IsReduction {G : Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}}
    (π : ∀ U : X.ProEt, L₀.obj U →+ G.obj.obj (op U)) : Prop where
  naturality {U V : X.ProEt} (f : V ⟶ U) (s : L₀.obj U) :
    π V ⟨L.val.map f.op s.1, L₀.map_mem f s.2⟩ = G.obj.map f.op (π U s)
  eq_zero_iff {U : X.ProEt} (s : L₀.obj U) :
    π U s = 0 ↔ ∃ t ∈ L₀.obj U, s.1 = (scalarEnd ℓ ϖ L).val.app (op U) t
  exists_eq {U : X.ProEt} (g : G.obj.obj (op U)) : ∃ S ∈ Scheme.ProEt.topology X U,
    ∀ ⦃V : X.ProEt⦄ (f : V ⟶ U), S f → ∃ s, π V s = G.obj.map f.op g

end AdicLattice

end ComparisonTheorems.GeometricCanonicalBasis
