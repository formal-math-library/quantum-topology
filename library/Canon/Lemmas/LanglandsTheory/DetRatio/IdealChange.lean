import Canon.Lemmas.LanglandsTheory.DetRatio.ReflectsComplement
import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.SquareMap

/-!
# Changing the ideal of a disc square

A disc square whose disc is also a disc along another ideal sheaf with the same complement of the
support gives a square along that ideal with the same sides.  For a smaller ideal it maps to the
first by identities, which reflect partners, and maps of squares into the first whose ideals go
into the smaller one lift to it, with maps of sides that respect lattices.

## Main definitions

* `LanglandsTheory.withIdeal`, `LanglandsTheory.sideWithIdeal`
* `LanglandsTheory.ofWithIdeal`, `LanglandsTheory.sideOfWithIdeal`
* `LanglandsTheory.liftWithIdeal`, `LanglandsTheory.sideLiftWithIdeal`

## Main results

* `LanglandsTheory.reflectsPartners_sideOfWithIdeal`
* `LanglandsTheory.isLatticeHom_sideLiftWithIdeal`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Square

variable {Y : Over (Spec (CommRingCat.of k))} (c : DiscSquare H Y) {I : Y.left.IdealSheafData}
  (hI : IsDiscAlong c.j I) (hs : I.support.compl = c.I.support.compl)

/-- The square with another ideal. -/
abbrev withIdeal : DiscSquare H Y :=
  { c with
    I := I
    isDiscAlong := hI
    opensRange_ι := hs ▸ c.opensRange_ι
    opensRange_κ := hs ▸ c.opensRange_κ }

/-- A side of the square as a side of that with another ideal. -/
abbrev sideWithIdeal (F : c.Side) : (withIdeal c hI hs).Side :=
  { P := F.P, Q := F.Q, m := F.m, e := F.e, d := F.d, comm := F.comm }

end Square

variable {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
  {c : DiscSquare H (X ⊗ testScheme R)} {I : (X ⊗ testScheme R).left.IdealSheafData}
  (hI : IsDiscAlong c.j I) (hs : I.support.compl = c.I.support.compl)

/-- The map of squares from that with a smaller ideal, by identities. -/
def ofWithIdeal (hle : I ≤ c.I) : DiscSquare.Hom (testHom (𝟙 R)) (withIdeal c hI hs) c where
  π := 𝟙 _
  comm := by rw [LanglandsStatement.whiskerLeft_testHom_id, Category.id_comp, Category.comp_id]
  ideal_le := by
    rw [LanglandsStatement.whiskerLeft_testHom_id]
    exact (Scheme.IdealSheafData.comap_id I).le.trans hle

/-- The identity of a side as a map from it with the smaller ideal. -/
def sideOfWithIdeal (hle : I ≤ c.I) (F : c.Side) :
    DiscSquare.Side.Hom (ofWithIdeal hI hs hle) (sideWithIdeal c hI hs F) F where
  p := MapOver.idMap F.P (LanglandsStatement.whiskerLeft_testHom_id _)
  q := MapOver.idMap F.Q rfl
  comm := (Category.id_comp _).trans (Category.comp_id _).symm

/-- **The identities reflect partners.** -/
theorem reflectsPartners_sideOfWithIdeal [Algebra.FiniteType k H] (hle : I ≤ c.I) (F G : c.Side) :
    ReflectsPartners (sideOfWithIdeal hI hs hle F) (sideOfWithIdeal hI hs hle G) :=
  reflectsPartners_of_complement _ _ (σ₁ := 𝟙 c.Y₀)
    (by rw [LanglandsStatement.whiskerLeft_testHom_id, Category.comp_id, Category.id_comp])
    (MapOver.idMap c.P₀ rfl) ((Category.id_comp _).trans (Category.comp_id _))
    ((Category.id_comp _).trans (Category.comp_id _))

variable {R₀ : CommAlgCat.{u} k} {ν : R₀ ⟶ R} {c₀ : DiscSquare H (X ⊗ testScheme R₀)}
  (φ : DiscSquare.Hom (testHom ν) c₀ c) (hle₀ : c₀.I.comap (X ◁ testHom ν).left ≤ I)

/-- A map of squares lifted to the square with another ideal. -/
def liftWithIdeal : DiscSquare.Hom (testHom ν) c₀ (withIdeal c hI hs) where
  π := φ.π
  comm := φ.comm
  ideal_le := hle₀

/-- A map of sides lifted. -/
def sideLiftWithIdeal {F₀ : c₀.Side} {F : c.Side} (g : DiscSquare.Side.Hom φ F₀ F) :
    DiscSquare.Side.Hom (liftWithIdeal hI hs φ hle₀) F₀ (sideWithIdeal c hI hs F) where
  p := g.p
  q := g.q
  comm := g.comm

/-- **Lifts of maps that respect lattices respect lattices.** -/
theorem isLatticeHom_sideLiftWithIdeal [IsSeparated X.hom] {F₀ G₀ : c₀.Side} {F G : c.Side}
    {g : DiscSquare.Side.Hom φ F₀ F} {g₁ : DiscSquare.Side.Hom φ G₀ G} {V : FDComod.{u, u} k H}
    {M M' N N' : ℕ} {hl₀ : F₀.IsLattice G₀ V M M'} {hl : F.IsLattice G V M N}
    (hg : IsLatticeHom g g₁ V hl₀ hl)
    (hl' : (sideWithIdeal c hI hs F).IsLattice (sideWithIdeal c hI hs G) V M N') :
    IsLatticeHom (sideLiftWithIdeal hI hs φ hle₀ g) (sideLiftWithIdeal hI hs φ hle₀ g₁) V hl₀
      hl' where
  le := comap_pow_le hle₀ M
  map_partner W W' hW U s := by
    refine (latticeMap_eq hl' ?_).symm
    show (boxHom g V hW U.1 (s : Γ(bundle F₀ V, box X.hom (testScheme R₀) U.1 W.1)),
      boxHom g₁ V hW U.1 (latticeMap hl₀ U s)) ∈
        partners F.e G.e V (box X.hom (testScheme R) U.1 W'.1)
    rw [hg.map_partner W W' hW U s]
    exact latticeMap_mem hl U ⟨_, boxHom_mem_latticeBox g V hW hg.le U s⟩

end LanglandsTheory

end
