import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.LocusPoints

/-!
# The formal completion along an element of the ground ring

The animated algebras in whose components an element `c` of the ground ring is nilpotent span a
derived stack with affine diagonal, the completion `Spf` of `Spec k` along `c = 0`.  It has a
point over every algebra in which `c` is nilpotent, and over the algebra of any of its simplicial
points some power of `c` is homotopic to zero.

## Main results

* `DerivedGeometry.FurtherTheory.nilpotentLocus c`, with `isDerivedStack_nilpotentLocus` and
  `hasAffineDiagonal_nilpotentLocus`.
* `DerivedGeometry.FurtherTheory.exists_simplicialPoint_nilpotentLocus`.
* `DerivedGeometry.FurtherTheory.exists_pow_homotopic_zero`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.FurtherTheory

variable {k : Type u} [CommRing k]

/-- A nilpotent element of the ground ring stays nilpotent along maps of algebras. -/
theorem isNilpotent_algebraMap_of_hom (c : k) ⦃R S : CommAlgCat.{u} k⦄ (g : R ⟶ S)
    (h : IsNilpotent (algebraMap k R c)) : IsNilpotent (algebraMap k S c) :=
  g.hom.commutes c ▸ h.map g.hom

/-- An element of the ground ring is nilpotent in a finite product once it is in every factor. -/
theorem isNilpotent_algebraMap_of_bijective {ι : Type*} [Finite ι] {A : CommAlgCat.{u} k}
    {B : ι → CommAlgCat.{u} k} (g : ∀ i, A ⟶ B i)
    (hb : Function.Bijective fun (a : A) i => (g i).hom a) {c : k}
    (h : ∀ i, IsNilpotent (algebraMap k (B i) c)) : IsNilpotent (algebraMap k A c) := by
  classical
  have := Fintype.ofFinite ι
  choose N hN using h
  refine ⟨Finset.univ.sup N, hb.1 (funext fun i => ?_)⟩
  dsimp only
  rw [map_pow, AlgHom.commutes, map_zero]
  exact pow_eq_zero_of_le (Finset.le_sup (Finset.mem_univ i)) (hN i)

variable (c : k)

/-- The formal completion of `Spec k` along `c = 0`: the animated algebras in whose components
`c` is nilpotent. -/
abbrev nilpotentLocus : Prestack k :=
  algebraLocus (fun R => IsNilpotent (algebraMap k R c)) (isNilpotent_algebraMap_of_hom c)

/-- The completion has affine diagonal. -/
theorem hasAffineDiagonal_nilpotentLocus : HasAffineDiagonal (nilpotentLocus c).proj :=
  hasAffineDiagonal_of_mono _

/-- The completion is a derived stack. -/
theorem isDerivedStack_nilpotentLocus : IsDerivedStack (nilpotentLocus c).obj :=
  isDerivedStack_algebraLocus _
    (fun _ _ _ g hb h => isNilpotent_algebraMap_of_bijective g hb h)
    fun _ _ g hg h => (IsNilpotent.map_iff hg.injective).1
      ((congrArg IsNilpotent (g.hom.commutes c)).mpr h)

/-- The completion has a simplicial point over every algebra in which `c` is nilpotent. -/
theorem exists_simplicialPoint_nilpotentLocus {R : CommAlgCat.{u} k}
    (h : IsNilpotent (algebraMap k R c)) :
    ∃ y : (Prestack.simplicialPointsOf (nilpotentLocus c) : SSet.{u + 1}) _⦋0⦌,
      (Prestack.simplicialPointsOf.algebra (nilpotentLocus c)).app _ y =
        nerveEquiv.symm ((constAlgebras k).obj R) :=
  exists_simplicialPoint_algebraLocus h

variable (B : SimplicialObject (CommAlgCat.{u} k))

/-- **Over the algebra of a simplicial point of the completion a power of `c` is homotopic to
zero.** -/
theorem exists_pow_homotopic_zero
    (y : (Prestack.simplicialPointsOf (nilpotentLocus c) : SSet.{u + 1}) _⦋0⦌)
    (hy : (Prestack.simplicialPointsOf.algebra (nilpotentLocus c)).app _ y = nerveEquiv.symm B) :
    ∃ (M : ℕ) (h : B.obj (op ⦋1⦌)),
      (B.map (SimplexCategory.δ 1).op).hom h = algebraMap k _ (c ^ M) ∧
        (B.map (SimplexCategory.δ 0).op).hom h = algebraMap k _ 0 := by
  obtain ⟨M, hM⟩ := algebraLocus_components B y hy
  obtain ⟨h, h₁, h₀⟩ : algebraMap k (B.obj (op ⦋0⦌)) (c ^ M) ∈ homotopicToZero B :=
    Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow (algebraMap k _) c M).trans hM)
  exact ⟨M, h, h₁, h₀.trans (map_zero _).symm⟩

end DerivedGeometry.FurtherTheory

end
