import Canon.LanglandsStatement.SatakeFunctor.RepresentationFamily
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.StructureDegree

/-!
# Sheaves over a single colour

For the trivial group the local Hecke space of `n + 1` points carries the sheaves `O[l]`.  Here they
are values of families of representations, those over other tuples of colours being zero.

## Main definitions and results

* `LanglandsStatement.GrassmannianValueFixtures.singleColourSheaves X BG n l`: the values.
* `LanglandsStatement.GrassmannianValueFixtures.singleColourSheaves_cases`: their restrictions to
  the Grassmannians are `O[l]` and zero.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits AlgebraicGeometry DerivedGeometry InfinityCat

namespace LanglandsStatement.GrassmannianValueFixtures

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- The free modules on one generator of degree `l`. -/
def freeModules (l : ℤ) : AlgebraSection k :=
  ⟨freeSection fun _ : PUnit.{u + 1} => l, freeSection_toAlgebra _, freeSection_toNFin _,
    fun e => isCoCartesianEdge_freeSection _ e⟩

/-- A crystal constant for them is `O[l]`. -/
theorem IsConstant.eq_freeSheaf {Y : ClassicalPrestack k} {l : ℤ}
    {G : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} (h : IsConstant (freeModules k l) G) :
    G = Prestack.freeSheaf Y.deRham l := by
  refine Subtype.ext (Subtype.ext (Prod.ext ((Equiv.symm_apply_eq _).1 h) ?_))
  exact ((vertex_mem_fibre_iff _ _ _).1 G.2).trans
    ((vertex_mem_fibre_iff _ _ _).1 (Prestack.freeSheaf Y.deRham l).2).symm

open Classical in
/-- The sheaf `O[l]` over the tuple of one colour of Hecke kind with `n + 1` labels, and zero over
every other tuple. -/
def singleColourSheaves (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] (BG : Prestack k)
    (n : ℕ) (l : ℤ) (F : (representationFamily X BG) _⦋0⦌) : (localHeckeSheaves k k X) _⦋0⦌ :=
  sectionObject k X (if F.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))
    then freeModules k l else zeroModules k) F.1

/-- **Their restrictions to the Grassmannians**: `O[l]` for `n + 1` points and zero for another
number. -/
theorem singleColourSheaves_cases {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {BG : Prestack k} {n : ℕ} {l : ℤ}
    {P : ∀ m, (Prestack.QCoh (grassmannianGerbe k k X m).deRham : SSet.{u + 1}) _⦋0⦌ → Prop}
    (h₀ : P n (Prestack.freeSheaf _ l)) (h₁ : ∀ m ≠ n, ∀ G, IsConstant (zeroModules k) G → P m G)
    (m : ℕ) (F : (representationFamily X BG) _⦋0⦌)
    (hM : F.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour m))) :
    P m (grassmannianRestriction (singleColourSheaves X BG n l F) hM) := by
  obtain ⟨σ, t⟩ := F
  obtain rfl : σ = _ := hM
  have h (s : AlgebraSection k) : IsConstant s
      (grassmannianRestriction (n := m) (sectionObject k X s _) rfl) := by
    refine (Equiv.symm_apply_apply _ _).trans ?_
    change grassmannianParts k k X m ≫ pullback.snd _ _ ≫ pullback.snd _ _ ≫ s.map = _
    rw [grassmannianParts, pullback.lift_snd_assoc, pullback.lift_snd_assoc]
  classical
  change P m (grassmannianRestriction (n := m) (sectionObject k X (ite _ _ _) _) rfl)
  split_ifs with e
  · obtain rfl : m = n := by
      have e' := congrArg (fun z : ComposableArrows FactorisationOperad.{u + 1} 0 =>
        ∀ p, ((z.obj 0).colour p).size = m) e
      exact (cast e' (fun _ => rfl) (0 : Fin 1)).symm
    exact (congrArg (P m) (h _).eq_freeSheaf).mpr h₀
  · exact h₁ m (fun hn => e (by subst hn; rfl)) _ (h _)

end LanglandsStatement.GrassmannianValueFixtures

end
