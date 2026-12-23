/-
A continuous family of morphisms of families is determined by the families that it induces
between the members.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveMember
import Canon.Lemmas.InfinityCat.CoherentRetract

/-!
# A continuous family of morphisms of families is determined by its members

A simplex of a mapping object of the simplicial category of finite families of objects of a
topological category, all of whose morphisms send the member of index `i` into the member of
index `i`, is determined, together with its source and its target, by the simplices between
the one-member families of the members that it induces
(`OperadicNerve.Fam.sigma_ext_of_members`).
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace InfinityCat

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

namespace Fam

/-- If `jx` is the only index that the morphisms of a simplex `w` of a mapping object send to
`jy`, then `w` followed by the morphism to the member of index `jy` of the target factors
through the member of index `jx` of the source: it is the morphism to that member followed by
the simplex that `w` induces between the one-member families of the two members. -/
theorem sComp_memberHom_eq_sComp_memberHom {x y : Fam U hC} {d : SimplexCategoryᵒᵖ}
    (w : (sHom x y).obj d) (jx : Fin x.1) (jy : Fin y.1)
    (hw : ∀ t i, Hom.index (simplexMap w t) i = some jy ↔ i = jx) :
    CoherentNerve.sComp w (CoherentNerve.constSimplex (memberHom y jy) d) =
      CoherentNerve.sComp (CoherentNerve.constSimplex (memberHom x jx) d)
        (CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl x jx) d)
          (CoherentNerve.sComp w (CoherentNerve.constSimplex (memberHom y jy) d))) := by
  rw [← CoherentNerve.sComp_assoc, CoherentNerve.sComp_constSimplex]
  exact (sComp_memberHom_absorb w jx jy hw).symm

/-- Two simplices of mapping objects between families with `m` members, all of whose morphisms
send the member of index `i` into the member of index `i`, are equal, together with their
sources and targets, as soon as for every `i` the induced simplices between the one-member
families of the members of index `i` are equal, together with their sources and targets. -/
theorem sigma_ext_of_members {m : ℕ} {d : SimplexCategoryᵒᵖ} {x y x' y' : Fam U hC}
    (hx : x.1 = m) (hy : y.1 = m) (hx' : x'.1 = m) (hy' : y'.1 = m)
    (w : (sHom x y).obj d) (w' : (sHom x' y').obj d)
    (hw : ∀ t i, Hom.index (simplexMap w t) i = some (Fin.cast (hx.trans hy.symm) i))
    (hw' : ∀ t i, Hom.index (simplexMap w' t) i = some (Fin.cast (hx'.trans hy'.symm) i))
    (h : ∀ i : Fin m,
      (⟨singleObj U hC (x.2 (Fin.cast hx.symm i)), singleObj U hC (y.2 (Fin.cast hy.symm i)),
        CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl x (Fin.cast hx.symm i)) d)
          (CoherentNerve.sComp w
            (CoherentNerve.constSimplex (memberHom y (Fin.cast hy.symm i)) d))⟩ :
          Σ X Y : Fam U hC, (sHom X Y).obj d) =
        ⟨singleObj U hC (x'.2 (Fin.cast hx'.symm i)), singleObj U hC (y'.2 (Fin.cast hy'.symm i)),
          CoherentNerve.sComp
            (CoherentNerve.constSimplex (memberIncl x' (Fin.cast hx'.symm i)) d)
            (CoherentNerve.sComp w'
              (CoherentNerve.constSimplex (memberHom y' (Fin.cast hy'.symm i)) d))⟩) :
    (⟨x, y, w⟩ : Σ X Y : Fam U hC, (sHom X Y).obj d) = ⟨x', y', w'⟩ := by
  obtain ⟨k, X⟩ := x
  obtain ⟨l, Y⟩ := y
  obtain ⟨k', X'⟩ := x'
  obtain ⟨l', Y'⟩ := y'
  dsimp only at hx hy hx' hy'
  subst hx
  subst hy
  subst hx'
  subst hy'
  simp only [Fin.cast_eq_self] at *
  -- the members of the sources and of the targets agree
  have hX : X = X' := funext fun i =>
    congrFun (eq_of_heq (Sigma.mk.inj (congrArg Sigma.fst (h i))).2) 0
  have hY : Y = Y' := funext fun i =>
    congrFun (eq_of_heq (Sigma.mk.inj (congrArg (fun z => z.2.1) (h i))).2) 0
  subst hX
  subst hY
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
  -- the two simplices agree after the morphism to every member of the target
  have hww : w = w' := by
    refine sHom_ext_memberHom w w' fun j => ?_
    rw [sComp_memberHom_eq_sComp_memberHom w j j fun t i => by rw [hw t i, Option.some_inj],
      sComp_memberHom_eq_sComp_memberHom w' j j fun t i => by rw [hw' t i, Option.some_inj],
      h j]
  rw [hww]

end Fam

end OperadicNerve

end InfinityCat
