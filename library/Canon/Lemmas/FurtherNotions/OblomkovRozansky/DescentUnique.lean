import Canon.Lemmas.FurtherNotions.OblomkovRozansky.CochainDescent
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.StrictLocalization

/-!
# The descent of complexes is determined by the equivariant complexes

## Main results

* `OblomkovRozansky.nonempty_iso_derivedDescent_iff`: the functors that take a complex whose
  differential commutes with `B` to itself are the descent.
* `OblomkovRozansky.smul_eq_torusScaling`: the torus `T_sc` acts on points by `torusScaling`.
-/

noncomputable section

open CategoryTheory FurtherTheory MatrixFactorization MatrixFactorization.BorelSpace FurtherNotions

namespace OblomkovRozansky

variable {n : ℕ}

/-- **The descent of complexes.**  A functor on the factorizations of zero on the triples
`(X, Y, v)` is the descent if and only if it takes each complex whose differential commutes with
`B`, naturally in the equivariant maps, to the complex of its `B`-equivariant module of sections. -/
theorem nonempty_iso_derivedDescent_iff
    (F : LargeHomotopyCategory (freeTripleSpace n) (fun _ => 0) true false ⥤
      DerivedCategory n) :
    Nonempty (F ≅ derivedDescent n) ↔
      Nonempty (strictInclusion (freeTripleSpace n) (fun _ => 0) ⋙ F ≅
        equivariantSections n ⋙ (stableQuasiIsos n).Q) :=
  ⟨fun ⟨e⟩ => ⟨Functor.isoWhiskerLeft _ e ≪≫ strictDescentIso n⟩, fun ⟨e⟩ =>
    ⟨Localization.liftNatIso (strictInclusion (freeTripleSpace n) fun _ => 0)
      ((MorphismProperty.isomorphisms _).inverseImage (strictInclusion _ _)) _ _ F _
      (e ≪≫ (strictDescentIso n).symm)⟩⟩

/-- **The torus `T_sc`** acts on the matrices `X` and `Y_k` of a point of `𝒳_ℓ` by
`torusScaling`. -/
theorem smul_eq_torusScaling {ℓ : ℕ} (t : ℂˣ × ℂˣ) (z : ConfigPoint n ℓ) :
    ((((1, 1, t) : EquivGroup (GL (Fin n) ℂ) n ℓ) • z).X,
      (((1, 1, t) : EquivGroup (GL (Fin n) ℂ) n ℓ) • z).Y) = torusScaling t (z.X, z.Y) := by
  simp [smul_X, torusScaling, funext_iff, smul_Y]

end OblomkovRozansky
