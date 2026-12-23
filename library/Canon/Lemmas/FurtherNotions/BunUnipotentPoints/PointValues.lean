import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterPullback
import Canon.Lemmas.FurtherNotions.BunUnipotentPoints.Values

/-!
# Values of functions on the bundle of a point of `Bun_{N,F}`

The functions on the bundle of a point of `Bun_{N,F}` that come from its algebra or from the torus
bundle have the expected values.

## Main results

* `FurtherNotions.BunUnipotent.valueAt_scalarFunctions`, `FurtherNotions.BunUnipotent.valueAt_pullFixed`
* `FurtherNotions.BunUnipotent.valueAt_lineFunction`: a section of the line of a character is twisted.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory MonoidalCategory AlgebraicGeometry ClassicalLanglands
open ClassicalLanglands.BunG BunUnipotent BunUnipotent.Cospan HopfAlgebra LanglandsStatement
open scoped TensorProduct MonObj

namespace FurtherNotions.BunUnipotent

section General

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y : Over (Spec (CommRingCat.of k))}
  {E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {U V : Y.left.Opens} {A B : CommAlgCat.{u} k}

/-- The value at the image of a point. -/
theorem valueAt_affineMap (φ : A ⟶ B) (p : affineBase A ⟶ E.tot) (p' : affineBase B ⟶ E.tot)
    (e : p' = affineMap φ ≫ p) (hp : ⊤ ≤ p.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U))
    (hp' : ⊤ ≤ p'.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U)) (f : totalSections Y.hom E.proj.left U) :
    valueAt p' hp' f = φ (valueAt p hp f) := by
  subst e
  refine (specFunctions B).injective ?_
  rw [specFunctions_valueAt]
  have h : specFunctions B (φ (valueAt p hp f)) =
      overMap (affineMap φ).left (Over.w (affineMap φ)) le_top (specFunctions A (valueAt p hp f)) :=
    (overMap_toSpecSections φ.hom (Over.w (affineMap φ)) _).symm
  rw [h, specFunctions_valueAt]
  exact (overMap_comp p.left _ (affineMap φ).left (Over.w (affineMap φ)) hp le_top f).symm

/-- The value of a restricted function. -/
theorem valueAt_totalRes (h : V ≤ U) (p : affineBase A ⟶ E.tot)
    (hp : ⊤ ≤ p.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ V)) (hp' : ⊤ ≤ p.left ⁻¹ᵁ (E.proj.left ⁻¹ᵁ U))
    (f : totalSections Y.hom E.proj.left U) :
    valueAt p hp (totalRes Y.hom E.proj.left h f) = valueAt p hp' f := by
  refine (specFunctions A).injective ?_
  rw [specFunctions_valueAt, specFunctions_valueAt]
  exact (overMap_comp (𝟙 _) _ p.left _ _ hp f).trans (overMap_congr (Category.comp_id _) _ _ _ _ f)

end General

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}
  {y : BunUnipotentPoint P C F} {U : C.left.Opens} {B : CommAlgCat.{u} k}

/-- The value of a scalar. -/
theorem valueAt_scalarFunctions (p : affineBase B ⟶ y.borel.torsor.tot)
    (hp : ⊤ ≤ p.left ⁻¹ᵁ (y.borel.torsor.proj.left ⁻¹ᵁ preimageOpen y U)) (σ : y.borel.algebra ⟶ B)
    (hσ : p ≫ y.borel.torsor.proj ≫ snd C (affineBase y.borel.algebra) = affineMap σ)
    (s : y.borel.algebra) : valueAt p hp (scalarFunctions y U s) = σ s := by
  refine (specFunctions B).injective ?_
  rw [specFunctions_valueAt]
  refine (overMap_comp (y.borel.torsor.proj ≫ snd C (affineBase y.borel.algebra)).left
    ((Over.w _).trans (Over.w y.borel.torsor.proj).symm) p.left _ le_top hp
    (toSpecSections y.borel.algebra s)).trans ?_
  refine (overMap_congr (congrArg CommaMorphism.left hσ) _ (Over.w (affineMap σ)) _ le_top _).trans
    ?_
  exact overMap_toSpecSections σ.hom (Over.w (affineMap σ)) s

/-- The value of a function on the torus bundle. -/
theorem valueAt_pullFixed (p : affineBase B ⟶ y.borel.torsor.tot) (q : affineBase B ⟶ F.tot)
    (e : p ≫ y.toFixed = q) (hp : ⊤ ≤ p.left ⁻¹ᵁ (y.borel.torsor.proj.left ⁻¹ᵁ preimageOpen y U))
    (hq : ⊤ ≤ q.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U)) (f : totalSections C.hom F.proj.left U) :
    valueAt p hp (pullFixed y U f) = valueAt (E := F) q hq f := by
  refine (specFunctions B).injective ?_
  rw [specFunctions_valueAt, specFunctions_valueAt]
  exact (overMap_comp _ _ p.left _ _ hp f).trans
    (overMap_congr (congrArg CommaMorphism.left e) _ _ _ _ f)

omit [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The functions of a point of the torus. -/
theorem pointFunctions_charPoint (t : Multiplicative X →* B) (α : X) :
    pointFunctions (H := AddMonoidAlgebra k X) (charPoint t) (AddMonoidAlgebra.single α 1) =
      specFunctions B (t (Multiplicative.ofAdd α)) := by
  refine (pointFunctions_algHomEquivSpec (H := AddMonoidAlgebra k X)
    (AddMonoidAlgebra.lift k B X t) _).trans (congrArg (specFunctions B) ?_)
  rw [AddMonoidAlgebra.lift_single, one_smul]

/-- A section of the line of a character is twisted. -/
theorem isCrossed_lineFunction {α : X} (s : Γ(F.associatedBundle (FDComod.character k α), U)) :
    F.IsCrossed (AddMonoidAlgebra.single α 1) 0 U (lineFunction s) := by
  refine (congrArg (_ + ·) (map_zero _)).trans ((add_zero _).trans ?_)
  refine ((SplitTorus.mem_equivariantSections_lineVector_iff F U α (lineFunction s)).1 ?_).symm
  rw [← tmul_lineFunction s]
  exact (show equivariantSections C.hom F.proj.left F.schemeAct F.schemeAct_proj
    (FDComod.character k α) U from s).2

/-- The values of a section of the line of a character at two points of the torus bundle. -/
theorem valueAt_lineFunction {α : X} (s : Γ(F.associatedBundle (FDComod.character k α), U))
    (p p' : affineBase B ⟶ F.tot) (t : Multiplicative X →* B)
    (e : p' = lift p (charPoint t) ≫ F.act) (hp : ⊤ ≤ p.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U))
    (hp' : ⊤ ≤ p'.left ⁻¹ᵁ (F.proj.left ⁻¹ᵁ U)) :
    valueAt (E := F) p' hp' (lineFunction s) * t (Multiplicative.ofAdd α) =
      valueAt (E := F) p hp (lineFunction s) := by
  have h := pullTotal_of_isCrossed (isCrossed_lineFunction s) p p' (charPoint t) e hp hp'
  refine (specFunctions B).injective ?_
  rw [map_mul, specFunctions_valueAt, specFunctions_valueAt, ← h, map_zero, add_zero,
    pointFunctions_charPoint]

end FurtherNotions.BunUnipotent

end
