import Canon.ClassicalLanglands.BeilinsonDrinfeld
import Canon.Lemmas.ClassicalLanglands.Curve.DiagonalCharts
import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineOpen
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.RationalFrames

/-!
# Equations of the graphs of a tuple of moving points

For a point `x` of `X^I` over `T` the pullbacks of the local equations of the diagonal along the
maps `X × T → X × X`, `(z, t) ↦ (z, x_i t)`, are local equations of the graphs: each is a unit
off its graph and they differ by units on overlaps.

## Main results

* `AlgebraicGeometry.BeilinsonDrinfeld.mem_offGraphs_iff_forall`: the complement of the graphs.
* `AlgebraicGeometry.BeilinsonDrinfeld.exists_graph_equations`: the equations.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace AlgebraicGeometry

variable {Y : Scheme.{u}} [IsIntegral Y]

/-- A quotient of two sections with associated germs is a unit. -/
theorem isRationalUnit_of_associated {V : Y.Opens} [Nonempty V] (a b : Γ(Y, V))
    (h : ∀ y (hy : y ∈ V), Associated (Y.presheaf.germ V y hy a) (Y.presheaf.germ V y hy b))
    {α β : Y.functionFieldˣ} (hα : (α : Y.functionField) = Y.germToFunctionField V a)
    (hβ : (β : Y.functionField) = Y.germToFunctionField V b) :
    IsRationalUnit V (α * β⁻¹) := by
  have key : ∀ y ∈ V, ∃ u : (Y.presheaf.stalk y)ˣ,
      algebraMap (Y.presheaf.stalk y) Y.functionField u = (α * β⁻¹ : Y.functionFieldˣ) := by
    intro y hy
    obtain ⟨u, hu⟩ := (h y hy).symm
    refine ⟨u, ?_⟩
    rw [Units.val_mul, Units.eq_mul_inv_iff_mul_eq, hα, hβ,
      ← Y.algebraMap_germ_eq_germToFunctionField hy, ← Y.algebraMap_germ_eq_germToFunctionField hy,
      ← hu, map_mul, mul_comm]
  obtain ⟨s, hs⟩ := ClassicalLanglands.CurveBridge.exists_germToFunctionField_eq
    (U := V) ((α * β⁻¹ : Y.functionFieldˣ) : Y.functionField) fun y hy =>
      let ⟨u, hu⟩ := key y hy; ⟨u, hu⟩
  obtain ⟨s', hs'⟩ := ClassicalLanglands.CurveBridge.exists_germToFunctionField_eq
    (U := V) (((α * β⁻¹ : Y.functionFieldˣ)⁻¹ : Y.functionFieldˣ) : Y.functionField) fun y hy => by
      obtain ⟨u, hu⟩ := key y hy
      refine ⟨(u⁻¹ : (Y.presheaf.stalk y)ˣ), ?_⟩
      rw [map_units_inv, hu, Units.val_inv_eq_inv_val]
  refine @fun _ => ⟨Units.mkOfMulEqOne s s' (Y.germToFunctionField_injective V ?_), hs⟩
  rw [map_mul, map_one, hs, hs', Units.mul_inv]

namespace BeilinsonDrinfeld

variable {k : Type u} [Field k] {X T : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Finite I] (x : T ⟶ power X I)

/-- A point is off the graphs when no map to the square of the curve sends it to the diagonal. -/
theorem mem_offGraphs_iff_forall (z : (X ⊗ T).left) :
    z ∈ offGraphs x ↔ ∀ i, (X ◁ coord x i).left z ∈ diagonalComplement X := by
  rw [mem_offGraphs]
  refine forall_congr' fun i => ?_
  have h := SetLike.ext_iff.1 (ClassicalLanglands.preimage_graphsComplementOpens (coord x i)
    (fun _ : Unit => 𝟙 X)) z
  rw [Scheme.Hom.mem_preimage, ClassicalLanglands.mem_graphsComplementOpens,
    ClassicalLanglands.mem_graphsComplementOpens, forall_const, forall_const] at h
  simp only [Category.comp_id] at h
  exact h.symm

variable [SmoothOfRelativeDimension 1 X.hom] [IsIntegral (X ⊗ X).left]

/-- **Local equations of the graphs**: a covering with, for each index, functions that are units
off the graph of that index and have associated germs on overlaps, pulled back from the equations
of the diagonal. -/
theorem exists_graph_equations :
    ∃ (W : Option X.left → (X ⊗ X).left.Opens) (t : ∀ c, Γ((X ⊗ X).left, W c))
      (C : Type u) (V : C → (X ⊗ T).left.Opens) (_ : ∀ j, Nonempty (V j)) (c : C → I → Option X.left)
      (hV : ∀ j i, V j ≤ (X ◁ coord x i).left ⁻¹ᵁ W (c j i)),
      (∀ y, ∃ j, y ∈ V j) ∧
      (∀ j i y (hy : y ∈ V j), (X ◁ coord x i).left y ∈ diagonalComplement X →
        IsUnit ((X ⊗ T).left.presheaf.germ _ y hy
          ((X ◁ coord x i).left.appLE (W (c j i)) (V j) (hV j i) (t (c j i))))) ∧
      (∀ j j' i y (hy : y ∈ V j ⊓ V j'), Associated
        ((X ⊗ T).left.presheaf.germ _ y hy.1
          ((X ◁ coord x i).left.appLE (W (c j i)) (V j) (hV j i) (t (c j i))))
        ((X ⊗ T).left.presheaf.germ _ y hy.2
          ((X ◁ coord x i).left.appLE (W (c j' i)) (V j') (hV j' i) (t (c j' i))))) ∧
      ∀ c (a : 𝟙_ _ ⟶ X) (w : (𝟙_ (Over (Spec (CommRingCat.of k)))).left)
        [IsDomain (X.left.presheaf.stalk (a.left w))]
        [IsDiscreteValuationRing (X.left.presheaf.stalk (a.left w))]
        (hy : (slice a).left (a.left w) ∈ W c) {ϖ : X.left.presheaf.stalk (a.left w)},
        Irreducible ϖ → Associated ((slice a).left.stalkMap (a.left w)
          ((X ⊗ X).left.presheaf.germ _ _ hy (t c))) ϖ := by
  obtain ⟨W, t, hcov, hunit, hass, hslice⟩ := exists_diagonal_equations (X := X)
  let V₀ : (I → Option X.left) → (X ⊗ T).left.Opens := fun c =>
    ⟨⋂ i, ((X ◁ coord x i).left ⁻¹ᵁ W (c i) : Set (X ⊗ T).left),
      isOpen_iInter_of_finite fun i => ((X ◁ coord x i).left ⁻¹ᵁ W (c i)).2⟩
  have hgerm : ∀ (i : I) {O : (X ⊗ X).left.Opens} {O' : (X ⊗ T).left.Opens}
      (e : O' ≤ (X ◁ coord x i).left ⁻¹ᵁ O) (y) (hy : y ∈ O') (s : Γ((X ⊗ X).left, O)),
      (X ⊗ T).left.presheaf.germ O' y hy ((X ◁ coord x i).left.appLE O O' e s) =
        (X ◁ coord x i).left.stalkMap y ((X ⊗ X).left.presheaf.germ O _ (e hy) s) := by
    intro i O O' e y hy s
    refine ((Scheme.Hom.germ_stalkMap_apply _ O y (e hy) s).trans ?_).symm
    delta Scheme.Hom.appLE
    rw [CategoryTheory.comp_apply]
    exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm
  refine ⟨W, t, {c : I → Option X.left // Nonempty (V₀ c)}, fun j => V₀ j.1, fun j => j.2,
    fun j => j.1, fun j i y hy => Set.mem_iInter.1 hy i, fun y => ?_, ?_, ?_, hslice⟩
  · choose c hc using fun i => hcov ((X ◁ coord x i).left y)
    exact ⟨⟨c, ⟨y, Set.mem_iInter.2 hc⟩⟩, Set.mem_iInter.2 hc⟩
  · intro j i y hy hyc
    rw [hgerm i]
    exact (hunit _ _ _ hyc).map _
  · intro j j' i y hy
    rw [hgerm i, hgerm i]
    exact (hass _ _ _ (Set.mem_iInter.1 hy.1 i) (Set.mem_iInter.1 hy.2 i)).map
      ((X ◁ coord x i).left.stalkMap y).hom

end BeilinsonDrinfeld

end AlgebraicGeometry
