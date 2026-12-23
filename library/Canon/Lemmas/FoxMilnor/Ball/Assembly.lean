/-
The Fox–Milnor factorisation for a slice disc in a compact `4`-manifold with boundary, from the
homology of the complements of the disc in the double and of its boundary in the boundary.
-/
import Canon.Lemmas.Alexander.HomologyOne
import Canon.Lemmas.CyclicCover.OrientedDuality
import Canon.Lemmas.Duality.EndVanishing
import Canon.Lemmas.Duality.Oriented.PoincareDualityOpen
import Canon.Lemmas.FoxMilnor.Assembly
import Canon.Lemmas.TopManifold.CollarDouble.Consumers
import Canon.Lemmas.TopManifold.CollarDouble.Splitting

/-!
# The Fox–Milnor factorisation for a slice disc: assembly

Let `X` be a compact `4`-manifold with boundary `Y` and `D` a slice disc in `X`.  The boundary of
`D` is the subset `Subtype.val ⁻¹' D` of `Y`; write `C` for its complement in `Y`.  In the double
`M` of `X` along `Y` with a collar (`TopManifold.collarDouble`) the disc lifts to a closed subset
`Z` (`TopManifold.CollarDouble.lift`), two copies of `D` joined by a cylinder on its boundary;
write `U` for the complement of `Z` in `M`.  The reflection of the double splits `U` symmetrically
along `C` (`TopManifold.CollarDouble.symmetricSplitting`).

This file proves the Fox–Milnor factorisation of the Alexander polynomials of `C` from the
following properties of `U` and `C`:

* `U` is path connected with infinite cyclic first integral homology, and its rational homology
  vanishes in the degrees `≥ 2` if that of `C` does;
* `U` and `C` carry orientations;
* for every path connected infinite cyclic covering of `U` and of `C`, a power of `t - 1` kills
  the homology of the covering near `Z` and near the boundary of `D`
  (`CyclicCovering.IsShiftNilpotentNear`);
* a point of the boundary of `D` has, in each of its neighbourhoods, the image of a map into `C`
  that is surjective on the first integral homology.

The properties are combined as in the case of the `4`-ball: the symmetric splitting gives an
infinite cyclic covering of `U`, split by two halves that meet in an infinite cyclic covering of
`C` (`SymmetricSplitting.exists_split_covering`); duality for the oriented complement `C` gives
the vanishing of its rational homology in the degrees `≥ 2` (the theorem
`subsingleton_singularHomology_rat_compl_of_hasFlatChartAt` of
`Canon.Lemmas.Duality.EndVanishing`); Milnor duality for the two coverings
(`CyclicCovering.exists_finite_and_associated_charpoly_of_hasFlatChartAt`) and the
multiplicativity of characteristic polynomials along the Mayer–Vietoris sequence of the two
halves (`FoxMilnor.exists_eq_T_mul_mul_invert_of_split_covering`) finish the proof.
-/

open CategoryTheory AlgebraicTopology TopManifold Polynomial LaurentPolynomial
open scoped Topology

namespace FoxMilnor

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] {Y D Kx : Set X}

/-- **The Fox–Milnor factorisation for a slice disc, from the homology of the complements.**  Let
`X` be a compact `4`-manifold with boundary `Y`, and `D` a slice disc in `X` whose boundary
`Subtype.val ⁻¹' D` in `Y` is connected and has a flat chart of `Y` at each of its points.  Let
`C` be the complement of the boundary of `D` in `Y` and `U` the complement of the lift of `D` in
the double of `X` along `Y` with a collar.  Suppose that:

* `U` is path connected, its first integral homology is infinite cyclic, and its rational
  homology vanishes in the degrees `≥ 2` if that of `C` does;
* `U` and `C` carry orientations `OU` and `OC`;
* for every path connected infinite cyclic covering of `U` and of `C`, a power of `t - 1` kills
  the homology of the covering near the lift of `D` and near the boundary of `D`;
* a point `z₀` of the boundary of `D` has, in each of its neighbourhoods, the image of a map
  into `C` that is surjective on the first integral homology.

Then every Alexander polynomial `Δ` of `C` is `± T ^ n * f * f(T⁻¹)` for an integer `n` and an
integral Laurent polynomial `f` with `f(1) = ± 1`. -/
theorem exists_eq_T_mul_mul_invert_of_isSliceDisc_of_homology (hY : Y = boundary 4 X)
    (hD : IsSliceDisc D Kx)
    (hflat : ∀ y ∈ (Subtype.val ⁻¹' D : Set ↥Y),
      HasFlatChartAt 3 1 (Subtype.val ⁻¹' D : Set ↥Y) y)
    (hconn : IsPreconnected (Subtype.val ⁻¹' D : Set ↥Y))
    [PathConnectedSpace ↥(CollarDouble.lift Y D)ᶜ]
    (hU : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(CollarDouble.lift Y D)ᶜ) ≃+ ℤ))
    (hUℚ : (∀ k, 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ))) →
      ∀ k, 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of ↥(CollarDouble.lift Y D)ᶜ)))
    {OU : singularChain ↥(CollarDouble.lift Y D)ᶜ 4 → ↥(CollarDouble.lift Y D)ᶜ → Prop}
    (hOU : IsOrientation OU)
    {OC : singularChain ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ 3 →
      ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ → Prop}
    (hOC : IsOrientation OC)
    (hgU : ∀ {E : Type} [TopologicalSpace E] [AddAction ℤ E] [PathConnectedSpace E]
      {p : E → ↥(CollarDouble.lift Y D)ᶜ} (hp : IsAddQuotientCoveringMap p ℤ),
      ∃ m : ℕ, CyclicCovering.IsShiftNilpotentNear hp
        (Subtype.val : ↥(CollarDouble.lift Y D)ᶜ → ↥(collarDouble Y)) (CollarDouble.lift Y D) m)
    (hgC : ∀ {E : Type} [TopologicalSpace E] [AddAction ℤ E] [PathConnectedSpace E]
      {q : E → ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ} (hq : IsAddQuotientCoveringMap q ℤ),
      ∃ m : ℕ, CyclicCovering.IsShiftNilpotentNear hq
        (Subtype.val : ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ → ↥Y) (Subtype.val ⁻¹' D : Set ↥Y) m)
    {z₀ : ↥Y} (hz₀ : z₀ ∈ (Subtype.val ⁻¹' D : Set ↥Y))
    (htube : ∀ N ∈ 𝓝 z₀, ∃ (W : Type) (_ : TopologicalSpace W)
      (f : C(W, ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ)), (∀ w, ((f w : ↥Y)) ∈ N) ∧
        Function.Surjective ⇑(((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)).hom)
    {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ Δ) :
    ∃ f : ℤ[T;T⁻¹], (eval₂ (RingHom.id ℤ) 1 f = 1 ∨ eval₂ (RingHom.id ℤ) 1 f = -1) ∧
      ∃ n : ℤ, Δ = T n * (f * invert f) ∨ Δ = -(T n * (f * invert f)) := by
  have hC : PathConnectedSpace ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ := hΔ.1
  have hC1 := hΔ.nonempty_singularHomology_one_addEquiv_int
  have := compactSpace_of_eq_boundary hY
  have := compactSpace_collarDouble_of_eq_boundary hY
  have hDcl : IsClosed D := hD.isProperSubmanifold.2.1
  have hZcl : IsClosed (CollarDouble.lift Y D) := hD.isClosed_lift
  have hKcl : IsClosed (Subtype.val ⁻¹' D : Set ↥Y) := hDcl.preimage continuous_subtype_val
  -- the rational homology of the two complements
  have hCℚ : ∀ k, 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ)) := fun k hk =>
    (Oriented.isPoincareDualityOn_univ hOC
      (by norm_num)).subsingleton_singularHomology_rat_compl_of_hasFlatChartAt hOC hKcl hconn
      (m := 3) (d := 1) le_rfl hflat hz₀ htube (by omega)
  have hUℚ' := hUℚ hCℚ
  -- the coverings
  have := CollarDouble.locallyPathConnectedSpace_compl_lift hY hDcl
  obtain ⟨l⟩ := hU
  obtain ⟨y₀⟩ := (inferInstance : Nonempty ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ)
  obtain ⟨E, _, _, p, hp, _, r, A, B, hr, -, -, -, hA, hB, hAB, hrA, htA, htB, -, -, EY, _, _, q,
    hq, _, h, hh, -⟩ := (CollarDouble.symmetricSplitting Y D y₀).exists_split_covering
      (CollarDouble.semilocallySimplyConnected_compl_lift hY hDcl) l
  -- the germs of the coverings near the disc and near its boundary
  obtain ⟨mE, hgE⟩ := hgU hp
  obtain ⟨mY, hgY⟩ := hgC hq
  -- duality
  obtain ⟨hfinY, _, hN3⟩ := CyclicCovering.exists_finite_and_associated_charpoly_of_hasFlatChartAt
    (exists_chart_of_eq_boundary hY) hKcl hflat (by norm_num) hOC hC1 hCℚ hq hgY
    (q := 1) (q' := 1) le_rfl le_rfl rfl
  exact exists_eq_T_mul_mul_invert_of_split_covering hp hq
    (CyclicCovering.exists_finset_forall_eq_top_of_hasFlatChartAt hKcl
      (exists_chart_of_eq_boundary hY) hflat hq 1)
    hA hB hAB (fun e he => htA 1 e he) (fun e he => htB 1 e he) r (fun e => hr 1 e) hrA h
    (fun y => hh 1 y)
    (CyclicCovering.subsingleton_homology_rat_of_hasFlatChartAt
      (exists_chart_of_eq_boundary hY) hKcl hflat hOC hC1 hCℚ hq hgY (q := 2) (by norm_num) rfl)
    ⟨hfinY, hN3⟩
    (CyclicCovering.exists_finite_and_associated_charpoly_of_hasFlatChartAt
      (exists_chart_collarDouble_of_eq_boundary hY) hZcl (fun z hz => hD.hasFlatChartAt_lift hY hz)
      (by norm_num) hOU ⟨l⟩ hUℚ' hp hgE (q := 1) (q' := 2) le_rfl (by norm_num) rfl)
    hΔ

end FoxMilnor
