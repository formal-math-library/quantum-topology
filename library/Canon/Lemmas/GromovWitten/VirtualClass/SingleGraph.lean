/-
The virtual class on classes that live at the fixed maps with one graph.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ChartGroup
import Canon.Lemmas.GromovWitten.VirtualClass.VirtualLocalisation

/-!
# Classes at the fixed maps with one graph

The components of the space of fixed maps belong to the isomorphism classes of graphs.  So the
integral of a class that is zero at the maps with any other graph is one integral over the curves at
the vertices of the graph, divided by the number of symmetries of the graph.

## Main results

* `GromovWitten.FixedMaps.FixedSpace.integral_eq_graphIntegral`: the integral.
* `GromovWitten.FixedMaps.HasLocalForms.eval₂_eq_graphIntegral`: the value of the virtual class.
-/

open AlgebraicTopology GromovWitten.TorusKnotBrane Set StableMappingClass.Moduli
open StableMappingClass.Recon
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

/-- **The integral over the space of fixed maps** of a class that is zero at the maps with any other
graph. -/
theorem FixedSpace.integral_eq_graphIntegral {g h n d : ℕ} (G : NumberedGraph g h n d)
    {y : ComplexCohomology (FixedSpace g h n d)} (hy : ∀ G' ∉ range G.renumber,
      ComplexCohomology.pullback ⟨G'.glue, G'.continuous_glue⟩ y = 0) :
    FixedSpace.integral y = ((Nat.card G.automorphisms : ℂ) * ∏ k, (G.graph.degree k : ℂ))⁻¹ *
      graphIntegral (fun v => G.graph.genus v) (numPoints G.graph G.mark)
        (ComplexCohomology.pullback ⟨G.glue, G.continuous_glue⟩ y) := by
  obtain ⟨d', chart, hI, hc, hJ⟩ :=
    (NumberedGraph.existsUnique_isGluedIntegral (g := g) (h := h) (n := n) (d := d)).choose_spec.1
  let I := {G' : NumberedGraph g h n d // G' ∈ range G.renumber → G' = G}
  let G₀ : I := ⟨G, fun _ => rfl⟩
  refine (CurveGraph.isGluedIntegral_apply_eq
    (fun _ : I => finSumFinEquiv.symm) (fun i => i.1.two_lt)
    (q := fun i => ⟨i.1.glue, i.1.continuous_glue⟩) (fun i => i.1.isOpenMap_glue) (fun p => ?_)
    (G := fun i => i.1.automorphisms) (fun i x y => NumberedGraph.glue_eq_iff)
    (fun i => Finset.prod_ne_zero_iff.2 fun k _ => (i.1.graph.degree_pos k).ne')
    (fun i => i.1.automorphismCount_glue) ⟨d', chart, hI, fun c i => hc c i.1, hJ⟩ y).trans ?_
  · obtain ⟨G', x, rfl⟩ := exists_glue_eq p
    by_cases h : G' ∈ range G.renumber
    · obtain ⟨ρ, rfl⟩ := h
      obtain ⟨x, rfl⟩ := (G.isRenumbering_renumber ρ).homeomorph.surjective x
      exact ⟨G₀, x, (G.glue_renumber ρ x).symm⟩
    · exact ⟨⟨G', fun h' => (h h').elim⟩, x, rfl⟩
  · have h1 : Nat.card {i : I // ∃ x y, G₀.1.glue x = i.1.glue y} = 1 :=
      Nat.card_eq_one_iff_exists.2 ⟨⟨G₀, Classical.arbitrary _, _, rfl⟩, fun ⟨i, x, y, hxy⟩ =>
        Subtype.ext (Subtype.ext (i.2 (NumberedGraph.mem_range_renumber_iff.2 ⟨y, hxy.symm⟩)))⟩
    rw [finsum_eq_single _ G₀ fun i hi => ?_]
    · refine congrArg (fun c : ℂ => c⁻¹ * _) ?_
      refine (congrArg (fun c : ℕ => (c : ℂ) * _ * _) h1).trans ?_
      rw [Nat.cast_one, one_mul, Nat.cast_prod]
    · exact (congrArg _ ((congrArg _ (hy i.1 fun h => hi (Subtype.ext (i.2 h)))).trans
        (map_zero _))).trans (mul_zero _)

variable {g d a b e r : ℕ} {hd : 0 < d} {hr : r + 2 = 2 * g + 2 * d}
  {c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹]}

/-- **The value of the virtual class** at a class that is zero at the fixed maps with any other
graph. -/
theorem HasLocalForms.eval₂_eq_graphIntegral (hc : HasLocalForms hd hr c)
    (Γ : FixedGraph g d 0 a b e) {x : MapCohomology g d}
    (hx : ∀ {a' b' e' : ℕ} (Γ' : FixedGraph g d 0 a' b' e'),
      (∀ y y', graphMap hd Γ' y' ≠ graphMap hd Γ y) → graphPullback hd Γ' x = 0) (t : ℂˣ) :
    LaurentPolynomial.eval₂ (.id ℂ) t (c x) = (Nat.card (symmetryGroup Γ) : ℂ)⁻¹ *
      graphIntegral (fun v => Γ.genus v) (numPoints Γ ![])
        ((graphPullback hd Γ x).eval (algebraMap ℂ _ (t : ℂ)) *
          (inverseNormalClass Γ ![] (t : ℂ)).1) := by
  let G : NumberedGraph g 0 0 d := ⟨Γ, ![], fun v _ => exists_slotVertex_eq_of_pos hd Γ v⟩
  have hG : (Nat.card (symmetryGroup Γ) : ℂ) =
      Nat.card G.automorphisms * ∏ k, (G.graph.degree k : ℂ) := by
    rw [card_symmetryGroup, Nat.cast_mul, Nat.cast_prod]
    rfl
  rw [hc.eval₂_eq, hG, FixedSpace.integral_eq_graphIntegral G fun G' h => ?_]
  · rw [map_mul, FixedSpace.pullback_glue_inverseNormalClass,
      FixedSpace.pullback_glue_eval_restrict hd Γ]
  · obtain ⟨Γ', m, hm⟩ := G'
    obtain rfl : m = ![] := Subsingleton.elim _ _
    rw [map_mul, FixedSpace.pullback_glue_eval_restrict hd Γ', hx Γ' fun y y' hy => h ?_,
      Polynomial.eval_zero, zero_mul]
    exact (NumberedGraph.mem_range_renumber_iff (Γ := G)).2 ⟨_, Subtype.ext (Subtype.ext
      ((StableMap.toSmallModuli g 0 d).injective hy))⟩

end GromovWitten.FixedMaps
