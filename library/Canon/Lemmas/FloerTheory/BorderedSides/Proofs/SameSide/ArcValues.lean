/-
The values of the arcs of two diagrams placed exactly at one side.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Exact
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.ContractingCurves

/-!
# Values on the arcs

For two diagrams placed at one side the arcs with one end are, below the side, the same core
along one path each.  So a cocycle of the surface that extends below the side takes on them
values that differ by one conjugation, whatever the end.

## Main definitions

* `FloerTheory.BorderedSides.arcLoop`: an arc as a loop at the puncture.

## Main results

* `FloerTheory.BorderedSides.IsPlaced.exists_arc_conjugator`.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter BorderedFloer FloerAnalysis IsLocalCocycle

noncomputable section

namespace FloerTheory.BorderedSides

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}

/-- An arc run by a whole turn is a loop at the puncture. -/
def arcLoop (H : AnalyticBorderedDiagram Z) (q : Fin (4 * k)) (s : ℝ) (hs : |s| = 1) :
    Path H.puncture H.puncture where
  toFun t := arcTurn H q s t
  continuous_toFun := (H.arc_spec.1 _).1.continuous.comp (by fun_prop)
  source' := by simp [arcTurn, (H.arc_spec.1 _).2.1]
  target' := by
    show H.arc _ (Circle.exp (2 * Real.pi * (s * ((1 : I) : ℝ)))) = _
    rw [Icc.coe_one, mul_one]
    rcases abs_eq (zero_le_one' ℝ) |>.1 hs with rfl | rfl <;>
      simp [(H.arc_spec.1 _).2.1, Circle.exp_neg]

/-- The loop of an arc misses the α-circles. -/
theorem arcLoop_notMem {q : Fin (4 * k)} {s : ℝ} (hs : |s| = 1) (t : I) :
    arcLoop H q s hs t ∉ ⋃ i, range (H.alpha i) := fun h =>
  let ⟨i, hi⟩ := mem_iUnion.1 h
  disjoint_left.1 ((H.arc_spec.1 (Z.matching q)).2.2.2 i) (mem_range_self _) hi

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {ψ : Z.Surface → Y}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] {ι : P → Y}
  {U : Set P} {e : H.Surface → P} {e' : H'.Surface → P}

/-- **The arcs differ by one conjugation.** -/
theorem IsPlaced.exists_arc_conjugator (hι : Continuous ι) (h : IsPlaced H o ψ ι U e)
    (h' : IsPlaced H' o ψ ι U e') (hx' : IsExact H' ι U e') {g : H.Surface → H'.Surface}
    (hgc : Continuous g) (hg : ∀ x, e' (g x) = e x) {G : Type} [Group G]
    {φ : H'.Surface → H'.Surface → G} (hφ : IsLocalCocycle φ)
    (hk : ∀ i, Killed φ (range (H'.alpha i))) :
    ∃ d : G, ∀ q s s', ∀ (hs : LeavesBy H q s) (hs' : LeavesBy H' q s'),
      hφ.holonomy (g H.puncture) (Path.Homotopic.Quotient.mk ((arcLoop H q s hs.1).map hgc)) =
        d * hφ.holonomy H'.puncture (Path.Homotopic.Quotient.mk (arcLoop H' q s' hs'.1)) * d⁻¹ := by
  obtain ⟨hS, hext⟩ := hx'.alpha_extends
  obtain ⟨χ, u, hχ, hu⟩ := hext G φ hφ hk
  have hf : Continuous (ι ∘ e') := hι.comp h'.contMDiff.continuous
  set f : H'.Surface → lowerBody ι U := fun x => ⟨(ι ∘ e') x, hS x⟩
  obtain ⟨τ, hτ0, hτ1, hτr, harc⟩ := h.arcs
  obtain ⟨τ', hτ0', hτ1', hτr', harc'⟩ := h'.arcs
  set z₀ : lowerBody ι U := ⟨ψ (Z.planePoint 0), hτ1 ▸ hτr (mem_range_self 1)⟩
  let T : Path (f (g H.puncture)) z₀ :=
    { toFun := fun r => ⟨τ r, hτr (mem_range_self r)⟩
      continuous_toFun := τ.continuous.subtype_mk _
      source' := Subtype.ext (hτ0.trans (congrArg ι (hg _).symm))
      target' := Subtype.ext hτ1 }
  let T' : Path (f H'.puncture) z₀ :=
    { toFun := fun r => ⟨τ' r, hτr' (mem_range_self r)⟩
      continuous_toFun := τ'.continuous.subtype_mk _
      source' := Subtype.ext hτ0'
      target' := Subtype.ext hτ1' }
  obtain ⟨w, hw, -⟩ := hχ.exists_follows T.continuous (1 : G)
  obtain ⟨w', hw', -⟩ := hχ.exists_follows T'.continuous (1 : G)
  set E := w 1 * (w 0)⁻¹
  set E' := w' 1 * (w' 0)⁻¹
  refine ⟨u (g H.puncture) * E⁻¹ * E' * (u H'.puncture)⁻¹, fun q s s' hs hs' => ?_⟩
  obtain ⟨F, hFr, hF0, hF1, hFs⟩ := harc q s hs
  obtain ⟨F', hFr', hF0', hF1', hFs'⟩ := harc' q s' hs'
  let K : C(I × I, lowerBody ι U) :=
    ⟨fun p => ⟨F p, hFr (mem_range_self p)⟩, F.continuous.subtype_mk _⟩
  let K' : C(I × I, lowerBody ι U) :=
    ⟨fun p => ⟨F' p, hFr' (mem_range_self p)⟩, F'.continuous.subtype_mk _⟩
  let core : Path z₀ z₀ :=
    { toFun := fun t => K (t, 1)
      continuous_toFun := by fun_prop
      source' := Subtype.ext ((hFs 1).1.trans hτ1)
      target' := Subtype.ext ((hFs 1).2.trans hτ1) }
  have ha := hχ.holonomy_eq_conj_of_homotopy (b := core) (τ := T)
    (a := ((arcLoop H q s hs.1).map hgc).map (hf.subtype_mk hS)) K
    (fun t => Subtype.ext ((hF0 t).trans (congrArg ι (hg _).symm))) (fun t => rfl)
    (fun r => Subtype.ext (hFs r).1) (fun r => Subtype.ext (hFs r).2) hw
  have hb := hχ.holonomy_eq_conj_of_homotopy (b := core) (τ := T')
    (a := (arcLoop H' q s' hs'.1).map (hf.subtype_mk hS)) K'
    (fun t => Subtype.ext (hF0' t)) (fun t => Subtype.ext ((hF1' t).trans (hF1 t).symm))
    (fun r => Subtype.ext (hFs' r).1) (fun r => Subtype.ext (hFs' r).2) hw'
  rw [holonomy_of_gauge hχ hφ hf hS hu] at ha hb
  set A := hφ.holonomy (g H.puncture) (Path.Homotopic.Quotient.mk ((arcLoop H q s hs.1).map hgc))
  set B := hφ.holonomy H'.puncture (Path.Homotopic.Quotient.mk (arcLoop H' q s' hs'.1))
  have h2 : E * ((u (g H.puncture))⁻¹ * A * u (g H.puncture)) * E⁻¹ =
      E' * ((u H'.puncture)⁻¹ * B * u H'.puncture) * E'⁻¹ := ha.symm.trans hb
  calc A = u (g H.puncture) * E⁻¹ *
        (E * ((u (g H.puncture))⁻¹ * A * u (g H.puncture)) * E⁻¹) *
        E * (u (g H.puncture))⁻¹ := by group
    _ = _ := by rw [h2]; group

end FloerTheory.BorderedSides

end
