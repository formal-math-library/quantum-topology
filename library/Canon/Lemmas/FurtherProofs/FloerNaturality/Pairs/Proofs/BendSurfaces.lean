/-
Bend morphisms of two vertices with the same circles over different marked surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendPaths

/-!
# Bend morphisms and marked surfaces

The identifications of the complexes of one pair of families over two marked surfaces carry the bend
morphisms to each other. Along a family of marked surfaces near a given one there are regular paths
that can be joined, so the bend morphisms correspond locally. The cone of a marked surface joins it
to the given surface.

## Main results

* `FurtherProofs.FloerNaturality.CircleVertex.IsGood.eventually_hasCommonBend`: surfaces near a
  given one.
* `FurtherProofs.FloerNaturality.vertexIso_comp_of_isBendHom_surface`: two surfaces.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {L N : NeckPlace E} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k}
  {f : Flavour} {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀)
  (H : ∀ X : SurfaceMotion E, X.IsTrivial → X.Carries m S Q a₀ b₀ S Q a₀ b₀)
  {c : BoundaryCoordinates E.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
  {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)}
  {hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀'} {hQ' : IsSidedClass (E := N.model hc) m S' Q'}
  {hR' : HasReferences (E := N.model hc) m Q' a₀' b₀'} (hS' : DependsOnCircles S')
  (H' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial →
    X.Carries (E := N.model hc) m S' Q' a₀' b₀' S' Q' a₀' b₀')
  {v : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'} {u : CircleVertex m f S Q a₀ b₀}

/-- The vertex with another path of the same data. -/
abbrev CircleVertex.over (u : CircleVertex m f S Q a₀ b₀) {Z : MarkedSurface E.Surface}
    (r : LowPath u.path.1 3 u.gens Z) : CircleVertex m f S Q a₀ b₀ :=
  { u with surface := Z, path := ⟨u.path.1, r⟩ }

/-- It is good as long as the disc is kept. -/
theorem CircleVertex.IsGood.over (hu : u.IsGood N) {Z : MarkedSurface E.Surface}
    (hZ : N.IsKeptBy Z) (r : LowPath u.path.1 3 u.gens Z) : (u.over r).IsGood N :=
  ⟨hu.lower, hu.upper, hu.strong, hZ, hu.isQuiet⟩

/-- **The paths of a family near one surface** have common bend morphisms. -/
theorem CircleVertex.IsGood.eventually_hasCommonBend (hu : u.IsGood N)
    {X : ℝ → MarkedSurface E.Surface} (hX : IsSurfaceFamily univ fun t => (X t).map)
    (hK : ∀ t, N.IsKeptBy (X t)) (t₀ : ℝ) : ∃ J : ∀ t, LowPath u.path.1 3 u.gens (X t),
      ∀ᶠ t in 𝓝 t₀, HasCommonBend hQ hR hB hQ' hR' v (u.over (J t₀)) (u.over (J t)) := by
  have hs := hQ.isSided hu.strong
  have hS := hs.isStrong (i := 0) (j := 1) (ha := u.isLower) (hb := u.isUpper) (hx := u.crosses)
    (by simp) (by simp)
  obtain ⟨J, hJ⟩ := exists_lowPath_family (D := withCircles u.isLower u.isUpper u.crosses)
    (A := u.path.1) (p := 3) (S := u.gens) (by norm_num) ENNReal.ofNat_ne_top
    hs.choose_spec.one (fun x hx y h => (hS.1 x y h).1 hx) hS.2 hX t₀
  obtain ⟨δ, hδ, hJ⟩ := Metric.eventually_nhds_iff_ball.1 hJ
  refine ⟨J, ?_⟩
  filter_upwards [ball_mem_nhds t₀ hδ] with t ht
  set γ : ℝ → ℝ := fun s => t₀ + Real.smoothTransition s * (t - t₀) with hγ
  have hγs : ContDiff ℝ ∞ γ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hγb : ∀ s, γ s ∈ ball t₀ δ := fun s => by
    rw [mem_ball, dist_eq_norm, Real.norm_eq_abs] at ht ⊢
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans_lt ht
  have key : ∀ a b, a = t₀ → b = t →
      HasCommonBend hQ hR hB hQ' hR' v (u.over (J a)) (u.over (J b)) →
        HasCommonBend hQ hR hB hQ' hR' v (u.over (J t₀)) (u.over (J t)) := by
    rintro _ _ rfl rfl h
    exact h
  exact key (γ 0) (γ 1) (by simp [hγ]) (by simp [hγ]) fun _ _ _ _ hg hg' =>
    vertexIso_comp_of_isBendHom_curve hQ hR (K := fun s => X (γ s)) (q := fun s => J (γ s))
      (fun s => hJ (γ s) (hγb s) (fun r => γ (s + r)) (hγs.comp (contDiff_const.add contDiff_id))
        (by rw [add_zero])) (fun s => hK _) hg hg'

include H hS' H' in
/-- **Other surfaces.**  The identification of two vertices with the same circles over different
marked surfaces carries the bend morphism of the one to that of the other. -/
theorem vertexIso_comp_of_isBendHom_surface (hL : IsShrunkCoordinate N.coord L.coord (1 / 32))
    {Z : MarkedSurface E.Surface} {q : CirclePath S u.isLower u.isUpper u.crosses Z}
    (hu' : u.IsGood L) (hu : u.IsGood N)
    (hw' : CircleVertex.IsGood L { u with surface := Z, path := q })
    (hw : CircleVertex.IsGood N { u with surface := Z, path := q }) {g g'}
    (hg : IsBendHom hB hQ' hR' hu v g) (hg' : IsBendHom hB hQ' hR' hw v g') :
    (vertexIso hQ hR u { u with surface := Z, path := q }).hom ≫ g' = g := by
  have hLN {Y : MarkedSurface E.Surface} (h : L.IsKeptBy Y) : N.IsKeptBy Y := fun x hx =>
    h x ((hL.mem_source x).1 hx).1
  obtain ⟨M, hM, hN⟩ := NeckPlace.exists_between (r := 1 / 4) (l := 1 / 8)
    (by norm_num; exact hL) (by norm_num) (by norm_num)
  have hE {Y : MarkedSurface E.Surface} (hY : L.IsKeptBy Y) (r : LowPath u.path.1 3 u.gens Y) :
      ∃ g, IsBendHom hB hQ' hR' (hu.over (hLN hY) r) v g :=
    ((hu'.over hY r).shrunk hM).exists_isBendHom hQ hR H hB hQ' hR' hN _ v
  have hP {Y : MarkedSurface E.Surface} (hY : L.IsKeptBy Y) (r r' : LowPath u.path.1 3 u.gens Y) :
      HasCommonBend hQ hR hB hQ' hR' v (u.over r) (u.over r') := fun h h' _ _ =>
    vertexIso_comp_of_isBendHom_path hQ hR H hS' H' hL (u := u.over r) (q := ⟨u.path.1, r'⟩)
      (hu'.over hY r) h (hu'.over hY r') h'
  have key (Y : MarkedSurface E.Surface) (hY : L.IsKeptBy Y) :
      (∀ r : LowPath u.path.1 3 u.gens (.refl E.Surface),
        HasCommonBend hQ hR hB hQ' hR' v u (u.over r)) ↔
      ∀ r : LowPath u.path.1 3 u.gens Y, HasCommonBend hQ hR hB hQ' hR' v u (u.over r) := by
    let P (t : ℝ) : Prop := ∀ r : LowPath u.path.1 3 u.gens (Y.cone t),
      HasCommonBend hQ hR hB hQ' hR' v u (u.over r)
    have h : IsLocallyConstant P := by
      refine (IsLocallyConstant.iff_eventually_eq P).2 fun t₀ => ?_
      obtain ⟨J, hJ⟩ := hu.eventually_hasCommonBend hQ hR (hB := hB) (hQ' := hQ') (hR' := hR')
        (v := v) (X := fun t => Y.cone t)
        ((MarkedSurface.isSurfaceFamily_cone (X := fun _ : ℝ => Y)
          (Y.isSurfaceFamily_const univ)).comp (c := fun t : ℝ => ((0 : ℝ), t))
            (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ => ⟨mem_univ _, mem_univ _⟩)
        (fun t => hLN (hY.cone t)) t₀
      exact hJ.mono fun t e => propext ⟨fun h r => ((h (J t)).trans e.symm (hE (hY.cone _) _)).trans
        (hP (hY.cone _) _ _) (hE (hY.cone _) _), fun h r => ((h (J t₀)).trans e
          (hE (hY.cone _) _)).trans (hP (hY.cone _) _ _) (hE (hY.cone _) _)⟩
    have h := h.apply_eq_of_preconnectedSpace 0 1
    simp only [P] at h
    rw [MarkedSurface.cone_zero, MarkedSurface.cone_one] at h
    exact h.to_iff
  obtain ⟨r⟩ := nonempty_lowPath (D := withCircles u.isLower u.isUpper u.crosses)
    (A := u.path.1) (p := 3) (S := u.gens) (by norm_num) ENNReal.ofNat_ne_top Z
  refine ((key Z hw'.isKeptBy).1 ((key _ hu'.isKeptBy).2 (hP hu'.isKeptBy u.path.2)) r).trans
    (fun h h' _ _ => ?_) (hE hw'.isKeptBy r) hu hw g g' hg hg'
  exact vertexIso_comp_of_isBendHom_path hQ hR H hS' H' hL (u := u.over r) (q := q)
    (hu'.over hw'.isKeptBy r) h hw' h'

end FurtherProofs.FloerNaturality
