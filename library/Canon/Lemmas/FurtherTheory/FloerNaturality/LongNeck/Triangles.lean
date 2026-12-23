/-
The triangle near a triangle followed by a continuation disc, for a long neck.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Pieces
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Zeros
import Canon.Lemmas.FloerAnalysis.GLUA.GluableIsometry
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckEnd
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBreaking
import Canon.Lemmas.FloerAnalysis.TRI.VertexGluedMembers

/-!
# Triangles of a long neck

A triangle and a continuation disc leaving its top vertex are nondegenerate pieces in joined
charts.  Then for every long neck the family with the strip inserted has exactly one triangle near
their splice, it has the class of the splice, it tends to the splice, and it is regular.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_triangle_near_splice`: the triangle.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis

open Punctured
open GLUB (IsSplicedAt stripCurve stripPointIn)

/-- A Whitney triangle is given by its values on the strip without the origin. -/
theorem IsWhitneyTriangle.ext_stripForm {X : Type*} [TopologicalSpace X] [T2Space X]
    {Tα Tβ Tγ : Set X} {x y v : X} {a b : C(closedBall (0 : ℂ) 1, X)}
    (ha : IsWhitneyTriangle Tα Tβ Tγ x y v a) (hb : IsWhitneyTriangle Tα Tβ Tγ x y v b)
    (h : EqOn (stripForm a) (stripForm b) triangleStrip) : a = b := by
  refine GLUB.eq_of_forall_stripPointIn fun s t => ?_
  by_cases hst : (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip
  · rw [GLUB.apply_stripPointIn, GLUB.apply_stripPointIn, h hst]
  · have h0 : (((s : ℝ), t) : ℝ × ℝ) = 0 := by
      by_contra h
      exact hst ⟨⟨s.2, mem_univ _⟩, h⟩
    obtain ⟨hs0, rfl⟩ := Prod.ext_iff.1 h0
    rw [Prod.snd_zero, ha.apply_stripPointIn_zero s hs0, hb.apply_stripPointIn_zero s hs0]

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jij Jjl J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {T₀ T' : ℝ}

/-- **The triangle of a long neck.**  Near a triangle and a continuation disc that are pieces in
joined charts the family with the strip inserted has for every long neck exactly one triangle of
the class of the splice; it tends to the splice and is regular. -/
theorem MultiAnalyticData.exists_triangle_near_splice (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hJij : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jij)
    (hJjl : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jjl)
    (hJ' : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J')
    {F : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl J T₀} (hT₀ : 1 ≤ T₀)
    {S : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hS : IsStripFamily (range ∘ D.curve i) (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric
      univ J J' T' fun s t => S t s)
    (hp : 2 < p) (hp' : p ≠ ⊤) {x y v z : SymmetricProductSpace D.Surface D.d}
    {u w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ₁ Ψ₂ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W₁ W₂ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    {P : ∀ k, PuncturedPiece (CR.realSubspace D.d) (isSpaced_vertexPunctures k) p (Fin 0 → ℝ)}
    (h : IsTopPieces (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v z F.1 S u w Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R P)
    (hT₀R : T₀ ≤ R) (hT'R : T' ≤ R)
    (hu : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u)
    (hw : IsWhitneyDisk (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v z w)
    {k : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y z}
    (hk : spliceThird (Quot.mk _ ⟨u, hu⟩) (Quot.mk _ ⟨w, hw⟩) = k)
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : Topology.IsEmbedding e) :
    ∃ δ > 0, ∀ ε > 0, ∀ᶠ T in atTop,
      ∃ a ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (insertTop T F.1 fun s t => S t s) k,
        IsRegularTriangle p (insertTop T F.1 fun s t => S t s) (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y z a ∧
        IsSplicedAt (stripCurve e u) (stripCurve e w) ε 0 (2 * T) (stripCurve e a) ∧
        ∀ b ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (insertTop T F.1 fun s t => S t s) k,
          IsSplicedAt (stripCurve e u) (stripCurve e w) δ 0 (2 * T) (stripCurve e b) → b = a := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
  have hisom : Isometry e := Isometry.of_dist_eq fun _ _ => rfl
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hiff : ∀ (ε g : ℝ) (a : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsSplicedAt (stripCurve e u) (stripCurve e w) ε 0 g (stripCurve e a) ↔
        IsSplicedAt (stripCurve id u) (stripCurve id w) ε 0 g (stripCurve id a) :=
    fun _ _ _ => GLUA.isSplicedAt_comp_isometry hisom
  simp only [hiff]
  have hρ : ρ / 2 < ρ := half_lt_self h.joined.fst.radius_pos
  set M : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    fun T => insertTop T F.1 fun s t => S t s with hMdef
  have hM : ∀ T > R, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl J' (2 * T + max T' 0) (M T) :=
    fun T hT => F.2.insertTop hS hT₀ (hT₀R.trans_lt hT) (hT'R.trans_lt hT)
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps (i := i) (j := j) (l := l)
  obtain ⟨n, e', he'⟩ := Δ.exists_isStripTarget
  -- the zeros of the glued equation
  obtain ⟨m, hm, hzero⟩ := exists_regular_glued_zero (K := M) hp hp' h.radius_eq h.nondegenerate
    (h.isJoinedPieces (lt_add_one R) hp hp') <| by
      filter_upwards [eventually_ge_atTop (2 * (R + 1))] with T hT hN
      exact h.exists_glued_coefficients F.2.2.2.2.2 (fun s hs t ht => (hS.2 s hs t).2.1 ht) hT₀R
        hT'R (lt_add_one R) hN hT
  obtain ⟨e₁, he₁, T₁, hclass⟩ := exists_triangleClass_eq_spliceThird hNc hNo hNd hu hw
  obtain ⟨e₂, he₂, T₂, hread⟩ := exists_reading_of_close h.joined hρ rfl rfl h.radius_eq h.sol_fst
    h.sol_snd hp hp' hm
  obtain ⟨hx, hy, hv⟩ := hu.vertices_mem
  have hz := (D.mem_of_isWhitneyDisk hw).2
  refine ⟨e₂, he₂, fun ε hε => ?_⟩
  obtain ⟨m', hm', T₃, hdist⟩ := exists_dist_gluedSection_le h.joined hρ rfl rfl h.radius_eq
    h.sol_fst h.sol_snd hp hp' (lt_min hε he₁)
  filter_upwards [hzero m' hm', eventually_isLongNeck vertexPunctures, eventually_gt_atTop T₁,
    eventually_gt_atTop T₂, eventually_gt_atTop T₃, eventually_ge_atTop (R + 1),
    eventually_gt_atTop ε⁻¹] with T hzero hN hT₁ hT₂ hT₃ hTR hTε
  obtain ⟨η, hη, hball, hop, hbij, huniq⟩ := hzero hN
  obtain ⟨-, hd⟩ := hdist T hT₃ hN η hη
  set G : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl J' (2 * T + max T' 0) := ⟨M T, hM T (by linarith)⟩
  have hsq : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (t : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), M T ζ q (M T ζ q t) = -t := fun ζ hζ =>
    (G.2.2.1 ζ ⟨ball_subset_closedBall hζ, fun h => by
      rcases h with rfl | rfl | rfl <;> simp at hζ⟩).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  have hchart := h.joined.isTriangleChart_glue hTR
  obtain ⟨R', hab⟩ := (Δ.hasTriangleCoefficients hij hjl Jij Jjl J' _).exists_const hchart G 0
  have hC : gluePunctures vertexPunctures T = {0} := by simp [gluePunctures, vertexPunctures]
  -- the zero is a triangle
  obtain ⟨a, ha, hsm, heq, hreg, hform⟩ : ∃ a : C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace D.Surface D.d), IsWhitneyTriangle (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y z a ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension a) (ball 0 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) (diskExtension a) ζ Complex.I =
        M T ζ (diskExtension a ζ)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) (diskExtension a) ζ (1 : ℂ))) ∧
      IsRegularTriangle p (M T) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x y z a ∧
      ∀ q ∈ triangleStrip,
        stripForm a q = glueTop T Φ₁ Φ₂ (q, rep (gluedSection P hN + η) q) := by
    generalize gluedSection P hN + η = ξ at hball hop hbij
    revert ξ
    generalize hN.isSpaced isSpaced_vertexPunctures = hC'
    revert hC'
    rw [hC]
    intro hC' ξ hball hop hbij
    obtain ⟨a, ha, hsm, heq, hsec⟩ := exists_triangle_of_zero hp hp' hchart hab hsq hx hy hz
      ⟨ρ / 2, hρ, hball⟩ hop
    exact ⟨a, ha, hsm, heq, ⟨_, _, _, _, _, _, hchart, ξ, hsec, hop, hbij.2⟩, hsec.2⟩
  have hclose : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip →
      dist (a (stripPointIn s t)) (GLUB.splice (fun s t => u (stripPointIn s t))
        (fun s t => w (stripPointIn s t)) 0 (2 * T) s t) ≤ min ε e₁ := fun s t hst => by
    rw [GLUB.apply_stripPointIn, hform _ hst]
    exact hd s t hst
  have hmem : a ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (M T) k :=
    ⟨ha, (hclass T hT₁ a ha fun s t hst => (hclose s t hst).trans (min_le_right _ _)).trans hk,
      hsm, heq⟩
  refine ⟨a, hmem, hreg, ⟨by linarith [inv_pos.2 hε], fun s t => ?_⟩, fun b hb hbs => ?_⟩
  · by_cases hst : (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip
    · exact (hclose s t hst).trans (min_le_left _ _)
    · have h0 : (((s : ℝ), t) : ℝ × ℝ) = 0 := by
        by_contra h
        exact hst ⟨⟨s.2, mem_univ _⟩, h⟩
      obtain ⟨hs0, rfl⟩ := Prod.ext_iff.1 h0
      simp only [stripCurve, GLUB.splice, id, Prod.snd_zero, sub_zero]
      rw [if_pos (by linarith [hN.pos]), ha.apply_stripPointIn_zero s hs0,
        hu.apply_stripPointIn_zero s hs0, dist_self]
      exact hε.le
  -- a triangle near the splice is the zero
  have hr := hread T hT₂ hN b hbs.2
  have hbs := Δ.isSmoothTriangle_of_mem hij hjl hil hJij hJjl hJ' (J := G) hb
  obtain ⟨K, hK, hpc⟩ := Δ.exists_pieceTriangle_of_mem hij hjl hil hJij hJjl hJ' (F := G)
    (he' j i hij.symm) hb
  obtain ⟨ζ, hζ, hζ0⟩ : ∃ ζ : PuncturedSections D.d (hN.isSpaced isSpaced_vertexPunctures) p,
      EqOn (rep ζ) (fun q => glueTop T Ψ₁ Ψ₂ (q, stripForm b q)) triangleStrip ∧
        gluedEquation Φ₁ Φ₂ (M T) T ζ = 0 := by
    generalize hN.isSpaced isSpaced_vertexPunctures = hC'
    revert hC'
    rw [hC]
    exact fun hC' => hchart.exists_section_of_pieceTriangle (he' j i hij.symm) hp' hρ hK hsq hbs.1
      hbs.2.1 hbs.2.2 hpc fun q hq => ⟨(hr q hq).1, (hr q hq).2.2.1⟩
  have hadd : gluedSection P hN + (ζ - gluedSection P hN) = ζ := add_sub_cancel _ _
  have hζη := huniq (ζ - gluedSection P hN) (hadd.symm ▸ hζ0) fun q => by
    by_cases hq : q ∈ triangleStrip
    · rw [map_sub, Pi.sub_apply, hζ hq]
      exact (hr q hq).2.2.2
    · rw [rep_of_notMem _ (by rwa [puncturedStrip_glue rfl rfl]), norm_zero]
      exact hm.le
  refine hbs.1.ext_stripForm ha fun q hq => ?_
  rw [hform q hq, ← hζη, hadd, hζ hq]
  exact (hr q hq).2.1.symm

end FloerAnalysis
