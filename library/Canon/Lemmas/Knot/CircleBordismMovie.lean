/-
The movie of an embedded Morse surface between two circles.
-/
import Canon.Lemmas.Bordism.InCollarChart
import Canon.Lemmas.Bordism.MorseSurfaceChain
import Canon.Lemmas.Bordism.RegularLevelsCircles
import Canon.Lemmas.Diagram.ExistsDiagram

/-!
# The movie of an embedded Morse surface between two circles

A connected surface in `ℝ³ × ℝ` between two knots, on which the height is a Morse function, is
cut by regular levels into slabs; the slab charts give a movie of plane diagrams between diagrams
of the two knots.  Its Euler characteristic is that of the surface, it is connected, and its
deaths are at most as many as the maxima of the height.

## Main results

* `BordismB.IsMorseEmbedding.exists_planeMovie`: the movie.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace Knot

/-- A one-component link, renumbered, is itself. -/
theorem Link.sublink_equiv_fin_one
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (e : Fin 1 ≃ Fin 1) :
    L.sublink e.toEmbedding = L := by
  ext i s
  have : e i = i := Subsingleton.elim _ _
  simp [Link.sublink, this]

end Knot

namespace BordismB

open Knot Classical in
/-- **The movie of an embedded Morse surface between two circles.**  Let the connected bordism
`W` from the circle to the circle be embedded in `ℝ³ × ℝ` by `Φ` and the normalised Morse
function `f`, vertically near its incoming end, and let the knots `k₀` and `k₁` be its two
boundary circles, run in the direction of the circle.  Then a movie of plane diagrams leads from
a diagram of `k₀` to a diagram of `k₁`, with Euler characteristic minus twice the genus of `W`,
such that a choice of components respected by its steps is constant and the steps at which a
component ends are at most as many as the critical points of index `2`. -/
theorem IsMorseEmbedding.exists_planeMovie {W : BordismB circle circle} {f : W.carrier → ℝ}
    {Φ : W.carrier → EuclideanSpace ℝ (Fin 3)} (h : W.IsMorseEmbedding f Φ)
    [ConnectedSpace W.carrier] {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hΦ : ∀ p : EuclideanHalfSpace 1 × circle.carrier, p.1.1 0 < ε₀ →
      Φ (W.inCollar p) = Φ (W.inCollar (Manifold.halfLineMk 0, p.2)))
    (k₀ k₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hk₀ : ∀ θ : ℝ, Φ (W.inCollar (Manifold.halfLineMk 0, Circle.exp θ)) = k₀ 0 θ)
    (hk₁ : ∀ θ : ℝ, Φ (W.outCollar (Manifold.halfLineMk 0, Circle.exp θ)) = k₁ 0 θ)
    (x : W.carrier) :
    ∃ (M : Diagram.PlaneMovie) (D₀ D₁ : Diagram.PlaneDiagram 1),
      M.level 0 = ⟨1, D₀⟩ ∧ M.level (Fin.last M.length) = ⟨1, D₁⟩ ∧ D₀.IsDiagramOf k₀ ∧
      D₁.IsDiagramOf k₁ ∧ M.euler = -2 * (genus W (ConnectedComponents.mk x) : ℤ) ∧
      (∀ T : ∀ i, Fin (M.level i).1 → Bool,
        (∀ (i : Fin M.length) a b, (M.step i).Rel a b → T i.castSucc a = T i.succ b) →
        ∀ i a j b, T i a = T j b) ∧
      (Nat.card {i // ∃ a, ∀ b, ¬ (M.step i).Rel a b} : ℕ∞) ≤
        {y ∈ criticalSet W f | Manifold.morseIndexB (𝓡∂ 2) f y = 2}.encard := by
  obtain ⟨δ₁, hδ₁, htop⟩ := h.exists_forall_isotopic_of_isLevelLink k₁ hk₁
  obtain ⟨δ₀, hδ₀, hbot⟩ := h.exists_forall_isotopic_of_isLevelLink_inCollar hε₀ hΦ k₀ hk₀
  obtain ⟨N, t, z, η, ht, hη, ht0, ht0δ, htNδ, htN1, hreg, hslab, heuler, hjoin⟩ :=
    h.isMorseOn.exists_regular_levels_of_circles h.injOn x (lt_min hδ₀ hδ₁)
  have hval : ∀ v, v ∈ Icc (t 0 - η) (t (Fin.last N) + η) → ∃ y, f y = v := by
    intro v hv
    obtain ⟨ε, hε, hin⟩ := h.isMorseOn.inCollar
    have h0 : f (W.inCollar (Manifold.halfLineMk 0, (1 : Circle))) = 0 := by
      have e : ((Manifold.halfLineMk 0, (1 : Circle)) :
          EuclideanHalfSpace 1 × circle.carrier).1.1 0 = 0 :=
        Manifold.halfLineCoord_mk_of_nonneg le_rfl
      rw [hin _ (by rw [e]; exact hε), e, add_zero]
    have h1 := intermediate_value_univ (W.inCollar (Manifold.halfLineMk 0, (1 : Circle)))
      (W.outCollar (Manifold.halfLineMk 0, Circle.exp 0)) h.isMorseOn.contMDiff.continuous
    have h2 : f (W.outCollar (Manifold.halfLineMk 0, Circle.exp 0)) = 1 :=
      h.isMorseOn.apply_outCollar_zero _
    rw [h0, h2] at h1
    exact h1 ⟨by linarith [hv.1], by linarith [hv.2]⟩
  obtain ⟨G, S, c, hchain, hlinks, -, hcharts, heuler', hmax, hjoined⟩ :=
    h.exists_isSlabChain_of_levels ht hη ht0 htN1 hval hreg hslab hjoin
  -- the first level
  obtain ⟨X₀, D₀, hX₀, hD₀⟩ : ∃ (X₀ : LevelDiagram (G 0) (t 0))
      (D₀ : Diagram.PlaneDiagram 1), (⟨X₀.n, X₀.diagram⟩ : Diagram.PlaneLevel) = ⟨1, D₀⟩ ∧
        D₀.IsDiagramOf k₀ := by
    obtain ⟨n, L, γ, hL⟩ := hlinks 0
    obtain ⟨a, b, g, ψ, hc, hab, hG2, hG1⟩ := hcharts 0
    obtain ⟨e, hiso⟩ := hbot (t 0) ⟨by linarith, ht0δ.trans_le (min_le_left _ _)⟩ a b g ψ (G 0)
      hc hab hG2 hG1 n L γ hL
    have hn : n = 1 := by simpa using (Fintype.card_congr e).symm
    subst hn
    rw [L.sublink_equiv_fin_one e] at hiso
    obtain ⟨D, hD⟩ := L.exists_isDiagramOf
    exact ⟨⟨1, L, γ, D, hL, hD⟩, D, rfl, hD.of_isotopic hiso⟩
  obtain ⟨M, Y, hM0, hM1, hMe, hMd, hMc⟩ := hchain.exists_planeMovie X₀ hjoined
  -- the last level
  obtain ⟨D₁, hY, hD₁⟩ : ∃ D₁ : Diagram.PlaneDiagram 1,
      (⟨Y.n, Y.diagram⟩ : Diagram.PlaneLevel) = ⟨1, D₁⟩ ∧ D₁.IsDiagramOf k₁ := by
    obtain ⟨n, L, γ, D, hL, hD⟩ := Y
    obtain ⟨a, b, g, ψ, hc, hab, hG2, hG1⟩ := hcharts (Fin.last N)
    obtain ⟨e, hiso⟩ := htop (t (Fin.last N))
      ⟨by linarith [min_le_right δ₀ δ₁], by linarith⟩ a b g ψ (G (Fin.last N)) hc hab hG2 hG1
      n L γ hL
    have hn : n = 1 := by simpa using (Fintype.card_congr e).symm
    subst hn
    rw [L.sublink_equiv_fin_one e] at hiso
    exact ⟨D, rfl, hD.of_isotopic hiso⟩
  refine ⟨M, D₀, D₁, hM0.trans hX₀, hM1.trans hY, hD₀, hD₁,
    hMe.trans (heuler'.trans heuler), hMc, ?_⟩
  -- the maxima
  refine (Nat.cast_le.2 hMd).trans ?_
  have hcard : (Nat.card {i : Fin N // IsMaxAt (fun p => (G i.castSucc p).2) (c i)} : ℕ∞) =
      {i : Fin N | IsMaxAt (fun p => (G i.castSucc p).2) (c i)}.encard := by
    rw [← Set.Finite.cast_ncard_eq (Set.toFinite _), ← Nat.card_coe_set_eq]
    rfl
  rw [hcard]
  refine Set.encard_le_encard_of_injOn (f := z) (fun i hi => hmax i hi) fun i hi j hj hij => ?_
  rcases hslab i with ⟨-, hiI, -⟩ | ⟨hi', -⟩
  · rcases hslab j with ⟨-, hjI, -⟩ | ⟨hj', -⟩
    · rcases lt_trichotomy i j with hlt | heq | hlt
      · have := ht.monotone (Fin.succ_le_castSucc_iff.2 hlt)
        rw [hij] at hiI
        linarith [hiI.2, hjI.1]
      · exact heq
      · have := ht.monotone (Fin.succ_le_castSucc_iff.2 hlt)
        rw [hij] at hiI
        linarith [hjI.2, hiI.1]
    · exact absurd (hmax j hj).1 hj'
  · exact absurd (hmax i hi).1 hi'

end BordismB
