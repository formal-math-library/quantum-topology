/-
Discs over the bigon on a neck of their structure.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Planes
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedPath
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckDistance
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckFamily
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckTerm

/-!
# Discs over the bigon on a neck

On the half disc about a point of the edges, the part in the fibre of a disc over the bigon solves
the equation of the neck.  At the mouth of the neck it is short and lies near a given compact set.

## Main definitions

* `SymplecticKhovanov.IsNeckPart hj ι s V D b G a r ρ R ε q w`: the map `w` is such a part.

## Main results

* `SymplecticKhovanov.IsNeckPart.exists_forall_mem`: the disc in the coordinates of the neck.
-/

open EmbeddedKahler Filter FloerAnalysis Function HeegaardFloer SeidelSmith Set
open scoped ContDiff Manifold Topology

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

namespace SymplecticKhovanov

variable {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {M X : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [Nonempty M] [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] {ι : M → E} {j : M → X} {s : ℝ}

/-- The map `w` is the part in the fibre of a disc over the bigon, on the half disc of radius `ρ`
about the point `b` of the edges, for a structure with the neck `D`.  It lies in the manifold off
the point `q` of the neck, with the bound `R`, and at the mouth it is short and near a point of
`G`. -/
structure IsNeckPart (hj : Manifold.IsChartExtension (Fin d → ℂ) j) (ι : M → E) (s : ℝ)
    (V : Bool → Set (M × (Fin N → ℂ))) (D : NeckData (d + N) (M × (Fin N → ℂ))) (b : Bool)
    (G : Set (M × (Fin N → ℂ))) (a r ρ R ε : ℝ) (q : ℝ × ℝ) (w : ℝ × ℝ → X × (Fin N → ℂ)) :
    Prop where
  exists_isTermSolution : ∃ O, IsTermSolution (Prod.map j id '' V false) (Prod.map j id '' V true)
      (fun z => (isChartExtension_prodMap hj).extendPath (D.fibres a r b
        (bend (rightCorner, stripForm planeBigon z))) z.1)
      (extend (Prod.map j id) D.velocity 0) (fun z => D.time a r b (z.1 + z.2 * Complex.I)) O w ∧
    (∀ z ∈ O, ‖edgeCoordinate b (z.1 + z.2 * Complex.I)‖ ≤ 1 / 16) ∧
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖edgeCoordinate b (z.1 + z.2 * Complex.I)‖ ≤ ρ → z ∈ O
  exists_eq : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ρ * Real.exp (-(Real.pi * z.2)) ≤ 1 / 16 →
    z ≠ q → ∃ m, j m = (w (neckPoint b ρ z)).1 ∧ min 1 (dist z q) * ‖ι m‖ ≤ R
  exists_mem : ∀ v : ℝ × ℝ → M × (Fin N → ℂ), (∀ t ∈ Icc (0 : ℝ) 1,
      ∀ᶠ z in 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (t, 0), Prod.map j id (v z) = w (neckPoint b ρ z)) →
    ∃ m ∈ G, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (planesEmbedding s N ι (v (t, 0))) (planesEmbedding s N ι m) ≤ ε ∧
        ‖fderivWithin ℝ (fun z => planesEmbedding s N ι (v z)) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
          (1, 0)‖ ≤ ε

/-- **The mouth of the neck.**  There the disc is short, in the coordinates of the neck, and near a
point of `G`. -/
theorem IsNeckPart.exists_forall_mem {hj : Manifold.IsChartExtension (Fin d → ℂ) j}
    {V : Bool → Set (M × (Fin N → ℂ))} {D : NeckData (d + N) (M × (Fin N → ℂ))} {b : Bool}
    {G : Set (M × (Fin N → ℂ))} {a r ρ R ε : ℝ} {q : ℝ × ℝ} {w : ℝ × ℝ → X × (Fin N → ℂ)}
    (hw : IsNeckPart hj ι s V D b G a r ρ R ε q w) (hρ : ρ < 1 / 16) (hq : q.2 ≠ 0)
    {v : ℝ × ℝ → M × (Fin N → ℂ)}
    (hv : ∀ z p, Prod.map j id p = w (neckPoint b ρ z) → v z = p) : ∃ m ∈ G, ∀ t ∈ Icc (0 : ℝ) 1,
      Prod.map j id (v (t, 0)) = w (neckPoint b ρ (t, 0)) ∧
      dist (planesEmbedding s N ι (v (t, 0))) (planesEmbedding s N ι m) ≤ ε ∧
      ‖fderivWithin ℝ (fun z => planesEmbedding s N ι (v z)) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
        (1, 0)‖ ≤ ε := by
  have h1 (t : ℝ) : ∀ᶠ z in 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (t, 0),
      Prod.map j id (v z) = w (neckPoint b ρ z) := by
    have h2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (t, 0), ρ * Real.exp (-(Real.pi * z.2)) < 1 / 16 ∧ z.2 ≠ q.2 :=
      ((by fun_prop : Continuous fun z : ℝ × ℝ => ρ * Real.exp (-(Real.pi * z.2))).continuousAt
        |>.eventually_lt_const (by simpa using hρ)).and
      (continuous_snd.continuousAt.eventually_ne hq.symm)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with z hz ⟨h3, h4⟩
    obtain ⟨m, hm, -⟩ := hw.exists_eq z hz h3.le fun h5 => h4 (h5 ▸ rfl)
    have h5 : Prod.map j id (m, (w (neckPoint b ρ z)).2) = w (neckPoint b ρ z) := Prod.ext hm rfl
    rw [hv z _ h5, h5]
  obtain ⟨m, hm, h2⟩ := hw.exists_mem v fun t _ => h1 t
  exact ⟨m, hm, fun t ht => ⟨(h1 t).self_of_nhdsWithin ⟨ht, mem_univ _⟩, h2 t ht⟩⟩

end SymplecticKhovanov
