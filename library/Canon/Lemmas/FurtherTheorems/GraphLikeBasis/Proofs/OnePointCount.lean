/-
The dimensions of the spaces of a surface with one coloured point.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Checks.WRT.Proofs.PointRank
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Manifold3.HeegaardManifold

/-!
# The dimensions for one coloured point

A point of colour `2 e` on the boundary of a handlebody can be the foot of a loop of colour at least
`e` on one more handle.  So the dimensions of the spaces with one point, weighted by the number of
these loops, add up to the dimension for the boundary of the handlebody with one more handle.

## Main results

* `FurtherTheorems.GraphLikeBasis.isOfType_of_handlebody`: the genus of the boundary.
* `FurtherTheorems.GraphLikeBasis.sum_finrank_recolour`: the sum of the dimensions.
-/

open BordismB Function Module Set WRT
open Canon.BHMVPlanar (LegPath)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- The boundary surface of a handlebody of genus `g` has genus `g`. -/
theorem isOfType_of_handlebody {E S : ClosedOrientedManifold 2} [IsEmpty E.carrier]
    (W : BordismB E S) {g : ℕ} (h : Nonempty (W.carrier ≃ₜ Manifold3.handlebody g)) :
    Surface.IsOfType S.carrier g 0 0 := by
  obtain ⟨e⟩ := h
  have h0 : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 ↔ t = Manifold.halfLineMk 0 := fun t => by
    constructor
    · intro ht
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i
      simp [Manifold.halfLineMk, ht]
    · rintro rfl
      simp [Manifold.halfLineMk]
  have hb : ∀ x, (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g) ↔ x ∈ range W.outEnd := by
    intro x
    rw [← Manifold3.mem_boundary_iff_of_homeomorph_handlebody e,
      TopManifold.boundary_eq_modelBoundary, W.boundary_eq]
    constructor
    · rintro (⟨p, -, -⟩ | ⟨⟨t, y⟩, ht, rfl⟩)
      · exact isEmptyElim p.2
      · exact ⟨y, congrArg (fun s => W.outCollar (s, y)) ((h0 t).1 ht).symm⟩
    · rintro ⟨y, rfl⟩
      exact Or.inr ⟨(Manifold.halfLineMk 0, y), (h0 _).2 rfl, rfl⟩
  let f : S.carrier → frontier (Manifold3.handlebody g) :=
    fun y => ⟨e (W.outEnd y), (hb _).2 ⟨y, rfl⟩⟩
  have hf : Continuous f := by fun_prop
  have hbij : Bijective f := by
    refine ⟨fun y y' h => ?_, fun z => ?_⟩
    · have h1 := congrArg Subtype.val h
      exact congrArg Prod.snd (W.injective_outCollar (e.injective (Subtype.ext h1)))
    · obtain ⟨y, hy⟩ := (hb (e.symm ⟨z, (Manifold3.isClosed_handlebody g).frontier_subset z.2⟩)).1
        (by simp)
      exact ⟨y, Subtype.ext (by simp [f, hy])⟩
  exact (Manifold3.isOfType_frontier_handlebody g).of_homeomorph
    (hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)).symm

/-- The dimension of the space of a surface with evenly coloured points is the number of admissible
colourings of loops, sticks and legs. -/
theorem finrank_eq_card_legPath {m : ℕ} (hm : 1 ≤ m) [hp : Fact (2 * m + 1).Prime] {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) {S : ExtendedSurface} {g : ℕ}
    (hS : Surface.IsOfType S.surface.carrier g 0 0) (P : BandedPoints S)
    (hP : ∀ i, Even (P.colour i) ∧ P.colour i < 2 * m) :
    finrank ℂ (PointStateSpace (2 * m + 1) A P) =
      Fintype.card (LegPath (2 * m - 1) m g P.colour) := by
  refine Nat.cast_injective (R := ℝ) ?_
  rw [Checks.PointRank.finrank_pointStateSpace hp.out (by omega) hA hS P fun i => ⟨(hP i).1, by
    obtain ⟨⟨a, ha⟩, h⟩ := hP i; omega⟩, Checks.PointRank.card_legPath_eq hm g _ hP,
    show (2 * m + 1) / 2 = m by omega]

/-- The two orders of summation over a triangle. -/
theorem sum_sum_range_succ (f : ℕ → ℕ) (m : ℕ) :
    ∑ e ∈ Finset.range m, ∑ c ∈ Finset.range (e + 1), f c =
      ∑ c ∈ Finset.range m, (m - c) * f c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ m, Finset.sum_range_succ _ m,
      ← add_assoc, ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c hc => ?_) (by simp)
    rw [Nat.succ_sub (Finset.mem_range.1 hc).le, Nat.succ_mul]

/-- Summed over a loop for the leg, the colourings with one leg are those with one more loop. -/
theorem sum_card_legPath_one {m : ℕ} (hm : 1 ≤ m) (g : ℕ) (c₀ : Fin 0 → ℕ) :
    ∑ e ∈ Finset.range m, (m - e) *
        Fintype.card (LegPath (2 * m - 1) m g fun _ : Fin 1 => 2 * e) =
      Fintype.card (LegPath (2 * m - 1) m (g + 1) c₀) := by
  have h0 := Canon.BHMVPlanar.sum_card_legPath (k := 2 * m - 1) (m := m) (g := g + 1) (n := 0)
    (by omega)
  have h1 := Canon.BHMVPlanar.sum_card_legPath (k := 2 * m - 1) (m := m) (g := g) (n := 1)
    (by omega)
  have h2 : ∀ c : Fin 0 → ℕ, Fintype.card (LegPath (2 * m - 1) m (g + 1) c) =
      Fintype.card (LegPath (2 * m - 1) m (g + 1) c₀) := fun c => by rw [Subsingleton.elim c c₀]
  rw [← sum_sum_range_succ fun c => Fintype.card (LegPath (2 * m - 1) m g fun _ : Fin 1 => 2 * c)]
  refine Eq.trans ?_ (h1.trans (h0.symm.trans (by simpa using h2 _)))
  rw [← (Equiv.funUnique (Fin 1) (Fin m)).symm.sum_comp, Finset.sum_range]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_bij' (fun c hc _ => ⟨2 * c, by
    have := e.isLt
    have := Finset.mem_range.1 hc
    omega⟩) (fun c _ => (c 0 : ℕ) / 2) (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_)
    (fun c hc => ?_) fun c hc => rfl
  · simpa using Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)
  · obtain ⟨-, h⟩ : Even (c 0 : ℕ) ∧ (c 0 : ℕ) ≤ 2 * e := by simpa using hc
    exact Finset.mem_range.2 (by omega)
  · simp
  · obtain ⟨⟨a, h⟩, -⟩ : Even (c 0 : ℕ) ∧ (c 0 : ℕ) ≤ 2 * e := by simpa using hc
    refine funext fun i => Fin.ext ?_
    rw [Subsingleton.elim i 0]
    show 2 * ((c 0 : ℕ) / 2) = c 0
    omega

/-- **The dimensions for one coloured point.**  A point of colour `2 e` counts `m - e` times, once
for every loop that it can be the stick of; together they give the surface with one more handle. -/
theorem sum_finrank_recolour {m : ℕ} [Fact (2 * m + 1).Prime] {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hm : 1 ≤ m) {S T E E' : ExtendedSurface}
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] (P : BandedPoints S)
    (hP : P.count = 1) {g : ℕ} (H : ExtendedBordismB E S)
    (hH : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g)) (H' : ExtendedBordismB E' T)
    (hH' : Nonempty (H'.toBordismB.carrier ≃ₜ Manifold3.handlebody (g + 1))) :
    ∑ e ∈ Finset.range m, (m - e) *
        finrank ℂ (PointStateSpace (2 * m + 1) A (P.recolour fun _ => 2 * e)) =
      finrank ℂ (PointStateSpace (2 * m + 1) A (BandedPoints.empty T)) := by
  have key : ∀ n, n = 1 → ∀ e, Fintype.card (LegPath (2 * m - 1) m g fun _ : Fin n => 2 * e) =
      Fintype.card (LegPath (2 * m - 1) m g fun _ : Fin 1 => 2 * e) := by
    rintro _ rfl e
    rfl
  rw [finrank_eq_card_legPath hm hA (isOfType_of_handlebody H'.toBordismB hH') _ fun i => i.elim0]
  refine Eq.trans (Finset.sum_congr rfl fun e he => ?_) (sum_card_legPath_one hm g _)
  have he := Finset.mem_range.1 he
  rw [finrank_eq_card_legPath hm hA (isOfType_of_handlebody H.toBordismB hH)
    (P.recolour fun _ => 2 * e) fun _ => ⟨even_two_mul e, by show 2 * e < 2 * m; omega⟩]
  exact congrArg _ (key _ hP e)

end FurtherTheorems.GraphLikeBasis
