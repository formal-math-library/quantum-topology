/-
The levels of a diagram as counts of slab points.
-/
import Canon.Lemmas.KnotFloer.GenusDetection.LevelPotential

/-!
# Levels as counts of slab points

On a doubly pointed diagram let a map to the circle of the surface without the basepoints turn
once round the second and take `-i` on no lower and `i` on no upper circle, and let the slab
points be the crossings at which the real part of its value is negative.  Then minus the number of
the slab points of a generator gives the levels of the second basepoint.

## Main results

* `FloerAnalysis.PointedDiagram.isLevel_neg_slabCount`.
-/

open Set Filter Topology HeegaardFloer
open scoped Manifold Real

noncomputable section

namespace FloerAnalysis.PointedDiagram

open Classical in
/-- **Levels from the slab**: minus the number of slab points of a generator. -/
theorem isLevel_neg_slabCount (D : PointedDiagram) (hk : D.k = 1) (z : Fin D.k → D.Surface)
    {σ τ : D.Generator → Fin D.d → Circle}
    {ρ : D.Generator → Equiv.Perm (Fin D.d)}
    (hσ : ∀ x, SymmetricProductSpace.mk (fun j => D.lower j (σ x j)) =
      (x : SymmetricProductSpace D.Surface D.d))
    (hρ : ∀ x, (fun j => D.upper j (τ x j)) = (fun j => D.lower j (σ x j)) ∘ ρ x)
    (m : Fin D.k) (hz : z m ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hwz : D.w m ≠ z m) {T : TopologicalSpace.Opens D.Surface}
    (hT : (T : Set D.Surface) = {D.w m, z m}ᶜ) (u : C(T, Circle))
    (hδ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (h : ∀ ζ, coordCircle (z m) ε ζ ∈ T)
      (hc : Continuous fun ζ => (⟨coordCircle (z m) ε ζ, h ζ⟩ : T)),
      Circle.displacement u
        (curvePath (fun ζ => (⟨coordCircle (z m) ε ζ, h ζ⟩ : T)) hc 0 (2 * π)) = 1)
    (hl : ∀ k ζ (h : D.lower k ζ ∈ T), (u ⟨D.lower k ζ, h⟩ : ℂ) ≠ -Complex.I)
    (hu : ∀ k ζ (h : D.upper k ζ ∈ T), (u ⟨D.upper k ζ, h⟩ : ℂ) ≠ Complex.I)
    (Q : Set D.Surface)
    (hQ : ∀ a b s t (h : D.upper b t ∈ T), D.lower a s = D.upper b t →
      ((u ⟨D.upper b t, h⟩ : ℂ).re < 0 ↔ D.upper b t ∈ Q)) :
    D.IsLevel (Set.finite_range z).toFinset fun x =>
      -((Finset.univ.filter fun j => D.lower j (σ x j) ∈ Q).card : ℤ) := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hrange : (Set.finite_range z).toFinset = {z m} := by
    ext p
    simp only [Set.Finite.mem_toFinset, mem_range, Finset.mem_singleton]
    exact ⟨fun ⟨i, hi⟩ => by rw [← hi, Subsingleton.elim i m], fun h => ⟨m, h.symm⟩⟩
  have hτ : ∀ x : D.Generator, SymmetricProductSpace.mk (fun j => D.upper j (τ x j)) =
      (x : SymmetricProductSpace D.Surface D.d) := fun x =>
    ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨ρ x, hρ x⟩).symm.trans (hσ x)
  have hT' : ∀ b t, D.upper b t ∈ T := fun b t => by
    rw [← SetLike.mem_coe, hT, mem_compl_iff, mem_insert_iff, mem_singleton_iff]
    rintro (h | h)
    · exact (D.w_notMem_circle m b).2 ⟨t, h⟩
    · exact (notMem_of_mem_offCurves hz).2 b ⟨t, h⟩
  set W : D.Surface → ℤ := fun p =>
    if h : p ∈ T then if (u ⟨p, h⟩ : ℂ).re < 0 then 1 else 0 else 0 with hW
  have hn := D.isLevel_neg_sum_half m hz hwz hT u hδ hl hu W
    (fun q => dif_pos q.2) hτ
  have hsum : ∀ x, ∑ j, W (D.upper j (τ x j)) =
      ((Finset.univ.filter fun j => D.lower j (σ x j) ∈ Q).card : ℤ) := fun x => by
    have h1 : ∀ j, W (D.upper j (τ x j)) =
        if D.lower (ρ x j) (σ x (ρ x j)) ∈ Q then 1 else 0 := fun j => by
      have hp : D.upper j (τ x j) = D.lower (ρ x j) (σ x (ρ x j)) := congrFun (hρ x) j
      rw [hW, ← hp]
      exact (dif_pos (hT' _ _)).trans (if_congr (hQ _ _ _ _ _ hp.symm) rfl rfl)
    rw [Finset.sum_congr rfl fun j _ => h1 j,
      Equiv.sum_comp (ρ x) fun j => if D.lower j (σ x j) ∈ Q then (1 : ℤ) else 0,
      Finset.sum_boole]
  simp only [hsum] at hn
  rw [← hrange] at hn
  exact hn

end FloerAnalysis.PointedDiagram

end
