/-
The pairing of the domain of a class from a generator to itself with the first Chern class, for a
given frame.
-/
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.CLS.Periodic
import Canon.Lemmas.FloerAnalysis.IND.PeriodicMeasures
import Canon.Lemmas.FloerAnalysis.SpinClass.BallIndependence
import Canon.Lemmas.FloerAnalysis.SpinClass.GeneratorClass
import Canon.Lemmas.FloerAnalysis.SpinPairing.TuplePairing
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Surface.TorusType

/-!
# The pairing of a loop in a framed manifold

A class from a generator of the structure `s` to itself has, less its multiplicity at the
basepoint, a periodic domain, and this pairs with `c₁(s)` to the index less twice that
multiplicity: the index formula read with Proposition 7.5 of Ozsváth and Szabó, *Holomorphic
disks and topological invariants for closed three-manifolds*.  The statement is for circles on an
embedded surface, so that it serves each pair of a triple diagram, and for a manifold with a
positive frame.

## Main results

* `FurtherNotions.RelativeGrading.hasChernPairing_loop`: the pairing.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

noncomputable section

namespace FurtherNotions.RelativeGrading

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → M}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **The pairing of a loop**: the index less twice the multiplicity at the basepoint. -/
theorem hasChernPairing_loop (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {n : ℕ} {H₁ H₂ : Set M} {a b : Fin (n + 1 - 1) → Circle → S} {z : S}
    (hD : Manifold3.IsPointedHeegaardDiagram n 1 H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ b j)
      fun _ => ι z)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hemb : Topology.IsEmbedding ι) (hdι : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p))
    (hrange : range ι = H₁ ∩ H₂) (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b j (Circle.exp θ))
    {x : SymmetricProductSpace S (n + 1 - 1)} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {s : Manifold.VectorFieldClass (𝓡 3) M}
    (hs : ∃ p, SymmetricProductSpace.mk p = x ∧
      IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ b j) (ι z) (ι ∘ p) s)
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x} {μ : ℤ} {f : S → ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ μ)
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) :
    Manifold3.IsPeriodicDomain univ (⋃ k, range (a k)) (⋃ k, range (b k)) {z}
        (fun p => f p - f z) ∧
      HasChernPairing o H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ b j)
        (extend ι (fun p => f p - f z) 0) s (μ - 2 * f z) := by
  have hsp := hD.isHeegaardSplitting
  have : ConnectedSpace M := hsp.connectedSpace
  let j : S ≃ₜ ↥(H₁ ∩ H₂) := hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)
  obtain ⟨eS⟩ := hsp.nonempty_homeomorph_inter_standard
  have hS : Surface.IsOfType S n 0 0 :=
    Surface.isOfType_of_homeomorph_standard (j.trans eS)
  have : ConnectedSpace S := hS.connectedSpace
  have : CompactSpace S := hS.compactSpace
  have hP : Manifold3.IsPeriodicDomain univ (⋃ k, range (a k)) (⋃ k, range (b k)) {z}
      fun p => f p - f z :=
    hf.isPeriodicDomain_sub_const ha.isClosed_range hb.isClosed_range fun p hp =>
      congrArg f (mem_singleton_iff.1 hp)
  refine ⟨hP, ?_⟩
  obtain ⟨p, hpx, hp⟩ := hs
  obtain ⟨q, hqa, hqx⟩ := hx.1
  obtain ⟨r, hrb, hrx⟩ := hx.2
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 (hqx.trans hpx.symm)
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff r q).1 (hrx.trans hqx.symm)
  have hp' : IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ b j) (ι z) (ι ∘ q) s := by
    rw [show q = p ∘ π.symm from funext fun k => by simp [hπ]]
    exact SpinClass.isGeneratorSpinClass_comp_perm π.symm hp
  obtain ⟨w, hw, v, hv, hball, hvs⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hp'
  obtain ⟨K, hK, hKe⟩ := SpinPairing.exists_hasChernPairing_tuple (n := n) hD he ho hι hemb hdι
    hrange ha hb hab hsa hsb hw τ hqa (fun k => by simpa [hτ] using hrb (τ k)) hv hball hP
  rw [← IND.pointMeasure_mk, hqx] at hKe
  obtain ⟨σ, Z, sgn, ψ, hσ, hzero, hsgn, hσa, hψ, hσb, hψX, hsum⟩ :=
    RegionIndex.exists_quarticSection ha hb hab hsa hsb
  have hind := IND.index_formula_of_section ha hb hab hσ hzero hsgn hσa
    (fun k => hψ.comp (hb.continuous k)) hσb hψX hsum hx hx hμ hf
  let C : Cells.CurvePair S (n + 1 - 1) := ⟨fun c => if c then b else a,
    fun c => by cases c <;> assumption, hab⟩
  have hcross : ∀ u ∈ SymmetricProductSpace.points x, IsCrossing (range ∘ a) (range ∘ b) u :=
    fun u hu => (Cells.CurvePair.isCrossing_iff C).2
      (Cells.CurvePair.mem_crossings_of_mem_points (P := C) hx hu)
  have hd : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ u ∈ R, f u = regionValue f R :=
    fun R hR u hu => hf.eqOn_region ha.isClosed_range hb.isClosed_range hR hu
  simp only [sub_eq_add_neg] at hKe
  rw [eulerMeasure_add_const ha hb hab hsa hsb hd, pointMeasure_add_const f _ hcross,
    hS.eulerCharacteristic_eq_of_punctured] at hKe
  have h2 : (K : ℚ) = ((μ - 2 * f z : ℤ) : ℚ) := by
    rw [hKe]
    push_cast [show n + 1 - 1 = n from rfl] at hind ⊢
    linear_combination -hind
  rw [← Int.cast_inj.1 h2, ← hvs]
  exact hK

end FurtherNotions.RelativeGrading

end
