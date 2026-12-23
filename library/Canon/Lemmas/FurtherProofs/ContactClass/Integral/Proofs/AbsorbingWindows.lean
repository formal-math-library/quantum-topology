/-
Lemmas only: no domain leaves the windows of a frame or tuples that are kept.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Renumber
import Canon.Lemmas.RefinedNotions.OpenBookClass.KeptTuples
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.PathChange
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Frame

/-!
# Windows that absorb

Let the upper circles of a diagram avoid a set.  The generators with a point in each of some windows
are an absorbing set, if domains beside the lower circles keep these windows off the set: no domain
that is not negative and vanishes at the basepoint leads out of them.  So are the generators with a
point in the square of each window of a frame that the upper circles follow, if the lower ones avoid
its tether.

## Main results

* `FurtherProofs.ContactClass.isAbsorbing_of_keepsTuples`: the lower circles keep the windows.
* `FurtherProofs.ContactClass.isAbsorbing_upper`: the upper circles follow a frame.
-/

open Set Function FloerAnalysis FloerAnalysis.HS HeegaardFloer Manifold3
open FloerAnalysis.AnalyticBridge (pointed)
open RefinedNotions (KeepsTuples)
open Complex (I)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {κ : Type*}

/-- **Windows that are kept** by a family with the same circles as the lower one, off a set that the
upper circles avoid. -/
theorem isAbsorbing_of_keepsTuples (hd : 0 < D.genus + 1 - 1) {d : ℕ}
    {a : Fin d → Circle → D.Surface} (ha : CurveFamily.IsCurveFamily a)
    (h : range (range ∘ D.lower) = range (range ∘ a)) {K C : Set D.Surface} {W : κ → Set D.Surface}
    (hR : KeepsTuples a D.basepoint K C {x | ∀ j, ∃ p ∈ SymmetricProductSpace.points x, p ∈ W j})
    (hK : Disjoint K (circleSet D.upper)) :
    IsAbsorbing D {x | ∀ j, ∃ p ∈ SymmetricProductSpace.points x.1, p ∈ W j} := by
  have hca := (pointed D hd).isCurveFamily_lower
  have hcb := (pointed D hd).isCurveFamily_upper
  obtain ⟨τ, hτ'⟩ := Transport.exists_equiv_of_range_eq
    (Transport.injective_range_of_disjoint ha.disjoint)
    (Transport.injective_range_of_disjoint hca.disjoint) h.symm
  obtain rfl : d = D.genus + 1 - 1 := by simpa using Fintype.card_congr τ.symm
  have hτ : range ∘ D.lower = (range ∘ a) ∘ τ := funext hτ'
  intro x y φ f hf hf0 hfz hx
  -- the class and its domain between the circles of the family and the upper ones
  have hoff : offCurves (range ∘ D.lower) (range ∘ D.upper) =
      offCurves (range ∘ a) (range ∘ D.upper) := by
    rw [hτ, offCurves, offCurves, curveUnion, curveUnion]
    exact congrArg (fun s => (s ∪ _)ᶜ) (τ.surjective.iUnion_comp (range ∘ a))
  have hclass : ∀ {T T' : Set (SymmetricProductSpace D.Surface (D.genus + 1 - 1))}, T = T' →
      ∀ φ : WhitneyClass T (torus (range ∘ D.upper)) x.1 y.1,
        ∃ φ' : WhitneyClass T' (torus (range ∘ D.upper)) x.1 y.1, ∀ p n,
          (∃ u h, Quot.mk _ ⟨u, h⟩ = φ ∧ HasMultiplicity SymmetricProductSpace.mk p u n) ↔
            ∃ u h, Quot.mk _ ⟨u, h⟩ = φ' ∧ HasMultiplicity SymmetricProductSpace.mk p u n := by
    rintro _ _ rfl φ
    exact ⟨φ, fun _ _ => .rfl⟩
  obtain ⟨φ', hφ'⟩ := hclass (hτ ▸ torus_comp_perm (range ∘ a) τ) φ
  have hf' : IsDomain (range ∘ a) (range ∘ D.upper) φ' f := fun p hp n =>
    (hφ' p n).symm.trans (hf p (hoff ▸ hp) n)
  obtain ⟨s, t, s', t', hs, ht, hs', ht', hj, -⟩ := exists_boundary_jumps ha hcb hf'
  refine hR.mem_of_nonneg (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hcb.continuous i)).isClosed) hK (fun u hu v hv =>
      hf'.eq_of_mem_connectedComponentIn (fun i => (isCompact_range (ha.continuous i)).isClosed)
        (fun i => (isCompact_range (hcb.continuous i)).isClosed) hu hv) (fun u hu => hf0 u ?_) hfz
    ⟨s, t, hs, ht, fun k θ hk => hj k θ fun j hj => hk (mem_iUnion.2 ⟨j, hj⟩)⟩
    (fun p hp => ?_) (fun p hp => ?_) hx
  · rw [hoff]
    exact hu
  · rw [← ht', SymmetricProductSpace.mem_points_mk] at hp
    obtain ⟨i, rfl⟩ := hp
    exact mem_iUnion.2 ⟨i, _, rfl⟩
  · rw [← hs', SymmetricProductSpace.mem_points_mk] at hp
    obtain ⟨i, rfl⟩ := hp
    exact mem_iUnion.2 ⟨i, _, rfl⟩

/-- **The upper circles follow a frame**, and the lower ones avoid its tether. -/
theorem isAbsorbing_upper {Z : Set D.Surface} {Ψ : κ → OpenPartialHomeomorph D.Surface ℂ}
    (hd : 0 < D.genus + 1 - 1) (hΨ : IsFrame Z Ψ) (hZ : D.basepoint ∈ Z)
    (hb : Follows Z Ψ I (circleSet D.upper)) (ha : Disjoint (tether Z Ψ I) (circleSet D.lower)) :
    IsAbsorbing D {x | MeetsSquares Ψ x.1} := by
  intro x y φ f hf hf0 hfz hx
  have hca := (pointed D hd).isCurveFamily_lower
  have hcb := (pointed D hd).isCurveFamily_upper
  obtain ⟨s, t, s', t', hs, ht, hs', ht', -, hj⟩ := exists_boundary_jumps hca hcb hf
  have hoff : (circleSet D.upper ∪ circleSet D.lower)ᶜ =
      offCurves (range ∘ D.lower) (range ∘ D.upper) := by
    rw [union_comm]
    rfl
  refine hΨ.meetsSquares_upper_of_disjoint hcb hb (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hca.continuous i)).isClosed) ha (fun u hu v hv => ?_)
      (fun u hu => hf0 u (hoff ▸ hu)) hZ hfz
    ⟨s', t', hs', ht', fun k θ hk => hj k θ fun j hj => hk (mem_iUnion.2 ⟨j, hj⟩)⟩
    (fun p hp => ?_) (fun p hp => ?_) hx
  · replace hv : v ∈ connectedComponentIn (circleSet D.upper ∪ circleSet D.lower)ᶜ u := hv
    rw [hoff] at hv
    exact hf.eq_of_mem_connectedComponentIn (fun i => ((pointed D hd).isClosed_circles i).1)
      (fun i => ((pointed D hd).isClosed_circles i).2) (hoff.le hu) hv
  · rw [← hs, SymmetricProductSpace.mem_points_mk] at hp
    obtain ⟨i, rfl⟩ := hp
    exact mem_iUnion.2 ⟨i, _, rfl⟩
  · rw [← ht, SymmetricProductSpace.mem_points_mk] at hp
    obtain ⟨i, rfl⟩ := hp
    exact mem_iUnion.2 ⟨i, _, rfl⟩

end FurtherProofs.ContactClass

end
