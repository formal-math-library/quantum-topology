/-
Periodic domains of two families of curves and their lifts.
-/
import Canon.Lemmas.FloerAnalysis.ISO.PeriodicBridge

/-!
# Periodic domains and periodic lifts

Each curve of a family that cuts a surface has a cut function, which jumps by one across the curve.
A periodic lift of two families is a continuous function `L` with integral coefficients `n` and `m`
such that `L` differs from the combination of the cut functions by an integer everywhere and by zero
at the base points.  These differences, the values of the lift, are the periodic domains.

## Main results

* `Published2.Links.PeriodicDomain.isPeriodicLift_iff`: the lifts are the functions whose values
  are a periodic domain.
* `Published2.Links.PeriodicDomain.existsUnique_isPeriodicLift`: a periodic domain has one lift.
-/

open Set FloerAnalysis.Isotopy Manifold3

namespace Published2.Links.PeriodicDomain

variable {X : Type*} [TopologicalSpace X] {ι κ : Type*} [Fintype ι] [Fintype κ]
  {F : CutFamily X ι} {G : CutFamily X κ} {b : Set X}

/-- **Periodic lifts.**  For all families of cuts, coefficients and base points, a continuous
function is a periodic lift exactly when its values are an official periodic domain. -/
theorem isPeriodicLift_iff {n : ι → ℤ} {m : κ → ℤ} {L : C(X, ℝ)} :
    IsPeriodicLift F G b n m L ↔
      ∃ φ : X → ℤ, IsPeriodicDomain univ F.union G.union b φ ∧
        ∀ x, liftValue F G n m L x = φ x := by
  refine ⟨IsPeriodicLift.exists_isPeriodicDomain, ?_⟩
  rintro ⟨φ, hφ, h⟩
  refine ⟨fun x => ?_, fun y hy => by rw [h, hφ.2.1 y hy, Int.cast_zero]⟩
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub]
  exact (AddCircle.coe_eq_zero_iff 1).2 ⟨φ x, by simpa [liftValue] using (h x).symm⟩

/-- **A periodic domain has exactly one lift.**  Let the curves of the two families cross in
crossing charts and let no base point lie on a curve.  A periodic domain determines the
coefficients and the continuous function of a periodic lift whose values off the curves it gives. -/
theorem existsUnique_isPeriodicLift [LocallyConnectedSpace X]
    (hX : ∀ p ∈ F.union ∩ G.union, ∃ c, IsCrossingChart univ F.union G.union p c)
    (hb : b ⊆ (F.union ∪ G.union)ᶜ) {φ : X → ℤ}
    (hφ : IsPeriodicDomain univ F.union G.union b φ) :
    ∃! l : (ι → ℤ) × (κ → ℤ) × C(X, ℝ), IsPeriodicLift F G b l.1 l.2.1 l.2.2 ∧
      ∀ x ∉ F.union ∪ G.union, liftValue F G l.1 l.2.1 l.2.2 x = φ x := by
  obtain ⟨n, m, L, hL, hv⟩ := exists_periodicLift_of_isPeriodicDomain hb hφ hX
  refine ⟨(n, m, L), ⟨hL, hv⟩, ?_⟩
  rintro ⟨n', m', L'⟩ ⟨-, hv'⟩
  have h : ∀ x ∈ univ, x ∉ F.union ∪ G.union → (φ x : ℝ) + (F.combo n x + G.combo m x) = L x :=
    fun x _ hx => by rw [← hv x hx, liftValue, sub_add_cancel]
  have h' : ∀ x ∈ univ, x ∉ F.union ∪ G.union →
      (φ x : ℝ) + (F.combo n' x + G.combo m' x) = L' x :=
    fun x _ hx => by rw [← hv' x hx, liftValue, sub_add_cancel]
  have hn : n' = n := funext fun i => by
    obtain ⟨p, hp⟩ := (F.isConnected i).nonempty
    obtain ⟨q, -, hq, hqG⟩ :=
      mem_closure_iff.1 (subset_closure_sdiff_union hX i hp) univ isOpen_univ (mem_univ p)
    exact coeff_eq_of_localLift isOpen_univ L'.continuous.continuousOn L.continuous.continuousOn
      h' h hq (mem_univ q) hqG
  have hm : m' = m := funext fun j => by
    obtain ⟨p, hp⟩ := (G.isConnected j).nonempty
    obtain ⟨q, -, hq, hqF⟩ := mem_closure_iff.1
      (subset_closure_sdiff_union (exists_crossingChart_swap hX) j hp) univ isOpen_univ (mem_univ p)
    rw [union_comm F.union] at h h'
    exact coeff_eq_of_localLift isOpen_univ L'.continuous.continuousOn L.continuous.continuousOn
      (fun x hx hx' => (add_comm (F.combo n' x) _ ▸ h' x hx hx'))
      (fun x hx hx' => (add_comm (F.combo n x) _ ▸ h x hx hx')) hq (mem_univ q) hqF
  obtain rfl := hn
  obtain rfl := hm
  refine Prod.ext rfl (Prod.ext rfl (ContinuousMap.ext fun x => ?_))
  exact congrFun (Continuous.ext_on dense_compl_unions L'.continuous L.continuous
    fun x hx => (h' x trivial hx).symm.trans (h x trivial hx)) x

end Published2.Links.PeriodicDomain
