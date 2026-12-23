/-
The sums of the contributions to the skein-valued count are compatible.
-/
import Canon.Lemmas.BareCurves.Value.Classes
import Canon.Lemmas.FurtherProofs.SkeinCount.SmallPerturbations
import Canon.Lemmas.FurtherProofs.SkeinCount.UniqueTerm

/-!
# The sum of the contributions

The sums of the contributions for different bounds on the Euler characteristic are compatible.  So
they are the classes of one element of the completed skein.

## Main result

* `SkeinCount.exists_forall_eq_sum`: the sum in the completed skein.
-/

open AlgebraicTopology BareCurves Filter Manifold Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

variable {F : Set ℂ}

/-- Compatible elements of the skein are the classes of one element of the completed skein. -/
theorem exists_completedSkein {D : Set ℤ} (hD : ∀ M N, M ≤ N → N ∈ D → M ∈ D)
    {s : ℤ → CountSkein F} (hs : ∀ M N, M ≤ N → N ∈ D → s N - s M ∈ orderSubgroup F M) :
    ∃ x : CompletedSkein F, ∀ N ∈ D, x.1 N = (s N : CountSkein F) := by
  have hs' {M N} (h : M ≤ N) (hN : N ∈ D) :
      (s N : CountSkein F ⧸ orderSubgroup F M) = (s M : CountSkein F) := by
    refine QuotientAddGroup.eq.2 ?_
    have h1 := neg_mem (hs M N h hN)
    rwa [neg_sub, sub_eq_neg_add] at h1
  by_cases h : ∃ N ∈ D, ∀ M ∈ D, M ≤ N
  · obtain ⟨N, hN, h⟩ := h
    exact ⟨CompletedSkein.of (s N), fun M hM => hs' (h M hM) hN⟩
  · push Not at h
    obtain rfl | ⟨N₀, hN₀⟩ := D.eq_empty_or_nonempty
    · exact ⟨0, fun N hN => hN.elim⟩
    have h1 (k : ℕ) : N₀ + k ∈ D := by
      induction k with
      | zero => simpa using hN₀
      | succ k ih =>
        obtain ⟨M, hM, hk⟩ := h _ ih
        exact hD _ M (by push_cast; omega) hM
    have h2 (N) : N ∈ D := hD N _ (by omega) (h1 (N - N₀).toNat)
    refine ⟨⟨fun N => (s N : CountSkein F), fun M N hMN y hy => (hs' hMN (h2 N)).symm.trans ?_⟩,
      fun N _ => rfl⟩
    exact QuotientAddGroup.eq.2 (orderSubgroup_antitone F hMN (QuotientAddGroup.eq.1 hy))

/-- A finite list of a set gives one of each part. -/
theorem IsListOf.exists_of_subset {X : Type} [TopologicalSpace X] {i : thickening F → X}
    {S S' : Set (BareMap (range i))} {m : ℕ} {u : Fin m → BareMap (range i)} (hu : IsListOf S' u)
    (h : S ⊆ S') : ∃ (m : ℕ) (u : Fin m → BareMap (range i)), IsListOf S u := by
  obtain ⟨m', ⟨e⟩⟩ := Finite.exists_equiv_fin {k // ∃ v ∈ S, v.IsIsomorphic (u k)}
  choose v hv hvu using fun k : {k // ∃ v ∈ S, v.IsIsomorphic (u k)} => k.2
  refine ⟨m', fun j => v (e.symm j), fun j => hv _, fun w hw => ?_⟩
  obtain ⟨k, hk, huniq⟩ := hu.2 w (h hw)
  refine ⟨e ⟨k, w, hw, hk⟩, ?_, fun j hj => ?_⟩
  · simpa using hk.trans (hvu ⟨k, w, hw, hk⟩).symm
  · rw [← e.symm_apply_eq]
    exact Subtype.ext (huniq _ (hj.trans (hvu _)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation F)} {𝔰 : Manifold.SpinStructureB _ p₀}
  {B : Brane J i 𝔰} {hJ : IsAlmostComplexStructure J} {Λ : Perturbation σ J (range i)}

/-- The contribution of a curve has an order. -/
theorem HasTerm.mem_orderSubgroup {u : BareMap (range i)} {y : CountSkein F}
    (h : HasTerm B Λ u hJ y) {N : ℤ} (hN : N ≤ -eulerCharacteristic u.carrier) :
    y ∈ orderSubgroup F N := by
  obtain ⟨-, -, -, w, D, -, -, rfl⟩ := h
  exact AddSubgroup.subset_closure ⟨D, _, fun j hj => HahnSeries.coeff_single_of_ne (by omega), rfl⟩

/-- A regular perturbation is regular for fewer maps and larger Euler characteristics. -/
theorem IsRegular.mono {S S' : Set (BareMap (range i))} {n n' : ℤ} (h : IsRegular B Λ hJ S n)
    (hS : S' ⊆ S) (hn : n ≤ n') : IsRegular B Λ hJ S' n' := by
  have h' : solutions Λ S' n' ⊆ solutions Λ S n := fun v hv => ⟨hS hv.1, hv.2.1, hn.trans hv.2.2⟩
  obtain ⟨⟨m, u, hu⟩, h⟩ := h
  exact ⟨hu.exists_of_subset h', fun v hv => h v (h' hv)⟩

/-- **The sums of the contributions** are the classes of one element of the completed skein. -/
theorem exists_forall_eq_sum (Λ : Perturbation σ J (range i)) (S : Set (BareMap (range i))) :
    ∃ x : CompletedSkein F, ∀ n, IsRegular B Λ hJ S n →
      ∃ (m : ℕ) (u : Fin m → BareMap (range i)) (y : Fin m → CountSkein F),
        IsListOf (solutions Λ S n) u ∧
          (∀ k, HasTerm B Λ (u k) hJ (y k)) ∧ x.1 (1 - n) = (∑ k, y k : CountSkein F) := by
  classical
  have h1 (n) (hn : IsRegular B Λ hJ S n) : ∃ (m : ℕ) (u : Fin m → BareMap (range i))
      (y : Fin m → CountSkein F), IsListOf (solutions Λ S n) u ∧
        ∀ k, HasTerm B Λ (u k) hJ (y k) := by
    obtain ⟨⟨m, u, hu⟩, hn⟩ := hn
    choose y hy using fun k => hn (u k) (hu.1 k)
    exact ⟨m, u, y, hu, hy⟩
  choose m u y hu hy using h1
  obtain ⟨x, hx⟩ := exists_completedSkein (D := {N | IsRegular B Λ hJ S (1 - N)})
    (s := fun N => if hN : IsRegular B Λ hJ S (1 - N) then ∑ k, y (1 - N) hN k else 0)
    (fun M N h hN => hN.mono Subset.rfl (by omega)) fun M N h (hN : IsRegular B Λ hJ S (1 - N)) => by
      have hM : IsRegular B Λ hJ S (1 - M) := hN.mono Subset.rfl (by omega)
      obtain ⟨l, e, he⟩ := IsListFor.exists_part (hu _ hN) (R' := solutions Λ S (1 - M))
        (fun v hv => ⟨hv.1, hv.2.1, by have := hv.2.2; omega⟩) fun k v hv hvk =>
          ⟨((hu _ hN).1 k).1, ((hu _ hN).1 k).2.1,
            hv.2.2.trans_eq (invariants_eq_of_isIsomorphic hvk).1⟩
      have h1 := sum_eq_of_isListOf he (fun j => hy _ hN (e j)) (hu _ hM) (hy _ hM)
      rw [e.sum_comp fun k => y _ hN k] at h1
      rw [dif_pos hN, dif_pos hM, ← h1, ← Fintype.sum_subtype_add_sum_subtype
        (fun k => u _ hN k ∈ solutions Λ S (1 - M)), add_sub_cancel_left]
      refine sum_mem fun k _ => (hy _ hN k).mem_orderSubgroup ?_
      have h2 : ¬ 1 - M ≤ eulerCharacteristic (u _ hN k).carrier :=
        fun h => k.2 ⟨((hu _ hN).1 k).1, ((hu _ hN).1 k).2.1, h⟩
      omega
  refine ⟨x, fun n hn => ?_⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = 1 - N := ⟨1 - n, by omega⟩
  refine ⟨m _ hn, u _ hn, y _ hn, hu _ hn, hy _ hn, ?_⟩
  rw [sub_sub_cancel, hx N hn, dif_pos hn]

end SkeinCount
