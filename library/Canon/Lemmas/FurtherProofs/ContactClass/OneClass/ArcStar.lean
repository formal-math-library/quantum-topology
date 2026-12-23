/-
Stars of arcs in a disc.
-/
import Canon.Lemmas.Jordan.Arc

/-!
# Stars of arcs in a disc

Arcs of the plane that meet in one point alone do not separate it.  So each point of the closed
disc off such arcs of the disc is joined to the circle off them.

## Main results

* `FurtherProofs.ContactClass.isLogTrivial_iUnion`: a union of arcs through one point.
* `FurtherProofs.ContactClass.exists_isPreconnected_sphere`: the way to the circle.
-/

open Set Metric Jordan ContinuousLog

namespace FurtherProofs.ContactClass

/-- A finite union of closed logarithmically trivial sets that meet in one point alone is
logarithmically trivial. -/
theorem isLogTrivial_iUnion {X ι : Type*} [TopologicalSpace X] [Finite ι] {A : ι → Set X} {x : X}
    (hA : ∀ i, IsLogTrivial (A i)) (hc : ∀ i, IsClosed (A i))
    (hd : Pairwise fun i j => A i ∩ A j ⊆ {x}) : IsLogTrivial (⋃ i, A i) := by
  classical
  have := Fintype.ofFinite ι
  have h : ∀ s : Finset ι, IsLogTrivial (⋃ i ∈ s, A i) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun f _ _ => ⟨0, by simp, by simp⟩
    | insert i s his ih =>
      intro f hf hf0
      rw [Finset.set_biUnion_insert] at hf hf0 ⊢
      refine HasLogOn.union (hc i) (s.finite_toSet.isClosed_biUnion fun j _ => hc j) ?_
        (hA i f (hf.mono subset_union_left) fun z hz => hf0 z (Or.inl hz))
        (ih f (hf.mono subset_union_right) fun z hz => hf0 z (Or.inr hz))
      refine (Set.subsingleton_singleton (a := x)).anti (fun z hz => ?_) |>.isPreconnected
      obtain ⟨j, hj, hz'⟩ := mem_iUnion₂.1 hz.2
      exact hd (ne_of_mem_of_not_mem hj his).symm ⟨hz.1, hz'⟩
  simpa using h Finset.univ

/-- **The way to the circle.**  A point of the closed disc off arcs that meet in one point alone
is joined to the circle in the closed disc off the arcs. -/
theorem exists_isPreconnected_sphere {ι : Type*} [Finite ι] {A : ι → Set ℂ} {x : ℂ}
    (hA : ∀ i, IsLogTrivial (A i)) (hc : ∀ i, IsCompact (A i))
    (hd : Pairwise fun i j => A i ∩ A j ⊆ {x}) (hsub : ∀ i, A i ⊆ closedBall 0 1) {y : ℂ}
    (hy : y ∈ closedBall (0 : ℂ) 1) (hyA : y ∉ ⋃ i, A i) :
    ∃ C : Set ℂ, IsPreconnected C ∧ y ∈ C ∧ (C ∩ sphere 0 1).Nonempty ∧
      C ⊆ closedBall 0 1 \ ⋃ i, A i := by
  have hcl : IsClosed (⋃ i, A i) := isClosed_iUnion_of_finite fun i => (hc i).isClosed
  have h2 : (2 : ℂ) ∈ (⋃ i, A i)ᶜ := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    have := mem_closedBall_zero_iff.1 (hsub i hi)
    norm_num at this
  have hU : IsPathConnected (⋃ i, A i)ᶜ := hcl.isOpen_compl.isConnected_iff_isPathConnected.1
    ⟨⟨y, hyA⟩, (isLogTrivial_iUnion hA (fun i => (hc i).isClosed) hd).isPreconnected_compl
      (isCompact_iUnion hc)⟩
  obtain ⟨γ, hγ⟩ := hU.joinedIn y hyA 2 h2
  obtain ⟨t, ht, htm⟩ : ∃ t, IsLeast {t | 1 ≤ ‖γ t‖} t :=
    (isClosed_le continuous_const γ.continuous.norm).isCompact.exists_isLeast ⟨1, by simp⟩
  have hlt : ∀ s < t, ‖γ s‖ < 1 := fun s hs => not_le.1 fun h => (htm h).not_gt hs
  have hle : ‖γ t‖ ≤ 1 := by
    rcases (Iio t).eq_empty_or_nonempty with h | h
    · rw [(Iio_eq_empty_iff.1 h).eq_bot, show γ ⊥ = y from γ.source]
      exact mem_closedBall_zero_iff.1 hy
    · exact closure_minimal (fun s hs => (hlt s hs).le)
        (isClosed_le γ.continuous.norm continuous_const) ((closure_Iio' h).ge (mem_Iic.2 le_rfl))
  refine ⟨γ '' Iic t, ordConnected_Iic.isPreconnected.image γ γ.continuous.continuousOn,
    ⟨0, mem_Iic.2 bot_le, γ.source⟩,
    ⟨γ t, ⟨t, mem_Iic.2 le_rfl, rfl⟩, mem_sphere_zero_iff_norm.2 (hle.antisymm ht)⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨mem_closedBall_zero_iff.2 ?_, hγ s⟩
  rcases (show s ≤ t from hs).eq_or_lt with rfl | h
  exacts [hle, (hlt s h).le]

end FurtherProofs.ContactClass
