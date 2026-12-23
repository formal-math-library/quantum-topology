/-
Lemmas only: exactness within sets of generators, restricted, transported and assembled.
-/
import Canon.Lemmas.Grid.Skein.Coefficient
import Canon.Lemmas.Grid.Skein.ExactWithin
import Canon.Lemmas.Grid.HomologyGauge

/-!
# Exactness within sets of grid states

Exactness within a set of generators passes to closed subsets, along injections that intertwine
the differentials, to unions of parts that do not see one another or are ordered by a rank, and
across a homotopy that starts and ends in a complementary part.  For the complexes of rectangles
avoiding a set of cells it does not depend on the signs and only sees the rectangles between the
states of the set.

* `Finsupp.IsExactWithin.of_rank`, `Finsupp.IsExactWithin.of_homotopy`.
* `Grid.isExactWithin_avoidingBoundary_of_isSignFunction`.
-/

open Finsupp

namespace Finsupp

variable {α β γ k : Type*} [CommRing k]
  {D : (α →₀ k) →ₗ[k] (α →₀ k)} {D₀ : (β →₀ k) →ₗ[k] (β →₀ k)} {s t : Set α}

/-- Exactness passes to a subset which does not see the rest of the set. -/
theorem IsExactWithin.of_subset (h : IsExactWithin D t) (hst : s ⊆ t)
    (hout : ∀ z ∈ supported k k s, ∀ x ∈ t, x ∉ s → D z x = 0)
    (hin : ∀ z ∈ supported k k (t \ s), ∀ x ∈ s, D z x = 0) : IsExactWithin D s := by
  classical
  intro z hz hD
  obtain ⟨w, hw, hwz⟩ := h z (supported_mono hst hz) fun x hx =>
    if hxs : x ∈ s then hD x hxs else hout z hz x hx hxs
  rw [← Set.union_sdiff_cancel hst] at hw
  obtain ⟨u, hu, v, hv, rfl⟩ := exists_add_eq_of_mem_supported_union hw
  exact ⟨u, hu, fun x hx => by simpa [hin v hv x hx] using hwz x (hst hx)⟩

/-- Exactness passes along an injection that intertwines the differentials. -/
theorem IsExactWithin.image {f : β → α} (hf : Function.Injective f)
    (hcomm : ∀ z, D (mapDomain f z) = mapDomain f (D₀ z)) {A : Set β}
    (h : IsExactWithin D₀ A) : IsExactWithin D (f '' A) := by
  intro z hz hD
  rw [← lmapDomain_supported (M := k) (R := k) f, Submodule.mem_map] at hz
  obtain ⟨z₀, hz₀, rfl⟩ := hz
  rw [lmapDomain_apply] at hD ⊢
  obtain ⟨w, hw, hwz⟩ := h z₀ hz₀ fun y hy => by
    have := hD (f y) ⟨y, hy, rfl⟩
    rwa [hcomm, mapDomain_apply hf] at this
  refine ⟨mapDomain f w, ?_, ?_⟩
  · rw [← lmapDomain_supported (M := k) (R := k) f, Submodule.mem_map]
    exact ⟨w, hw, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [hcomm, mapDomain_apply hf, mapDomain_apply hf, hwz y hy]

/-- A set cut into parts that do not see one another is exact if they are. -/
theorem IsExactWithin.of_fibres [Finite α] (f : α → γ)
    (h : ∀ b, IsExactWithin D {x | x ∈ s ∧ f x = b})
    (horth : ∀ b, ∀ z ∈ supported k k {x | x ∈ s ∧ f x = b}, ∀ x ∈ s, f x ≠ b → D z x = 0) :
    IsExactWithin D s := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have key : ∀ F : Finset γ, IsExactWithin D {x | x ∈ s ∧ f x ∈ F} := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro z hz _
      exact ⟨0, zero_mem _, fun x hx => absurd hx.2 (Finset.notMem_empty _)⟩
    | insert b F hb ih =>
      have e : {x | x ∈ s ∧ f x ∈ insert b F} =
          {x | x ∈ s ∧ f x = b} ∪ {x | x ∈ s ∧ f x ∈ F} := by
        ext x
        simp [and_or_left]
      rw [e]
      refine (h b).union_of_orthogonal ih (Set.disjoint_left.2 fun x hx hx' => hb (hx.2 ▸ hx'.2))
        (fun z hz x hx => horth b z hz x hx.1 fun he => hb (he ▸ hx.2)) fun z hz x hx => ?_
      have hz' : z = ∑ y ∈ z.support, single y (z y) := z.sum_single.symm
      rw [hz', map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun y hy => ?_
      have hy' := (mem_supported k z).1 hz hy
      exact horth (f y) _ (single_mem_supported k _ ⟨hy'.1, rfl⟩) x hx.1
        fun he => hb (hx.2 ▸ he ▸ hy'.2)
  have := key (Finset.univ.image f)
  simpa using this

/-- **Assembly by a rank.**  A closed set along whose parts the differential never lowers the
rank is exact if each part of constant rank is. -/
theorem IsExactWithin.of_rank (ρ : α → ℕ) (N : ℕ) (hN : ∀ x ∈ s, ρ x ≤ N)
    (hsq : ∀ z, D (D z) = 0) (hs : ∀ z ∈ supported k k s, D z ∈ supported k k s)
    (hρ : ∀ j, ∀ z ∈ supported k k {y | y ∈ s ∧ j ≤ ρ y}, ∀ x ∈ s, ρ x < j → D z x = 0)
    (h : ∀ j, IsExactWithin D {x | x ∈ s ∧ ρ x = j}) : IsExactWithin D s := by
  have key : ∀ i j, N < j + i → IsExactWithin D {x | x ∈ s ∧ j ≤ ρ x} := by
    intro i
    induction i with
    | zero =>
      intro j hj z hz _
      exact ⟨0, zero_mem _, fun x hx => absurd (hN x hx.1) (by have := hx.2; omega)⟩
    | succ i ih =>
      intro j hj
      have e : {x | x ∈ s ∧ j ≤ ρ x} =
          {x | x ∈ s ∧ ρ x = j} ∪ {x | x ∈ s ∧ j + 1 ≤ ρ x} := by
        ext x
        simp only [Set.mem_union, Set.mem_ofPred_eq, ← and_or_left]
        exact and_congr_right fun _ => by omega
      rw [e]
      refine (h j).union (ih (j + 1) (by omega))
        (Set.disjoint_left.2 fun x hx hx' => by have := hx.2; have := hx'.2; omega) ?_ hsq
        fun z hz x hx => hρ (j + 1) z hz x hx.1 (by have := hx.2; omega)
      rw [← e]
      intro z hz
      refine (mem_supported' k _).2 fun x hx => ?_
      by_cases hxs : x ∈ s
      · exact hρ j z hz x hxs (not_le.1 fun hle => hx ⟨hxs, hle⟩)
      · exact apply_eq_zero_of_mem_supported (hs z (supported_mono (fun y hy => hy.1) hz)) hxs
  simpa using key (N + 1) 0 (by omega)

/-- **Across a homotopy.**  If `h` is a homotopy on `Y` from the identity to `ψ ∘ φ` and `φ`, `ψ`
pass to and from an exact set `X` commuting with the differential up to sign, then `Y` is exact. -/
theorem IsExactWithin.of_homotopy {X Y : Set α} {h φ ψ : (α →₀ k) →ₗ[k] (α →₀ k)}
    (hXcl : ∀ z ∈ supported k k X, D z ∈ supported k k X)
    (hYcl : ∀ z ∈ supported k k Y, D z ∈ supported k k Y)
    (hh : ∀ z ∈ supported k k Y, h z ∈ supported k k Y)
    (hφ : ∀ z ∈ supported k k Y, φ z ∈ supported k k X)
    (hψ : ∀ z ∈ supported k k X, ψ z ∈ supported k k Y)
    (rel : ∀ z ∈ supported k k Y, D (h z) + h (D z) + ψ (φ z) = z)
    (hDφ : ∀ z ∈ supported k k Y, D (φ z) = -φ (D z))
    (hDψ : ∀ z ∈ supported k k X, D (ψ z) = -ψ (D z))
    (hX : IsExactWithin D X) : IsExactWithin D Y := by
  classical
  intro z hz hD
  have hz0 : D z = 0 := Finsupp.ext fun x => if hx : x ∈ Y then hD x hx else
    apply_eq_zero_of_mem_supported (hYcl z hz) hx
  obtain ⟨u, hu, hux⟩ := hX (φ z) (hφ z hz) fun x _ => by simp [hDφ z hz, hz0]
  have hDu : D u = φ z := Finsupp.ext fun x => if hx : x ∈ X then hux x hx else by
    rw [apply_eq_zero_of_mem_supported (hXcl u hu) hx,
      apply_eq_zero_of_mem_supported (hφ z hz) hx]
  refine ⟨h z - ψ u, sub_mem (hh z hz) (hψ u hu), fun x _ => ?_⟩
  have h1 := rel z hz
  rw [hz0, map_zero, add_zero] at h1
  rw [map_sub, hDψ u hu, hDu, sub_neg_eq_add, h1]

end Finsupp

namespace Grid

variable {n : ℕ} {k : Type*} [CommRing k] {S S' : EmptyRectB n → ℤˣ}
  {Q Q' : Set (Fin n × Fin n)} {A C : Set (Equiv.Perm (Fin n))}

/-- Exactness passes to the intersection with a closed set of states. -/
theorem isExactWithin_inter_of_isClosedUnder (h : IsExactWithin (avoidingBoundary k S Q) A)
    (hC : IsClosedUnder Q C) : IsExactWithin (avoidingBoundary k S Q) (A ∩ C) := by
  refine h.of_subset Set.inter_subset_left (fun z hz x hxA hx => ?_) fun z hz x hx => ?_
  · refine avoidingBoundary_apply_eq_zero hz fun r hs ht hQ => hx ⟨hxA, ?_⟩
    exact ht ▸ (hC r hQ).1 hs.2
  · refine avoidingBoundary_apply_eq_zero hz fun r hs ht hQ => hs.2 ⟨hs.1, ?_⟩
    exact (hC r hQ).2 (ht ▸ hx.2)

/-- Exactness within a set only depends on the rectangles between its states. -/
theorem isExactWithin_congr_cells (h : IsExactWithin (avoidingBoundary k S Q) A)
    (he : ∀ r : EmptyRectB n, r.src ∈ A → r.tgt ∈ A → (r.rect.Avoids Q ↔ r.rect.Avoids Q')) :
    IsExactWithin (avoidingBoundary k S Q') A :=
  h.congr fun _ hz _ hx =>
    avoidingBoundary_apply_congr hz fun r hs ht => he r hs (ht ▸ hx)

/-- **Exactness does not depend on the signs.** -/
theorem isExactWithin_avoidingBoundary_of_isSignFunction (hS : IsSignFunction k S)
    (hS' : IsSignFunction k S') (h : IsExactWithin (avoidingBoundary k S Q) A) :
    IsExactWithin (avoidingBoundary k S' Q) A := by
  classical
  by_cases h2 : (2 : k) = 0
  · have e : avoidingBoundary k S Q = avoidingBoundary k S' Q := by
      refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, avoidingBoundary_single,
        intCast_units_eq_one_of_two_eq_zero h2]
    rwa [← e]
  obtain ⟨T, rfl⟩ := hS.resolve_left h2
  obtain ⟨T', rfl⟩ := hS'.resolve_left h2
  obtain ⟨f, hf⟩ := T.exists_gauge T'
  let ε : Equiv.Perm (Fin n) → k := fun x => ((f x : ℤ) : k)
  let g : (Equiv.Perm (Fin n) →₀ k) →ₗ[k] (Equiv.Perm (Fin n) →₀ k) :=
    linearCombination k fun x => single x (ε x)
  have hε : ∀ x, ε x * ε x = 1 := fun x => by
    simp only [ε, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one]
  have hg : ∀ z x, g z x = z x * ε x := by
    intro z x
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, add_apply, ha, hb, add_apply, add_mul]
    | single y a =>
      simp only [g, linearCombination_single, smul_single, smul_eq_mul]
      by_cases hy : y = x
      · simp [hy]
      · simp [hy]
  have hgg : ∀ z, g (g z) = z := fun z => Finsupp.ext fun x => by
    rw [hg, hg, mul_assoc, hε, mul_one]
  have hgs : ∀ z ∈ supported k k A, g z ∈ supported k k A := fun z hz =>
    (mem_supported' k _).2 fun x hx => by rw [hg, (mem_supported' k _).1 hz x hx, zero_mul]
  have hcomm : ∀ z, avoidingBoundary k T'.sign Q (g z) = g (avoidingBoundary k T.sign Q z) := by
    refine LinearMap.congr_fun (f := avoidingBoundary k T'.sign Q ∘ₗ g)
      (g := g ∘ₗ avoidingBoundary k T.sign Q) ?_
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, lsingle_apply, g, linearCombination_single, one_smul]
    rw [show single x (ε x) = ε x • single x (1 : k) by rw [smul_single, smul_eq_mul, mul_one],
      map_smul, avoidingBoundary_single, avoidingBoundary_single, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hx : r.src = x := (Finset.mem_filter.1 hr).2.1
    rw [linearCombination_single, smul_single, smul_single, smul_eq_mul, smul_eq_mul]
    congr 1
    simp only [ε, hf r, hx, Units.val_mul, Int.cast_mul]
    linear_combination (-((f x : ℤ) : k) * ((T'.sign r : ℤ) : k)) * hε r.tgt
  intro z hz hD
  obtain ⟨w, hw, hwz⟩ := h (g z) (hgs z hz) fun x hx => by
    have := congrArg (fun v => v x) (hcomm (g z))
    simp only [hgg, hg] at this
    have h0 := hD x hx
    rw [this] at h0
    have := congrArg (· * ε x) h0
    simpa [mul_assoc, hε] using this
  refine ⟨g w, hgs w hw, fun x hx => ?_⟩
  rw [hcomm, hg, hwz x hx, hg, mul_assoc, hε, mul_one]

end Grid
