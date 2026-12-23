import Canon.Lemmas.GeometricCanonicalBasis.Sink.PositionLocus
import Canon.Lemmas.GeometricCanonicalBasis.Sink.PositionPair
import Canon.Lemmas.GeometricCanonicalBasis.Sink.PositionPiece

/-!
# The strata of the flags at a sink

The flags in a given position to the image of the representation at a sink form a locally closed
subset of the scheme of flags.
-/

universe u

open CategoryTheory AlgebraicGeometry Module

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {m : ℕ} {d : I → ℕ}
  {w : Fin m → I → ℕ} {i : I} {a : Fin m → ℕ} {T : Scheme.{u}}

variable (i) in
/-- The dimension of the sum of a step of the flag at the vertex `i` and the image of the
representation. -/
noncomputable def flagRank (r : ℕ) (y : flagScheme out inn k d w) : ℕ :=
  (flagPoint (𝟙 _) i).joinRank (sinkMatrix i (flagMap out inn k d w) i) r y

/-- For a family of flags, the dimension at a point of the base is that of the sum of the step of
the family and the image. -/
theorem flagRank_apply (f : T ⟶ flagScheme out inn k d w) (r : ℕ) (t : T) : flagRank i r (f t) =
    (flagPoint f i).joinRank (sinkMatrix i (f ≫ flagMap out inn k d w) i) r t := by
  rw [sinkMatrix_comp, flagRank, ← BundleFlag.joinRank_pullback, ← flagPoint_comp,
    Category.comp_id]

variable (i a) in
/-- The flags in a given position to the image of the representation at the vertex `i`. -/
def positionSet : Set (flagScheme out inn k d w) :=
  {y | ∀ r : ℕ, flagRank i r y + ∑ s : Fin m, (if s.1 < r then a s else 0) = d i}

/-- After the last step the dimension is that of the image of the representation. -/
theorem flagRank_of_le {r : ℕ} (hr : m ≤ r) (y : flagScheme out inn k d w) : flagRank i r y =
    fibreRank (columnSpan (sinkMatrix i (flagMap out inn k d w) i) y) := by
  rw [flagRank, BundleFlag.joinRank, BundleFlag.step_eq_bot _ _ hr, bot_sup_eq]

/-- Every flag is in exactly one position. -/
theorem exists_mem_positionSet (y : flagScheme out inn k d w) :
    ∃ a : Fin m → ℕ, (∀ r, a r ≤ w r i) ∧ y ∈ positionSet i a :=
  BundleFlag.exists_position _ _ y

/-- A flag has at most one position. -/
theorem eq_of_mem_positionSet {a' : Fin m → ℕ} {y : flagScheme out inn k d w}
    (h : y ∈ positionSet i a) (h' : y ∈ positionSet i a') : a = a' :=
  eq_of_sum_ite_eq fun r _ => Nat.add_left_cancel ((h r).trans (h' r).symm)

variable [Finite Ω]

/-- A lower bound for the dimension of a sum describes an open set of flags. -/
theorem isOpen_setOf_le_flagRank_add (r c : ℕ) :
    IsOpen {y : flagScheme out inn k d w | d i ≤ flagRank i r y + c} := by
  simp only [← tsub_le_iff_right]
  exact BundleFlag.isOpen_setOf_le_joinRank _ _ r _

/-- An upper bound for the dimension of a sum describes a closed set of flags. -/
theorem isClosed_setOf_flagRank_add_le (r c : ℕ) :
    IsClosed {y : flagScheme out inn k d w | flagRank i r y + c ≤ d i} := by
  have h : {y : flagScheme out inn k d w | flagRank i r y + c ≤ d i}ᶜ =
      {y | d i + 1 - c ≤ flagRank i r y} := by
    ext y
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, tsub_le_iff_right, not_le,
      Nat.lt_iff_add_one_le]
  exact isOpen_compl_iff.1 (h ▸ BundleFlag.isOpen_setOf_le_joinRank _ _ r _)

/-- The flags in a given position form a locally closed set. -/
theorem isLocallyClosed_positionSet :
    IsLocallyClosed (positionSet i a : Set (flagScheme out inn k d w)) := by
  let σ (r : ℕ) := ∑ s : Fin m, if s.1 < r then a s else 0
  refine ⟨_, _, isOpen_iInter_of_finite fun r : Fin (m + 1) =>
    isOpen_setOf_le_flagRank_add (i := i) r (σ r), isClosed_iInter fun r =>
      isClosed_setOf_flagRank_add_le (i := i) r (σ r), Set.ext fun y => ?_⟩
  rw [Set.mem_inter_iff, Set.mem_iInter, Set.mem_iInter]
  refine ⟨fun h => ⟨fun r => (h r).ge, fun r => (h r).le⟩, fun h r => (h.2 r).antisymm ?_⟩
  rcases le_total r m with hr | hr
  · exact h.1 ⟨r, Nat.lt_succ_of_le hr⟩
  · have : d i ≤ flagRank i m y + σ m := h.1 (Fin.last m)
    rw [flagRank_of_le le_rfl, show σ m = _ from sum_ite_of_le a le_rfl] at this
    rwa [flagRank_of_le hr, sum_ite_of_le a hr]

/-- The position determines the stratum of the representation. -/
theorem flagMap_mem_sinkLocus_iff (hi : ∀ h, out h ≠ i) {y : flagScheme out inn k d w}
    (h : y ∈ positionSet i a) {n : ℕ} :
    flagMap out inn k d w y ∈ sinkLocus out inn k d i n ↔ n ≤ ∑ r, a r := by
  have := h m
  rw [flagRank_of_le le_rfl, sum_ite_of_le a le_rfl] at this
  rw [mem_sinkLocus_iff hi]
  omega

/-- The strata over a part of the space of representations can be numbered such that the first ones
form a closed subset, together with the smaller parts. -/
theorem exists_positionSet_enumeration (hi : ∀ h, out h ≠ i) (n : ℕ) :
    ∃ (N : ℕ) (e : Fin N ≃ {a : Fin m → ℕ // (∀ r, a r ≤ w r i) ∧ ∑ r, a r = n}), ∀ n' : ℕ,
      IsClosed (flagMap out inn k d w ⁻¹' sinkLocus out inn k d i (n + 1) ∪
        {y | ∃ j : Fin N, j < n' ∧ y ∈ positionSet i (e j).1}) := by
  let σ (a : Fin m → ℕ) (r : ℕ) := ∑ s : Fin m, if s.1 < r then a s else 0
  have : Finite {a : Fin m → ℕ // (∀ r, a r ≤ w r i) ∧ ∑ r, a r = n} :=
    ((Set.Finite.pi' fun r => Set.finite_Iic (w r i)).subset fun a ha => ha.1).to_subtype
  have hE := (sinkLocus out inn k d i (n + 1)).isClosed.preimage (flagMap out inn k d w).continuous
  let D (a : {a : Fin m → ℕ // (∀ r, a r ≤ w r i) ∧ ∑ r, a r = n}) :
    Set (flagScheme out inn k d w) := ⋂ r, {y | flagRank i r y + σ a.1 r ≤ d i}
  have hD a : IsClosed (D a) := isClosed_iInter fun r => isClosed_setOf_flagRank_add_le r _
  have hRD a : positionSet i a.1 ⊆ D a := fun y h => Set.mem_iInter.2 fun r => le_of_eq (h r)
  refine exists_closed_enumeration hE (fun a => ∑ r ∈ Finset.range (m + 1), σ a.1 r) hD hRD
    fun a y h => ?_
  obtain ⟨a', ha', hy⟩ := exists_mem_positionSet (i := i) y
  have hσ (r : ℕ) : σ a.1 r ≤ σ a' r := by
    have h₁ : flagRank i r y + σ a.1 r ≤ d i := Set.mem_iInter.1 h r
    have h₂ : flagRank i r y + σ a' r = d i := hy r
    omega
  have hm := hσ m
  rw [show σ a.1 m = _ from sum_ite_of_le _ le_rfl, show σ a' m = _ from sum_ite_of_le _ le_rfl,
    a.2.2] at hm
  obtain hlt | heq := hm.lt_or_eq
  · exact .inl ((flagMap_mem_sinkLocus_iff hi hy).2 hlt)
  · refine .inr ⟨⟨a', ha', heq.symm⟩, hy, (Finset.sum_le_sum fun r _ => hσ r).lt_or_eq.imp id ?_⟩
    intro h'
    rw [Finset.sum_eq_sum_iff_of_le fun r _ => hσ r] at h'
    exact Subtype.ext (eq_of_sum_ite_eq fun r hr => h' r (Finset.mem_range_succ_iff.2 hr))

end ComparisonTheorems.GeometricCanonicalBasis
