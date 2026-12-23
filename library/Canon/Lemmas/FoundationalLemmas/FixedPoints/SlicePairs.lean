import Canon.Lemmas.FoundationalLemmas.FixedPoints.JoinStages
import Canon.Lemmas.FoundationalLemmas.FixedPoints.PairLifting

/-!
# Lifting against a cube times a slice of the join

For a compact Euclidean neighbourhood retract `G`, the product of a cube with the slice of a stage
of the join, and its part over the boundary of the cube or the stage before, are compact
neighbourhood retracts in coordinates, so weak homotopy equivalences lift against this pair.

## Main result

* `FoundationalLemmas.FixedPoints.liftsUpToHomotopy_cube_slice`.
-/

open Set Topology Function MilnorJoin RealAlgebraic
open scoped unitInterval

noncomputable section

namespace FoundationalLemmas.FixedPoints

universe u v

variable {m : Type*} {ι : Type*}

/-- The product of two sets of coordinates, in the coordinates indexed by the sum. -/
def sumSet (S : Set (m → ℝ)) (T : Set (ι → ℝ)) : Set (m ⊕ ι → ℝ) :=
  {z | (z ∘ Sum.inl) ∈ S ∧ (z ∘ Sum.inr) ∈ T}

/-- A product of closed sets is closed. -/
theorem isClosed_sumSet {S : Set (m → ℝ)} {T : Set (ι → ℝ)} (hS : IsClosed S) (hT : IsClosed T) :
    IsClosed (sumSet S T) :=
  (hS.preimage (continuous_pi fun _ => continuous_apply _)).inter
    (hT.preimage (continuous_pi fun _ => continuous_apply _))

/-- A product of neighbourhood retracts is one. -/
theorem isNbhdRetract_sumSet [Fintype m] [Fintype ι] {S : Set (m → ℝ)} {T : Set (ι → ℝ)}
    (hS : IsNbhdRetract S) (hT : IsNbhdRetract T) : IsNbhdRetract (sumSet S T) := by
  obtain ⟨U, hU, hSU, r, hr, hrm, hrid⟩ := hS
  obtain ⟨V, hV, hTV, s, hs, hsm, hsid⟩ := hT
  have hl : Continuous fun z : m ⊕ ι → ℝ => z ∘ Sum.inl := by fun_prop
  have hrr : Continuous fun z : m ⊕ ι → ℝ => z ∘ Sum.inr := by fun_prop
  refine ⟨(fun z => z ∘ Sum.inl) ⁻¹' U ∩ (fun z => z ∘ Sum.inr) ⁻¹' V,
    (hU.preimage hl).inter (hV.preimage hrr), fun z hz => ⟨hSU hz.1, hTV hz.2⟩,
    fun z => Sum.elim (r (z ∘ Sum.inl)) (s (z ∘ Sum.inr)), ?_,
    fun z hz => ⟨by simpa using hrm hz.1, by simpa using hsm hz.2⟩, fun z hz => ?_⟩
  · refine continuousOn_pi.2 fun j => ?_
    cases j with
    | inl i =>
      exact (continuous_apply i).comp_continuousOn
        (hr.comp hl.continuousOn fun z hz => hz.1)
    | inr i =>
      exact (continuous_apply i).comp_continuousOn
        (hs.comp hrr.continuousOn fun z hz => hz.2)
  · simp only [id_eq, hrid hz.1, hsid hz.2, Sum.elim_comp_inl_inr]

/-- The unit cube is a neighbourhood retract. -/
theorem isNbhdRetract_unitCube (k : ℕ) :
    IsNbhdRetract {x : Fin k → ℝ | ∀ i, x i ∈ Icc (0 : ℝ) 1} :=
  isNbhdRetract_of_retraction (fun x i => (projIcc 0 1 zero_le_one (x i) : ℝ)) (by fun_prop)
    (fun x i => (projIcc 0 1 zero_le_one (x i)).2)
    fun x hx => funext fun i => congrArg Subtype.val (projIcc_of_mem _ (hx i))

/-- The boundary of the unit cube is a neighbourhood retract: project from the centre. -/
theorem isNbhdRetract_cubeBoundary (k : ℕ) :
    IsNbhdRetract {x : Fin k → ℝ | (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ ∃ i, x i = 0 ∨ x i = 1} := by
  let ctr : Fin k → ℝ := fun _ => 1 / 2
  refine ⟨{x | ‖x - ctr‖ ≠ 0}, isOpen_ne_fun (continuous_id.sub continuous_const).norm
    continuous_const, ?_, fun x i => 1 / 2 + (x i - 1 / 2) / (2 * ‖x - ctr‖), ?_, ?_, ?_⟩
  · rintro x ⟨-, i, hi⟩ h
    have h' : |x i - 1 / 2| ≤ ‖x - ctr‖ := norm_le_pi_norm (x - ctr) i
    rw [h] at h'
    rcases hi with hi | hi <;> norm_num [hi] at h'
  · refine continuousOn_pi.2 fun i => continuousOn_const.add (ContinuousOn.div ?_ ?_ fun x hx => ?_)
    · fun_prop
    · fun_prop
    · exact mul_ne_zero two_ne_zero hx
  · intro x hx
    have hpos : 0 < ‖x - ctr‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    have hle : ∀ i, |x i - 1 / 2| ≤ ‖x - ctr‖ := fun i => norm_le_pi_norm (x - ctr) i
    have hbd : ∀ i, |(x i - 1 / 2) / (2 * ‖x - ctr‖)| ≤ 1 / 2 := fun i => by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * ‖x - ctr‖ by positivity), div_le_iff₀
        (by positivity)]
      linarith [hle i]
    refine ⟨fun i => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := abs_le.1 (hbd i)
      constructor <;> linarith
    · by_contra hcon
      push Not at hcon
      have hlt : ∀ i, |x i - 1 / 2| < ‖x - ctr‖ := by
        intro i
        refine lt_of_le_of_ne (hle i) fun heq => ?_
        obtain ⟨h0, h1⟩ := hcon i
        rcases abs_choice (x i - 1 / 2) with hs | hs <;> rw [hs] at heq
        · exact h1 (by rw [heq]; field_simp; ring)
        · refine h0 ?_
          rw [show x i - 1 / 2 = -‖x - ctr‖ by linarith]
          field_simp
          ring
      exact (lt_irrefl ‖x - ctr‖) ((pi_norm_lt_iff hpos).2 hlt)
  · rintro x ⟨hx, i, hi⟩
    have hn : ‖x - ctr‖ = 1 / 2 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_) ?_
      · change |x j - 1 / 2| ≤ 1 / 2
        exact abs_le.2 ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩
      · have h' : |x i - 1 / 2| ≤ ‖x - ctr‖ := norm_le_pi_norm (x - ctr) i
        rcases hi with hi | hi <;> norm_num [hi] at h' ⊢ <;> linarith
    funext j
    simp [hn]

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]

/-- A weak homotopy equivalence lifts against the product of a cube with a slice of the join of a
compact Euclidean neighbourhood retract, relative to the boundary and the stage before. -/
theorem liftsUpToHomotopy_cube_slice {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : f.IsWeakHomotopyEquiv) (hG : IsEuclideanNeighborhoodRetract G)
    (k n : ℕ) :
    LiftsUpToHomotopy f ((Fin k → I) × slice G n)
      {p | p.1 ∈ Cube.boundary (Fin k) ∨ p.2.1 ∈ stage G n} := by
  classical
  obtain ⟨ι, _, φ, hφ, hinj, hsl, hst⟩ := exists_slice_retractions hG n
  let Q : Set (Fin k → ℝ) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}
  let dQ : Set (Fin k → ℝ) := {x | (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ ∃ i, x i = 0 ∨ x i = 1}
  let S : Set (ι → ℝ) := φ '' slice G n
  let T : Set (ι → ℝ) := φ '' stage G n
  let B : Set (Fin k ⊕ ι → ℝ) := sumSet Q S
  let A : Set (Fin k ⊕ ι → ℝ) := sumSet dQ S ∪ sumSet Q T
  have hslc : IsCompact (slice G n) :=
    (isCompact_stage (G := G) (n + 1)).of_isClosed_subset (isClosed_slice n) inter_subset_left
  have := isCompact_iff_compactSpace.1 hslc
  have hSc : IsClosed S := (hslc.image hφ).isClosed
  have hTc : IsClosed T := ((isCompact_stage n).image hφ).isClosed
  have hQc : IsClosed Q := by
    simp only [Q, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
  have hdQc : IsClosed dQ := by
    rw [show dQ = Q ∩ ⋃ i, {x | x i = 0 ∨ x i = 1} by ext; simp [dQ, Q]]
    exact hQc.inter (isClosed_iUnion_of_finite fun i =>
      (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply i) continuous_const))
  have hTS : T ⊆ S := image_mono (stage_subset_slice n)
  let e₀ : (Fin k → I) × slice G n → B := fun p =>
    ⟨Sum.elim (fun i => (p.1 i : ℝ)) (φ p.2.1), ⟨fun i => (p.1 i).2, mem_image_of_mem φ p.2.2⟩⟩
  have he₀ : Continuous e₀ := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    cases j with
    | inl i => exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
    | inr i =>
      exact (continuous_apply i).comp
        (hφ.comp (continuous_subtype_val.comp continuous_snd))
  have hbij : Bijective e₀ := by
    refine ⟨fun p q h => ?_, fun ⟨z, hz, x, hx, hzx⟩ => ?_⟩
    · have h' := congrArg Subtype.val h
      exact Prod.ext (funext fun i => Subtype.ext (congrFun h' (Sum.inl i)))
        (Subtype.ext (hinj p.2.2.1 q.2.2.1 (funext fun i => congrFun h' (Sum.inr i))))
    · exact ⟨(fun i => ⟨z (Sum.inl i), hz i⟩, ⟨x, hx⟩), Subtype.ext (funext fun j => by
        cases j with
        | inl i => rfl
        | inr i => exact congrFun hzx i)⟩
  let e : (Fin k → I) × slice G n ≃ₜ B :=
    he₀.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e₀ hbij)
  have hBc : IsCompact B := by
    rw [isCompact_iff_compactSpace]
    exact e.compactSpace
  refine LiftsUpToHomotopy.of_homeomorph e (fun p => ?_)
    (liftsUpToHomotopy_of_isNbhdRetract hf hBc
    (A := A) ((isClosed_sumSet hdQc hSc).union (isClosed_sumSet hQc hTc))
    (union_subset (fun z hz => ⟨hz.1.1, hz.2⟩) fun z hz => ⟨hz.1, hTS hz.2⟩)
    (isNbhdRetract_sumSet (isNbhdRetract_unitCube k) hsl) ?_)
  · have h1 : (e₀ p).1 ∈ A ↔ p.1 ∈ Cube.boundary (Fin k) ∨ p.2.1 ∈ stage G n := by
      simp only [A, sumSet, mem_union, mem_ofPred_eq, e₀, Sum.elim_comp_inl, Sum.elim_comp_inr]
      refine or_congr ⟨fun ⟨⟨_, i, hi⟩, _⟩ => ⟨i, hi.imp Subtype.ext Subtype.ext⟩,
        fun ⟨i, hi⟩ => ⟨⟨fun j => (p.1 j).2, i, hi.imp (congrArg Subtype.val)
          (congrArg Subtype.val)⟩, mem_image_of_mem φ p.2.2⟩⟩
        ⟨fun ⟨_, x, hx, hxp⟩ => ?_, fun h => ⟨fun j => (p.1 j).2, mem_image_of_mem φ h⟩⟩
      rwa [← hinj (stage_mono (Nat.le_succ n) hx) p.2.2.1 hxp]
    exact h1.symm
  · refine IsNbhdRetract.union (isClosed_sumSet hdQc hSc) (isClosed_sumSet hQc hTc)
      (isNbhdRetract_sumSet (isNbhdRetract_cubeBoundary k) hsl)
      (isNbhdRetract_sumSet (isNbhdRetract_unitCube k) hst) ?_
    rw [show sumSet dQ S ∩ sumSet Q T = sumSet dQ T from Set.ext fun z =>
      ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, hTS h.2⟩, h.1.1, h.2⟩⟩]
    exact isNbhdRetract_sumSet (isNbhdRetract_cubeBoundary k) hst

end FoundationalLemmas.FixedPoints
