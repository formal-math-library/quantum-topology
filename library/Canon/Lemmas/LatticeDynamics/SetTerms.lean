/-
Terms of a finite-range Hamiltonian indexed by small nonempty sets of sites.
-/
import Canon.Lemmas.LatticeDynamics.EvolutionLimit
import Mathlib.MeasureTheory.Group.Integral

/-!
# Finite-range terms

A Hamiltonian given as a sum over all subsets of a finite volume, with terms that vanish on the
sets of diameter above `R`, is a sum over the nonempty sets of diameter at most `R`, each centred
at one of its sites with boundedly many at a site, plus the term of the empty set.  The latter
commutes with everything local, and so it does not change a generator averaged against an odd
weight.

* `LatticeDynamics.SmallSet`: the index set of the terms.
* `LatticeDynamics.smallSetSequence`: the terms in an exhausting sequence of volumes.
* `LatticeDynamics.sum_powerset_eq_add_sum_smallSetsIn`: the splitting of the sum.
* `LatticeDynamics.smearedEvolution_add_commute`: central parts drop out.
-/

open MeasureTheory Finset

namespace LatticeDynamics

variable {V : Type*} (G : SiteGeometry V)

/-- The nonempty sets of sites of diameter at most `R`. -/
abbrev SmallSet (R : ℕ) : Type _ :=
  {X : Finset V // X.Nonempty ∧ ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R}

variable {G} {R : ℕ}

/-- A site of a small set. -/
noncomputable def SmallSet.center (X : SmallSet G R) : V := X.2.1.choose

/-- The site belongs to the set. -/
theorem SmallSet.center_mem (X : SmallSet G R) : X.center ∈ X.1 := X.2.1.choose_spec

/-- A small set is in the ball around its site. -/
theorem SmallSet.subset_ball (X : SmallSet G R) : X.1 ⊆ G.ball X.center R := fun y hy =>
  (G.mem_ball _ _ _).2 (X.2.2 _ X.center_mem y hy)

variable (G R)

/-- The bound on the number of small sets with one centre. -/
noncomputable def smallSetMult : ℕ := 2 ^ ⌊G.growth * (1 + R : ℝ) ^ G.dim⌋₊

variable {G R}

/-- Boundedly many small sets have the same centre. -/
theorem SmallSet.card_le (x : V) (s : Finset (SmallSet G R)) (hs : ∀ i ∈ s, i.center = x) :
    s.card ≤ smallSetMult G R :=
  calc s.card ≤ (G.ball x R).powerset.card :=
        card_le_card_of_injOn (fun i => i.1)
          (fun i hi => mem_powerset.2 (hs i hi ▸ i.subset_ball)) Subtype.val_injective.injOn
    _ ≤ _ := by
        rw [card_powerset]
        exact Nat.pow_le_pow_right two_pos (Nat.le_floor (G.card_ball_le x R))

variable (G R) [DecidableEq V]

/-- The small sets inside a volume. -/
def smallSetsIn (Λ : Finset V) : Finset (SmallSet G R) :=
  Λ.powerset.subtype fun X => X.Nonempty ∧ ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R

variable {G R}

omit [DecidableEq V] in
/-- Membership in the small sets of a volume. -/
theorem mem_smallSetsIn {Λ : Finset V} {X : SmallSet G R} :
    X ∈ smallSetsIn G R Λ ↔ X.1 ⊆ Λ := by
  simp [smallSetsIn]

/-- Boundedly many small sets of a volume have the same centre. -/
theorem card_center_le (Λ : Finset V) (x : V) :
    (Finset.filter (fun i : smallSetsIn G R Λ => i.1.center = x) univ).card
      ≤ smallSetMult G R := by
  rw [← card_map (Function.Embedding.subtype _)]
  exact SmallSet.card_le x _ fun i hi => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    exact (Finset.mem_filter.1 hj).2

variable (G R)

/-- The small sets in an increasing exhausting sequence of volumes. -/
noncomputable def smallSetSequence (Λ : ℕ → Finset V) (hΛ : Monotone Λ)
    (hΛ' : ∀ x, ∃ n, x ∈ Λ n) : VolumeSequence G (SmallSet G R) where
  supp X := X.1
  anchor X := X.center
  range := R
  mult := smallSetMult G R
  volume := Λ
  terms n := smallSetsIn G R (Λ n)
  anchor_mem X := X.center_mem
  supp_subset X := X.subset_ball
  card_le x s hs := SmallSet.card_le x s hs
  volume_mono := hΛ
  exists_mem_volume := hΛ'
  mem_terms _ _ := mem_smallSetsIn

variable {G R}

/-- A sum over the subsets of a volume of terms vanishing on the large sets. -/
theorem sum_powerset_eq_add_sum_smallSetsIn {A : Type*} [AddCommMonoid A] (Λ : Finset V)
    (F : Finset V → A) (hF : ∀ X, (∃ x ∈ X, ∃ y ∈ X, R < G.dist x y) → F X = 0) :
    ∑ X ∈ Λ.powerset, F X = F ∅ + ∑ X ∈ smallSetsIn G R Λ, F X.1 := by
  rw [← add_sum_erase _ _ (empty_mem_powerset Λ), smallSetsIn,
    sum_subtype_eq_sum_filter F
      (p := fun X : Finset V => X.Nonempty ∧ ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R)]
  refine congrArg (F ∅ + ·) (sum_subset (fun X hX => ?_) fun X hX hX' => hF X ?_).symm
  · obtain ⟨h, h'⟩ := Finset.mem_filter.1 hX
    exact mem_erase.2 ⟨h'.1.ne_empty, h⟩
  · obtain ⟨h, h'⟩ := mem_erase.1 hX
    by_contra hc
    push Not at hc
    exact hX' (Finset.mem_filter.2 ⟨h', nonempty_iff_ne_empty.2 h, hc⟩)

variable {A : Type*} [CStarAlgebra A]

/-- The integral of an odd function vanishes. -/
theorem integral_eq_zero_of_odd {W : ℝ → ℝ} (hW : ∀ t, W (-t) = -W t) : ∫ t, W t = 0 := by
  have h := integral_neg_eq_self W volume
  simp only [hW, integral_neg] at h
  linarith

/-- Parts of the Hamiltonian and of the element that commute with all the rest do not change an
averaged evolution against an odd weight. -/
theorem smearedEvolution_add_commute {W : ℝ → ℝ} (hW : Integrable W) (hodd : ∀ t, W (-t) = -W t)
    {H a c c' : A} (hH : IsSelfAdjoint H) (hcH : Commute c H) (hca : Commute c a)
    (hcc : Commute c c') (hc'H : Commute c' H) :
    smearedEvolution W (c + H) (c' + a) = smearedEvolution W H a := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have key : ∀ t, heisenberg (c + H) t (c' + a) = heisenberg H t a + c' := by
    intro t
    set z : ℂ := Complex.I * (t : ℂ)
    have hcc' : Commute c (c' + a) := hcc.add_right hca
    have hsplit : NormedSpace.exp (z • (c + H)) =
        NormedSpace.exp (z • H) * NormedSpace.exp (z • c) := by
      rw [smul_add, add_comm, NormedSpace.exp_add_of_commute ((hcH.symm.smul_left z).smul_right z)]
    have hsplit' : NormedSpace.exp (-(z • (c + H))) =
        NormedSpace.exp (-(z • c)) * NormedSpace.exp (-(z • H)) := by
      rw [smul_add, neg_add,
        NormedSpace.exp_add_of_commute (((hcH.smul_left z).smul_right z).neg_left.neg_right)]
    have h1 : Commute (NormedSpace.exp (z • c)) (c' + a) := (hcc'.smul_left z).exp_left
    have h2 : Commute (NormedSpace.exp (z • H)) c' := (hc'H.symm.smul_left z).exp_left
    rw [heisenberg, hsplit, hsplit', mul_assoc (NormedSpace.exp (z • H)), h1.eq]
    rw [show NormedSpace.exp (z • H) * ((c' + a) * NormedSpace.exp (z • c)) *
        (NormedSpace.exp (-(z • c)) * NormedSpace.exp (-(z • H))) = NormedSpace.exp (z • H) *
        (c' + a) * (NormedSpace.exp (z • c) * NormedSpace.exp (-(z • c))) *
        NormedSpace.exp (-(z • H)) by simp only [mul_assoc],
      ← NormedSpace.exp_add_of_commute (Commute.refl (z • c)).neg_right, add_neg_cancel,
      NormedSpace.exp_zero, mul_one, mul_add, add_mul, h2.eq, mul_assoc c',
      ← NormedSpace.exp_add_of_commute (Commute.refl (z • H)).neg_right, add_neg_cancel,
      NormedSpace.exp_zero, mul_one, add_comm]
    rfl
  simp only [smearedEvolution, key, smul_add]
  rw [integral_add (integrable_heisenberg hW hH a) (hW.smul_const c'), integral_smul_const,
    integral_eq_zero_of_odd hodd, zero_smul, add_zero]

end LatticeDynamics
