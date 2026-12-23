/-
The numbers of trajectories over a slice which is divided into parts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.MovingPart
import Canon.Lemmas.FurtherProofs.Orbifold.Components.PartTrajectories
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlidingOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitMatrices
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.TrajectoryNumbers
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Constant

/-!
# Numbers of trajectories over a slice in parts

A slice is the disjoint union of parts with data of instanton homology.  Then the trajectories of
index one over the slice move over one part.  So their numbers are the entries of the differential
of the tensor product of the complexes of the parts.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.IsIsolated N B C a`: trajectories of index one.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.NormalSigns.HasParts.ArePartSigns.exists_finsum_eq`: **the
  numbers of trajectories** over a slice in parts.
-/

open scoped Manifold Quaternion
open Function Module Set
open FurtherProofs.InstantonKnot (lineSign pathForm)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

variable {N : SliceDatum (𝓡 3)}

/-- The trajectory `a` of index one runs from `B` to `C`. -/
def IsIsolated (B C : {B // N.term.IsCritical B})
    (a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : Prop :=
  N.term.IsTrajectory B.1 C.1 a ∧ (N.operator (pathForm a)).toLinearMap.index = 1

/-- Paths with the same translates. -/
private theorem exists_eq_of_range_eq {X : Type*} {a a' : ℝ → X}
    (h : (range fun c t : ℝ => a (t + c)) = range fun c t : ℝ => a' (t + c)) :
    ∃ c, a' = fun t => a (t + c) := by
  obtain ⟨c, hc⟩ := h.symm.subset ⟨0, rfl⟩
  exact ⟨c, by simpa using hc.symm⟩

private theorem range_comp_add {X : Type*} (a : ℝ → X) (c : ℝ) :
    (range fun d t : ℝ => a (t + d + c)) = range fun d t : ℝ => a (t + d) := by
  simp only [add_assoc]
  exact (Equiv.addRight c).surjective.range_comp fun d t => a (t + d)

/-- The limit is determined by the translates. -/
private theorem IsIsolated.eq_of_range_eq {B C C' : {B // N.term.IsCritical B}}
    {a a' : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : N.IsIsolated B C a)
    (ha' : N.IsIsolated B C' a')
    (h : (range fun c t : ℝ => a (t + c)) = range fun c t : ℝ => a' (t + c)) : C = C' := by
  obtain ⟨c, rfl⟩ := exists_eq_of_range_eq h
  exact Subtype.ext (funext fun y =>
    tendsto_nhds_unique ((ha.1.comp_add c).tendsto_atTop y) (ha'.1.tendsto_atTop y))

variable {ι : Type} {M : ι → FloerSlice} {j : ∀ i, OpenPartialHomeomorph (M i).Space N.Slice}

private theorem image_range (i : ι) (a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    (fun a t => a t ∘ j i) '' (range fun (c : ℝ) t => a (t + c)) =
      range fun (c : ℝ) t => a (t + c) ∘ j i :=
  (range_comp (fun (a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) t => a t ∘ j i) _).symm

variable [Fintype ι] [DecidableEq ι]

section Pieces

variable (h : AreLocalParts (fun i => (M i).datum) (fun _ : Fin 1 => N) (fun _ => 0) j)
  (B : {B // N.term.IsCritical B})

/-- The trajectories of index one from `B` which move over one part and end over this part in a
given class, up to translations. -/
private def piece (p : Σ i, (M i).Generator) :
    Set (Set (ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) :=
  {O | ∃ C a, N.IsIsolated B C a ∧ O = range (fun c t => a (t + c)) ∧
    (∀ k ≠ p.1, ∀ t, a t ∘ j k = B.1 ∘ j k) ∧ h.restrictClass p.1 ⟦C⟧ = p.2}

/-- **Trajectories of the parts.** -/
private theorem bijOn_piece (p : Σ i, (M i).Generator) :
    BijOn (image fun a t => a t ∘ j p.1) (piece h B p)
      ((M p.1).datum.orbits (h.restrict p.1 B) p.2) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hP (k : ι) : (M k).datum.cylinder.IsRegularUpTo (M k).datum.perturbation 1 :=
    (M k).isRegularUpTo.mono (by norm_num)
  obtain ⟨i, y⟩ := p
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨C, a, ha, rfl, hi, hy⟩
    exact ⟨fun t => a t ∘ j i, ⟨(h.index_operator_eq hE hP ha.1 hi).symm.trans ha.2,
      h.restrict i C, hy, h.isTrajectory_comp ha.1 i⟩, (image_range i a).symm⟩
  · rintro _ ⟨C, a, ha, rfl, hi, -⟩ _ ⟨C', a', ha', rfl, hi', -⟩ h1
    obtain ⟨c, hc⟩ := exists_eq_of_range_eq (a := fun t => a t ∘ j i) (a' := fun t => a' t ∘ j i)
      ((image_range i a).symm.trans (h1.trans (image_range i a')))
    obtain rfl : a' = fun t => a (t + c) := funext fun t => funext fun x => by
      obtain ⟨⟨k, z⟩, hz⟩ := h.bijective.2 ⟨0, x⟩
      obtain rfl : j k z = x := eq_of_heq (Sigma.mk.inj_iff.1 hz).2
      rcases eq_or_ne k i with rfl | hk
      · exact congrFun (congrFun hc t) z
      · exact (congrFun (hi' k hk t) z).trans (congrFun (hi k hk (t + c)) z).symm
    exact (range_comp_add a c).symm
  · rintro _ ⟨b, ⟨h1, Y, hY, hb⟩, rfl⟩
    obtain ⟨C, a, ha, hC, h2⟩ := h.exists_isTrajectory (A := B) (B := update (h.restrict · B) i Y)
      (b := update (fun k _ => (h.restrict k B).1) i b) fun k => by
        rcases eq_or_ne k i with rfl | hk
        · simpa using hb
        · simpa [hk] using (h.restrict k B).2.isTrajectory
    have h3 : (fun t => a t ∘ j i) = b := funext fun t => by simpa using h2 i t
    have h4 (k) (hk : k ≠ i) (t : ℝ) : a t ∘ j k = B.1 ∘ j k := by
      have h5 := h2 k t
      rw [update_of_ne hk] at h5
      exact h5
    refine ⟨_, ⟨C, a, ⟨ha, (h.index_operator_eq hE hP ha h4).trans (h3 ▸ h1)⟩, rfl, h4, ?_⟩, ?_⟩
    · exact (congrArg _ ((hC i).trans (update_self ..))).trans hY
    · exact h3 ▸ image_range i a

/-- The pieces are disjoint. -/
private theorem pairwise_disjoint_piece : Pairwise (Disjoint on piece h B) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hP (k : ι) : (M k).datum.cylinder.IsRegularUpTo (M k).datum.perturbation 1 :=
    (M k).isRegularUpTo.mono (by norm_num)
  rintro ⟨i, y⟩ ⟨i', y'⟩ hne
  refine disjoint_left.2 ?_
  rintro _ ⟨C, a, ha, rfl, hi, hy⟩ ⟨C', a', ha', h1, hi', hy'⟩
  obtain rfl := ha.eq_of_range_eq ha' h1
  obtain ⟨c, rfl⟩ := exists_eq_of_range_eq h1
  obtain rfl : i = i' := by
    by_contra h2
    have h3 := h.index_operator_eq_zero hE hP ha.1 (k := i) fun t => by
      simpa using hi' i h2 (t - c)
    exact one_ne_zero (ha.2.symm.trans ((h.index_operator_eq hE hP ha.1 hi).trans h3))
  exact hne (congrArg _ (hy.symm.trans hy'))

omit [DecidableEq ι] in
/-- Each trajectory of index one is in a piece. -/
private theorem iUnion_piece : ⋃ p, piece h B p =
    {O | ∃ C a, N.IsIsolated B C a ∧ O = range fun c t => a (t + c)} := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  refine Subset.antisymm (iUnion_subset fun p O ⟨C, a, ha, hO, _⟩ => ⟨C, a, ha, hO⟩) ?_
  rintro _ ⟨C, a, ha, rfl⟩
  obtain ⟨i, -, hi⟩ := h.exists_forall_eq hE (fun k => (M k).isRegularUpTo.mono (by norm_num))
    ha.1 ha.2
  exact mem_iUnion.2 ⟨⟨i, h.restrictClass i ⟦C⟧⟩, C, a, ha, rfl, hi, rfl⟩

end Pieces

variable {S : ∀ i, (M i).Symmetry} {D : N.NormalSigns}
  {h : D.HasParts (fun i => (S i).signs) j} {r : ι → ℕ} {e : N.CriticalClass → ℤˣ}

/-- A sum over the fibres of a map. -/
private theorem sum_fibres {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β)
    (d : α → ℤ) (g : β → ℤ) : ∑ s, (∑ y with f y = s, d y) * g s = ∑ y, d y * g (f y) := by
  rw [← Finset.sum_fiberwise Finset.univ f]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2]

private theorem mul_mul_eq (u v : ℤˣ) (x : ℤ) : (u * v * (u * v * x) : ℤ) = x := by
  rw [← mul_assoc, mul_mul_mul_comm, Int.units_coe_mul_self, Int.units_coe_mul_self, one_mul,
    one_mul]

/-- The sign of a trajectory which moves over the part `i`. -/
private theorem sign_eq (he : h.ArePartSigns r e) (hr : Injective r)
    {B C : {B // N.term.IsCritical B}} {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : N.IsIsolated B C a) {i : ι} (hi : ∀ k ≠ i, ∀ t, a t ∘ j k = B.1 ∘ j k) {K R}
    (hR : N.IsVelocityOperator a K R)
    {σ : Set (ℝ → (M i).Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → ℤ}
    (hσ : ∀ (Y : {B // (M i).datum.term.IsCritical B}) (b : _),
      (M i).datum.term.IsTrajectory (h.restrict i B).1 Y.1 b →
        ((M i).datum.operator (pathForm b)).toLinearMap.index = 1 →
          ∀ K R, (M i).datum.IsVelocityOperator b K R → σ (range fun c r => b (r + c)) =
            (S i).signs.signs (.inl Y) (.inl (h.restrict i B)) R) :
    e ⟦B⟧ * e ⟦C⟧ * D.signs (.inl C) (.inl B) R = degreeSign (∑ k with r i < r k,
      (S k).degree (SliceDatum.orbit (S k).group (h.restrictClass k ⟦B⟧))) *
        σ (range fun c t => a (t + c) ∘ j i) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hP (k : ι) : (M k).datum.cylinder.IsRegularUpTo (M k).datum.perturbation 1 :=
    (M k).isRegularUpTo.mono (by norm_num)
  have h1 := (h.index_operator_eq hE hP ha.1 hi).symm.trans ha.2
  have h2 := h.isTrajectory_comp ha.1 i
  obtain ⟨K', R', hR'⟩ := exists_isVelocityOperator (X := h.restrict i B) (Y := h.restrict i C) hE
    (hP i) h2 h1
  rw [he.signs_eq hE hr (h.areRestrictions.isRegular fun k => (M k).isRegular)
    (fun k => (M k).isRegular) ha.1 hi hR hR', hσ (h.restrict i C) _ h2 h1 K' R' hR', mul_mul_eq]
  exact congrArg (degreeSign · * _) (Finset.sum_congr rfl fun k _ =>
    ((S k).degree_inl _).trans ((S k).degree_orbit _).symm)

open Classical in
/-- **The numbers of trajectories** of index one over the disjoint union of slices, up to
translations. -/
theorem NormalSigns.HasParts.ArePartSigns.exists_finsum_eq (he : h.ArePartSigns r e)
    (hr : Injective r) (B : {B // N.term.IsCritical B}) :
    ∃ (ε : Set (ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → ℤ)
      (target : Set (ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → ∀ i, (S i).Orbit),
      {O | ∃ C a, N.IsIsolated B C a ∧ O = range fun c t => a (t + c)}.Finite ∧
      (∀ C a, N.IsIsolated B C a → (∃ K R, N.IsVelocityOperator a K R) ∧
        target (range fun c t => a (t + c)) =
            (fun i => SliceDatum.orbit (S i).group (h.restrictClass i ⟦C⟧)) ∧
          ∀ K R, N.IsVelocityOperator a K R →
            ε (range fun c t => a (t + c)) = e ⟦B⟧ * e ⟦C⟧ * D.signs (.inl C) (.inl B) R) ∧
      ∀ t, -lineSign * OrbitEntries.differentialRight (S := S) (S' := S) r
          (fun s t => if s = t then 1 else 0)
            (fun i => SliceDatum.orbit (S i).group (h.restrictClass i ⟦B⟧)) t =
        ∑ᶠ O ∈ {O | (∃ C a, N.IsIsolated B C a ∧ O = range fun c t => a (t + c)) ∧ target O = t},
          ε O := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hP (k : ι) : (M k).datum.cylinder.IsRegularUpTo (M k).datum.perturbation 1 :=
    (M k).isRegularUpTo.mono (by norm_num)
  choose σ hσ hd using fun i => (S i).exists_differential_eq (h.restrict i B)
  let s (i) : (S i).Orbit := SliceDatum.orbit (S i).group (h.restrictClass i ⟦B⟧)
  let κ (i) : ℤ := degreeSign (∑ k with r i < r k, (S k).degree (s k))
  have key (O : Set (ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) :
      ∃ (x : ℤ) (t : ∀ i, (S i).Orbit), ∀ C a, N.IsIsolated B C a →
        O = range (fun c t => a (t + c)) →
          t = (fun i => SliceDatum.orbit (S i).group (h.restrictClass i ⟦C⟧)) ∧
            ∀ K R, N.IsVelocityOperator a K R →
              x = e ⟦B⟧ * e ⟦C⟧ * D.signs (.inl C) (.inl B) R := by
    by_cases hO : ∃ C a, N.IsIsolated B C a ∧ O = range fun c t => a (t + c)
    · obtain ⟨C, a, ha, rfl⟩ := hO
      obtain ⟨i, -, hi⟩ := h.exists_forall_eq hE hP ha.1 ha.2
      refine ⟨κ i * σ i (range fun c t => a (t + c) ∘ j i),
        fun i => SliceDatum.orbit (S i).group (h.restrictClass i ⟦C⟧), fun C' a' ha' h1 => ?_⟩
      obtain rfl := ha.eq_of_range_eq ha' h1
      obtain ⟨c, rfl⟩ := exists_eq_of_range_eq h1
      refine ⟨rfl, fun K R hR => ?_⟩
      rw [sign_eq he hr ha' (fun k hk t => hi k hk (t + c)) hR (hσ i),
        range_comp_add (fun t => a t ∘ j i)]
    · exact ⟨0, s, fun C a ha h1 => (hO ⟨C, a, ha, h1⟩).elim⟩
  choose ε target hε using key
  have h1 (C a) (ha : N.IsIsolated B C a) : ∃ K R, N.IsVelocityOperator a K R := by
    obtain ⟨i, h1, hi⟩ := h.exists_forall_eq hE hP ha.1 ha.2
    exact h.exists_isVelocityOperator hE hP ha.1 hi h1
  have h2 (p) : (piece h.toAreLocalParts B p).Finite :=
    (bijOn_piece h.toAreLocalParts B p).finite_iff_finite.2 (hd p.1 p.2).1
  -- the trajectories in a piece
  have h3 (p) : ∀ O ∈ piece h.toAreLocalParts B p,
      target O = update s p.1 (SliceDatum.orbit (S p.1).group p.2) ∧
        ε O = κ p.1 * σ p.1 (image (fun a t => a t ∘ j p.1) O) := by
    rintro _ ⟨C, a, ha, rfl, hi, hy⟩
    obtain ⟨K, R, hR⟩ := h1 C a ha
    refine ⟨(hε _ C a ha rfl).1.trans (funext fun k => ?_), ((hε _ C a ha rfl).2 K R hR).trans
      ((sign_eq he hr ha hi hR (hσ p.1)).trans (congrArg (_ * σ p.1 ·) (image_range p.1 a).symm))⟩
    rcases eq_or_ne k p.1 with rfl | hk
    · rw [update_self, hy]
    · rw [update_of_ne hk]
      exact congrArg (fun X => SliceDatum.orbit (S k).group ⟦X⟧) (Subtype.ext (funext fun y =>
        tendsto_nhds_unique (ha.1.tendsto_atTop (j k y)) (tendsto_const_nhds.congr fun t =>
          (congrFun (hi k hk t) y).symm)) : h.restrict k C = h.restrict k B)
  have h4 (p) : ∑ᶠ O ∈ piece h.toAreLocalParts B p, ε O =
      -lineSign * (κ p.1 * (M p.1).differential (h.restrictClass p.1 ⟦B⟧) p.2) := by
    rw [finsum_mem_eq_of_bijOn (g := fun O => κ p.1 * σ p.1 O) _
      (bijOn_piece h.toAreLocalParts B p) fun O hO => (h3 p O hO).2, ← mul_finsum_mem,
      ← (hd p.1 p.2).2]
    exact mul_left_comm _ _ _
  refine ⟨ε, target, ?_, fun C a ha => ⟨h1 C a ha, hε _ C a ha rfl⟩, fun t => ?_⟩
  · rw [← iUnion_piece h.toAreLocalParts]
    exact finite_iUnion h2
  have h5 : {O | (∃ C a, N.IsIsolated B C a ∧ O = range fun c t => a (t + c)) ∧ target O = t} =
      ⋃ p ∈ {p : Σ i, (M i).Generator | update s p.1 (SliceDatum.orbit (S p.1).group p.2) = t},
        piece h.toAreLocalParts B p := by
    ext O
    change O ∈ {O | ∃ C a, N.IsIsolated B C a ∧ O = range fun c t => a (t + c)} ∧ _ ↔ _
    rw [← iUnion_piece h.toAreLocalParts]
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨⟨p, hp⟩, ht⟩ => ⟨p, (h3 p O hp).1.symm.trans ht, hp⟩,
      fun ⟨p, ht, hp⟩ => ⟨⟨p, hp⟩, (h3 p O hp).1.trans ht⟩⟩
  rw [h5, finsum_mem_biUnion ((pairwise_disjoint_piece h.toAreLocalParts B).set_pairwise _)
    (toFinite _) fun p _ => h2 p]
  simp only [h4]
  rw [← mul_finsum_mem, ← Finset.coe_filter_univ, finsum_mem_coe_finset, Finset.sum_filter,
    Fintype.sum_sigma]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  simp only [s, (S i).differential_orbit]
  rw [sum_fibres, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by simp [κ, s]

end FurtherProofs.Orbifold.SliceDatum

end
