/-
Periodic domains stay periodic when a closed set of curves is added to the lower family.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Restrict

/-!
# Extra lower curves

A periodic domain of two families has on both sides of a further curve the same value.  So where
this curve crosses the upper family and the lower one is absent, the alternating sum vanishes,
and the domain is periodic for the larger lower family.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.isPeriodicDomain_union`: the larger lower family.
-/

open scoped Manifold Topology
open Set Metric HeegaardFloer Manifold3 BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

variable {Y : Type*} [TopologicalSpace Y] {A B E b : Set Y} {P : Y → ℤ}

/-- Off the lower family the quarters at a crossing of a further curve with the upper family are
read alike in pairs. -/
theorem alternatingSum_eq_zero_of_notMem (hP : IsPeriodicDomain univ A B b P) (hA : IsClosed A)
    {p : Y} (hpA : p ∉ A) {c : OpenPartialHomeomorph (univ : Set Y) ℂ}
    (hc : IsCrossingChart univ (A ∪ E) B p c) {q : ZMod 4 → Y} (hq : ∀ j, q j ∈ cornerSet c j) :
    ∑ j : ZMod 4, (-1) ^ j.val * P (q j) = 0 := by
  set g : ℂ → Y := fun z => (c.symm z : Y)
  have hg : ContinuousOn g (ball 0 1) :=
    continuous_subtype_val.comp_continuousOn (hc.1 ▸ c.continuousOn_symm)
  obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.1 ((hg.continuousAt (ball_mem_nhds _ one_pos)
    ).preimage_mem_nhds (hA.isOpen_compl.mem_nhds (show g 0 ∈ Aᶜ by
      show ((c.symm 0 : (univ : Set Y)) : Y) ∈ Aᶜ
      rw [hc.2.1]
      exact hpA)))
  set ρ := min δ 1
  have hρ : 0 < ρ := lt_min hδ one_pos
  have hB : ∀ z ∈ ball (0 : ℂ) ρ, z.re ≠ 0 → g z ∈ univ \ (A ∪ B) := fun z hz hre =>
    ⟨mem_univ _, fun h => h.elim (hδA (ball_subset_ball (min_le_left δ 1) hz))
      fun h' => hre ((hc.2.2 z (ball_subset_ball (min_le_right δ 1) hz)).2.1 h')⟩
  have hside : ∀ S : Set ℂ, Convex ℝ S → (∀ z ∈ S, z.re ≠ 0) →
      ∀ z ∈ S ∩ ball 0 ρ, ∀ z' ∈ S ∩ ball 0 ρ, P (g z') = P (g z) := fun S hS hre z hz z' hz' =>
    hP.1 _ (hB z hz.2 (hre z hz.1)) _ ((((hS.inter (convex_ball 0 ρ)).isPreconnected).image g
      (hg.mono (inter_subset_right.trans (ball_subset_ball (min_le_right δ 1))))
      ).subset_connectedComponentIn ⟨z, hz, rfl⟩
      (fun _ ⟨u, hu, hug⟩ => hug ▸ hB u hu.2 (hre u hu.1)) ⟨z', hz', rfl⟩)
  choose w hw hwρ using fun j => exists_mem_sector_inter_ball j hρ
  have hsmall : ∀ j, P (q j) = P (g (w j)) := fun j =>
    hP.1 _ ⟨mem_univ _, fun h => ((hc.cornerSet_subset j) ⟨w j, hw j, rfl⟩).2
        (h.imp_left Or.inl)⟩ _
      ((hc.isPreconnected_cornerSet j).subset_connectedComponentIn (F := univ \ (A ∪ B))
        ⟨w j, hw j, rfl⟩
        (fun _ hx => ⟨mem_univ _, fun h => ((hc.cornerSet_subset j) hx).2 (h.imp_left Or.inl)⟩)
        (hq j))
  have hpow2 : ((-Complex.I : ℂ)) ^ 2 = -1 := by simp [pow_two]
  have hpow3 : ((-Complex.I : ℂ)) ^ 3 = Complex.I := by simp [pow_succ]
  have h0 : 0 < (w 0).re := by simpa using (hw 0).2.1
  have h1 : (w 1).re < 0 := by
    have := (hw 1).2.2
    rw [show (1 : ZMod 4).val = 1 from rfl] at this
    simpa using this
  have h2 : (w 2).re < 0 := by
    have := (hw 2).2.1
    rw [show (2 : ZMod 4).val = 2 from rfl, hpow2] at this
    simpa using this
  have h3 : 0 < (w 3).re := by
    have := (hw 3).2.2
    rw [show (3 : ZMod 4).val = 3 from rfl, hpow3] at this
    simpa using this
  have h03 := hside {z | 0 < z.re} (convex_halfSpace_re_gt 0) (fun _ h => ne_of_gt h) _
    ⟨h0, hwρ 0⟩ _ ⟨h3, hwρ 3⟩
  have h12 := hside {z | z.re < 0} (convex_halfSpace_re_lt 0) (fun _ h => ne_of_lt h) _
    ⟨h1, hwρ 1⟩ _ ⟨h2, hwρ 2⟩
  simp only [hsmall]
  refine (Fin.sum_univ_four fun j : ZMod 4 => (-1 : ℤ) ^ j.val * P (g (w j))).trans ?_
  have e0 : ZMod.val (n := 4) (0 : Fin 4) = 0 := rfl
  have e1 : ZMod.val (n := 4) (1 : Fin 4) = 1 := rfl
  have e2 : ZMod.val (n := 4) (2 : Fin 4) = 2 := rfl
  have e3 : ZMod.val (n := 4) (3 : Fin 4) = 3 := rfl
  have d03 : P (g (w (3 : Fin 4))) = P (g (w (0 : Fin 4))) := h03
  have d12 : P (g (w (2 : Fin 4))) = P (g (w (1 : Fin 4))) := h12
  simp only [e0, e1, e2, e3, d03, d12]
  ring

/-- **Adding curves to the lower family**, which meet the upper family off the old lower one,
keeps a domain periodic. -/
theorem isPeriodicDomain_union (hP : IsPeriodicDomain univ A B b P) (hA : IsClosed A)
    (hE : IsClosed E) (hAE : Disjoint (E ∩ B) A) : IsPeriodicDomain univ (A ∪ E) B b P := by
  have hsub : (univ : Set Y) \ (A ∪ E ∪ B) ⊆ univ \ (A ∪ B) :=
    sdiff_subset_sdiff_right (union_subset_union_left _ subset_union_left)
  refine ⟨fun x hx y hy => hP.1 x (hsub hx) y (connectedComponentIn_mono x hsub hy), hP.2.1,
    fun p hp c hc q hq => ?_⟩
  by_cases hpE : p ∈ E
  · exact alternatingSum_eq_zero_of_notMem hP hA (disjoint_left.1 hAE ⟨hpE, hp.2⟩) hc hq
  refine alternatingSum_eq_zero (OpenPartialHomeomorph.refl Y) (n := P) hP hE.isOpen_compl
    (subset_univ _) (fun x hx => ⟨fun h => .inl h, fun h => h.resolve_right hx⟩)
    (fun x _ => Iff.rfl) (fun x hx y hy => hP.1 x ⟨mem_univ _, fun h => hx (h.imp_left Or.inl)⟩ y
      (connectedComponentIn_mono x (show (A ∪ E ∪ B)ᶜ ⊆ univ \ (A ∪ B) from fun z hz =>
        ⟨mem_univ _, fun h => hz (h.imp_left Or.inl)⟩) hy))
    (fun _ _ _ => rfl) hp hpE hc hq

end FloerTheory.BorderedUniqueness.Cap

end
