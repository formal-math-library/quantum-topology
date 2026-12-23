/-
The homology of signed complexes without differential and of two generators joined by one disk.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation

/-!
# Signed complexes with few disks

A signed complex in which no disk counts has the free group on its generators as homology, and two
generators with a count of `1` or `-1` from the one to the other have none.

## Main results

* `Published2.KnotHomologyLemmas.nonempty_signedHomology_addEquiv`: no disk counts.
* `Published2.KnotHomologyLemmas.subsingleton_signedHomology`: two generators that cancel.
-/

open Set HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace Published2.KnotHomologyLemmas

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
  {P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop} {G : Set ↥(Tα ∩ Tβ)}

/-- If no disk counts between the generators in `G`, the homology is free on these generators. -/
theorem nonempty_signedHomology_addEquiv
    (h : ∀ x ∈ G, ∀ y ∈ G, o.signedCount J x y (P x y) = 0) :
    Nonempty (o.signedHomology J P G ≃+ (↥G →₀ ℤ)) := by
  have h0 : o.signedDifferential J P G = 0 := by
    refine Finsupp.lhom_ext fun x c => ?_
    have : ∀ y : ↥G, Finsupp.single y (o.signedCount J x.1 y.1 (P x.1 y.1)) = 0 := fun y => by
      rw [h x.1 x.2 y.1 y.2, Finsupp.single_zero]
    simp [CoherentOrientation.signedDifferential, this]
  unfold CoherentOrientation.signedHomology
  rw [h0]
  refine ⟨((Submodule.quotEquivOfEqBot _ ?_).trans
    ((LinearEquiv.ofEq _ _ LinearMap.ker_zero).trans Submodule.topEquiv)).toAddEquiv⟩
  simp [Submodule.submoduleOf, LinearMap.range_zero]

/-- If `G` consists of two generators and the only count is `1` or `-1` from the first to the
second, there is no homology. -/
theorem subsingleton_signedHomology {x y : ↥(Tα ∩ Tβ)} (hxy : x ≠ y) (hx : x ∈ G) (hy : y ∈ G)
    (hG : ∀ z ∈ G, z = x ∨ z = y)
    (h0 : ∀ u ∈ G, ∀ v ∈ G, ¬ (u = x ∧ v = y) → o.signedCount J u v (P u v) = 0)
    (h1 : IsUnit (o.signedCount J x y (P x y))) : Subsingleton (o.signedHomology J P G) := by
  classical
  set δ := o.signedDifferential J P G with hδ
  set n := o.signedCount J x y (P x y)
  let x' : ↥G := ⟨x, hx⟩
  let y' : ↥G := ⟨y, hy⟩
  have hs : ∀ (u : ↥G) (c : ℤ), δ (Finsupp.single u c) =
      if u = x' then Finsupp.single y' (c * n) else 0 := fun u c => by
    rw [hδ, CoherentOrientation.signedDifferential, Finsupp.linearCombination_single]
    split_ifs with hu
    · subst hu
      rw [finsum_eq_single _ y' fun v hv => by
        rw [h0 _ x'.2 _ v.2 fun h => hv (Subtype.ext h.2), Finsupp.single_zero]]
      rw [Finsupp.smul_single, smul_eq_mul]
    · rw [finsum_eq_zero_of_forall_eq_zero fun v => by
        rw [h0 _ u.2 _ v.2 fun h => hu (Subtype.ext h.1), Finsupp.single_zero], smul_zero]
  have hv : ∀ c : ↥G →₀ ℤ, δ c = Finsupp.single y' (c x' * n) := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb, Finsupp.add_apply, add_mul, Finsupp.single_add]
    | single u c =>
      rw [hs]
      split_ifs with hu
      · rw [hu, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne (fun h => hu h.symm), zero_mul, Finsupp.single_zero]
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun c _ => ?_)
  have hc : δ c.1 = 0 := c.2
  have hcx : c.1 x' = 0 := by
    rw [hv, Finsupp.single_eq_zero] at hc
    exact (mul_eq_zero.1 hc).resolve_right h1.ne_zero
  obtain ⟨ε, hε⟩ := h1
  refine ⟨Finsupp.single x' (c.1 y' * (ε⁻¹ : ℤˣ)), ?_⟩
  change δ _ = c.1
  rw [hs, if_pos rfl, ← hε, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  ext z
  rcases hG z.1 z.2 with h | h
  · rw [show z = x' from Subtype.ext h, hcx, Finsupp.single_eq_of_ne fun h =>
      hxy (congrArg Subtype.val h)]
  · rw [show z = y' from Subtype.ext h, Finsupp.single_eq_same]

end Published2.KnotHomologyLemmas
