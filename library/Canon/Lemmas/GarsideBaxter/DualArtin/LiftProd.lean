import Canon.GarsideBaxter.DualArtin

/-!
# Multiplicative maps of an interval and the dual Artin group

A map of an interval into a group that is multiplicative on products of additive length takes a
shortest reflection word to the product of the values, so it factors through the dual Artin group.

* `GarsideBaxter.map_prod_of_reduced`: the value at a shortest word.
* `GarsideBaxter.dualArtinLift`: the map of the dual Artin group.
* `GarsideBaxter.dualArtinLift_apply`: it carries one such map to another.
-/

namespace GarsideBaxter

variable {B W G : Type*} [Group W] [Group G] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {w : W} {F : W → G}

/-- A map is multiplicative on the products of additive length inside the interval. -/
def IsIntervalMul (cs : CoxeterSystem M W) (w : W) (F : W → G) : Prop :=
  ∀ a ∈ reflectionInterval cs w, ∀ b ∈ reflectionInterval cs w, a * b ∈ reflectionInterval cs w →
    reflectionLength cs (a * b) = reflectionLength cs a + reflectionLength cs b →
      F (a * b) = F a * F b

/-- A shortest word in the interval has its letters in the interval and its value is the product
of their values. -/
theorem map_prod_of_reduced (hF : IsIntervalMul cs w F) {ts : List W}
    (hts : ∀ t ∈ ts, cs.IsReflection t) (hmem : ts.prod ∈ reflectionInterval cs w)
    (hlen : reflectionLength cs ts.prod = ts.length) :
    (∀ t ∈ ts, t ∈ reflectionInterval cs w) ∧ F ts.prod = (ts.map F).prod := by
  induction ts with
  | nil =>
    refine ⟨by simp, ?_⟩
    have h := hF 1 (one_mem_reflectionInterval cs w) 1 (one_mem_reflectionInterval cs w)
      (by simp [one_mem_reflectionInterval]) (by simp)
    simpa using h
  | cons t ts ih =>
    have hts' := fun x hx => hts x (List.mem_cons_of_mem t hx)
    have h1 := reflectionLength_prod_le cs hts'
    have h2 : reflectionLength cs t ≤ 1 := by
      simpa using reflectionLength_prod_le cs (l := [t]) (by simpa using hts t (by simp))
    have h3 := reflectionLength_mul_le cs t ts.prod
    simp only [List.prod_cons, List.length_cons] at hmem hlen ⊢
    have ht : t ∈ reflectionInterval cs w :=
      mem_reflectionInterval_of_mul cs (a := 1) (b := t) (c := ts.prod) (by simpa using hmem)
        (by simp only [one_mul, reflectionLength_one]; omega)
    have hp : ts.prod ∈ reflectionInterval cs w :=
      mem_reflectionInterval_of_mul cs (a := t) (b := ts.prod) (c := 1) (by simpa using hmem)
        (by simp only [mul_one, reflectionLength_one]; omega)
    obtain ⟨hall, hprod⟩ := ih hts' hp (by omega)
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      exacts [ht, hall x hx]
    · rw [hF t ht _ hp hmem (by omega), hprod, List.map_cons, List.prod_cons]

/-- The homomorphism of the dual Artin group given by a multiplicative map of the interval. -/
noncomputable def dualArtinLift (hF : IsIntervalMul cs w F) : DualArtinGroup cs w →* G :=
  PresentedGroup.toGroup (f := fun r => F r.1) fun x ⟨l, l', he, hmem, hlen, hlen', hx⟩ => by
    have key : ∀ k : List (IntervalReflection cs w),
        intervalWordProd cs k ∈ reflectionInterval cs w →
        reflectionLength cs (intervalWordProd cs k) = k.length →
        FreeGroup.lift (fun r => F r.1) (k.map FreeGroup.of).prod =
          F (intervalWordProd cs k) := fun k hk hl => by
      have h := (map_prod_of_reduced hF (ts := k.map Subtype.val) (fun t ht => by
        obtain ⟨r, -, rfl⟩ := List.mem_map.1 ht
        exact r.2.1) hk (by simpa [intervalWordProd] using hl)).2
      rw [intervalWordProd, h, map_list_prod, List.map_map, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun r _ => by simp)
    rw [hx, map_mul, map_inv, key l hmem hlen, key l' (he ▸ hmem) (he ▸ hlen'.symm ▸ hlen),
      he, mul_inv_cancel]

/-- The homomorphism on a generator. -/
theorem dualArtinLift_of (hF : IsIntervalMul cs w F) (r : IntervalReflection cs w) :
    dualArtinLift hF (DualArtinGroup.of cs w r) = F r.1 :=
  PresentedGroup.toGroup.of _

/-- The homomorphism carries every multiplicative lift into the dual Artin group to the map. -/
theorem dualArtinLift_apply (hF : IsIntervalMul cs w F) {φ : W → DualArtinGroup cs w}
    (hφ : IsIntervalMul cs w φ)
    (hof : ∀ r : IntervalReflection cs w, φ r.1 = DualArtinGroup.of cs w r)
    {u : W} (hu : u ∈ reflectionInterval cs w) : dualArtinLift hF (φ u) = F u := by
  obtain ⟨ts, hlen, hts, rfl⟩ := exists_minimal_reflection_word cs u
  obtain ⟨hall, hprod⟩ := map_prod_of_reduced hφ hts hu hlen.symm
  rw [hprod, (map_prod_of_reduced hF hts hu hlen.symm).2, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun t ht => ?_)
  rw [Function.comp_apply, hof ⟨t, hts t ht, hall t ht⟩, dualArtinLift_of]

end GarsideBaxter
