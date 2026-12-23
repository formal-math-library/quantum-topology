import Canon.Lemmas.LowDimensionalTopology.Fibred.Horizontal.Base
import Canon.Lemmas.Surface.PuncturedBasis.Words

/-!
# The peripheral words of a surface are malnormal

The free group of a surface with `m + 1` boundary circles is the group of a base with as many
circles, the peripheral words being the circles.  So, unless the surface is a disc or an annulus,
two powers of peripheral words are conjugate only if the words are equal and the conjugation is by
a power of that word.

## Main results

* `eq_and_mem_zpowers_of_conj_peripheralWord`
-/

open LowDimensionalTopology.Fibred LowDimensionalTopology.SeifertBordered NormalSurfaces.SeifertClass Surface

noncomputable section

namespace Published.Links.BoundarySlope

variable {g m : ℕ}

/-- The generators of the group of a base with `m + 1` circles in the free group of the surface. -/
def baseGen (g m : ℕ) : Gen true g (0 + (m + 1)) → FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) :=
  Sum.elim (fun i => peripheralWord g m (i.cast (zero_add _)))
    fun a => FreeGroup.of (Sum.inl (bif a.2 then Sum.inr a.1 else Sum.inl a.1))

/-- The generators of the free group of the surface in the group of the base. -/
def surfaceGen (g m : ℕ) : (Fin g ⊕ Fin g) ⊕ Fin m → HorizontalBase true g (m + 1) :=
  Sum.elim (Sum.elim (fun i => PresentedGroup.of (Sum.inr (i, false)))
    fun i => PresentedGroup.of (Sum.inr (i, true))) fun j => basePeriph j.castSucc

/-- The product of a list of values on `Fin n`, with another name for `n`. -/
theorem prod_finRange_cast {G : Type*} [Monoid G] {n n' : ℕ} (h : n = n') (f : Fin n' → G) :
    ((List.finRange n).map fun i => f (i.cast h)).prod = (List.ofFn f).prod := by
  subst h
  simp [List.ofFn_eq_map]

/-- The homomorphism from the group of the base. -/
def ofBase (g m : ℕ) : HorizontalBase true g (m + 1) →* FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) :=
  PresentedGroup.toGroup (f := baseGen g m) (by
    rintro _ (rfl | ⟨i, rfl⟩)
    · have h1 : FreeGroup.lift (baseGen g m)
          ((List.finRange (0 + (m + 1))).map fun i => FreeGroup.of (cone i)).prod =
            (List.ofFn (peripheralWord g m)).prod := by
        rw [map_list_prod, List.map_map, ← prod_finRange_cast (zero_add (m + 1))]
        exact congrArg List.prod (List.map_congr_left fun i _ => by simp [baseGen])
      have h2 : FreeGroup.lift (baseGen g m) (surfaceWord true g (0 + (m + 1))) =
          FreeGroup.map Sum.inl (surfaceRelator g) := by
        rw [surfaceWord, surfaceRelator, map_list_prod, map_list_prod, List.ofFn_eq_map,
          List.map_map, List.map_map]
        exact congrArg List.prod (List.map_congr_left fun i _ => by simp [baseGen])
      rw [baseWord, map_mul, h1, h2, List.ofFn_succ', List.concat_eq_append, List.prod_append,
        List.prod_singleton, peripheralWord_last]
      simp only [peripheralWord_castSucc]
      group
    · simp [coneWord])

/-- The circles go to the peripheral words. -/
theorem ofBase_basePeriph (j : Fin (m + 1)) : ofBase g m (basePeriph j) = peripheralWord g m j := by
  rw [ofBase, basePeriph, PresentedGroup.toGroup.of]
  simp [baseGen]

/-- The peripheral words go to the circles. -/
theorem lift_surfaceGen_peripheralWord (j : Fin (m + 1)) :
    FreeGroup.lift (surfaceGen g m) (peripheralWord g m j) = basePeriph j := by
  induction j using Fin.lastCases with
  | cast j => simp [surfaceGen]
  | last =>
    let π := PresentedGroup.mk (orbifoldRels true g fun _ : Fin (0 + (m + 1)) => 0)
    have h1 : π ((List.finRange (0 + (m + 1))).map fun i => FreeGroup.of (cone i)).prod =
        (List.ofFn (basePeriph : Fin (m + 1) → HorizontalBase true g (m + 1))).prod := by
      rw [map_list_prod, List.map_map, ← prod_finRange_cast (zero_add (m + 1))]
      refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
      rw [basePeriph, show Fin.natAdd 0 (i.cast (zero_add (m + 1))) = i from Fin.ext (by simp)]
      rfl
    have h2 : π (surfaceWord true g (0 + (m + 1))) =
        FreeGroup.lift (surfaceGen g m) (FreeGroup.map Sum.inl (surfaceRelator g)) := by
      rw [surfaceWord, surfaceRelator, map_list_prod, map_list_prod, map_list_prod,
        List.ofFn_eq_map, List.map_map, List.map_map, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
      simp [surfaceGen]
      rfl
    have h := PresentedGroup.one_of_mem (rels := orbifoldRels true g fun _ : Fin (0 + (m + 1)) => 0)
      (Set.mem_insert (baseWord true g (0 + (m + 1))) _)
    rw [baseWord, map_mul] at h
    have h3 := (congrArg₂ (· * ·) h1 h2).symm.trans h
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton] at h3
    rw [peripheralWord_last, map_inv, map_mul, map_list_prod, List.map_ofFn, inv_eq_iff_mul_eq_one,
      mul_assoc]
    refine (congrArg (fun x => _ * (List.prod x * _)) ?_).trans (mul_eq_one_comm.1 h3)
    exact congrArg List.ofFn (funext fun i => by simp [surfaceGen])

/-- The group of the base is that of the surface. -/
theorem ofBase_bijective : Function.Bijective (ofBase g m) := by
  refine Function.bijective_iff_has_inverse.2 ⟨FreeGroup.lift (surfaceGen g m), fun x => ?_,
    fun x => ?_⟩
  · refine DFunLike.congr_fun (PresentedGroup.ext
      (φ := (FreeGroup.lift (surfaceGen g m)).comp (ofBase g m)) (ψ := MonoidHom.id _) ?_) x
    rintro (i | ⟨i, b⟩)
    · have h : (PresentedGroup.of (Sum.inl i) : HorizontalBase true g (m + 1)) =
          basePeriph (i.cast (zero_add (m + 1))) :=
        congrArg (fun k => PresentedGroup.of (Sum.inl k)) (Fin.ext (by simp))
      rw [h, MonoidHom.comp_apply, ofBase_basePeriph, lift_surfaceGen_peripheralWord]
      rfl
    · rw [MonoidHom.comp_apply, ofBase, PresentedGroup.toGroup.of]
      cases b <;> simp [baseGen, surfaceGen]
  · refine DFunLike.congr_fun (FreeGroup.ext_hom
      ((ofBase g m).comp (FreeGroup.lift (surfaceGen g m))) (MonoidHom.id _) ?_) x
    rintro ((i | i) | j)
    · simp [surfaceGen, ofBase, baseGen]
    · simp [surfaceGen, ofBase, baseGen]
    · simp [surfaceGen, ofBase_basePeriph]

/-- **The peripheral words are malnormal.**  Unless the surface is a disc or an annulus, powers of
two peripheral words are conjugate only for equal words, by a power of the word. -/
theorem eq_and_mem_zpowers_of_conj_peripheralWord (h : g ≠ 0 ∨ 2 ≤ m) {i j : Fin (m + 1)}
    {b : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m)} {p q : ℤ} (hp : p ≠ 0)
    (e : b * peripheralWord g m i ^ p * b⁻¹ = peripheralWord g m j ^ q) :
    i = j ∧ b ∈ Subgroup.zpowers (peripheralWord g m i) := by
  have hL : IsLarge true g (m + 1) (Fin.elim0 : Fin 0 → ℕ) :=
    ⟨Nat.succ_pos m, fun i => i.elim0, by simp, by simp, fun _ hg => by omega, by simp⟩
  obtain ⟨b, rfl⟩ := (ofBase_bijective (g := g) (m := m)).2 b
  rw [← ofBase_basePeriph, ← ofBase_basePeriph, ← map_zpow, ← map_zpow, ← map_inv, ← map_mul,
    ← map_mul] at e
  obtain ⟨h1, k, hk⟩ := eq_and_mem_of_conj_basePeriph hL hp ((ofBase_bijective).1 e)
  exact ⟨h1, k, by rw [← hk]; simp [ofBase_basePeriph]⟩

end Published.Links.BoundarySlope
