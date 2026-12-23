import Canon.Lemmas.FurtherTheorems.QuantumDouble.Proofs.RunSeeds
import Canon.Lemmas.FurtherTheorems.QuantumDouble.Proofs.SeedReturn

/-!
# Runs of quantum mutations that return

A run of quantum mutations of the double of a feed with multipliers `1` is, on the generators, an
isometry of the lattice between two automorphisms of the first torus. The automorphisms come from
two runs of quantum seeds with principal coefficients. When the run returns on the basic tropical
points up to a permutation of the indices, both runs of seeds return, so the automorphisms are
trivial and the isometry is the permutation.

## Main results

* `FurtherTheorems.QuantumDouble.IsDoubleRun`: the runs of quantum mutations.
* `FurtherTheorems.QuantumDouble.IsDoubleRun.apply_gen`: a run that returns on the basic tropical
  points permutes the generators.
-/

noncomputable section

namespace FurtherTheorems.QuantumDouble

open Cluster Cluster.Feed Cluster.Feed.QuantumTorus Cluster.IsQuantumDouble Cluster.QuantumSeed
open GarsideBaxter.DonaldsonThomas
open Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField LaurentPolynomial

variable {I : Type*} [Fintype I] [DecidableEq I]

section Seeds

variable {K : Type*} [CommRing K] {v : Kˣ} {F : Type*} [DivisionRing F] [Algebra K F]
  {S : QuantumSeed v F (principalIndices I)}

/-- The frozen variables do not change in a run. -/
theorem seedRun_M_inr (S : QuantumSeed v F (principalIndices I)) (ks : List I) (j : I) :
    (seedRun S ks).M (Pi.single (Sum.inr j) 1) = S.M (Pi.single (Sum.inr j) 1) := by
  induction ks using List.reverseRecOn with
  | nil => rfl
  | append_singleton ks k ih =>
    rw [seedRun_append_singleton, QuantumSeed.mutate_M_of_eq_zero _ _ (by simp [inlIndex]), ih]

/-- A run that restores the coefficients up to a permutation restores the variables up to this
permutation. -/
theorem IsFramed.seedRun_M_inl (hS : IsFramed S) (hv : ∀ n : ℤ, v ^ n = 1 → n = 0) {ks : List I}
    {p : Equiv.Perm I}
    (hp : ∀ a k, (seedRun S ks).B (Sum.inr a) (inlIndex (p k)) = if a = k then 1 else 0) (i : I) :
    (seedRun S ks).M (Pi.single (Sum.inl (p i)) 1) = S.M (Pi.single (Sum.inl i) 1) := by
  rw [(hS.isReordering (reachable_iff_exists_seedRun.2 ⟨ks, rfl⟩) hv hp).2.2.2]
  congr 1
  ext (j | j) <;> simp [Pi.single_apply]

end Seeds

/-- A run of quantum mutations of the double of a feed along the directions of a list. -/
inductive IsDoubleRun (f : Feed I) : List I → ∀ g : Feed I,
    ((doubleFeed g).SkewField ≃ₐ[ℚ[T;T⁻¹]] (doubleFeed f).SkewField) → Prop
  | nil : IsDoubleRun f [] f AlgEquiv.refl
  | concat {ks : List I} {g : Feed I} {φ} (h : IsDoubleRun f ks g φ) (k : I) {g' : Feed I}
      (hd : g'.d = g.d) (hε : g'.ε = matrixMutation id g.ε k) :
      IsDoubleRun f (ks ++ [k]) g' ((doubleMutation g g' k hd hε).trans φ)

variable {f g : Feed I} {ks : List I}
  {φ : (doubleFeed g).SkewField ≃ₐ[ℚ[T;T⁻¹]] (doubleFeed f).SkewField}

/-- The multipliers of the feeds of a run. -/
theorem IsDoubleRun.d_eq (h : IsDoubleRun f ks g φ) : g.d = f.d := by
  induction h with
  | nil => rfl
  | concat h k hd hε ih => exact hd.trans ih

omit [DecidableEq I] in
/-- The matrix of a feed with multipliers `1` is skew-symmetric. -/
theorem ε_eq_neg_of_unit {f : Feed I} (hf : ∀ k, f.d k = 1) (i j : I) : f.ε i j = -f.ε j i := by
  have h := f.skew i j
  rw [hf, hf, Nat.cast_one, div_one, div_one] at h
  exact_mod_cast h

/-- The form on two generators `B`. -/
theorem form_inl_inl (f : Feed I) (i j : I) :
    (doubleFeed f).torusForm (Pi.single (Sum.inl i) 1) (Pi.single (Sum.inl j) 1) = 0 := by
  rw [IsQuantumDouble.torusForm_single]
  simp [scaledSkew, doubleFeed]

/-- The first seed at the start of a run has principal coefficients. -/
theorem isFramed_seedT (f : Feed I) (hf : ∀ k, f.d k = 1) : IsFramed (seedT f hf) where
  lower _ _ := Pi.single_apply ..
  left i j := by
    change (-(doubleFeed f).torusForm) _ _ = 0
    rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, form_inl_inl, neg_zero]
  mixed i j := by
    change (-(doubleFeed f).torusForm) _ _ = _
    rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, form_inr hf]
    simp [Pi.single_apply, eq_comm]

/-- The lower block of the exchange matrices in a run. -/
theorem seedRun_seedT_B (hf : ∀ k, f.d k = 1) (ks : List I) (j k : I) :
    (seedRun (seedT f hf) ks).B (Sum.inr j) (inlIndex k) =
      tropicalXRun f.ε ks (Pi.single j 1) k := by
  have hsq : -squarePart (seedT f hf).B = f.ε :=
    Matrix.ext fun a b => (ε_eq_neg_of_unit hf a b).symm
  rw [(isFramed_seedT f hf).seedRun_inr, hsq]

/-- Every run has a decomposition. -/
theorem IsDoubleRun.exists_isSplit (hf : ∀ k, f.d k = 1) (h : IsDoubleRun f ks g φ) :
    ∃ S Θ Ξ, IsSplit f g φ (seedRun (seedT f hf) ks) (seedRun (seedX f hf) ks) S Θ Ξ := by
  induction h with
  | nil => exact ⟨_, _, _, .refl f hf⟩
  | @concat ks g φ h k g' hd hε ih =>
    obtain ⟨S, Θ, Ξ, H⟩ := ih
    obtain ⟨s, hs, hsl⟩ := exists_sign_tropicalXRun (ε_eq_neg_of_unit hf) ks k
    have h1 := H.step hf (fun k => (congrFun h.d_eq k).trans (hf k)) k hd hε hs fun j => by
      rw [seedRun_seedT_B]
      exact hsl j
    rwa [seedRun_append_singleton, seedRun_append_singleton]

omit [Fintype I] in
/-- The exponents of an exchangeable variable in the first frame. -/
theorem frameT_single_inl (S : (I ⊕ I → ℤ) →+ (I ⊕ I → ℤ)) (i : I) :
    frameT S (Pi.single (Sum.inl i) 1) = S (Pi.single (Sum.inl i) 1) := by
  have h1 : (bVec fun j => (Pi.single (Sum.inl i) 1 : I ⊕ I → ℤ) (Sum.inl j)) =
      Pi.single (Sum.inl i) 1 := by ext (j | j) <;> simp [bVec]
  have h2 : (xVec fun j => (Pi.single (Sum.inl i) 1 : I ⊕ I → ℤ) (Sum.inr j)) = 0 := by
    ext (j | j) <;> simp [xVec]
  change S _ + xVec _ = _
  rw [h1, h2, add_zero]

omit [Fintype I] in
/-- The exponents of a frozen variable in the first frame. -/
theorem frameT_single_inr (S : (I ⊕ I → ℤ) →+ (I ⊕ I → ℤ)) (i : I) :
    frameT S (Pi.single (Sum.inr i) 1) = Pi.single (Sum.inr i) 1 := by
  have h1 : (bVec fun j => (Pi.single (Sum.inr i) 1 : I ⊕ I → ℤ) (Sum.inl j)) = 0 := by
    ext (j | j) <;> simp [bVec]
  have h2 : (xVec fun j => (Pi.single (Sum.inr i) 1 : I ⊕ I → ℤ) (Sum.inr j)) =
      Pi.single (Sum.inr i) 1 := by ext (j | j) <;> simp [xVec]
  change S _ + xVec _ = _
  rw [h1, h2, map_zero, zero_add]

/-- The exponents of an exchangeable variable in the second frame. -/
theorem frameX_single_inl (f : Feed I) (S : (I ⊕ I → ℤ) →+ (I ⊕ I → ℤ)) (i : I) :
    frameX f S (Pi.single (Sum.inl i) 1) = -S (Pi.single (Sum.inl i) 1) := by
  have h1 : (bVec fun j => (Pi.single (Sum.inl i) 1 : I ⊕ I → ℤ) (Sum.inl j)) =
      Pi.single (Sum.inl i) 1 := by ext (j | j) <;> simp [bVec]
  have h2 : (tVec f fun j => (Pi.single (Sum.inl i) 1 : I ⊕ I → ℤ) (Sum.inr j)) = 0 := by
    simp [tVec]
  change tVec f _ - S _ = _
  rw [h1, h2, zero_sub]

/-- The exponents of a frozen variable in the second frame. -/
theorem frameX_single_inr (f : Feed I) (S : (I ⊕ I → ℤ) →+ (I ⊕ I → ℤ)) (i : I) :
    frameX f S (Pi.single (Sum.inr i) 1) = tildeVec f i := by
  have h1 : (bVec fun j => (Pi.single (Sum.inr i) 1 : I ⊕ I → ℤ) (Sum.inl j)) = 0 := by
    ext (j | j) <;> simp [bVec]
  have h2 : (fun j => (Pi.single (Sum.inr i) 1 : I ⊕ I → ℤ) (Sum.inr j)) = Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  change tVec f _ - S _ = _
  rw [h1, h2, map_zero, sub_zero, tVec_single]

/-- The parameter `q ^ (1 / N)` has infinite order. -/
theorem eq_zero_of_laurentRoot_zpow {n : ℤ} (h : laurentRoot ^ n = 1) : n = 0 := by
  have h1 : ∀ n : ℤ, ((laurentRoot ^ n : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = T n := fun n => by
    induction n using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, T_zero]
    | succ n ih =>
      rw [zpow_add_one, Units.val_mul, ih, T_add]
      rfl
    | pred n ih =>
      rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, T_add]
      rfl
  have h2 := h1 n
  rw [h, Units.val_one, ← T_zero] at h2
  have h3 := congrArg (fun P : ℚ[T;T⁻¹] => P.coeff n) h2
  rw [T_apply, T_apply, if_pos rfl] at h3
  by_contra h4
  rw [if_neg (Ne.symm h4)] at h3
  exact zero_ne_one h3

/-- The frame of the second seed on the exchangeable variables. -/
theorem seedX_M_inl (f : Feed I) (hf : ∀ k, f.d k = 1) (i : I) :
    (seedX f hf).M (Pi.single (Sum.inl i) 1) = gen f (-Pi.single (Sum.inl i) 1) :=
  congrArg (IsQuantumDouble.gen f) (frameX_single_inl f (AddMonoidHom.id _) i)

/-- The frame of the second seed on the frozen variables. -/
theorem seedX_M_inr (f : Feed I) (hf : ∀ k, f.d k = 1) (i : I) :
    (seedX f hf).M (Pi.single (Sum.inr i) 1) = gen f (tildeVec f i) :=
  congrArg (IsQuantumDouble.gen f) (frameX_single_inr f (AddMonoidHom.id _) i)

/-- The second seed at the start of a run has principal coefficients. -/
theorem isFramed_seedX (f : Feed I) (hf : ∀ k, f.d k = 1) : IsFramed (seedX f hf) where
  lower _ _ := Pi.single_apply ..
  left i j := by
    change (doubleFeed f).torusForm (frameX f (AddMonoidHom.id _) _) (frameX f _ _) = 0
    rw [frameX_single_inl, frameX_single_inl, AddMonoidHom.id_apply, AddMonoidHom.id_apply, map_neg,
      map_neg, AddMonoidHom.neg_apply, neg_neg, form_inl_inl]
  mixed i j := by
    change (doubleFeed f).torusForm (frameX f (AddMonoidHom.id _) _) (frameX f _ _) = _
    rw [frameX_single_inl, frameX_single_inr, AddMonoidHom.id_apply, form_tilde hf]
    simp [Pi.single_apply, eq_comm]

/-- The vectors whose generators are fixed by an automorphism. -/
def fixedVectors (f : Feed I) (Θ : (doubleFeed f).SkewField ≃ₐ[ℚ[T;T⁻¹]] (doubleFeed f).SkewField) :
    AddSubgroup (I ⊕ I → ℤ) where
  carrier := {y | Θ (gen f y) = gen f y}
  zero_mem' := by
    change Θ (gen f 0) = gen f 0
    rw [(isTwisted_gen f).map_zero, map_one]
  add_mem' := fun hx hy => ((isTwisted_gen f).map Θ.toAlgHom).eq_add (isTwisted_gen f) hx hy
  neg_mem' := fun hx => ((isTwisted_gen f).map Θ.toAlgHom).eq_neg (isTwisted_gen f)
    (doubleFeed f).torusForm_self hx

/-- An automorphism that fixes the generators of the basis vectors fixes all generators. -/
theorem forall_map_gen_eq {Θ : (doubleFeed f).SkewField ≃ₐ[ℚ[T;T⁻¹]] (doubleFeed f).SkewField}
    (h : ∀ i, Θ (gen f (Pi.single i 1)) = gen f (Pi.single i 1)) (y : I ⊕ I → ℤ) :
    Θ (gen f y) = gen f y := by
  have h1 : y = ∑ i, y i • Pi.single i (1 : ℤ) := by
    simp [← Pi.single_smul, Finset.univ_sum_single]
  have h2 : y ∈ fixedVectors f Θ := by
    rw [h1]
    exact sum_mem fun i _ => zsmul_mem (h i) _
  exact h2

/-- **A run that returns on the basic tropical points is trivial on the double.** -/
theorem IsDoubleRun.apply_gen (hf : ∀ k, f.d k = 1) (h : IsDoubleRun f ks g φ) {p : Equiv.Perm I}
    (hp : ∀ j k, tropicalXRun f.ε ks (Pi.single j 1) (p k) = if j = k then 1 else 0)
    (x : I ⊕ I → ℤ) : φ (gen g x) = gen f (relabelLattice (Equiv.sumCongr p p) x) := by
  obtain ⟨S, Θ, Ξ, H⟩ := h.exists_isSplit hf
  have hlow : ∀ k, (fun j => (seedRun (seedT f hf) ks).B (Sum.inr j) (inlIndex (p k))) =
      Pi.single k 1 := fun k => funext fun j => by
    rw [seedRun_seedT_B, hp, Pi.single_apply]
  have hSx : ∀ k, S (Pi.single (Sum.inr (p k)) 1) = Pi.single (Sum.inr k) 1 := fun k => by
    rw [H.map_inr, hlow, xVec, Sum.elim_zero_single]
  have hg : ∀ k, g.d k = 1 := fun k => (congrFun h.d_eq k).trans (hf k)
  have hSb : ∀ k, S (Pi.single (Sum.inl (p k)) 1) = Pi.single (Sum.inl k) 1 := fun k => by
    ext (j | j)
    · have h1 := H.isometry (Pi.single (Sum.inl (p k)) 1) (Pi.single (Sum.inr (p j)) 1)
      rw [hSx, form_inr hf, form_inr hg] at h1
      have h2 : ∀ i, S (Pi.single (Sum.inl (p k)) 1) (Sum.inr i) = 0 := fun i => by
        rw [← Sum.elim_single_zero]
        exact H.map_inl _ i
      simpa [h2, Pi.single_apply] using h1
    · rw [← Sum.elim_single_zero]
      exact H.map_inl _ j
  have hS : ∀ y, S y = relabelLattice (Equiv.sumCongr p p) y := by
    refine DFunLike.congr_fun (AddMonoidHom.functions_ext' _ S
      (relabelLattice (Equiv.sumCongr p p)).toAddMonoidHom fun i => AddMonoidHom.ext_int ?_)
    obtain ⟨i, rfl⟩ := (Equiv.sumCongr p p).surjective i
    change S (Pi.single _ 1) = relabelLattice _ (Pi.single _ 1)
    rw [relabelLattice_single, Equiv.symm_apply_apply]
    rcases i with i | i
    · exact hSb i
    · exact hSx i
  have hv' : ∀ n : ℤ, laurentRoot⁻¹ ^ n = 1 → n = 0 := fun n hn =>
    eq_zero_of_laurentRoot_zpow (by rwa [inv_zpow, inv_eq_one] at hn)
  have hp' : ∀ a k, (seedRun (seedT f hf) ks).B (Sum.inr a) (inlIndex (p k)) =
      if a = k then 1 else 0 := fun a k => (congrFun (hlow k) a).trans (Pi.single_apply ..)
  have hΘ : ∀ y, Θ (gen f y) = gen f y := by
    refine forall_map_gen_eq fun i => ?_
    rcases i with i | i
    · have h1 := H.frame_fst (Pi.single (Sum.inl (p i)) 1)
      rw [frameT_single_inl, hSb, (isFramed_seedT f hf).seedRun_M_inl hv' hp'] at h1
      exact h1.symm
    · have h1 := H.frame_fst (Pi.single (Sum.inr i) 1)
      rw [frameT_single_inr, seedRun_M_inr] at h1
      exact h1.symm
  have hΞ : ∀ y, Ξ (gen f y) = gen f y := by
    have hB : ∀ i, Pi.single (Sum.inl i) 1 ∈ fixedVectors f Ξ := fun i => by
      have h1 := H.frame_snd (Pi.single (Sum.inl (p i)) 1)
      rw [frameX_single_inl, hSb, (isFramed_seedX f hf).seedRun_M_inl
        (fun _ => eq_zero_of_laurentRoot_zpow) (by rw [H.matrix_eq]; exact hp'), seedX_M_inl] at h1
      exact neg_mem_iff.1 h1.symm
    have hT : ∀ i, tildeVec f i ∈ fixedVectors f Ξ := fun i => by
      have h1 := H.frame_snd (Pi.single (Sum.inr i) 1)
      rw [frameX_single_inr, seedRun_M_inr, seedX_M_inr] at h1
      exact h1.symm
    refine forall_map_gen_eq fun i => ?_
    rcases i with i | i
    · exact hB i
    · have h1 := sub_mem (hT i) (sum_mem fun l (_ : l ∈ Finset.univ) => zsmul_mem (hB l) (f.ε i l))
      rwa [tildeVec_eq, add_sub_cancel_right] at h1
  rw [H.apply, hΞ, hΘ, hS]

/-- The variables `B` after a run that returns on the basic tropical points. -/
theorem IsDoubleRun.apply_B (hf : ∀ k, f.d k = 1) (h : IsDoubleRun f ks g φ) {p : Equiv.Perm I}
    (hp : ∀ j k, tropicalXRun f.ε ks (Pi.single j 1) (p k) = if j = k then 1 else 0) (k : I) :
    φ (B g (p k)) = B f k := by
  rw [B_eq_gen, h.apply_gen hf hp, relabelLattice_single, B_eq_gen]
  simp

/-- The variables `X` after a run that returns on the basic tropical points. -/
theorem IsDoubleRun.apply_X (hf : ∀ k, f.d k = 1) (h : IsDoubleRun f ks g φ) {p : Equiv.Perm I}
    (hp : ∀ j k, tropicalXRun f.ε ks (Pi.single j 1) (p k) = if j = k then 1 else 0) (k : I) :
    φ (IsQuantumDouble.X g (p k)) = IsQuantumDouble.X f k := by
  rw [X_eq_gen, h.apply_gen hf hp, relabelLattice_single, X_eq_gen]
  simp

end FurtherTheorems.QuantumDouble
