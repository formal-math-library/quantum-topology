/-
The cyclic cone of a large surgery coefficient as a window of a surgery cone.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConePlus
import Canon.Lemmas.KnotFloer.SurgeryFormula.CyclicCone
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.DeltaTruncation

/-!
# Unfolding a cyclic cone onto a window

Let the sources of a cyclic cone with labels in `[M, N')` be the kernels of `U ^ n` in the
complexes `A⁺` of a surgery cone, the copies of the target that kernel in `B⁺`, and let the maps
agree with `v` and `h` up to homotopies commuting with `U`; on the other labels let one map vanish
and the other be bijective on homology.  Then the homology of the cyclic cone is, as a relatively
graded module, that of the kernel of `U ^ n` in the window, whatever the sign of the step.

## Main results

* `KnotFloer.SurgeryFormula.hasRelativelyGradedEquiv_cyclicWindow`: the identification.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis.ConeTails
open scoped Polynomial

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {G : Type*} {C : KnotComplex G} {hC : HasFlipEquivalence C} {s sh : ℤ → ℤ}

/-- The component of a chain of a surgery cone in the copy of `A⁺` with label `k`. -/
def coneReadA (C : KnotComplex G) (s : ℤ → ℤ) (k : ℤ) :
    (ConeBasis C s →₀ ZMod 2) →ₗ[ZMod 2] (aComplex C (s k)).Chain :=
  lcomapDomain (fun p => Sum.inl ⟨k, p⟩) (Sum.inl_injective.comp sigma_mk_injective)

/-- The component in the copy of `B⁺` with label `t`. -/
def coneReadB (C : KnotComplex G) (s : ℤ → ℤ) (t : ℤ) :
    (ConeBasis C s →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain :=
  lcomapDomain (fun q => Sum.inr (t, q)) (Sum.inr_injective.comp (Prod.mk_right_injective t))

/-- The component in a copy of `A⁺` of one included there. -/
theorem coneReadA_inclA_self (k : ℤ) (u : (aComplex C (s k)).Chain) :
    coneReadA C s k (coneInclA C s k u) = u :=
  Finsupp.ext fun p => mapDomain_apply (f := fun q => (Sum.inl ⟨k, q⟩ : ConeBasis C s))
    (Sum.inl_injective.comp sigma_mk_injective) u p

/-- The component in a copy of `A⁺` of one included elsewhere. -/
theorem coneReadA_inclA_of_ne {j k : ℤ} (h : k ≠ j) (u : (aComplex C (s k)).Chain) :
    coneReadA C s j (coneInclA C s k u) = 0 :=
  Finsupp.ext fun p => mapDomain_of_notMem_range
    (f := fun q => (Sum.inl ⟨k, q⟩ : ConeBasis C s)) u _ (by
      rintro ⟨q, hq⟩
      exact h (congrArg Sigma.fst (Sum.inl_injective hq)))

/-- A copy of `B⁺` has no component in `A⁺`. -/
theorem coneReadA_inclB (j t : ℤ) (u : (bComplex C).Chain) :
    coneReadA C s j (coneInclB C s t u) = 0 :=
  Finsupp.ext fun _ => mapDomain_of_notMem_range
    (f := fun q => (Sum.inr (t, q) : ConeBasis C s)) u _ (by
      rintro ⟨q, hq⟩; exact Sum.inr_ne_inl hq)

/-- A copy of `A⁺` has no component in `B⁺`. -/
theorem coneReadB_inclA (j k : ℤ) (u : (aComplex C (s k)).Chain) :
    coneReadB C s j (coneInclA C s k u) = 0 :=
  Finsupp.ext fun _ => mapDomain_of_notMem_range
    (f := fun q => (Sum.inl ⟨k, q⟩ : ConeBasis C s)) u _ (by
      rintro ⟨q, hq⟩; exact Sum.inl_ne_inr hq)

/-- The component in a copy of `B⁺` of an included one. -/
theorem coneReadB_inclB (j t : ℤ) (u : (bComplex C).Chain) :
    coneReadB C s j (coneInclB C s t u) = if t = j then u else 0 := by
  refine Finsupp.ext fun p => ?_
  split_ifs with h
  · subst h
    exact mapDomain_apply (Sum.inr_injective.comp (Prod.mk_right_injective t)) u p
  · exact mapDomain_of_notMem_range (f := fun q => (Sum.inr (t, q) : ConeBasis C s)) u _ (by
      rintro ⟨q, hq⟩
      exact h (congrArg Prod.fst (Sum.inr_injective hq)))

/-- Reading a copy of `A⁺` commutes with `U`. -/
theorem coneReadA_coneU (j : ℤ) (y : ConeBasis C s →₀ ZMod 2) :
    coneReadA C s j (coneU C s y) = (aComplex C (s j)).U (coneReadA C s j y) := by
  suffices h : coneReadA C s j ∘ₗ coneU C s = (aComplex C (s j)).U ∘ₗ coneReadA C s j from
    LinearMap.congr_fun h y
  refine cone_hom_ext C s (fun k u => ?_) fun k u => ?_ <;> simp only [LinearMap.comp_apply]
  · rw [coneU_inclA]
    by_cases h : k = j
    · subst h
      rw [coneReadA_inclA_self, coneReadA_inclA_self]
    · rw [coneReadA_inclA_of_ne h, coneReadA_inclA_of_ne h, map_zero]
  · rw [coneU_inclB, coneReadA_inclB, coneReadA_inclB, map_zero]

/-- Reading a copy of `B⁺` commutes with `U`. -/
theorem coneReadB_coneU (j : ℤ) (y : ConeBasis C s →₀ ZMod 2) :
    coneReadB C s j (coneU C s y) = (bComplex C).U (coneReadB C s j y) := by
  suffices h : coneReadB C s j ∘ₗ coneU C s = (bComplex C).U ∘ₗ coneReadB C s j from
    LinearMap.congr_fun h y
  refine cone_hom_ext C s (fun k u => ?_) fun k u => ?_ <;> simp only [LinearMap.comp_apply]
  · rw [coneU_inclA, coneReadB_inclA, coneReadB_inclA, map_zero]
  · rw [coneU_inclB, coneReadB_inclB, coneReadB_inclB]
    split_ifs
    · rfl
    · rw [map_zero]

/-- A chain of the window is the sum of its components there. -/
theorem sum_coneRead {step M N : ℤ} {y : ConeBasis C s →₀ ZMod 2}
    (hy : ∀ b ∉ window C s step M N, y b = 0) :
    ∑ k ∈ Finset.Ico M N, coneInclA C s k (coneReadA C s k y) +
      ∑ t ∈ Finset.Ico (M + step) N, coneInclB C s t (coneReadB C s t y) = y := by
  refine Finsupp.ext fun b => ?_
  rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  rcases b with ⟨k, p⟩ | ⟨t, q⟩
  · have h0 : ∀ j u, coneInclB C s j u (Sum.inl ⟨k, p⟩) = 0 := fun j u =>
      mapDomain_of_notMem_range (f := fun r => (Sum.inr (j, r) : ConeBasis C s)) _ _ (by
        rintro ⟨r, hr⟩; exact Sum.inr_ne_inl hr)
    have h1 : ∀ j, j ≠ k → ∀ u, coneInclA C s j u (Sum.inl ⟨k, p⟩) = 0 := fun j hne u =>
      mapDomain_of_notMem_range (f := fun r => (Sum.inl ⟨j, r⟩ : ConeBasis C s)) _ _ (by
        rintro ⟨r, hr⟩; exact hne (congrArg Sigma.fst (Sum.inl_injective hr)))
    have h2 : coneInclA C s k (coneReadA C s k y) (Sum.inl ⟨k, p⟩) = y (Sum.inl ⟨k, p⟩) :=
      (mapDomain_apply (f := fun r => (Sum.inl ⟨k, r⟩ : ConeBasis C s))
        (Sum.inl_injective.comp sigma_mk_injective) (coneReadA C s k y) p).trans
        (comapDomain_apply _ _ _ _)
    simp only [h0, Finset.sum_const_zero, add_zero]
    refine (Finset.sum_eq_single
      (f := fun j => coneInclA C s j (coneReadA C s j y) (Sum.inl ⟨k, p⟩))
      k (fun j _ hne => h1 j hne _) fun hk => ?_).trans h2
    exact h2.trans (hy _ fun h => hk (Finset.mem_Ico.2 h))
  · have h0 : ∀ j u, coneInclA C s j u (Sum.inr (t, q)) = 0 := fun j u =>
      mapDomain_of_notMem_range (f := fun r => (Sum.inl ⟨j, r⟩ : ConeBasis C s)) _ _ (by
        rintro ⟨r, hr⟩; exact Sum.inl_ne_inr hr)
    have h1 : ∀ j, j ≠ t → ∀ u, coneInclB C s j u (Sum.inr (t, q)) = 0 := fun j hne u =>
      mapDomain_of_notMem_range (f := fun r => (Sum.inr (j, r) : ConeBasis C s)) _ _ (by
        rintro ⟨r, hr⟩; exact hne (congrArg Prod.fst (Sum.inr_injective hr)))
    have h2 : coneInclB C s t (coneReadB C s t y) (Sum.inr (t, q)) = y (Sum.inr (t, q)) :=
      (mapDomain_apply (f := fun r => (Sum.inr (t, r) : ConeBasis C s))
        (Sum.inr_injective.comp (Prod.mk_right_injective t)) (coneReadB C s t y) q).trans
        (comapDomain_apply _ _ _ _)
    simp only [h0, Finset.sum_const_zero, zero_add]
    refine (Finset.sum_eq_single
      (f := fun j => coneInclB C s j (coneReadB C s j y) (Sum.inr (t, q)))
      t (fun j _ hne => h1 j hne _) fun ht => ?_).trans h2
    exact h2.trans (hy _ fun h => ht (Finset.mem_Ico.2 h))

/-- Outside the window a copy of `B⁺` restricts to zero. -/
theorem windowRestrict_inclB {step M N t : ℤ} (ht : ¬ (M + step ≤ t ∧ t < N))
    (u : (bComplex C).Chain) :
    windowRestrict (window C s step M N) (coneInclB C s t u) = 0 := by
  refine Finsupp.ext fun x => mapDomain_of_notMem_range
    (f := fun q => (Sum.inr (t, q) : ConeBasis C s)) u _ ?_
  rintro ⟨q, hq⟩
  have hx := x.2
  rw [← hq] at hx
  exact ht hx

/-- A map read on the window, on a chain of the window. -/
theorem windowEnd_restrict {W : Set (ConeBasis C s)}
    (f : Module.End (ZMod 2) (ConeBasis C s →₀ ZMod 2)) {y : ConeBasis C s →₀ ZMod 2}
    (hy : ∀ b ∉ W, y b = 0) :
    windowEnd f W (windowRestrict W y) = windowRestrict W (f y) := by
  simp [windowEnd, windowExtend_restrict hy]

variable {X β : Type*} {α : ℤ → Type*} {P : CyclicCone X β α}

/-- The identifications of a cyclic cone on the labels `[M, N')` with the kernels of `U ^ n` in a
surgery cone: chain isomorphisms `ψ`, `φ` commuting with `U` of one degree `c`, and homotopies
`Kv`, `Kh` from `v`, `h` to the two maps of the surgery cone. -/
structure IsWindowComparison (hC : HasFlipEquivalence C) (sh : ℤ → ℤ) (P : CyclicCone X β α)
    (n : ℕ) (c M N' : ℤ) (ψ : ∀ k, (α k →₀ ZMod 2) →ₗ[ZMod 2] (aComplex C (s k)).Chain)
    (φ : (β →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain)
    (Kv Kh : ∀ k, (α k →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain) : Prop where
  /-- The sources map by chain maps. -/
  ψ_comm : ∀ k ∈ Set.Ico M N', ∀ u, ψ k (P.dA k u) = (aComplex C (s k)).differential (ψ k u)
  /-- They commute with `U`. -/
  ψ_U : ∀ k ∈ Set.Ico M N', ∀ u, ψ k (P.UA k u) = (aComplex C (s k)).U (ψ k u)
  /-- They are injective. -/
  ψ_inj : ∀ k ∈ Set.Ico M N', Function.Injective (ψ k)
  /-- Their image is the kernel of `U ^ n`. -/
  ψ_range : ∀ k ∈ Set.Ico M N', ∀ w,
    ((aComplex C (s k)).U ^ n) w = 0 ↔ ∃ u, ψ k u = w
  /-- The target maps by a chain map. -/
  φ_comm : ∀ u, φ (P.dB u) = (bComplex C).differential (φ u)
  /-- It commutes with `U`. -/
  φ_U : ∀ u, φ (P.UB u) = (bComplex C).U (φ u)
  /-- It is injective. -/
  φ_inj : Function.Injective φ
  /-- Its image is the kernel of `U ^ n`. -/
  φ_range : ∀ w, ((bComplex C).U ^ n) w = 0 ↔ ∃ u, φ u = w
  /-- The first homotopy commutes with `U`. -/
  Kv_U : ∀ k ∈ Set.Ico M N', ∀ u, Kv k (P.UA k u) = (bComplex C).U (Kv k u)
  /-- So does the second. -/
  Kh_U : ∀ k ∈ Set.Ico M N', ∀ u, Kh k (P.UA k u) = (bComplex C).U (Kh k u)
  /-- The first map is `v` up to homotopy. -/
  v_homotopic : ∀ k ∈ Set.Ico M N', ∀ u, (verticalMap C (s k)).1 (ψ k u) + φ (P.v k u) =
    Kv k (P.dA k u) + (bComplex C).differential (Kv k u)
  /-- The second is `h` up to homotopy. -/
  h_homotopic : ∀ k ∈ Set.Ico M N', ∀ u, (horizontalMap C (s k) hC).1 (ψ k u) + φ (P.h k u) =
    Kh k (P.dA k u) + (bComplex C).differential (Kh k u)
  /-- The sources keep the degrees up to `c`. -/
  ψ_degree : ∀ k ∈ Set.Ico M N', IsHomogeneous (fun p => P.gr (P.placeA k p))
    (fun q => shiftGrading C s sh (Sum.inl ⟨k, q⟩)) c (ψ k)
  /-- So do the copies of the target. -/
  φ_degree : ∀ t ∈ Set.Ico (M + P.step) N', IsHomogeneous (fun p => P.gr (P.placeB t p))
    (fun q => shiftGrading C s sh (Sum.inr (t, q))) c φ
  /-- So does the first homotopy. -/
  Kv_degree : ∀ k ∈ Set.Ico M N', IsHomogeneous (fun p => P.gr (P.placeA k p))
    (fun q => shiftGrading C s sh (Sum.inr (k, q))) c (Kv k)
  /-- So does the second. -/
  Kh_degree : ∀ k ∈ Set.Ico M N', IsHomogeneous (fun p => P.gr (P.placeA k p))
    (fun q => shiftGrading C s sh (Sum.inr (k + P.step, q))) c (Kh k)

/-- The comparison map from the cyclic cone to the window. -/
def windowComparison (P : CyclicCone X β α) (M N' : ℤ)
    (ψ : ∀ k, (α k →₀ ZMod 2) →ₗ[ZMod 2] (aComplex C (s k)).Chain)
    (φ : (β →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain)
    (Kv Kh : ∀ k, (α k →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain) :
    (X →₀ ZMod 2) →ₗ[ZMod 2] (ConeBasis C s →₀ ZMod 2) :=
  ∑ k ∈ Finset.Ico M N',
      (coneInclA C s k ∘ₗ ψ k + coneInclB C s k ∘ₗ Kv k + coneInclB C s (k + P.step) ∘ₗ Kh k) ∘ₗ
        P.readA k +
    ∑ t ∈ Finset.Ico (M + P.step) N', coneInclB C s t ∘ₗ φ ∘ₗ P.readB t

/-- **Unfolding a cyclic cone.**  Its homology is that of the kernel of `U ^ n` in the window, as
relatively graded modules. -/
theorem hasRelativelyGradedEquiv_cyclicWindow (L : P.IsLawful) (hc : Commute P.U P.δ)
    (hsq : ∀ z, P.δ (P.δ z) = 0) (hhom : IsHomogeneous P.gr P.gr (-1) P.δ)
    {M N' : ℤ} (hMN : M ≤ N') (hMa : P.a ≤ M) (hNa : N' ≤ P.a + P.N) (h₁ : M + P.step ≤ N')
    (h₂ : N' ≤ M + P.step + P.m) (h₃ : N' ≤ M + P.m)
    (hv : ∀ k ∈ Set.Ico P.a M, P.v k = 0) (hh : ∀ k ∈ Set.Ico N' (P.a + P.N), P.h k = 0)
    (hinj : ∀ k ∈ P.far M N', ∀ u, P.dA k u = 0 →
      P.matchedMap M k u ∈ LinearMap.range P.dB → u ∈ LinearMap.range (P.dA k))
    (hsurj : ∀ k ∈ P.far M N', ∀ w, P.dB w = 0 →
      ∃ u, P.dA k u = 0 ∧ P.matchedMap M k u - w ∈ LinearMap.range P.dB)
    {n : ℕ} {c : ℤ} {ψ : ∀ k, (α k →₀ ZMod 2) →ₗ[ZMod 2] (aComplex C (s k)).Chain}
    {φ : (β →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain}
    {Kv Kh : ∀ k, (α k →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain}
    (W : IsWindowComparison (s := s) hC sh P n c M N' ψ φ Kv Kh)
    (PW : IsPlusComplex (windowEnd (coneU C s) (window C s P.step M N'))
      (windowEnd (coneDifferential C hC s P.step) (window C s P.step M N'))
      fun x : window C s P.step M N' => shiftGrading C s sh x) :
    HasRelativelyGradedEquiv (R := ZMod 2) (homologyPiece P.U P.δ P.gr)
      (deltaPiece PW.commute (fun x : window C s P.step M N' => shiftGrading C s sh x) n) := by
  classical
  set Wd := window C s P.step M N' with hWd
  set Φ := windowRestrict Wd ∘ₗ windowComparison P M N' ψ φ Kv Kh with hΦ
  have hsrc : ∀ k ∈ Set.Ico M N', k ∈ Set.Ico P.a (P.a + P.N) := fun k hk =>
    ⟨le_trans hMa hk.1, lt_of_lt_of_le hk.2 hNa⟩
  -- the values of the map
  have hA : ∀ k ∈ Set.Ico M N', ∀ u, Φ (P.inclA k u) = windowRestrict Wd
      (coneInclA C s k (ψ k u) + coneInclB C s k (Kv k u) +
        coneInclB C s (k + P.step) (Kh k u)) := by
    intro k hk u
    simp only [hΦ, windowComparison, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.sum_apply]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_Ico.2 hk) fun j hj hne => by
        rw [L.readA_inclA_of_ne (hsrc j (Finset.mem_Ico.1 hj)) (hsrc k hk) hne]
        simp,
      Finset.sum_eq_zero fun t _ => by rw [L.readB_inclA (hsrc k hk)]; simp,
      add_zero, L.readA_inclA (hsrc k hk)]
  have hAfar : ∀ k ∈ Set.Ico P.a (P.a + P.N), k ∉ Set.Ico M N' → ∀ u, Φ (P.inclA k u) = 0 := by
    intro k hk hk' u
    simp only [hΦ, windowComparison, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.sum_apply]
    rw [Finset.sum_eq_zero fun j hj => by
        rw [L.readA_inclA_of_ne (hsrc j (Finset.mem_Ico.1 hj)) hk fun e => hk' ?_]
        · simp
        · exact e ▸ Finset.mem_Ico.1 hj,
      Finset.sum_eq_zero fun t _ => by rw [L.readB_inclA hk]; simp, add_zero, map_zero]
  have hBwin : ∀ t b, N' - P.m ≤ t → t < M + P.step + P.m →
      Φ (P.inclB t b) = windowRestrict Wd (coneInclB C s t (φ b)) := by
    intro t b ht ht'
    simp only [hΦ, windowComparison, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.sum_apply]
    rw [Finset.sum_eq_zero fun j hj => by
        rw [L.readA_inclB (hsrc j (Finset.mem_Ico.1 hj))]; simp, zero_add]
    by_cases htw : t ∈ Finset.Ico (M + P.step) N'
    · rw [Finset.sum_eq_single_of_mem t htw fun j hj hne => ?_, L.readB_inclB, if_pos (by simp)]
      rw [L.readB_inclB, if_neg fun h => hne ?_]
      · simp
      · have := Finset.mem_Ico.1 hj
        have := Finset.mem_Ico.1 htw
        exact CyclicCone.eq_of_dvd (P := P) (b := M + P.step) (by omega) (by omega) (by omega)
          (by omega) h
    · rw [Finset.sum_eq_zero fun j hj => by
        rw [L.readB_inclB, if_neg fun h => htw ?_]
        · simp
        · have hj' := Finset.mem_Ico.1 hj
          have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
          rwa [show t = j by omega],
        map_zero, windowRestrict_inclB fun h => htw (Finset.mem_Ico.2 h)]
  have hBfar : ∀ t b, N' ≤ t → t < M + P.step + P.m → Φ (P.inclB t b) = 0 := fun t b h h' => by
    rw [hBwin t b (by have := L.pos; omega) h',
      windowRestrict_inclB fun h'' => by omega]
  have hsum : ∀ z, z = ∑ k ∈ Finset.Ico P.a (P.a + P.N), P.inclA k (P.readA k z) +
      ∑ t ∈ Finset.Ico (M + P.step) (M + P.step + P.m), P.inclB t (P.readB t z) := fun z =>
    (L.sum_read (M + P.step) z).symm
  have hext : ∀ F G' : (X →₀ ZMod 2) →ₗ[ZMod 2] (Wd →₀ ZMod 2),
      (∀ k ∈ Set.Ico P.a (P.a + P.N), ∀ u, F (P.inclA k u) = G' (P.inclA k u)) →
      (∀ t ∈ Set.Ico (M + P.step) (M + P.step + P.m), ∀ u,
        F (P.inclB t u) = G' (P.inclB t u)) → ∀ z, F z = G' z := by
    intro F G' h1 h2 z
    rw [hsum z]
    simp only [map_add, map_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k hk => h1 k (Finset.mem_Ico.1 hk) _
    · exact Finset.sum_congr rfl fun t ht => h2 t (Finset.mem_Ico.1 ht) _
  -- the maps of the window on the two kinds of chains
  have hclosed : IsClosedUnder (coneU C s) Wdᶜ :=
    isClosedUnder_coneU (fun _ _ _ h => h) fun _ _ _ h => h
  have hinclA : ∀ k ∈ Set.Ico M N', ∀ v, ∀ b ∉ Wd, coneInclA C s k v b = 0 := fun k hk v b hb =>
    mapDomain_of_notMem_range (f := fun p => (Sum.inl ⟨k, p⟩ : ConeBasis C s)) v b
      (by rintro ⟨p, rfl⟩; exact hb hk)
  have hdB : ∀ t v, windowEnd (coneDifferential C hC s P.step) Wd
      (windowRestrict Wd (coneInclB C s t v)) =
        windowRestrict Wd (coneInclB C s t ((bComplex C).differential v)) := by
    intro t v
    by_cases ht : M + P.step ≤ t ∧ t < N'
    · rw [windowEnd_restrict, KnotFloer.SurgeryFormula.coneDifferential_inclB]
      exact fun b hb => mapDomain_of_notMem_range (f := fun q => (Sum.inr (t, q) : ConeBasis C s))
        v b (by rintro ⟨q, rfl⟩; exact hb ht)
    · rw [windowRestrict_inclB ht, windowRestrict_inclB ht, map_zero]
  have hfd : ∀ z, Φ (P.δ z) = windowEnd (coneDifferential C hC s P.step) Wd (Φ z) := by
    refine hext (Φ ∘ₗ P.δ) (windowEnd (coneDifferential C hC s P.step) Wd ∘ₗ Φ)
      (fun k hk u => ?_) (fun t ht u => ?_) <;> simp only [LinearMap.comp_apply]
    · by_cases hkw : k ∈ Set.Ico M N'
      · obtain ⟨hk1, hk2⟩ := hkw
        have hm := L.pos
        rw [L.δ_inclA k hk, map_add, map_add, hA k ⟨hk1, hk2⟩, hA k ⟨hk1, hk2⟩,
          hBwin k _ (by omega) (by omega), hBwin (k + P.step) _ (by omega) (by omega),
          W.ψ_comm k ⟨hk1, hk2⟩]
        simp only [map_add, hdB]
        rw [windowEnd_restrict _ (hinclA k ⟨hk1, hk2⟩ _),
          KnotFloer.SurgeryFormula.coneDifferential_inclA]
        have e1 := congrArg (fun v => windowRestrict Wd (coneInclB C s k v))
          (W.v_homotopic k ⟨hk1, hk2⟩ u)
        have e2 := congrArg (fun v => windowRestrict Wd (coneInclB C s (k + P.step) v))
          (W.h_homotopic k ⟨hk1, hk2⟩ u)
        simp only [map_add] at e1 e2 ⊢
        linear_combination (norm := module) e1 + e2 -
          ZModModule.add_self (windowRestrict Wd
            (coneInclB C s k ((verticalMap C (s k)).1 (ψ k u)))) -
          ZModModule.add_self (windowRestrict Wd
            (coneInclB C s (k + P.step) ((horizontalMap C (s k) hC).1 (ψ k u)))) +
          ZModModule.add_self (windowRestrict Wd (coneInclB C s k (Kv k (P.dA k u)))) +
          ZModModule.add_self (windowRestrict Wd (coneInclB C s (k + P.step) (Kh k (P.dA k u))))
      · have hkf : k ∈ P.far M N' := by
          simp only [CyclicCone.far, Finset.mem_filter, Finset.mem_Ico]
          simp only [Set.mem_Ico, not_and, not_lt] at hkw hk
          omega
        rw [L.δ_far hMN hv hh hkf, map_add, hAfar k hk hkw, hAfar k hk hkw, map_zero, zero_add]
        have := L.N_eq
        obtain ⟨hk1, hk2⟩ := hk
        obtain ⟨-, hk3⟩ := CyclicCone.mem_of_mem_far hkf
        refine hBfar _ _ ?_ ?_ <;> rw [CyclicCone.mateB] <;> split_ifs <;> omega
    · have hm := L.pos
      have ht1 := ht.1
      rw [L.δ_inclB, hBwin t _ (by omega) ht.2, hBwin t _ (by omega) ht.2, hdB, W.φ_comm]
  have hfU : ∀ z, Φ (P.U z) = windowEnd (coneU C s) Wd (Φ z) := by
    refine hext (Φ ∘ₗ P.U) (windowEnd (coneU C s) Wd ∘ₗ Φ)
      (fun k hk u => ?_) (fun t ht u => ?_) <;> simp only [LinearMap.comp_apply]
    · rw [L.U_inclA k hk]
      by_cases hkw : k ∈ Set.Ico M N'
      · rw [hA k hkw, hA k hkw, ← windowRestrict_comm hclosed]
        simp only [map_add, coneU_inclA, coneU_inclB, W.ψ_U k hkw, W.Kv_U k hkw, W.Kh_U k hkw]
      · rw [hAfar k hk hkw, hAfar k hk hkw, map_zero]
    · have hm := L.pos
      have ht1 := ht.1
      rw [L.U_inclB, hBwin t _ (by omega) ht.2, hBwin t _ (by omega) ht.2,
        ← windowRestrict_comm hclosed, coneU_inclB, W.φ_U]
  have hpow : ∀ (j : ℕ) y, ((windowEnd (coneU C s) Wd) ^ j) (windowRestrict Wd y) =
      windowRestrict Wd ((coneU C s ^ j) y) := by
    intro j
    induction j with
    | zero => exact fun y => rfl
    | succ j ih =>
      intro y
      rw [pow_succ, Module.End.mul_apply, ← windowRestrict_comm hclosed, ih, pow_succ,
        Module.End.mul_apply]
  have hpowA : ∀ (j : ℕ) k v, (coneU C s ^ j) (coneInclA C s k v) =
      coneInclA C s k (((aComplex C (s k)).U ^ j) v) := by
    intro j
    induction j with
    | zero => exact fun k v => rfl
    | succ j ih =>
      intro k v
      rw [pow_succ, Module.End.mul_apply, coneU_inclA, ih, pow_succ, Module.End.mul_apply]
  have hpowB : ∀ (j : ℕ) t v, (coneU C s ^ j) (coneInclB C s t v) =
      coneInclB C s t (((bComplex C).U ^ j) v) := by
    intro j
    induction j with
    | zero => exact fun t v => rfl
    | succ j ih =>
      intro t v
      rw [pow_succ, Module.End.mul_apply, coneU_inclB, ih, pow_succ, Module.End.mul_apply]
  -- the variable of a source is nilpotent, so the homotopies land in the kernel
  have hker : ∀ k ∈ Set.Ico M N', ∀ (j : ℕ) u,
      ψ k ((P.UA k ^ j) u) = ((aComplex C (s k)).U ^ j) (ψ k u) ∧
      Kv k ((P.UA k ^ j) u) = ((bComplex C).U ^ j) (Kv k u) ∧
      Kh k ((P.UA k ^ j) u) = ((bComplex C).U ^ j) (Kh k u) := by
    intro k hk j
    induction j with
    | zero => exact fun u => ⟨rfl, rfl, rfl⟩
    | succ j ih =>
      intro u
      obtain ⟨a1, a2, a3⟩ := ih (P.UA k u)
      refine ⟨?_, ?_, ?_⟩
      · rw [pow_succ, Module.End.mul_apply, a1, W.ψ_U k hk, pow_succ, Module.End.mul_apply]
      · rw [pow_succ, Module.End.mul_apply, a2, W.Kv_U k hk, pow_succ, Module.End.mul_apply]
      · rw [pow_succ, Module.End.mul_apply, a3, W.Kh_U k hk, pow_succ, Module.End.mul_apply]
  have hnil : ∀ k ∈ Set.Ico M N', ∀ u, (P.UA k ^ n) u = 0 := fun k hk u =>
    W.ψ_inj k hk (by rw [(hker k hk n u).1, map_zero, (W.ψ_range k hk _).2 ⟨u, rfl⟩])
  have hKv : ∀ k ∈ Set.Ico M N', ∀ u,
      ((bComplex C).U ^ n) (Kv k u) = 0 ∧ ((bComplex C).U ^ n) (Kh k u) = 0 := fun k hk u =>
    ⟨by rw [← (hker k hk n u).2.1, hnil k hk, map_zero],
      by rw [← (hker k hk n u).2.2, hnil k hk, map_zero]⟩
  have hmem : ∀ z, ((windowEnd (coneU C s) Wd) ^ n) (Φ z) = 0 := by
    intro z
    change (windowEnd (coneU C s) Wd ^ n) (windowRestrict Wd (windowComparison P M N' ψ φ Kv Kh z))
      = 0
    rw [hpow]
    simp only [windowComparison, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      map_add, map_sum, hpowA, hpowB]
    rw [Finset.sum_eq_zero fun k hk => ?_, Finset.sum_eq_zero fun t _ => ?_, add_zero]
    · rw [(W.φ_range _).2 ⟨_, rfl⟩, map_zero, map_zero]
    · have hk' := Finset.mem_Ico.1 hk
      rw [(W.ψ_range k hk' _).2 ⟨_, rfl⟩, (hKv k hk' _).1, (hKv k hk' _).2]
      simp
  have honto : ∀ w, ((windowEnd (coneU C s) Wd) ^ n) w = 0 → ∃ z, Φ z = w := by
    intro w hw
    have hy : ∀ b ∉ Wd, windowExtend Wd w b = 0 := fun b hb =>
      windowExtend_apply_of_notMem w hb
    have hy0 : (coneU C s ^ n) (windowExtend Wd w) = 0 := by
      refine Finsupp.ext fun b => ?_
      by_cases hb : b ∈ Wd
      · have := DFunLike.congr_fun (hpow n (windowExtend Wd w)) ⟨b, hb⟩
        rw [windowRestrict_extend, hw] at this
        exact this.symm
      · have hclosed' : IsClosedUnder (coneU C s) Wd :=
          isClosedUnder_coneU (fun _ _ _ h => h) fun _ _ _ h => h
        have key : ∀ (j : ℕ) v, (∀ b ∉ Wd, v b = 0) → ∀ b ∉ Wd, (coneU C s ^ j) v b = 0 := by
          intro j
          induction j with
          | zero => exact fun v hv => hv
          | succ j ih =>
            intro v hv
            rw [pow_succ, Module.End.mul_apply]
            exact ih _ fun b hb => hclosed'.apply_eq_zero hv hb
        exact key n _ hy b hb
    have hrA : ∀ (j : ℕ) k y, coneReadA C s k ((coneU C s ^ j) y) =
        ((aComplex C (s k)).U ^ j) (coneReadA C s k y) := by
      intro j
      induction j with
      | zero => exact fun k y => rfl
      | succ j ih =>
        intro k y
        rw [pow_succ, Module.End.mul_apply, ih, coneReadA_coneU, pow_succ, Module.End.mul_apply]
    have hrB : ∀ (j : ℕ) k y, coneReadB C s k ((coneU C s ^ j) y) =
        ((bComplex C).U ^ j) (coneReadB C s k y) := by
      intro j
      induction j with
      | zero => exact fun k y => rfl
      | succ j ih =>
        intro k y
        rw [pow_succ, Module.End.mul_apply, ih, coneReadB_coneU, pow_succ, Module.End.mul_apply]
    have hBimage : ∀ t b, ((bComplex C).U ^ n) b = 0 →
        windowRestrict Wd (coneInclB C s t b) ∈ LinearMap.range Φ := by
      intro t b hb
      by_cases ht : M + P.step ≤ t ∧ t < N'
      · obtain ⟨u, rfl⟩ := (W.φ_range b).1 hb
        exact ⟨P.inclB t u, hBwin t u (by have := L.pos; omega) (by omega)⟩
      · rw [windowRestrict_inclB ht]
        exact zero_mem _
    suffices h : windowRestrict Wd (windowExtend Wd w) ∈ LinearMap.range Φ by
      rwa [windowRestrict_extend] at h
    rw [← sum_coneRead hy, map_add, map_sum, map_sum]
    refine add_mem (Submodule.sum_mem _ fun k hk => ?_) (Submodule.sum_mem _ fun t ht => ?_)
    · have hk' := Finset.mem_Ico.1 hk
      obtain ⟨u, hu⟩ := (W.ψ_range k hk' _).1 (by rw [← hrA, hy0, map_zero])
      have h0 : Φ (P.inclA k u) ∈ LinearMap.range Φ := LinearMap.mem_range_self _ _
      rw [hA k hk', map_add, map_add] at h0
      rw [← hu]
      exact (Submodule.add_mem_iff_left _ (hBimage k _ (hKv k hk' u).1)).1
        ((Submodule.add_mem_iff_left _ (hBimage (k + P.step) _ (hKv k hk' u).2)).1 h0)
    · exact hBimage t _ (by rw [← hrB, hy0, map_zero])
  have hf : IsHomogeneous P.gr (fun x : Wd => shiftGrading C s sh x) c Φ := by
    intro x q hq
    rcases L.exhaust x with ⟨k, hk, p, rfl⟩ | ⟨t₀, p, rfl⟩
    · rw [show single (P.placeA k p) (1 : ZMod 2) = P.inclA k (single p 1) by simp] at hq
      by_cases hkw : k ∈ Set.Ico M N'
      · rw [hA k hkw, mem_support_iff] at hq
        change (coneInclA C s k (ψ k (single p 1)) + coneInclB C s k (Kv k (single p 1)) +
          coneInclB C s (k + P.step) (Kh k (single p 1)) : ConeBasis C s →₀ ZMod 2) q.1 ≠ 0 at hq
        rcases Finset.mem_union.1 (support_add (mem_support_iff.2 hq)) with h | h
        · rcases Finset.mem_union.1 (support_add h) with h' | h'
          · obtain ⟨r, hr, hrq⟩ := Finset.mem_image.1 (mapDomain_support h')
            change shiftGrading C s sh q.1 = _
            rw [← hrq]
            exact W.ψ_degree k hkw p r hr
          · obtain ⟨r, hr, hrq⟩ := Finset.mem_image.1 (mapDomain_support h')
            change shiftGrading C s sh q.1 = _
            rw [← hrq]
            exact W.Kv_degree k hkw p r hr
        · obtain ⟨r, hr, hrq⟩ := Finset.mem_image.1 (mapDomain_support h)
          change shiftGrading C s sh q.1 = _
          rw [← hrq]
          exact W.Kh_degree k hkw p r hr
      · rw [hAfar k hk hkw, support_zero] at hq
        exact absurd hq (Finset.notMem_empty _)
    · have hm := L.pos
      have h0 := Int.emod_nonneg (t₀ - (M + P.step)) hm.ne'
      have h1 := Int.emod_lt_of_pos (t₀ - (M + P.step)) hm
      set t := M + P.step + (t₀ - (M + P.step)) % P.m
      have hdvd : P.m ∣ t₀ - t := ⟨(t₀ - (M + P.step)) / P.m, by
        have := Int.emod_add_mul_ediv (t₀ - (M + P.step)) P.m
        omega⟩
      rw [L.placeB_congr hdvd] at hq ⊢
      rw [show single (P.placeB t p) (1 : ZMod 2) = P.inclB t (single p 1) by simp,
        hBwin t _ (by omega) (by omega)] at hq
      by_cases ht : M + P.step ≤ t ∧ t < N'
      · rw [mem_support_iff] at hq
        change (coneInclB C s t (φ (single p 1)) : ConeBasis C s →₀ ZMod 2) q.1 ≠ 0 at hq
        obtain ⟨r, hr, hrq⟩ := Finset.mem_image.1 (mapDomain_support (mem_support_iff.2 hq))
        change shiftGrading C s sh q.1 = _
        rw [← hrq]
        exact W.φ_degree t ht p r hr
      · rw [windowRestrict_inclB ht, support_zero] at hq
        exact absurd hq (Finset.notMem_empty _)
  refine hasRelativelyGradedEquiv_deltaPiece_of_surjective PW n hc hhom hsq (c := c) Φ hmem honto
    hfd hfU hf fun z hz hdz => ?_
  -- what the map kills lies in the far part
  have hzero : ∀ b ∈ Wd, windowComparison P M N' ψ φ Kv Kh z b = 0 := fun b hb =>
    DFunLike.congr_fun hz ⟨b, hb⟩
  have hzA : ∀ k ∈ Set.Ico M N', P.readA k z = 0 := by
    intro k hk
    refine W.ψ_inj k hk ((?_ : ψ k (P.readA k z) =
      coneReadA C s k (windowComparison P M N' ψ φ Kv Kh z)).trans ?_)
    · simp only [windowComparison, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
        map_add, map_sum, coneReadA_inclB, add_zero, Finset.sum_const_zero]
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_Ico.2 hk) fun j _ hne =>
        coneReadA_inclA_of_ne hne _]
      exact (coneReadA_inclA_self k _).symm
    · rw [map_zero]
      exact Finsupp.ext fun p => hzero (Sum.inl ⟨k, p⟩) hk
  have hzB : ∀ t ∈ Set.Ico (M + P.step) N', P.readB t z = 0 := by
    intro t ht
    refine W.φ_inj ((?_ : φ (P.readB t z) =
      coneReadB C s t (windowComparison P M N' ψ φ Kv Kh z)).trans ?_)
    · simp only [windowComparison, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
        map_add, map_sum]
      rw [Finset.sum_eq_zero (s := Finset.Ico M N') fun k hk => by
          rw [hzA k (Finset.mem_Ico.1 hk)]; simp, zero_add,
        Finset.sum_eq_single_of_mem t (Finset.mem_Ico.2 ht) fun j _ hne => by
          rw [coneReadB_inclB, if_neg hne], coneReadB_inclB, if_pos rfl]
    · rw [map_zero]
      exact Finsupp.ext fun q => hzero (Sum.inr (t, q)) ht
  have hcomm : ∀ k ∈ P.far M N', ∀ u,
      P.matchedMap M k (P.dA k u) = P.dB (P.matchedMap M k u) := by
    intro k hk u
    have h := congrArg (P.readB (P.mateB M k)) (hsq (P.inclA k u))
    rw [L.δ_far hMN hv hh hk, map_add, L.δ_far hMN hv hh hk, L.δ_inclB, map_add, map_add,
      L.readB_inclA (CyclicCone.mem_of_mem_far hk).1, L.readB_inclB, if_pos (by simp),
      L.readB_inclB, if_pos (by simp), zero_add, map_zero, ← ZModModule.sub_eq_add,
      sub_eq_zero] at h
    exact h
  obtain ⟨t, ht, htA, htB⟩ :=
    L.exists_far_boundary hMN hMa hNa h₁ h₂ hv hh hcomm hinj hsurj hdz hzA hzB
  refine ⟨t, ?_, ht⟩
  simp only [hΦ, windowComparison, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply]
  rw [Finset.sum_eq_zero fun k hk => by rw [htA k (Finset.mem_Ico.1 hk)]; simp,
    Finset.sum_eq_zero fun j hj => by rw [htB j (Finset.mem_Ico.1 hj)]; simp, add_zero, map_zero]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula
