import Canon.Lemmas.SharedLemmasB.Proofs.QuantumGroupData
import Canon.Lemmas.Links.Proofs.QuantumGroup.CartanDatum
import Canon.Lemmas.RootSystem.Walls.Alcove
import Canon.Published.RootSystem.UpperWall

/-!
# The upper wall of the fundamental alcove

The upper wall of the fundamental alcove at a natural number `ℓ` is orthogonal to the root
`Published.RootSystem.upperWallRoot` and lies at the level `Published.RootSystem.upperWallLevel`.
The library has the same root and level as `QuantumGroup.CartanDatum.alcoveRoot` and
`QuantumGroup.CartanDatum.alcoveLevel`, and the root once more, as a condition on a root of a
`Canon.CartanDatum`, as `Canon.CartanDatum.IsAlcoveWallRoot`.

## Main results

* `Published.Links.UpperWall.alcoveRoot_eq`, `Published.Links.UpperWall.alcoveLevel_eq`: the roots
  and the levels are equal for every Cartan datum.
* `Published.Links.UpperWall.isAlcoveWallRoot_iff`: for an indecomposable datum of finite type the
  condition holds for this root only.
* `Published.Links.UpperWall.exists_forall_not_isAlcoveWallRoot`: a decomposable datum for which
  the condition holds for no root.
-/

open Finsupp Published.RootSystem

namespace Published.Links.UpperWall

variable {I : Type*} [Fintype I] (C : QuantumGroup.CartanDatum I)

/-- The root `QuantumGroup.CartanDatum.alcoveRoot` to which the upper wall of the alcove at `ℓ` is
orthogonal is the root `Published.RootSystem.upperWallRoot`. -/
theorem alcoveRoot_eq (ℓ : ℕ) : C.alcoveRoot ℓ = upperWallRoot C ℓ := rfl

/-- The level `QuantumGroup.CartanDatum.alcoveLevel` of the upper wall of the alcove at `ℓ` is the
level `Published.RootSystem.upperWallLevel`. -/
theorem alcoveLevel_eq (ℓ : ℕ) : C.alcoveLevel ℓ = upperWallLevel C ℓ := rfl

variable {C}

open CartanDatum (cartanDatumEquiv)

/-- An indecomposable Cartan datum of finite type is simple in the sense of
`Canon.CartanDatum.IsSimple`. -/
theorem isSimple_cartanDatumEquiv (hC : C.IsFiniteType) (hI : C.IsIndecomposable) :
    (cartanDatumEquiv C).IsSimple := by
  refine ⟨C.isFiniteType_toOther hC, hI.1, fun s hs hne => ?_⟩
  by_contra! h
  have hu := hI.2 s.toFinite.toFinset (by simpa using hs) fun i hi j hj => by
    simpa using h i (by simpa using hi) j (by simpa using hj)
  exact hne (by simpa using congrArg (fun t : Finset I => (t : Set I)) hu)

/-- The lacing numbers of an indecomposable Cartan datum of finite type agree. -/
theorem lacingNumber_cartanDatumEquiv (hC : C.IsFiniteType) (hI : C.IsIndecomposable) :
    (cartanDatumEquiv C).lacingNumber = C.lacingNumber := by
  obtain ⟨-, C', -, hC', h, -⟩ := (CartanDatum.isSimple_cartanDatumEquiv_iff C).1
    (isSimple_cartanDatumEquiv hC hI)
  rw [QuantumGroup.CartanDatum.lacingNumber_eq_of_cartan_eq h, ← C'.lacingNumber_toOther hC',
    Canon.CartanDatum.lacingNumber, Canon.CartanDatum.lacingNumber]
  simp [h]

/-- The highest root of an indecomposable Cartan datum of finite type is the one root that is
highest in the sense of `Canon.CartanDatum.IsHighestRoot`. -/
theorem isHighestRoot_iff (hC : C.IsFiniteType) (hI : C.IsIndecomposable) (θ : I →₀ ℤ) :
    (cartanDatumEquiv C).IsHighestRoot θ ↔ ⇑θ = C.highestRoot := by
  have hg := hC.isGreatest_highestRoot hI
  have h : (cartanDatumEquiv C).IsHighestRoot (equivFunOnFinite.symm C.highestRoot) :=
    ⟨C.mem_positiveRoots_toOther.2 ⟨hg.1, C.highestRoot_nonneg⟩,
      fun γ hγ => hg.2 (C.mem_positiveRoots_toOther.1 hγ).1⟩
  exact Iff.trans ⟨fun hθ => hθ.unique h, fun e => e ▸ h⟩ (Equiv.eq_symm_apply equivFunOnFinite)

/-- The highest short root of an indecomposable Cartan datum of finite type is the one root that
is highest among the short roots in the sense of `Canon.CartanDatum.IsHighestShortRoot`. -/
theorem isHighestShortRoot_iff (hC : C.IsFiniteType) (hI : C.IsIndecomposable) (θ : I →₀ ℤ) :
    (cartanDatumEquiv C).IsHighestShortRoot θ ↔ ⇑θ = C.highestShortRoot := by
  classical
  have hg := hC.isGreatest_highestShortRoot hI
  have : Nonempty I := hI.1
  obtain ⟨i, hi⟩ := Finite.exists_min C.d
  have hmin : ∀ γ ∈ C.roots, C.rootNorm (Pi.single i 1) ≤ C.rootNorm γ := fun γ hγ => by
    obtain ⟨j, hj⟩ := C.exists_rootNorm_eq_of_mem_roots hγ
    rw [C.rootNorm_single, hj]
    exact_mod_cast Nat.mul_le_mul_left 2 (hi j)
  have h0 : 0 ≤ C.highestShortRoot :=
    (Pi.single_nonneg.2 zero_le_one).trans (hg.2 ⟨C.single_mem_roots i, hmin⟩)
  have h : (cartanDatumEquiv C).IsHighestShortRoot (equivFunOnFinite.symm C.highestShortRoot) := by
    refine ⟨⟨.inl (C.mem_positiveRoots_toOther.2 ⟨hg.1.1, h0⟩), fun γ hγ => ?_⟩, fun γ hγ => ?_⟩
    · exact (C.form_toOther_self _).trans_le ((hg.1.2 _ (C.mem_positiveRoots_toOther.1 hγ).1).trans
        (C.form_toOther_self _).ge)
    · obtain h | h := hγ.1
      · refine hg.2 ⟨(C.mem_positiveRoots_toOther.1 h).1, fun δ hδ => le_trans ?_ (hmin δ hδ)⟩
        have hs := hγ.2 _ ((cartanDatumEquiv C).single_one_mem_positiveRoots i)
        rw [← single_eq_pi_single]
        exact (C.form_toOther_self _).ge.trans (hs.trans (C.form_toOther_self _).le)
      · exact (neg_nonneg.1 h.2).trans h0
  exact Iff.trans ⟨fun hθ => hθ.unique h, fun e => e ▸ h⟩ (Equiv.eq_symm_apply equivFunOnFinite)

/-- The roots `Canon.CartanDatum.IsAlcoveWallRoot` and `Published.RootSystem.upperWallRoot` agree
for an indecomposable Cartan datum of finite type: exactly one root satisfies the former condition
at `ℓ`, and it is the latter. -/
theorem isAlcoveWallRoot_iff (hC : C.IsFiniteType) (hI : C.IsIndecomposable) (ℓ : ℕ)
    (θ : I →₀ ℤ) : (cartanDatumEquiv C).IsAlcoveWallRoot ℓ θ ↔ ⇑θ = upperWallRoot C ℓ := by
  rw [Canon.CartanDatum.IsAlcoveWallRoot, lacingNumber_cartanDatumEquiv hC hI, upperWallRoot]
  split_ifs
  · exact isHighestRoot_iff hC hI θ
  · exact isHighestShortRoot_iff hC hI θ

/-- For a decomposable datum the two may differ. In type `A₁ × A₁` with simple roots of different
lengths the value of `Published.RootSystem.upperWallRoot` at `1` is the short simple root, while no
root satisfies `Canon.CartanDatum.IsAlcoveWallRoot` at `1`. -/
theorem exists_forall_not_isAlcoveWallRoot :
    ∃ C : QuantumGroup.CartanDatum (Fin 2), upperWallRoot C 1 = ![1, 0] ∧
      ∀ θ, ¬ (cartanDatumEquiv C).IsAlcoveWallRoot 1 θ := by
  let C : QuantumGroup.CartanDatum (Fin 2) :=
    { cartan := !![2, 0; 0, 2]
      d := ![1, 2]
      cartan_diag := by decide
      cartan_nonpos := fun i j => by fin_cases i <;> fin_cases j <;> simp
      d_pos := by decide
      symm := by decide }
  have hL (β : Fin 2 → ℤ) : β ∈ C.roots ↔ β ∈ [![1, 0], ![0, 1], ![-1, 0], ![0, -1]] := by
    rw [C.mem_roots_iff_of_words [([], 0), ([], 1), ([0], 0), ([1], 1)] (by decide) (by decide)]
    exact iff_of_eq (congrArg (β ∈ ·) (by decide))
  refine ⟨C, ?_, fun θ h => ?_⟩
  · rw [upperWallRoot, QuantumGroup.CartanDatum.lacingNumber_of_not_isIndecomposable (by decide),
      if_neg (by decide)]
    exact QuantumGroup.CartanDatum.highestShortRoot_eq_of_forall_mem hL (by decide) (by decide)
      (by decide)
  · have hl : (cartanDatumEquiv C).lacingNumber = 1 := by
      refine IsGreatest.csSup_eq ⟨Set.mem_insert _ _, ?_⟩
      rintro n (rfl | ⟨i, j, hij, rfl⟩)
      · exact le_rfl
      · fin_cases i <;> fin_cases j <;> simp_all [C]
    rw [Canon.CartanDatum.IsAlcoveWallRoot, hl, if_pos (one_dvd 1)] at h
    have h0 := h.2 _ ((cartanDatumEquiv C).single_one_mem_positiveRoots 0) 0
    have h1 := h.2 _ ((cartanDatumEquiv C).single_one_mem_positiveRoots 1) 1
    rw [single_eq_same] at h0 h1
    have hθ := (hL θ).1 (C.mem_positiveRoots_toOther.1 h.1).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
    rcases hθ with e | e | e | e <;> simp [e] at h0 h1

end Published.Links.UpperWall
