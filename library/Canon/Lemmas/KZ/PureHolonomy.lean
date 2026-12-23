/-
The Knizhnik–Zamolodchikov holonomy of pure braids at any base configuration.
-/
import Canon.Lemmas.KZ.PathTransport
import Canon.Lemmas.ConfigurationSpace.PureLoops
import Canon.Lemmas.ConfigurationSpace.Asphericity
import Canon.Lemmas.Braid.Magnus.Multiplicative
import Canon.Lemmas.ChordDiagram.DrinfeldKohnoChords

/-!
# The holonomy of pure braids

At any configuration `x` of `n` distinct points of the plane the pure braid group is isomorphic to
the fundamental group of the configuration space, the product running the left loop first, in
such a way that the Knizhnik–Zamolodchikov holonomy with values in the completed algebra of
horizontal chord diagrams becomes a multiplicative universal Vassiliev invariant
(`KZ.exists_pureHolonomy`).
-/

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra GradedCompletion
open scoped unitInterval

noncomputable section

namespace KZ

variable {n : ℕ}

/-- The chords make the Knizhnik–Zamolodchikov form flat. -/
theorem isAlgFlat_chordFamily (n : ℕ) :
    FlatTransport.IsAlgFlat pairForm (fun p : Fin n × Fin n => chordFamily ℂ n p.1 p.2)
      (distinctTuples n) := by
  refine isAlgFlat_pairForm (fun i j => ?_) (fun i j k l hij hkl h1 h2 h3 h4 => ?_)
    fun i j k hij hik hjk => ?_
  · rcases eq_or_ne i j with rfl | h
    · rfl
    · rw [chordFamily_of_ne ℂ n h, chordFamily_of_ne ℂ n h.symm]
      exact HorizontalAlgebra.chord_comm ℂ i j h
  · rw [chordFamily_of_ne ℂ n hij, chordFamily_of_ne ℂ n hkl]
    exact HorizontalAlgebra.chord_mul_chord_of_disjoint i j k l hij hkl h1 h2 h3 h4
  · rw [chordFamily_of_ne ℂ n hij, chordFamily_of_ne ℂ n hik, chordFamily_of_ne ℂ n hjk]
    exact HorizontalAlgebra.chord_mul_add i j k hij hik hjk

/-- The chord of a pair of strands has degree one. -/
theorem chordFamily_mem (i j : Fin n) :
    chordFamily ℂ n i j ∈ HorizontalAlgebra.gradedPart ℂ n 1 := by
  rcases eq_or_ne i j with rfl | h
  · rw [chordFamily, dif_pos rfl]; exact zero_mem _
  · rw [chordFamily_of_ne ℂ n h]; exact HorizontalAlgebra.chord_mem_gradedPart_one i j h

/-- The holonomy of a class of loops, as a series of horizontal chord diagrams. -/
def loopHolonomy (x : TopCat.configurationSpace (Fin n) ℂ) :
    (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) x)ᵐᵒᵖ →*
      GradedCompletion (HorizontalAlgebra.gradedPart ℂ n) where
  toFun p := ⟨(transportHom (isAlgFlat_chordFamily n) x p.unop).unop, fun d => by
    obtain ⟨p⟩ := p
    induction p using Path.Homotopic.Quotient.ind with
    | mk γ => exact coeff_pathTransport_mem _ _ chordFamily_mem γ d⟩
  map_one' := Subtype.ext (congrArg MulOpposite.unop
    (map_one (transportHom (isAlgFlat_chordFamily n) x)))
  map_mul' p q := Subtype.ext (congrArg MulOpposite.unop
    (map_mul (transportHom (isAlgFlat_chordFamily n) x) q.unop p.unop))

/-- The constant term of the holonomy is one. -/
theorem component_zero_loopHolonomy {x : TopCat.configurationSpace (Fin n) ℂ}
    (p : (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) x)ᵐᵒᵖ) :
    component (HorizontalAlgebra.gradedPart ℂ n) 0 (loopHolonomy x p) = 1 := by
  obtain ⟨p⟩ := p
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ => exact coeff_zero_pathTransport (chordFamily ℂ n) γ

/-- The term of degree one of the holonomy of a product of paths is the sum. -/
theorem coeff_one_pathTransport_trans {x y z : TopCat.configurationSpace (Fin n) ℂ}
    (γ : Path x y) (δ : Path y z) :
    PowerSeries.coeff 1 (pathTransport (chordFamily ℂ n) (γ.trans δ)) =
      PowerSeries.coeff 1 (pathTransport (chordFamily ℂ n) γ) +
        PowerSeries.coeff 1 (pathTransport (chordFamily ℂ n) δ) := by
  rw [pathTransport_trans (isAlgFlat_chordFamily n), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_one,
    coeff_zero_pathTransport, coeff_zero_pathTransport, one_mul, mul_one, add_comm]

/-- Moving a loop along a path does not change the term of degree one of its holonomy. -/
theorem component_one_loopHolonomy_conj {x y : TopCat.configurationSpace (Fin n) ℂ} (δ : Path x y)
    (p : FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) x) :
    component (HorizontalAlgebra.gradedPart ℂ n) 1
        (loopHolonomy y (MulOpposite.op
          (FundamentalGroup.fundamentalGroupMulEquivOfPath δ p))) =
      component (HorizontalAlgebra.gradedPart ℂ n) 1 (loopHolonomy x (MulOpposite.op p)) := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
    change PowerSeries.coeff 1 (pathTransport (chordFamily ℂ n) (δ.symm.trans (γ.trans δ))) =
      PowerSeries.coeff 1 (pathTransport (chordFamily ℂ n) γ)
    have h := coeff_one_pathTransport_trans δ.symm δ
    rw [pathTransport_congr (isAlgFlat_chordFamily n)
      (⟨(Path.Homotopy.reflSymmTrans δ).symm⟩ : (δ.symm.trans δ).Homotopic (Path.refl y)),
      pathTransport_refl (isAlgFlat_chordFamily n), PowerSeries.coeff_one,
      if_neg one_ne_zero] at h
    rw [coeff_one_pathTransport_trans, coeff_one_pathTransport_trans, add_left_comm, ← h,
      add_zero]

/-- Winding once about each other: the term of degree one of such a loop is the chord. -/
theorem coeff_one_pathTransport_of_winding {x : TopCat.configurationSpace (Fin n) ℂ}
    (γ : Path x x) {s t : Fin n} (hst : s ≠ t)
    (h : ∀ k l : Fin n, k ≠ l → ∃ L : C(I, ℂ),
      (∀ u, Complex.exp (L u) = (γ u).1 k - (γ u).1 l) ∧ L 1 - L 0 =
        if (k = s ∧ l = t) ∨ (k = t ∧ l = s) then 2 * Real.pi * Complex.I else 0) :
    PowerSeries.coeff 1 (pathTransport (chordFamily ℂ n) γ) =
      HorizontalAlgebra.chord ℂ s t hst := by
  rw [coeff_one_pathTransport (isAlgFlat_chordFamily n) γ
    (fun p => if (p.1 = s ∧ p.2 = t) ∨ (p.1 = t ∧ p.2 = s) then 2 * Real.pi * Complex.I else 0)
    (fun a => if_neg (by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hst rfl))
    (fun p hp => h p.1 p.2 hp)]
  rw [← Finset.sum_subset (Finset.subset_univ {(s, t), (t, s)}) fun p _ hp => by
    rw [if_neg (fun h' => hp (by
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [Prod.ext_iff, h1, h2])), mul_zero, zero_smul]]
  rw [Finset.sum_pair (by simp [Prod.ext_iff, hst]), if_pos (Or.inl ⟨rfl, rfl⟩),
    if_pos (Or.inr ⟨rfl, rfl⟩), chordFamily_of_ne ℂ n hst.symm, chordFamily_of_ne ℂ n hst,
    ← HorizontalAlgebra.chord_comm ℂ s t hst, ← add_smul]
  have e : (4 * Real.pi * Complex.I : ℂ)⁻¹ * (2 * Real.pi * Complex.I) +
      (4 * Real.pi * Complex.I : ℂ)⁻¹ * (2 * Real.pi * Complex.I) = 1 := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [e, one_smul]

/-- **The holonomy of pure braids.** At every base configuration the pure braid group is the
fundamental group, the product running the left loop first, so that the holonomy is a
multiplicative universal Vassiliev invariant. -/
theorem exists_pureHolonomy (x : TopCat.configurationSpace (Fin n) ℂ) :
    ∃ ψ : ↥(Braid.PureBraidGroup n) ≃*
        (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) x)ᵐᵒᵖ,
      Braid.IsUniversalVassiliev ((loopHolonomy x).comp ψ.toMonoidHom) := by
  obtain ⟨ψ, hψ, hwind⟩ := ConfigurationSpace.exists_pure_hom_bijective_winding n
  have : PathConnectedSpace (TopCat.configurationSpace (Fin n) ℂ) :=
    ConfigurationSpace.pathConnectedSpace n
  let δ := PathConnectedSpace.somePath (ConfigurationSpace.natTuple n) x
  let e := (MulEquiv.ofBijective ψ hψ).trans
    (MulEquiv.op (FundamentalGroup.fundamentalGroupMulEquivOfPath δ))
  refine ⟨e, Braid.isUniversalVassiliev_monoidHom _ (fun g => component_zero_loopHolonomy _)
    fun s t hst _ => ?_⟩
  have hconj := component_one_loopHolonomy_conj δ (ψ (Braid.pureA s t)).unop
  refine hconj.trans ?_
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (ψ (Braid.pureA s t)).unop
  have hcls : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
      (ψ (Braid.pureA s t)).unop := hγ
  rw [← hcls]
  exact coeff_one_pathTransport_of_winding γ hst (hwind s t hst γ hcls)

end KZ

end
