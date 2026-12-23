/-
The value on closed braids from the limit in a thin ring.
-/
import Canon.Lemmas.Jacobi.ChordSubstitution.Assembly
import Canon.Lemmas.Jacobi.ChordSubstitution.Core.RingLimit
import Canon.Lemmas.Jacobi.ChordSubstitution.FullTwist
import Canon.Lemmas.Kontsevich.ClosedBraid.BraidSeries
import Canon.Lemmas.StrandChord.ClosureTwist

/-!
# The value on closed braids from the limit in a thin ring

On knots in thin rings the series of configuration space integrals tends to the closure of the
image of the braid under the pair of the elements on three and two strands, up to a twist, times
the value of the ring on all strands.  The twist drops out of the closure, and the first term of
the closure is half the writhe plus half the framing of the ring on each strand times the chord.  So
the corrected series times `exp ((e + n m) α / 2)` is the closure of the image of the braid, less
`m` full twists, under a substituted associator times the value of the ring.

## Main results

* `Jacobi.component_one_braidClosure_braidRep`
* `Jacobi.exists_ring_value_of_tendsto`
-/

open scoped Manifold Topology
open Filter

noncomputable section

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜]

/-- The term of degree one of a product with a series that begins with `1` and has no term of
degree one. -/
theorem component_one_mul_of_component_one_eq_zero {x y : GradedCompletion 𝒜}
    (h0 : component 𝒜 0 y = 1) (h1 : component 𝒜 1 y = 0) :
    component 𝒜 1 (x * y) = component 𝒜 1 x := by
  rw [component_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  simp [h0, h1]

end GradedCompletion

namespace StrandChord

open CompletedChordAlgebra

/-- The closure along `τ` does not see a twist `x ↦ P⁻¹ * x * τ P` before a central element. -/
theorem closurePerm_component_twist_mul {R : Type*} [CommRing R] [Algebra ℚ R] {ι : Type*}
    [DecidableEq ι] [Fintype ι] (τ : Equiv.Perm ι) (x₀ : ι) (P : (CompletedChordAlgebra R ι)ˣ)
    (x : CompletedChordAlgebra R ι) {c : CompletedChordAlgebra R ι} (hc : ∀ y, Commute c y)
    (d : ℕ) :
    ChordAlgebra.closurePerm R τ x₀ (GradedCompletion.component (ChordAlgebra.degreePart R ι) d
        ((P⁻¹).val * x * permute R τ P.val * c)) =
      ChordAlgebra.closurePerm R τ x₀
        (GradedCompletion.component (ChordAlgebra.degreePart R ι) d (x * c)) := by
  have e : (P⁻¹).val * x * permute R τ P.val * c =
      (P⁻¹).val * (x * c) * permute R τ P.val := by
    simp only [mul_assoc, (hc _).eq]
  rw [e, closurePerm_component_mul_permute, ← mul_assoc, Units.mul_inv, one_mul]

end StrandChord

namespace Jacobi

open StrandChord CompletedChordAlgebra TangleSpace GradedCompletion Braid

/-- The first term of the exponential of a multiple of the closed chord. -/
theorem component_one_exp_smul_theta (c : ℂ) :
    component _ 1
        (exp (c • closedOfStrand ℂ (ofDiagram ℂ (StrandChord.Diagram.chord (0 : Fin 1) 0)))) =
      c • Diagram.singleChord.closedClass ℂ := by
  have hθ : ofChordSpace ℂ (ChordDiagram.Space.of ℂ (ChordDiagram.OnCircles.mk ![[0, 0]]
      (by decide))) = Diagram.singleChord.closedClass ℂ := by
    rw [ofChordSpace_theta, Diagram.closedClass,
      dif_pos (show Diagram.singleChord.IsLegLinked from fun v => v.elim0)]
  rw [← ofHomogeneous_theta_eq_closedOfStrand, GradedCompletion.component_exp]
  simp [Finset.sum_range_succ, hθ]
  exact congrArg _ (component_ofHomogeneous_self _ _)

/-- The first term of the closure of the image of a braid is half the writhe times the chord. -/
theorem component_one_braidClosure_braidRep {Ψ : CompletedChordAlgebra ℂ (Fin 3)}
    (hΨ : IsAssociator ℂ Ψ) {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin 1 → Fin n}
    {C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hC : IsClosedBraidFrom w f C) :
    component _ 1 (braidClosure ℂ (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))) (f 0)
        ((braidRep hΨ n (BraidGroup.mk n (FreeGroup.mk w))).left).val) =
      ((ReshetikhinTuraev.linkingMatrix w (ReshetikhinTuraev.Component.mk w (f 0))
          (ReshetikhinTuraev.Component.mk w (f 0)) : ℂ) / 2) •
        Diagram.singleChord.closedClass ℂ := by
  obtain ⟨φ, hφ⟩ := Associator.exists_isDrinfeldAssociator_one
  have hA := isAssociator_evalChords hφ
  have hA1 := component_one_evalChords ℂ 1 hφ.component_one
  obtain ⟨K, hCK, hK⟩ := C.exists_isotopic_isMorse
  have hkey := Kontsevich.finalFramedIntegral_mul_expTheta_apply hA
    (isComulSquare_evalChords ℂ 1 hφ.groupLike) hA1 hC hK hCK.symm (f 0) 1
  have hνd := component_one_mul_of_component_one_eq_zero
    (x := ((braidRep hA n (BraidGroup.mk n (FreeGroup.mk w))).left).val)
    (y := pull ℂ (fun _ : Fin n => some (0 : Fin 1)) (Ring.inverse (zigzag ℂ _)))
    (by rw [component_pull, component_zero_inverse_zigzag hA, map_one])
    (by rw [component_pull, component_one_inverse_zigzag hA hA1, map_zero])
  rw [hνd] at hkey
  have hcongr := BraidRep.closurePerm_component_braidRep_mul_congr hΨ hA
    (c := (1 : CompletedChordAlgebra ℂ (Fin n))) (fun x => Commute.one_left x)
    (BraidGroup.mk n (FreeGroup.mk w)) (f 0) 1
  rw [mul_one, mul_one] at hcongr
  rw [component_braidClosure, ← hcongr, ← hkey, ← component_ofCompletedChordSpace,
    ofCompletedChordSpace_mul, ofCompletedChordSpace_expTheta, mul_comm,
    component_one_mul_of_component_one_eq_zero]
  · rw [ofHomogeneous_theta_eq_closedOfStrand, component_one_exp_smul_theta]
  · rw [component_ofCompletedChordSpace, Kontsevich.finalFramedIntegral_apply_zero,
      ofChordSpace_one]
  · rw [component_ofCompletedChordSpace,
      Kontsevich.finalFramedIntegral_apply_one]
    simp

variable {a : CompletedChordAlgebra ℂ (Fin 2)} {Φc : (CompletedChordAlgebra ℂ (Fin 3))ˣ}
  {r : (CompletedChordAlgebra ℂ (Fin 2))ˣ} {u : CompletedChordAlgebra ℂ (Fin 1)} {m : ℤ}

/-- **The value on closed braids from the limit.**  Let the ring be a knot with Gauss integral and
parallel framing `m`, so that the closed braid of `w` is realised in it by `w` less `m` full twists.
If for every closed braid the series of configuration space integrals tends, along isotopic knots,
to the closure of a twist of the image of that braid under the pair `(Φc, exp (a/2))` times `u`,
then for every associator with image `Φc` the corrected series times `exp ((e + n m) α / 2)` is the
closure of the image of the braid under the substituted associator times `u`. -/
theorem exists_ring_value_of_tendsto
    (h1 : component (ChordAlgebra.degreePart ℂ (Fin 2)) 1 a =
      ChordAlgebra.of ℂ (Fin 2) (StrandChord.Diagram.chord 0 1))
    (hP : IsBraidingPair ℂ Φc r) (hr : r.val = exp (algebraMap ℚ ℂ 2⁻¹ • a))
    (hu : component (ChordAlgebra.degreePart ℂ (Fin 1)) 0 u = 1)
    (hu1 : component (ChordAlgebra.degreePart ℂ (Fin 1)) 1 u =
      ((m : ℂ) / 2) • ChordAlgebra.of ℂ (Fin 1) (StrandChord.Diagram.chord 0 0))
    (hlimit : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (f : Fin 1 → Fin n)
      (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      IsClosedBraidFrom w f C →
      ∃ (L : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (P : (CompletedChordAlgebra ℂ (Fin n))ˣ),
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), C.IsotopicB (L ε)) ∧
        ∀ (d : ℕ) (ℓ : Module.Dual ℂ (ClosedSpace ℂ)),
          Tendsto (fun ε => ℓ (component _ d (knotConfigurationSeries ℂ (L ε)))) (𝓝[>] (0 : ℝ))
            (𝓝 (ℓ (component _ d
              (braidClosure ℂ (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))) (f 0)
                ((P⁻¹).val * ((braidRepOfPair hP n (BraidGroup.mk n (FreeGroup.mk w) *
                    dualGarside n ^ ((n : ℤ) * -m))).left).val *
                  permute ℂ (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))) P.val *
                  pull ℂ (fun _ => some 0) u))))))
    (h : IsChordValue a) (Ψ : CompletedChordAlgebra ℂ (Fin 3)) (hΨ : IsAssociator ℂ Ψ)
    (hΨc : subst h Ψ = Φc.val) (n : ℕ) (w : List (Fin (n - 1) × Bool)) (f : Fin 1 → Fin n)
    (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hC : IsClosedBraidFrom w f C) :
    ∃ K, K.IsotopicB C ∧
      anomalyCorrectedSeries ℂ K * exp ((((ReshetikhinTuraev.linkingMatrix w
          (ReshetikhinTuraev.Component.mk w (f 0))
          (ReshetikhinTuraev.Component.mk w (f 0)) : ℂ) + (n : ℂ) * m) / 2) •
            bottTaubesAnomaly ℂ) =
        braidClosure ℂ (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))) (f 0)
          (subst h ((braidRep hΨ n (BraidGroup.mk n (FreeGroup.mk w) *
              dualGarside n ^ ((n : ℤ) * -m))).left).val *
            pull ℂ (fun _ => some 0) u) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 :=
    Nat.exists_eq_add_one_of_ne_zero fun h0 => (h0 ▸ f 0).elim0
  obtain ⟨L, P, hiso, hlim⟩ := hlimit (N + 1) w f C hC
  have hcomponent := component_one_braidClosure_braidRep hΨ hC
  set γ := BraidGroup.mk (N + 1) (FreeGroup.mk w) with hγ
  set g := γ * dualGarside (N + 1) ^ (((N + 1 : ℕ) : ℤ) * -m) with hg
  set x := ((braidRep hΨ (N + 1) g).left).val with hx
  have hrep : ((braidRepOfPair hP (N + 1) g).left).val = subst h x :=
    left_braidRepOfPair_eq_subst h hΨ hP hΨc.symm
      (by rw [hr, subst_rMatrix h (by decide), pull_pairOn_zero_one]) (N + 1) g
  have htwist : braidClosure ℂ (BraidGroup.toPerm (N + 1) γ) (f 0)
      ((P⁻¹).val * ((braidRepOfPair hP (N + 1) g).left).val *
        permute ℂ (BraidGroup.toPerm (N + 1) γ) P.val * pull ℂ (fun _ => some 0) u) =
      braidClosure ℂ (BraidGroup.toPerm (N + 1) γ) (f 0)
        (subst h x * pull ℂ (fun _ => some 0) u) :=
    GradedCompletion.ext fun d => by
      rw [component_braidClosure, component_braidClosure, hrep,
        closurePerm_component_twist_mul _ _ P _ (fun y => commute_pull_const ℂ 0 u y) d]
  rw [htwist] at hlim
  refine ⟨C, Knot.Link.IsotopicB.refl C,
    anomalyCorrectedSeries_mul_exp_eq_of_tendsto hiso ?_ hlim⟩
  -- the degree one of the limit
  have hx0 : component (ChordAlgebra.degreePart ℂ (Fin (N + 1))) 0 x = 1 :=
    BraidRep.component_zero_val_left_braidRep hΨ (N + 1) g
  have hx1 : component (ChordAlgebra.degreePart ℂ (Fin (N + 1))) 1 (subst h x) =
      component (ChordAlgebra.degreePart ℂ (Fin (N + 1))) 1 x := by
    have hmem : x - 1 ∈ degreeGE (ChordAlgebra.degreePart ℂ (Fin (N + 1))) 1 :=
      mem_degreeGE.mpr fun d hd => by
        obtain rfl : d = 0 := by omega
        rw [map_sub, hx0, component_zero_one, sub_self]
    have e := component_subst_of_mem_degreeGE h h1 hmem
    simpa [map_sub, GradedCompletion.component_one] using e
  have hsub0 : component (ChordAlgebra.degreePart ℂ (Fin (N + 1))) 0 (subst h x) = 1 := by
    rw [component_subst_of_mem_degreeGE h h1 (n := 0)
      (by rw [degreeGE_zero]; exact Submodule.mem_top), hx0]
  have hxv : x = ((braidRep hΨ (N + 1) γ).left).val *
      exp ((-m : ℂ) • BraidRep.allChords ℂ (N + 1)) := by
    have e := BraidRep.val_left_braidRep_mul_dualGarside_zpow hΨ γ (-m)
    push_cast at e
    rw [hx, hg]
    push_cast
    exact e
  have hA1 : component (ChordAlgebra.degreePart ℂ (Fin (N + 1))) 1 x =
      component (ChordAlgebra.degreePart ℂ (Fin (N + 1))) 1 ((braidRep hΨ (N + 1) γ).left).val +
        (-m : ℂ) • component (ChordAlgebra.degreePart ℂ (Fin (N + 1))) 1
          (BraidRep.allChords ℂ (N + 1)) := by
    rw [hxv, component_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, BraidRep.component_zero_val_left_braidRep hΨ (N + 1) γ,
      GradedCompletion.component_exp, component_zero_exp]
    simp [Finset.sum_range_succ, add_comm]
  have hu1' : component (ChordAlgebra.degreePart ℂ (Fin 1)) 1 u =
      ((m : ℂ) / 2) • component (ChordAlgebra.degreePart ℂ (Fin 1)) 1
        (ofDiagram ℂ (StrandChord.Diagram.chord (0 : Fin 1) 0)) := by
    rw [hu1, component_ofDiagram, if_pos (StrandChord.Diagram.degree_chord _ _).symm]
  have hpull : component (ChordAlgebra.degreePart ℂ (Fin (N + 1))) 1
      (pull ℂ (fun _ : Fin (N + 1) => some (0 : Fin 1)) u) =
      ((m : ℂ) / 2) • component (ChordAlgebra.degreePart ℂ (Fin (N + 1))) 1
          (∑ i : Fin (N + 1), ofDiagram ℂ (StrandChord.Diagram.chord i i)) +
        (m : ℂ) • component (ChordAlgebra.degreePart ℂ (Fin (N + 1))) 1
          (BraidRep.allChords ℂ (N + 1)) := by
    rw [component_pull, hu1', map_smul, ← component_pull, BraidRep.pull_const_chord_self, map_add,
      smul_add, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 2
    push_cast
    ring
  have hdeg : component (ChordAlgebra.degreePart ℂ (Fin (N + 1))) 1
      (subst h x * pull ℂ (fun _ : Fin (N + 1) => some (0 : Fin 1)) u) =
      component (ChordAlgebra.degreePart ℂ (Fin (N + 1))) 1 (((braidRep hΨ (N + 1) γ).left).val *
        exp (((m : ℂ) / 2) • ∑ i : Fin (N + 1), ofDiagram ℂ (StrandChord.Diagram.chord i i))) := by
    rw [component_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, component_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hsub0, CompletedChordAlgebra.component_pull (d := 0) (x := u), hu,
      map_one, hpull, hx1, hA1, BraidRep.component_zero_val_left_braidRep hΨ (N + 1) γ,
      component_zero_exp, GradedCompletion.component_exp]
    simp [Finset.sum_range_succ]
    abel
  rw [component_braidClosure, hdeg, ← component_braidClosure,
    braidClosure_mul_exp_sum_chord_self, mul_comm, component_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    hcomponent, component_zero_exp, one_mul, component_braidClosure _ _ _ _ 0,
    BraidRep.component_zero_val_left_braidRep hΨ (N + 1) γ]
  obtain ⟨q, hq, hglue⟩ := exists_braidClosure_eq_closedOfStrand_glue (k := ℂ)
    (s := BraidGroup.toPerm (N + 1) γ) (x₀ := f 0)
    (Equiv.Perm.mem_iterate_of_sameCycle fun y => by
      have := Kontsevich.sameCycle_of_isClosedBraidFrom hC y
      rwa [strandPerm_eq_toPerm_inv] at this)
  have hone : ofChordSpace ℂ (ChordAlgebra.closurePerm ℂ (BraidGroup.toPerm (N + 1) γ) (f 0) 1) =
      (1 : ClosedSpace ℂ) := by
    rw [← GradedCompletion.component_zero_one (𝒜 := ChordAlgebra.degreePart ℂ (Fin (N + 1))),
      ← component_braidClosure, hglue, glue_one hq, closedOfStrand_one, component_zero_one]
  rw [hone, mul_one, component_one_exp_smul_theta, ← add_smul]
  congr 1
  push_cast
  ring

end Jacobi

end
