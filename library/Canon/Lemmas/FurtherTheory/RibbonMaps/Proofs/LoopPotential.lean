/-
The action of a loop is null-homotopic where periodic domains meet it evenly.
-/
import Canon.Lemmas.FurtherTheory.RibbonMaps.Proofs.LoopSquares

/-!
# Loops of even pairing

On a diagram with one basepoint let the values of every periodic domain at an even number of points
off the circles have an even sum.  Then the total multiplicity of a class at these points is modulo
two a sum of one function at its ends.  So the discs weighted by the points are the commutator of
that function with the differential: the action of a loop depends on its homology class only, and on
rational homology spheres it is zero (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Section 4.2.5).

## Main definitions

* `FurtherTheory.RibbonMaps.diagonal`: multiplication by a function of the generators.

## Main results

* `FurtherTheory.RibbonMaps.exists_loopDiscs_eq`: the null homotopy.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.FlavourLevels (convolve)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.RibbonMaps

section Diagonal

variable {R G : Type*} [CommRing R]

open scoped Classical in
/-- Multiplication of the generators by the values of a function, in multiplicity zero. -/
def diagonal (g : G → R) (x y : G) (n : ℤ) : R :=
  if x = y ∧ n = 0 then g x else 0

variable [Finite G] (g : G → R) {c : G → G → ℤ → R} (hc : ∀ x y n, n < 0 → c x y n = 0)
include hc

/-- Multiplication before a map. -/
theorem convolve_diagonal_left (x v : G) (n : ℤ) :
    convolve (diagonal g) c x v n = g x * c x v n := by
  classical
  have := Fintype.ofFinite G
  rw [convolve, finsum_eq_sum_of_fintype, Finset.sum_eq_single x]
  · rcases lt_or_ge n 0 with hn | hn
    · rw [hc x v n hn, mul_zero, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    · rw [Finset.sum_eq_single 0]
      · simp [diagonal]
      · intro k _ hk
        simp [diagonal, hk]
      · intro h
        exact absurd (Finset.mem_Icc.2 ⟨le_rfl, hn⟩) h
  · intro y _ hy
    exact Finset.sum_eq_zero fun k _ => by simp [diagonal, hy.symm]
  · simp

/-- Multiplication after a map. -/
theorem convolve_diagonal_right (x v : G) (n : ℤ) :
    convolve c (diagonal g) x v n = c x v n * g v := by
  classical
  have := Fintype.ofFinite G
  rw [convolve, finsum_eq_sum_of_fintype, Finset.sum_eq_single v]
  · rcases lt_or_ge n 0 with hn | hn
    · rw [hc x v n hn, zero_mul, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    · rw [Finset.sum_eq_single n]
      · simp [diagonal]
      · intro k _ hk
        simp [diagonal, sub_eq_zero, Ne.symm hk]
      · intro h
        exact absurd (Finset.mem_Icc.2 ⟨hn, le_rfl⟩) h
  · intro y _ hy
    exact Finset.sum_eq_zero fun k _ => by simp [diagonal, hy]
  · simp

end Diagonal

section Potential

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {ι : Type*} [Fintype ι] {α β : Fin d → Circle → S} {z : S} {P : ι → S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The total multiplicity is a sum of values of the domain. -/
theorem totalMultiplicity_eq_sum (hP : ∀ i, P i ∈ offCurves (range ∘ α) (range ∘ β))
    {x y : Gen α β} {φ : Cls α β x y} {f : S → ℤ} (hf : IsDomain (range ∘ α) (range ∘ β) φ f) :
    totalMultiplicity P φ = ∑ i, f (P i) :=
  Finset.sum_congr rfl fun i _ => (hf _ (hP i) _).1
    (Classical.epsilon_spec (existsUnique_mult φ (hP i)).exists)

/-- **A potential gives a commutator.**  Where the total multiplicity is modulo two a sum of one
function at the ends, the discs weighted by the points are a commutator with the counts. -/
theorem loopDiscs_eq_of_potential {G : Set (Gen α β)} [Finite G]
    (h : DiscLevels.Inputs α β z J G) (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hαβ : Crosses α β) {g : Gen α β → ZMod 2}
    (hg : ∀ (x y : Gen α β) (φ : Cls α β x y), (totalMultiplicity P φ : ZMod 2) = g x + g y)
    (x v : G) (n : ℤ) : loopDiscs α β z P J x v n =
      convolve (diagonal fun a : G => g a) (fun a b : G => DiscLevels.count α β z J a b) x v n +
        convolve (fun a b : G => DiscLevels.count α β z J a b) (diagonal fun a : G => g a)
          x v n := by
  have hneg : ∀ (x y : G) n, n < 0 → DiscLevels.count α β z J x y n = 0 := fun x y n =>
    DiscLevels.count_of_neg _ _
  have := h.finite _ x.2 _ v.2 n
  rw [convolve_diagonal_left _ hneg, convolve_diagonal_right _ hneg, mul_comm _ (g v), ← add_mul,
    loopDiscs_eq_weightDiscs h, ← weightDiscs_one h hα hβ hαβ, weightDiscs, weightDiscs,
    FloerTheory.SignedRectangles.levelCount, FloerTheory.SignedRectangles.levelCount,
    mul_finsum' _ _ (toFinite _)]
  exact finsum_congr fun t => (hg _ _ t.1.1.1).trans (mul_one _).symm

end Potential

variable (D : PointedDiagram) [Subsingleton (Fin D.k)] (i₀ : Fin D.k) {ι : Type*} [Fintype ι]
  (hcard : Even (Fintype.card ι)) {P : ι → D.Surface}
  (hP : ∀ i, P i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
  (heven : ∀ f : D.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
    (Manifold3.circleSet D.upper) (range D.w) f → Even (∑ i, f (P i)))

include i₀ hcard hP heven

/-- Classes with the same ends have total multiplicities of one parity. -/
theorem totalMultiplicity_congr {x y : D.Generator} (φ φ' : Cls D.lower D.upper x y) :
    (totalMultiplicity P φ : ZMod 2) = totalMultiplicity P φ' := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨f', hf'⟩ := exists_isDomain φ'
  obtain ⟨ψ, -, -, hdom, -⟩ := exists_inverse_class D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses x.2 y.2 φ
  obtain ⟨a, ha⟩ := heven _ <| D.isPeriodicDomain_sub_const
    (isDomain_juxtapose x.2 y.2 x.2 hf' (hdom f hf)) (c := f' (D.w i₀) - f (D.w i₀)) fun m => by
      obtain rfl := Subsingleton.elim m i₀
      exact (sub_eq_add_neg _ _).symm
  obtain ⟨k, hk⟩ := hcard
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, hk, nsmul_eq_mul] at ha
  rw [totalMultiplicity_eq_sum hP hf, totalMultiplicity_eq_sum hP hf', ← sub_eq_zero,
    ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨-(a + k * (f' (D.w i₀) - f (D.w i₀))), ?_⟩
  push_cast at ha ⊢
  linarith

/-- **The potential** of points that periodic domains meet evenly. -/
theorem exists_potential : ∃ g : D.Generator → ZMod 2, ∀ (x y : D.Generator)
    (φ : Cls D.lower D.upper x y), (totalMultiplicity P φ : ZMod 2) = g x + g y := by
  classical
  let r : Setoid D.Generator :=
    ⟨fun x y => Nonempty (Cls D.lower D.upper x y),
      ⟨fun x => ⟨(WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _)⟩,
        fun {x y} ⟨φ⟩ => ⟨(exists_inverse_class D.isCurveFamily_lower D.isCurveFamily_upper
          D.crosses x.2 y.2 φ).choose⟩,
        fun ⟨φ⟩ ⟨ψ⟩ => ⟨juxtapose φ ψ⟩⟩⟩
  let rep : D.Generator → D.Generator := fun x => (Quotient.mk r x).out
  have ψ := fun x => (r.symm (Quotient.exact (Quotient.out_eq (Quotient.mk r x))) :
    r x (rep x)).some
  refine ⟨fun x => totalMultiplicity P (ψ x), fun x y φ => ?_⟩
  have he : rep y = rep x := congrArg Quotient.out (Quotient.sound (s := r) ⟨φ⟩).symm
  suffices ∀ z (χ : Cls D.lower D.upper y z), z = rep x → (totalMultiplicity P φ : ZMod 2) =
      totalMultiplicity P (ψ x) + totalMultiplicity P χ from this _ (ψ y) he
  rintro z χ rfl
  have := totalMultiplicity_congr D i₀ hcard hP heven (juxtapose φ χ) (ψ x)
  rw [totalMultiplicity_juxtapose hP, Int.cast_add] at this
  rw [← this, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **Loops that periodic domains meet evenly act by zero**: the discs weighted by an even number of
such points are a commutator with the differential. -/
theorem exists_loopDiscs_eq {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {G : Set D.Generator} [Finite G] (h : DiscLevels.Inputs D.lower D.upper (D.w i₀) J G) :
    ∃ g : G → ZMod 2, ∀ (x v : G) (n : ℤ), loopDiscs D.lower D.upper (D.w i₀) P J x v n =
      convolve (diagonal g) (fun a b : G => DiscLevels.count D.lower D.upper (D.w i₀) J a b) x v n +
        convolve (fun a b : G => DiscLevels.count D.lower D.upper (D.w i₀) J a b) (diagonal g)
          x v n := by
  obtain ⟨g, hg⟩ := exists_potential D i₀ hcard hP heven
  exact ⟨_, loopDiscs_eq_of_potential h D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hg⟩

end FurtherTheory.RibbonMaps

end
