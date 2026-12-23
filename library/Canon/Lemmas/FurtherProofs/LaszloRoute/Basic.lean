/-
Gluing data of flat unitary bundles over Teichmüller space, and what is asked of the comparison of
theta functions with vacua.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Interface
import Canon.QuantumRep.SUn.Laszlo

/-!
# Words that glue flat bundles

The bundle of a representation `ρ` of the surface group in `SU(N)`, reducible or not, is glued on
the conjugate of the curve of `h` by a product of loops.  The values of the vacua at the orbit
vectors of these products are the values of sections of the line bundle over the moduli space.

## Main definitions

* `LaszloRoute.Rep`, `LaszloRoute.Glues`: representations and the words that glue them.
* `LaszloRoute.IsGluingData`: the matrices of a gluing.
* `LaszloRoute.IsComparison`: factors that turn the values of vacua into sections.
-/

noncomputable section

open scoped MatrixGroups Topology ContDiff
open FlatConnection UpperHalfPlane QuantumRep.SUn

namespace LaszloRoute

variable {g N : ℕ}

/-- The representations of the surface group in `SU(N)`, reducible ones included. -/
abbrev Rep (g N : ℕ) : Type :=
  centralHolonomyVariety g _ (specialUnitaryCentre N 0)

/-- The values of a representation at the generators, as matrices. -/
def Rep.value (ρ : Rep g N) (x : Fin g × Fin 2) : Matrix (Fin N) (Fin N) ℂ :=
  (ρ.1 (some x)).1

/-- The class of a representation in the moduli space. -/
def Rep.toModuli (ρ : Rep g N) : SpecialUnitaryModuli g N 0 :=
  Quotient.mk'' ρ

/-- The word `w` glues the bundle of `ρ` on the conjugate of the curve of `h`. -/
def Glues (h : SurfaceGroupExtension g →* SL(2, ℝ)) (ρ : Rep g N) (w : List (RootFactor N)) :
    Prop :=
  IsGluingOf (mirrorMarking h) ρ.value w

/-- The matrices `A` on the upper half-plane and `B` on the disc of radius `r` of a gluing of the
bundle with the multipliers `R` on the curve of `h` by the word `w`. -/
structure IsGluingData (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) (w : List (RootFactor N)) (r : ℝ)
    (A B : ℂ → Matrix (Fin N) (Fin N) ℂ) : Prop where
  isHolomorphicOffOrbit : ∀ i j, IsHolomorphicOffOrbit h fun z => A z i j
  det_eq_one : ∀ z : ℍ, (z : ℂ) ∉ markedOrbit h → (A z).det = 1
  map_generator : ∀ (x : Fin g × Fin 2) (z : ℍ), (z : ℂ) ∉ markedOrbit h →
    A ((markedGenerator h x • z : ℍ) : ℂ) = R x * A z
  differentiableOn_disc : ∀ i j, DifferentiableOn ℂ (fun s => B s i j) (Metric.ball 0 r)
  det_disc : ∀ s ∈ Metric.ball (0 : ℂ) r, (B s).det = 1
  eq_mul : ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → B s = A (Complex.I + s) * loopMatrix w s

/-- The value at `t` of a word whose coefficients are functions of a parameter. -/
def wordAt {T : Type*} (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (T → ℂ))) (t : T) :
    List (RootFactor N) :=
  L.map fun f => (f.1, f.2.1, f.2.2 t)

/-- The numbers `κ p w`, for the points `p` of the circle bundle and the words `w` that glue the
representation below `p`, turn the values of the vacua of all levels at the orbit vectors into
holomorphic sections over the whole moduli space. -/
structure IsComparison (Q : QuantumModuli g N 0) (hN : 2 ≤ N)
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    (κ : Q.Total → List (RootFactor N) → ℂ) : Prop where
  ne_zero : ∀ (ρ : Rep g N) (w : List (RootFactor N)) (p : Q.Total), Glues h ρ w →
    Q.proj p = ρ.toModuli → κ p w ≠ 0
  exists_section : ∀ k : ℕ+, ∀ φ ∈ vacuaFibre hN k (mirrorMarking h),
    ∃ F ∈ Q.globalSections k h hh, ∀ (ρ : Rep g N) (w : List (RootFactor N)) (p : Q.Total),
      Glues h ρ w → Q.proj p = ρ.toModuli →
        F p = κ p w ^ (k : ℕ) * φ (loopOrbitVector hN k w)

/-- The matrices of a gluing show that the word glues. -/
theorem IsGluingData.isGluingOf {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {w : List (RootFactor N)} {r : ℝ}
    {A B : ℂ → Matrix (Fin N) (Fin N) ℂ} (hAB : IsGluingData h R w r A B) (hr : 0 < r) :
    IsGluingOf h R w := by
  refine ⟨A, B, hAB.isHolomorphicOffOrbit, hAB.det_eq_one, hAB.map_generator, fun i j => ?_,
    hAB.det_disc 0 (Metric.mem_ball_self hr), ?_⟩
  · exact (hAB.differentiableOn_disc i j).analyticAt (Metric.ball_mem_nhds 0 hr)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr)]
      with s hs hs' using hAB.eq_mul s hs' hs

end LaszloRoute

end
