/-
The full knot complex on the triples of a generator and two levels.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FurtherTheory.KnotFloer.KnotComplexLaws
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.SURG.KnotRow
import Canon.Lemmas.HeegaardFloer.Positivity

/-!
# The full knot complex on triples

The complex `CFK^∞` of a doubly pointed diagram of a knot is spanned by the triples `[x, i, j]` of
a generator and two levels with `A(x) + (i - j) = 0`.  Its differential counts the disks of index
one, a disk `φ` from `x` to `y` going from `[x, i, j]` to `[y, i - n_w(φ), j - n_z(φ)]`.  A knot
complex has these levels and these counts exactly when it has the Alexander grading `A` and the
differential of `CF⁻`.

## Main results

* `FurtherTheory.SurgeryCone.infinityDifferential_triple`: the counts of the full complex.
* `FurtherTheory.SurgeryCone.hasTriples_iff`: levels and counts determine the knot complex.
-/

noncomputable section

open Set Finsupp HeegaardFloer KnotFloer
open scoped Manifold ContDiff

open Metric (sphere)

namespace FurtherTheory.SurgeryCone

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Set S} {w z : S} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The first basepoint of a diagram lies off its curves. -/
theorem basepoint_notMem_of_isDiagramOf (h : IsKnotFilteredComplex.IsDiagramOf a b w z K) :
    (∀ k, w ∉ a k) ∧ ∀ k, w ∉ b k := by
  obtain ⟨H₁, H₂, α, β, ι, hK, -, ha, hb⟩ := h
  have hw : ι w ∉ Manifold3.circleSet α ∪ Manifold3.circleSet β :=
    (hK.isPointed.1.basepoint_mem 0).2
  exact ⟨fun k hk => hw (Or.inl (mem_iUnion.2 ⟨k, (ha k).subset hk⟩)),
    fun k hk => hw (Or.inr (mem_iUnion.2 ⟨k, (hb k).subset hk⟩))⟩

variable [Nonempty S] [Finite ↥(torus a ∩ torus b)]
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {M A : ↥(torus a ∩ torus b) → ℤ}
  {pieces : ℤ → AddSubgroup (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))}
  {filtration : ℤ → Submodule (ZMod 2) (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))}

/-- **The counts of the full complex.**  The coefficient of `[y, i', j']` in the differential of
`[x, i, j]` counts the disks that lower `i` by their multiplicity at the first basepoint and `j` by
that at the second, if the structures are the complex structure near the divisor of the first. -/
theorem infinityDifferential_triple
    (hK : IsKnotFilteredComplex a b w z J K M A (minusDifferential a b (fun _ : Fin 1 => w) J)
      pieces filtration)
    {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hwV : SymmetricProductSpace.mk '' {p | ∃ k, p k = w} ⊆ V)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, J s x v = Complex.I • v)
    {x y : ↥(torus a ∩ torus b)} {i j i' j' : ℤ} (hx : A x + (i - j) = 0)
    (hy : A y + (i' - j') = 0) :
    infinityDifferential (minusDifferential a b (fun _ : Fin 1 => w) J) (single (x, i) 1) (y, i') =
      diskCount SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y fun φ =>
        HasClassMultiplicity SymmetricProductSpace.mk a b w φ (i - i') ∧
          HasClassMultiplicity SymmetricProductSpace.mk a b z φ (j - j') := by
  obtain ⟨hwa, hwb⟩ := basepoint_notMem_of_isDiagramOf hK.diagram
  obtain ⟨hza, hzb⟩ := notMem_of_isDiagramOf hK.diagram
  rcases lt_or_ge i i' with hi | hi
  · rw [FloerAnalysis.Surgery.infinityDifferential_apply_eq_zero _ x y hi]
    by_contra hne
    obtain ⟨φ, -, ⟨hφ, -⟩, hm⟩ :=
      FloerAnalysis.HatDifferential.exists_class_of_diskCount_ne_zero (Ne.symm hne)
    have := Positivity.nonneg_of_nonempty_unparametrizedModuli hwa hwb hV hwV hJ hm hφ
    omega
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hi)
  obtain rfl : i' = i - k := by omega
  rw [FloerAnalysis.Surgery.infinityDifferential_single_apply_sub,
    FloerAnalysis.Grid.coeff_minusDifferential (M := M) fun x y φ μ n hμ hn => by
      simpa [maslovDifference] using hK.relative.1 x y φ μ (n 0) hμ (hn 0)]
  refine FloerAnalysis.HatDifferential.diskCount_congr fun φ hφ => ?_
  obtain ⟨m, hm⟩ := FloerAnalysis.CLS.exists_hasClassMultiplicity hza hzb φ
  rw [sub_sub_cancel]
  refine ⟨fun h => ?_, fun h => ⟨fun μ hμ => ?_, fun l n => ?_⟩⟩
  · have hw := (h.2 0 k).2 (by simp)
    obtain rfl : m = j - j' := by
      have := hK.relative.2 x y φ k m hw hm
      omega
    exact ⟨hw, hm⟩
  · have h₁ := hK.relative.1 x y φ μ k hμ h.1
    have h₂ := hK.relative.1 x y φ 1 k hφ h.1
    omega
  · rw [Subsingleton.elim l 0, single_eq_same]
    exact ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique hwa hwb hn h.1,
      fun hn => hn ▸ h.1⟩

/-- **Levels and counts determine the knot complex.**  For a path of nearly symmetric structures
of a diagram of the three-sphere with the gradings and the differential of a knot, a knot complex
has the generators `[x, i, j]` with `A(x) + (i - j) = 0`, filtered by the pairs `(i, j)`, and the
differential that counts disks on them, exactly when its Alexander grading is `A` and its
differential that of `CF⁻`. -/
theorem hasTriples_iff {D : AnalyticDiagram (Manifold.sphereOrientation 3)} {z : D.Surface}
    {J : D.StructurePath}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    {M A : D.Generator → ℤ}
    {pieces : ℤ → AddSubgroup (D.Generator →₀ MvPolynomial (Fin 1) (ZMod 2))}
    {filtration : ℤ → Submodule (ZMod 2) (D.Generator →₀ MvPolynomial (Fin 1) (ZMod 2))}
    (hK : IsKnotFilteredComplex (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint z J K M A
      (minusDifferential _ _ (fun _ : Fin 1 => D.basepoint) J) pieces filtration)
    (C : KnotComplex D.Generator) :
    (∀ x i j, A x + (i - j) = 0 →
      (∀ S hS, (x, i) ∈ (region C S hS).basis ↔ (i, j) ∈ S) ∧
      ∀ y i' j', A y + (i' - j') = 0 →
        infinityDifferential C.differential (Finsupp.single (x, i) 1) (y, i') =
          diskCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) J
            (x : D.SymProduct) (y : D.SymProduct) fun φ =>
              HasClassMultiplicity SymmetricProductSpace.mk _ _ D.basepoint φ (i - i') ∧
                HasClassMultiplicity SymmetricProductSpace.mk _ _ z φ (j - j')) ↔
      C.alexander = A ∧
        C.differential = minusDifferential _ _ (fun _ : Fin 1 => D.basepoint) J := by
  have := C.finite_generator
  obtain ⟨-, ⟨-, -, hV, -, hB, -⟩, -⟩ := D.exists_isNearlySymmetric
  have hwV : SymmetricProductSpace.mk '' {p | ∃ k, p k = D.basepoint} ⊆ D.nearDiagonal :=
    fun _ ⟨p, ⟨k, hk⟩, hp⟩ => hB ⟨p, ⟨k, hk ▸ D.basepoint_mem_marked⟩, hp⟩
  constructor
  · intro h
    have hA : C.alexander = A := funext fun x => by
      have := ((h x 0 (A x) (by ring)).1 {(0, A x)} ordConnected_singleton).2 rfl
      exact (zero_add _).symm.trans (congrArg Prod.snd (mem_singleton_iff.1 this))
    refine ⟨hA, Finsupp.lhom_ext fun x f => Finsupp.ext fun y => ?_⟩
    rw [← mul_one f, ← smul_eq_mul, ← smul_single, map_smul, map_smul, Finsupp.smul_apply,
      Finsupp.smul_apply]
    refine congrArg (f • ·) (MvPolynomial.ext _ _ fun m => ?_)
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = single 0 k :=
      ⟨m 0, Finsupp.ext fun l => by simp [Subsingleton.elim l 0]⟩
    have hx : A x + (0 - A x) = 0 := by ring
    have hy : A y + (0 - (k : ℤ) - (A y - k)) = 0 := by ring
    rw [← FloerAnalysis.Surgery.infinityDifferential_single_apply_sub _ x y 0,
      ← FloerAnalysis.Surgery.infinityDifferential_single_apply_sub _ x y 0]
    exact ((h x 0 (A x) hx).2 y _ _ hy).trans
      (infinityDifferential_triple hK hV hwV hJ.2.1 hx hy).symm
  · rintro ⟨rfl, hd⟩ x i j hx
    refine ⟨fun S hS => ?_, fun y i' j' hy =>
      hd ▸ infinityDifferential_triple hK hV hwV hJ.2.1 hx hy⟩
    obtain rfl : j = i + C.alexander x := by omega
    exact Iff.rfl

end FurtherTheory.SurgeryCone
