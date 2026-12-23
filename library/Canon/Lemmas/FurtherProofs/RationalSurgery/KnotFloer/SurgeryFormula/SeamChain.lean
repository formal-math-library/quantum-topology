/-
The seam: bijectivity onto the hook passes down a chain of middle families.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.SeamMaps
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.EndClassAlgebra
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SeamDescent

/-!
# The seam along a chain of families

Let the middle families `δ 0, …, δ P` between `α` and `β` each have the counts of one level at a
corner, let each step carry the inputs of a move, with effective homotopy and unit product at
those corners, and a move back that reflects boundaries on the hat levels, and let the labels be
kept by discs and triangles.  If the class of one label at the top is mapped bijectively onto the
hook, then at the bottom every map with the counts is bijective on the homology of the hook.

## Main results

* `KnotFloer.SurgeryFormula.eq_of_coeff`: maps over `F₂[U]` are fixed by their coefficients.
* `KnotFloer.SurgeryFormula.bijective_homologyMap_hookPart_of_chain`: the seam.
-/

noncomputable section

open scoped Manifold ContDiff
open Function Set HeegaardFloer HeegaardFloer.CurveFamily KnotFloer FloerAnalysis
  FloerAnalysis.Weighted FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
  FloerAnalysis.Surgery.LevelTriangles FloerAnalysis.FlavourLevels
open Finsupp hiding weight
open FloerAnalysis.Degeneration (Gen Cls)

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- **Maps over `F₂[U]` are fixed by their coefficients.** -/
theorem eq_of_coeff {X G : Type*} {f g : (X →₀ FU) →ₗ[FU] (G →₀ FU)}
    (h : ∀ x v (j : ℕ), (f (single x 1) v).coeff (single 0 j) =
      (g (single x 1) v).coeff (single 0 j)) : f = g :=
  Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun v => MvPolynomial.ext _ _
    fun μ => by
      rw [Finsupp.unique_single μ]
      exact h x v _)

variable {N : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {d : ℕ} {α β : Fin d → Circle → S} {δ : ℕ → Fin d → Circle → S} {w z : S}
  {A : SymmetricProductSpace S d → ℤ} {s : ℤ}
  {Jab Jbc : ℕ → ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℕ → ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {θ : ∀ p, Gen (δ p) β} {P : ℕ}

/-- **The seam.**  Bijectivity onto the hook at the top of a chain gives bijectivity on the
homology of the hook at its bottom. -/
theorem bijective_homologyMap_hookPart_of_chain
    (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hαβ : Crosses α β)
    (hδ : ∀ p ≤ P, IsCurveFamily (δ p)) (hαδ : ∀ p ≤ P, Crosses α (δ p))
    (hδβ : ∀ p ≤ P, Crosses (δ p) β) (hδδ : ∀ p < P, Crosses (δ (p + 1)) (δ p))
    (hw : ∀ k, w ∉ range (α k) ∧ w ∉ range (β k) ∧ ∀ p ≤ P, w ∉ range (δ p k))
    (hz : ∀ k, z ∉ range (α k) ∧ z ∉ range (β k) ∧ ∀ p ≤ P, z ∉ range (δ p k))
    (hN0 : 0 < N) (hN : ∀ v : Gen α β, ((A v.1 - s).toNat : ℤ) < N)
    (hcnt : ∀ p ≤ P, HasCounts (range ∘ α) (range ∘ δ p) (range ∘ β) w z A s (Jab p) (Jbc p) Jac
      (K p) (θ p))
    {L : Type*} {l : L} {lab : ∀ p, Gen α (δ p) → L}
    (hdisc : ∀ p ≤ P, ∀ x y, Cls α (δ p) x y → lab p y = lab p x)
    (hdown : ∀ p < P, ∀ (x : Gen α (δ (p + 1))) (y : Gen (δ (p + 1)) (δ p)) (v : Gen α (δ p)),
      TriangleClass (torus (range ∘ α)) (torus (range ∘ δ (p + 1))) (torus (range ∘ δ p))
        x.1 y.1 v.1 → lab p v = lab (p + 1) x)
    (hup : ∀ p < P, ∀ (x : Gen α (δ p)) (y : Gen (δ p) (δ (p + 1))) (v : Gen α (δ (p + 1))),
      TriangleClass (torus (range ∘ α)) (torus (range ∘ δ p)) (torus (range ∘ δ (p + 1)))
        x.1 y.1 v.1 → lab (p + 1) v = lab p x)
    (hstep : ∀ p < P, ∀ [Fintype (Gen (δ (p + 1)) (δ p))] [Fintype (Gen (δ (p + 1)) β)]
        [DecidableEq (Gen (δ (p + 1)) β)] [Fintype (Gen α (δ p))] [Fintype (Gen α (δ (p + 1)))],
      ∃ (Jm Jm' : ℝ → ∀ x : SymmetricProductSpace S d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
        (K₁ K₃ Kr : ℂ → ∀ x : SymmetricProductSpace S d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
        (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
        (μ : Gen (δ (p + 1)) (δ p)) (μ' : Gen (δ p) (δ (p + 1)))
        (e : Unit → Gen (δ (p + 1)) β → TwistedRing N 0),
        MiddleMoveInputs N 0 α (δ (p + 1)) (δ p) β ![w, w, z] (Jab (p + 1)) Jm (Jbc p) (Jab p)
          (Jbc (p + 1)) Jac K₁ (K p) K₃ (K (p + 1)) Jr (fun _ : Unit => μ)
          (fun _ => θ (p + 1)) (fun _ => θ p) (fun _ => 0) e ∧
        (∀ y, IsEffective (e () y)) ∧
        TriangleEnds (baseValue N) α (δ p) (δ (p + 1)) ![w, w, z] (Jab p) Jm' (Jab (p + 1)) Kr ∧
        levelMap (coefficientsAt (middleMoveMap N 0 α (δ p) (δ (p + 1)) ![w, w, z] Kr
              fun _ : Unit => μ')) Flavour.hat.levels ∘ₗ
            levelMap (coefficientsAt (middleDifferential N 0 α (δ p) ![w, w, z] (Jab p)))
              Flavour.hat.levels =
          levelMap (coefficientsAt (middleDifferential N 0 α (δ (p + 1)) ![w, w, z] (Jab (p + 1))))
              Flavour.hat.levels ∘ₗ
            levelMap (coefficientsAt (middleMoveMap N 0 α (δ p) (δ (p + 1)) ![w, w, z] Kr
              fun _ : Unit => μ')) Flavour.hat.levels ∧
        ∀ v, levelMap (coefficientsAt (middleDifferential N 0 α (δ p) ![w, w, z] (Jab p)))
            Flavour.hat.levels v = 0 →
          levelMap (coefficientsAt (middleMoveMap N 0 α (δ p) (δ (p + 1)) ![w, w, z] Kr
              fun _ : Unit => μ')) Flavour.hat.levels v ∈
            LinearMap.range (levelMap (coefficientsAt (middleDifferential N 0 α (δ (p + 1))
              ![w, w, z] (Jab (p + 1)))) Flavour.hat.levels) →
          v ∈ LinearMap.range (levelMap (coefficientsAt (middleDifferential N 0 α (δ p)
            ![w, w, z] (Jab p))) Flavour.hat.levels))
    {C : KnotComplex (Gen α β)} (hA : ∀ v, C.alexander v = A v.1)
    (hC : C.differential = minusDifferential (range ∘ α) (range ∘ β) (fun _ : Fin 1 => w) Jac)
    (htop : ∃ f : ({x // lab P x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU] (Gen α β →₀ FU),
      (∀ x v (j : ℕ), (f (single x 1) v).coeff (single 0 j) =
        (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ δ P) (range ∘ β) (K P)
            (selection (range ∘ α) (range ∘ δ P) (range ∘ β) w z A s) x.1.1 (θ P).1 v.1 //
          IsTriangleMultiplicity w u.1.1.1 (j : ℤ)} : ZMod 2)) ∧
      Bijective (hookPart f C.alexander s))
    {f : ({x // lab 0 x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU] (Gen α β →₀ FU)}
    {δU : ({x // lab 0 x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU] ({x // lab 0 x ∈ ({l} : Set L)} →₀ FU)}
    (hδU : ∀ x y (j : ℕ), (δU (single x 1) y).coeff (single 0 j) =
      DiscLevels.count α (δ 0) w (Jab 0) x.1 y.1 j)
    (hlev : HasLevelLE f C.alexander s) (hfd : f ∘ₗ δU = C.differential ∘ₗ f)
    (hf : ∀ x v (j : ℕ), (f (single x 1) v).coeff (single 0 j) =
      (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ δ 0) (range ∘ β) (K 0)
          (selection (range ∘ α) (range ∘ δ 0) (range ∘ β) w z A s) x.1.1 (θ 0).1 v.1 //
        IsTriangleMultiplicity w u.1.1.1 (j : ℤ)} : ZMod 2)) :
    Bijective (homologyMap (hookPart f C.alexander s) (hookPart_comm hlev hfd)) := by
  classical
  have : Finite (Gen α β) := (finite_generators hα hβ hαβ).to_subtype
  -- discs keep the label of a class
  have hlab : ∀ p ≤ P, ∀ x y, minusDifferential (range ∘ α) (range ∘ δ p) (fun _ : Fin 1 => w)
      (Jab p) (single x 1) y ≠ 0 → lab p y = lab p x := fun p hp x y hne => by
    have : Finite (Gen α (δ p)) := (finite_generators hα (hδ p hp) (hαδ p hp)).to_subtype
    obtain ⟨k, hk⟩ := MvPolynomial.ne_zero_iff.1 hne
    rw [Finsupp.unique_single k, Fin.default_eq_zero,
      DiscLevels.coeff_minusDifferential ((hcnt p hp).finite_discs.1 x y)] at hk
    obtain ⟨φ, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hk
    exact hdisc p hp x y φ
  have maps := fun p (hp : p ≤ P) => ((hcnt p hp).exists_seamMap
    ⟨fun k => (hw k).1, fun k => (hw k).2.2 p hp, fun k => (hw k).2.1⟩
    ⟨fun k => (hz k).1, fun k => (hz k).2.2 p hp, fun k => (hz k).2.1⟩
    hα (hδ p hp) hβ (hαδ p hp) (hδβ p hp) hαβ (C := C) hA hC (l := l) (hlab p hp))
  have hCcount := (maps P le_rfl).1
  -- the maps at all places
  let Good := fun (p : ℕ) (g : ({x // lab p x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU] (Gen α β →₀ FU))
      (D : ({x // lab p x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU]
        ({x // lab p x ∈ ({l} : Set L)} →₀ FU)) =>
    (∀ x y (j : ℕ), (D (single x 1) y).coeff (single 0 j) =
      DiscLevels.count α (δ p) w (Jab p) x.1 y.1 j) ∧
    HasLevelLE g C.alexander s ∧
    (∀ x v (j : ℕ), (g (single x 1) v).coeff (single 0 j) =
      (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ δ p) (range ∘ β) (K p)
          (selection (range ∘ α) (range ∘ δ p) (range ∘ β) w z A s) x.1.1 (θ p).1 v.1 //
        IsTriangleMultiplicity w u.1.1.1 (j : ℤ)} : ZMod 2)) ∧
    g ∘ₗ D = C.differential ∘ₗ g
  have hgood : ∀ p, ∃ g D, p ≤ P → Good p g D := fun p => by
    by_cases hp : p ≤ P
    · obtain ⟨g, D, h⟩ := (maps p hp).2
      exact ⟨g, D, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hp⟩
  choose g D hg using hgood
  obtain rfl : f = g 0 := eq_of_coeff fun x v j => (hf x v j).trans
    ((hg 0 P.zero_le).2.2.1 x v j).symm
  obtain rfl : δU = D 0 := eq_of_coeff fun x y j => (hδU x y j).trans
    ((hg 0 P.zero_le).1 x y j).symm
  refine bijective_homologyMap_hookPart_of_descent (X := fun p => Gen α (δ p))
    (lab := lab) (δX := D) (f := g) (P := P) (fun p hp => (hg p hp).2.1)
    (fun p hp => (hg p hp).2.2.2) (fun p hp ih => ?_) ?_
  · obtain ⟨hD, hl, hgc, hgd⟩ := hg p hp.le
    obtain ⟨hD', hl', hgc', hgd'⟩ := hg (p + 1) hp
    have := Fintype.ofFinite (Gen α β)
    have : Finite (Gen (δ (p + 1)) β) :=
      (finite_generators (hδ _ hp) hβ (hδβ _ hp)).to_subtype
    have : Finite (Gen (δ p) β) :=
      (finite_generators (hδ _ hp.le) hβ (hδβ _ hp.le)).to_subtype
    have : Finite (Gen α (δ (p + 1))) :=
      (finite_generators hα (hδ _ hp) (hαδ _ hp)).to_subtype
    have : Finite (Gen α (δ p)) :=
      (finite_generators hα (hδ _ hp.le) (hαδ _ hp.le)).to_subtype
    have : Finite (Gen (δ (p + 1)) (δ p)) :=
      (finite_generators (hδ _ hp) (hδ _ hp.le) (hδδ p hp)).to_subtype
    have := Fintype.ofFinite (Gen (δ (p + 1)) β)
    have := Fintype.ofFinite (Gen (δ p) β)
    have := Fintype.ofFinite (Gen α (δ (p + 1)))
    have := Fintype.ofFinite (Gen α (δ p))
    have := Fintype.ofFinite (Gen (δ (p + 1)) (δ p))
    obtain ⟨Jm, Jm', K₁, K₃, Kr, Jr, μ, μ', e, h, he, hback, hrefl⟩ := hstep p hp
    exact h.bijective_homologyMap_hookPart_of_reflects rfl he hN
      (fun v' v t r u hr hu => (hcnt p hp.le).level v' v t.1.1 r u hr hu) hN0 hA hCcount
      (fun x y t _ => hdisc _ hp x y t.1.1) (fun x y t _ => hdisc _ hp.le x y t.1.1)
      (fun i x v t _ => hdown p hp x μ v t.1.1) hback
      (fun i x v t _ => hup p hp x μ' v t.1.1) hrefl
      (fun x y => hD' x y 0) (fun x y => hD x y 0) hl' hl hgc' hgc hgd' hgd ih
  · obtain ⟨f', hf', hb⟩ := htop
    obtain ⟨hD, hl, hgc, hgd⟩ := hg P le_rfl
    obtain rfl : f' = g P := eq_of_coeff fun x v j => (hf' x v j).trans (hgc x v j).symm
    exact bijective_homologyMap_of_bijective _ hb

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
