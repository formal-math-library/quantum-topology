import Canon.Lemmas.FloerAnalysis.Flavours.SignedLevels
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Orientation.Torsor.Proofs.TorsorAlgebra

/-!
# Equivalent systems and the homology

Equivalent systems of orientations differ over a class from `x` to `y` by `e x * e y` for signs
`e` of the generators, so the signs of the disks, and with them the differentials, are conjugate
by the change of the signs of the generators: Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, §3.6.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Orientation.HasSignRatio.diskSign_eq`: the signs of the
  disks of a class.
* `FurtherProofs.DInvariant.FloerAnalysis.Orientation.exists_signs_of_areEquivalent`: the signs of
  the generators.
*
  `FurtherProofs.DInvariant.FloerAnalysis.Orientation.nonempty_integralHomology_equiv_of_areEquivalent`:
  the homology. -/

open Set Function HeegaardFloer SingularInstanton

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Orientation

open _root_.FloerAnalysis _root_.FloerAnalysis.Orientation

open FurtherProofs.DInvariant

section

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} {o o' : CoherentOrientation 𝒥 Tα Tβ} {x y : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y} {ε : ℤˣ}

/-- The ratio over a class goes both ways. -/
theorem HasSignRatio.symm (h : HasSignRatio o o' φ ε) : HasSignRatio o' o φ ε :=
  fun J r hJ hr b hb => by
    rw [h J r hJ hr b hb, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      one_mul]

/-- **The signs of the disks of a class differ by its ratio.** -/
theorem HasSignRatio.diskSign_eq (h : HasSignRatio o o' φ ε)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) :
    o'.diskSign J φ O = ε * o.diskSign J φ O := by
  have key : ∀ {o o' : CoherentOrientation 𝒥 Tα Tβ} {n : ℤ}, HasSignRatio o o' φ ε →
      o.HasDiskSign J φ O n → o'.HasDiskSign J φ O (ε * n) := by
    rintro o o' n h ⟨hJ, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, rfl⟩
    exact ⟨hJ, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, h J r hJ hr.1 b hb⟩
  by_cases hn : ∃ n, o.HasDiskSign J φ O n
  · obtain ⟨n, hn⟩ := hn
    rw [FloerAnalysis.Orientation.diskSign_eq o hn,
      FloerAnalysis.Orientation.diskSign_eq o' (key h hn)]
  · have h' : ∀ n, ¬ o'.HasDiskSign J φ O n := fun n hn' => hn ⟨_, key h.symm hn'⟩
    push Not at hn
    simp [CoherentOrientation.diskSign, hn, h']

end

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)
  (hframe : ∀ ⦃x y : D.Generator⦄
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y),
    ∃ (J : D.StructurePath) (r : StripRep (D.genus + 1 - 1) D.SymProduct)
      (b : StripBorder (D.genus + 1 - 1)),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J ∧ r.IsOver φ ∧
        b.IsFraming (r.operator J) (stripSections (D.genus + 1 - 1))
          (stripTargets (D.genus + 1 - 1)) (stripForms (D.genus + 1 - 1)))
  (hratio : ∀ (or or₂ : D.Orientations) ⦃x y : D.Generator⦄
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y),
    ∃ ε : ℤˣ, HasSignRatio or or₂ φ ε)
  (hmul : ∀ (or or₂ : D.Orientations) ⦃x y z : D.Generator⦄
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y)
    (φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (y : D.SymProduct) z)
    (ε ε' : ℤˣ), HasSignRatio or or₂ φ ε → HasSignRatio or or₂ φ' ε' →
      HasSignRatio (x := x) (y := z) or or₂ (juxtapose φ φ') (ε * ε'))
  (hconst : ∀ (or or₂ : D.Orientations) ⦃x : D.Generator⦄
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x)
    (f : D.Surface → ℤ) (c : ℤ), FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p = c) →
      HasSignRatio or or₂ φ 1)

include hframe hratio hmul hconst

/-- Equivalent systems agree over every class from a generator to itself. -/
theorem hasSignRatio_eq_one_of_areEquivalent {or or₂ : D.Orientations} {G : Set D.Generator}
    (h : D.AreEquivalent or or₂ G) {x : D.Generator} (hx : x ∈ G)
    {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x}
    {ε : ℤˣ} (hψ : HasSignRatio or or₂ ψ ε) : ε = 1 := by
  obtain ⟨f, hf⟩ := exists_isDomain ψ
  obtain ⟨φ, c, hφ, hφd⟩ := exists_comparedClass D x (isPeriodicDomain_domain D hf)
  obtain ⟨δ, hδ⟩ := hratio or or₂ φ
  obtain rfl : δ = 1 := by
    obtain ⟨J, r, b, hJ, hr, hb⟩ := hframe φ
    refine (hδ J r hJ hr).unique (isRatioAt_of_framing hJ hr hb ?_) hJ hr hb
    rw [Units.val_one, one_mul]
    exact (h x hx φ J r b hφ hJ hr hb).symm
  exact hasSignRatio_eq_of_isDomain D hframe hratio hmul hconst ψ hf hφd
    (c := f D.basepoint - c) (fun p _ => by ring) hψ hδ

/-- **Equivalent systems differ by signs of the generators.** -/
theorem exists_signs_of_areEquivalent {or or₂ : D.Orientations} {G : Set D.Generator}
    (hjoin : ∀ x ∈ G, ∀ y ∈ G, Nonempty (WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) y))
    (h : D.AreEquivalent or or₂ G) :
    ∃ e : D.Generator → ℤˣ, ∀ x ∈ G, ∀ y ∈ G, ∀ φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) y, HasSignRatio or or₂ φ (e x * e y) := by
  classical
  rcases G.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, fun x hx => absurd hx (notMem_empty x)⟩
  let e : D.Generator → ℤˣ := fun y =>
    if hy : y ∈ G then (hratio or or₂ (hjoin x₀ hx₀ y hy).some).choose else 1
  have he : ∀ y (hy : y ∈ G), HasSignRatio or or₂ (hjoin x₀ hx₀ y hy).some (e y) := fun y hy => by
    simp only [e, dif_pos hy]
    exact (hratio or or₂ _).choose_spec
  have one := @hasSignRatio_eq_one_of_areEquivalent
  refine ⟨e, fun x hx y hy φ => ?_⟩
  obtain ⟨ε, hε⟩ := hratio or or₂ φ
  obtain ⟨u, hu⟩ := hratio or or₂ (hjoin y hy x₀ hx₀).some
  have h1 : e y * u = 1 :=
    one D hframe hratio hmul hconst h hx₀ (hmul _ _ _ _ _ _ (he y hy) hu)
  have h2 : e x * ε * u = 1 :=
    one D hframe hratio hmul hconst h hx₀ (hmul _ _ _ _ _ _ (hmul _ _ _ _ _ _ (he x hx) hε) hu)
  have h3 : e x * ε = e y := mul_right_cancel (h2.trans h1.symm)
  rwa [← h3, ← mul_assoc, Int.units_mul_self, one_mul]

/-- **Equivalent systems give isomorphic homology**, for every path and flavour. -/
theorem nonempty_integralHomology_equiv_of_areEquivalent {or or₂ : D.Orientations}
    {G : Set D.Generator}
    (hjoin : ∀ x ∈ G, ∀ y ∈ G, Nonempty (WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) y))
    (h : D.AreEquivalent or or₂ G) (J : D.StructurePath) (f : Flavour) :
    Nonempty (D.integralHomology or J f G ≃ₗ[ℤ[X]] D.integralHomology or₂ J f G) := by
  obtain ⟨e, he⟩ := exists_signs_of_areEquivalent D hframe hratio hmul hconst hjoin h
  refine FlavourLevels.nonempty_linearEquiv_of_units (Equiv.refl G) (fun x => e x.1) fun x y n => ?_
  have hd := fun φ O => (he x.1 x.2 y.1 y.2 φ).diskSign_eq J O
  have hc : AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint J x.1.1 y.1.1
      (fun φ O => CoherentOrientation.diskSign or₂ J φ O) n =
      (e x.1 * e y.1 : ℤˣ) *
        AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint J x.1.1 y.1.1
        (fun φ O => CoherentOrientation.diskSign or J φ O) n := by
    simp only [AnalyticDiagram.integralHomology.count]
    split_ifs
    · simp
    · rw [mul_finsum]
      refine finsum_congr fun φ => ?_
      split_ifs
      · exact (finsum_congr fun O => finsum_congr fun _ => hd φ O).trans
          (mul_finsum_mem _ _).symm
      · simp
  refine (congrArg (_ * ·) hc).trans ?_
  rw [← mul_assoc, ← Units.val_mul, ← mul_assoc, Int.units_mul_self, one_mul, mul_comm]

end FurtherProofs.DInvariant.FloerAnalysis.Orientation

end
