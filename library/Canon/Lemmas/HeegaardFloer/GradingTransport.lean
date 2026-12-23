/-
The gradings of the Heegaard Floer complexes of two diagrams whose generators and classes of
disks correspond, and of two models of a symmetric product under a biholomorphism.
-/
import Canon.Lemmas.HeegaardFloer.ComplexTransport

/-!
# The gradings of the Floer complexes under a correspondence of two diagrams

Let two diagrams be given, each in a model of a symmetric product of a Riemann surface, with a
bijection `g` of their generators and bijections `E` of their classes of Whitney disks.  When
corresponding classes have the same Maslov indices, the same number of unparametrised
holomorphic disks and the same multiplicities at the basepoints, the differentials `∂⁻` and the
differentials of the hat complexes of the two diagrams are conjugate by the bijection of the
generators.  So the Maslov pieces, the cycles and the boundaries of the two complexes
correspond, and the hat homology of the one diagram in a bidegree is isomorphic to that of the
other for the corresponding gradings.  Hence a pair of functions on the generators of the
second diagram is a Maslov grading and an Alexander multi-grading exactly when the
corresponding functions on the generators of the first diagram are, and the hat homology
has the same dimensions for the two diagrams.

A biholomorphism `Ψ` of two models `q : S^d → X` and `q' : S^d → X'` of the symmetric product of
one surface, with `Ψ ∘ q = q'`, that carries a path `J` of almost complex structures on `X` to a
path `J'` on `X'` gives such a correspondence, for the same curves and basepoints.

## Main definitions

* `HeegaardFloer.ComplexTransport.MatchesDisks`: corresponding classes have the same Maslov
  indices and the same number of holomorphic disks.
* `HeegaardFloer.ComplexTransport.MatchesMultiplicity`: corresponding classes have the same
  multiplicities at a pair of points.

## Main results

* `HeegaardFloer.ComplexTransport.bigradedHomologyEquiv`: conjugate differentials have
  isomorphic homology in every bidegree.
* `HeegaardFloer.ComplexTransport.minusDifferential_model_domLCongr_of_matchesDisks`,
  `HeegaardFloer.ComplexTransport.hatFloerDifferential_domLCongr_of_matchesDisks`: the
  differentials of two matched diagrams are conjugate.
* `HeegaardFloer.ComplexTransport.isGrading_model_iff_of_matchesDisks`: the gradings of two
  matched diagrams correspond.
* `HeegaardFloer.ComplexTransport.hatLinkHomologyEquivOfMatchesDisks`: the hat homology
  is isomorphic in every bidegree for two matched diagrams.
* `HeegaardFloer.ComplexTransport.matchesDisks_classEquiv`,
  `HeegaardFloer.ComplexTransport.matchesMultiplicity_classEquiv`: a biholomorphism of two
  models over the quotient maps matches the disks and the multiplicities.
* `HeegaardFloer.ComplexTransport.hatFloerDifferential_domLCongr`,
  `HeegaardFloer.ComplexTransport.isGrading_model_iff`,
  `HeegaardFloer.ComplexTransport.hatLinkHomologyEquiv`,
  `HeegaardFloer.ComplexTransport.finrank_hatLinkHomology_model`: the differentials of the
  hat complexes, the gradings and the bigraded hat homology of two models
  that correspond under a biholomorphism.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer
namespace ComplexTransport

open ModuliTransport MaslovTransport

section Algebra

variable {l : ℕ} {G G' : Type*} (g : G ≃ G')

/-- For two endomorphisms that correspond under a linear isomorphism, an element is a boundary
exactly when its image is a boundary. -/
theorem map_mem_range_iff {R V V' : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid V'] [Module R V'] (L : V ≃ₗ[R] V') {δ : V →ₗ[R] V} {δ' : V' →ₗ[R] V'}
    (h : ∀ c, δ' (L c) = L (δ c)) (c : V) :
    L c ∈ LinearMap.range δ' ↔ c ∈ LinearMap.range δ := by
  constructor
  · rintro ⟨b', hb'⟩
    refine ⟨L.symm b', L.injective ?_⟩
    rw [← h, L.apply_symm_apply, hb']
  · rintro ⟨b, rfl⟩
    exact ⟨L b, h b⟩

/-- A bijection of the generators carries the Maslov pieces of the free module to the Maslov
pieces for the corresponding grading. -/
theorem domLCongr_mem_maslovPiece_iff (M' : G' → ℤ) (n : ℤ)
    (c : G →₀ MvPolynomial (Fin l) (ZMod 2)) :
    Finsupp.domLCongr (R := MvPolynomial (Fin l) (ZMod 2)) g c ∈ maslovPiece M' n ↔
      c ∈ maslovPiece (M' ∘ g) n := by
  have hmap : (maslovPiece (l := l) (M' ∘ g) n).map
      (Finsupp.domLCongr (R := MvPolynomial (Fin l) (ZMod 2)) (M := MvPolynomial (Fin l) (ZMod 2))
        g : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →+ (G' →₀ MvPolynomial (Fin l) (ZMod 2))) =
      maslovPiece M' n := by
    unfold maslovPiece
    rw [AddMonoidHom.map_closure]
    congr 1
    ext c'
    constructor
    · rintro ⟨_, ⟨x, m, hm, rfl⟩, rfl⟩
      exact ⟨g x, m, hm, Finsupp.domLCongr_single (R := MvPolynomial (Fin l) (ZMod 2)) g x _⟩
    · rintro ⟨x', m, hm, rfl⟩
      refine ⟨_, ⟨g.symm x', m, ?_, rfl⟩, ?_⟩
      · rwa [Function.comp_apply, g.apply_symm_apply]
      · exact (Finsupp.domLCongr_single (R := MvPolynomial (Fin l) (ZMod 2)) g _ _).trans
          (by rw [g.apply_symm_apply])
  rw [← hmap]
  exact AddSubgroup.mem_map_iff_mem
    (Finsupp.domLCongr (R := MvPolynomial (Fin l) (ZMod 2)) g).injective

/-- A bijection of the generators carries the chains of a bidegree to the chains of this
bidegree for the corresponding gradings. -/
theorem map_bigradedPiece (M' : G' → ℤ) (A' : G' → Fin l → ℚ) (n : ℤ) (s : Fin l → ℚ) :
    (bigradedPiece (M' ∘ g) (A' ∘ g) n s).map
        (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) g).toLinearMap =
      bigradedPiece M' A' n s := by
  ext c'
  simp only [Submodule.mem_map, bigradedPiece, Finsupp.mem_supported]
  constructor
  · rintro ⟨c, hc, rfl⟩ x' hx'
    have h1 : g.symm x' ∈ c.support := by
      simpa [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
        using hx'
    simpa using hc h1
  · intro hc'
    refine ⟨(Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) g).symm c', fun x hx => ?_,
      LinearEquiv.apply_symm_apply _ c'⟩
    have h1 : g x ∈ c'.support := by
      simpa [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
        using hx
    simpa using hc' h1

variable {δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
  {δ' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
  (h : ∀ c, δ' (Finsupp.domLCongr (R := ZMod 2) g c) = Finsupp.domLCongr (R := ZMod 2) g (δ c))

include h in
/-- For two differentials that correspond under a bijection of the generators, the bijection
carries the cycles of a bidegree to the cycles of this bidegree. -/
theorem map_bigradedPiece_inf_ker (M' : G' → ℤ) (A' : G' → Fin l → ℚ) (n : ℤ) (s : Fin l → ℚ) :
    (bigradedPiece (M' ∘ g) (A' ∘ g) n s ⊓ LinearMap.ker δ).map
        (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) g).toLinearMap =
      bigradedPiece M' A' n s ⊓ LinearMap.ker δ' := by
  rw [Submodule.map_inf _ (LinearEquiv.injective _), map_bigradedPiece]
  congr 1
  ext c'
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hc0 : δ c = 0 := hc
    exact LinearMap.mem_ker.2 ((h c).trans (by rw [hc0, map_zero]))
  · intro hc'
    have hc0 : δ' c' = 0 := hc'
    have h1 : δ ((Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) g).symm c') = 0 := by
      apply (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) g).injective
      rw [← h, LinearEquiv.apply_symm_apply, hc0, map_zero]
    exact ⟨(Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) g).symm c', h1,
      LinearEquiv.apply_symm_apply _ c'⟩

/-- For two differentials that correspond under a bijection of the generators, the homology in
a bidegree for the one is isomorphic to the homology in this bidegree for the other, with the
corresponding gradings. -/
noncomputable def bigradedHomologyEquiv (M' : G' → ℤ) (A' : G' → Fin l → ℚ) (n : ℤ)
    (s : Fin l → ℚ) :
    bigradedHomology δ (M' ∘ g) (A' ∘ g) n s ≃ₗ[ZMod 2] bigradedHomology δ' M' A' n s :=
  Submodule.Quotient.equiv _ _
    (LinearEquiv.ofSubmodules (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) g) _ _
      (map_bigradedPiece_inf_ker g h M' A' n s)) <| by
    ext c'
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · rintro ⟨c, ⟨b, hb, hbc⟩, rfl⟩
      refine ⟨Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) g b, ?_, ?_⟩
      · rw [← map_bigradedPiece g M' A' (n + 1) s]
        exact Submodule.mem_map_of_mem hb
      · rw [h, hbc]
        rfl
    · rintro ⟨b', hb', hbc'⟩
      rw [← map_bigradedPiece g M' A' (n + 1) s] at hb'
      obtain ⟨b, hb, rfl⟩ := hb'
      refine ⟨(LinearEquiv.ofSubmodules (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) g) _ _
        (map_bigradedPiece_inf_ker g h M' A' n s)).symm c', ⟨b, hb, ?_⟩,
        LinearEquiv.apply_symm_apply _ c'⟩
      apply (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) g).injective
      rw [← h]
      exact hbc'.trans (congrArg Subtype.val (LinearEquiv.apply_symm_apply
        (LinearEquiv.ofSubmodules (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) g) _ _
          (map_bigradedPiece_inf_ker g h M' A' n s)) c')).symm

end Algebra

section Correspondence

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] {d l : ℕ} {X X' : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
  {q : (Fin d → S) → X} {q' : (Fin d → S') → X'} {a b : Fin d → Set S} {a' b' : Fin d → Set S'}
  {g : ↥(torus.model q a ∩ torus.model q b) ≃ ↥(torus.model q' a' ∩ torus.model q' b')}
  (E : ∀ x y : ↥(torus.model q a ∩ torus.model q b),
    WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X) ≃
      WhitneyClass (torus.model q' a') (torus.model q' b') (g x : X') (g y : X'))
  (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (J' : ℝ → ∀ x : X', TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The bijection `g` of the generators of two diagrams and the bijections `E` of their classes
of Whitney disks *match the disks* for the paths `J`, `J'` of almost complex structures:
corresponding classes have the same Maslov indices and the same number of unparametrised
holomorphic disks. -/
def MatchesDisks : Prop :=
  ∀ (x y : ↥(torus.model q a ∩ torus.model q b))
    (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)),
    (∀ μ, HasClassMaslovIndex q' a' b' (E x y φ) μ ↔ HasClassMaslovIndex q a b φ μ) ∧
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J' (torus.model q' a') (torus.model q' b')
        (g x : X') (g y : X') (E x y φ)).ncard =
        (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) (x : X)
          (y : X) φ).ncard

/-- The bijections `E` of the classes of Whitney disks of two diagrams *match the
multiplicities* at the point `p` of the first surface and the point `p'` of the second:
corresponding classes have the same multiplicities there. -/
def MatchesMultiplicity (p : S) (p' : S') : Prop :=
  ∀ (x y : ↥(torus.model q a ∩ torus.model q b))
    (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)) (n : ℤ),
    HasClassMultiplicity q' a' b' p' (E x y φ) n ↔ HasClassMultiplicity q a b p φ n

variable {E J J'} (h : MatchesDisks E J J')

include h in
/-- For two diagrams whose disks are matched, the count of holomorphic disks of Maslov index
one between two generators is the count between the corresponding generators, for
corresponding conditions on the classes. -/
theorem diskCount_eq_of_matchesDisks (x y : ↥(torus.model q a ∩ torus.model q b))
    {P : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X) → Prop}
    {P' : WhitneyClass (torus.model q' a') (torus.model q' b') (g x : X') (g y : X') → Prop}
    (hP : ∀ φ, P' (E x y φ) ↔ P φ) :
    diskCount q' a' b' J' (g x : X') (g y : X') P' = diskCount q a b J (x : X) (y : X) P := by
  unfold diskCount
  refine (finsum_comp_equiv (E x y)).symm.trans (finsum_congr fun φ => ?_)
  simp only [(h x y φ).2]
  classical
  exact if_congr (and_congr ((h x y φ).1 1) (hP φ)) rfl rfl

variable {w z : Fin l → S} {w' z' : Fin l → S'} (hw : ∀ i, MatchesMultiplicity E (w i) (w' i))
  (hz : ∀ i, MatchesMultiplicity E (z i) (z' i))

include h hw in
/-- For two diagrams whose disks are matched, with matched multiplicities at the basepoints
`w_i`, the differentials `∂⁻` are conjugate by the bijection of the generators. -/
theorem minusDifferential_model_domLCongr_of_matchesDisks
    (v : ↥(torus.model q a ∩ torus.model q b) →₀ MvPolynomial (Fin l) (ZMod 2)) :
    minusDifferential.model q' a' b' w' J'
        ((Finsupp.domLCongr g :
          (_ →₀ MvPolynomial (Fin l) (ZMod 2)) ≃ₗ[MvPolynomial (Fin l) (ZMod 2)] _) v) =
      (Finsupp.domLCongr g :
        (_ →₀ MvPolynomial (Fin l) (ZMod 2)) ≃ₗ[MvPolynomial (Fin l) (ZMod 2)] _)
        (minusDifferential.model q a b w J v) := by
  unfold minusDifferential.model
  refine linearCombination_domLCongr g (fun x y => ?_) v
  refine finsum_congr fun m => congrArg (MvPolynomial.monomial m) ?_
  exact diskCount_eq_of_matchesDisks h x y fun φ =>
    and_congr (forall_congr' fun μ => imp_congr ((h x y φ).1 μ) Iff.rfl)
      (forall₂_congr fun i n => iff_congr (hw i x y φ n) Iff.rfl)

include h hw hz in
/-- For two diagrams whose disks are matched, with matched multiplicities at the basepoints,
the differentials of the hat complexes are conjugate by the bijection of the generators. -/
theorem hatFloerDifferential_domLCongr_of_matchesDisks
    (v : ↥(torus.model q a ∩ torus.model q b) →₀ ZMod 2) :
    hatFloerDifferential q' a' b' w' z' J' (Finsupp.domLCongr (R := ZMod 2) g v) =
      Finsupp.domLCongr (R := ZMod 2) g (hatFloerDifferential q a b w z J v) := by
  unfold hatFloerDifferential
  refine linearCombination_domLCongr g (fun x y => ?_) v
  exact diskCount_eq_of_matchesDisks h x y fun φ =>
    and_congr (forall_congr' fun μ => imp_congr ((h x y φ).1 μ) Iff.rfl) (forall_congr' fun i =>
      and_congr (forall_congr' fun n => iff_congr (hw i x y φ n) Iff.rfl)
        (forall_congr' fun n => iff_congr (hz i x y φ n) Iff.rfl))

include h hw hz in
/-- For two diagrams whose disks are matched, with matched multiplicities at the basepoints, a
pair of functions on the generators of the second diagram is a Maslov grading and an Alexander
multi-grading exactly when the corresponding functions on the generators of the first diagram
are. -/
theorem isGrading_model_iff_of_matchesDisks {r : ℕ} (comp : Fin l → Fin r)
    (M' : ↥(torus.model q' a' ∩ torus.model q' b') → ℤ)
    (A' : ↥(torus.model q' a' ∩ torus.model q' b') → Fin r → ℚ) :
    IsGrading.model q' a' b' w' z' J' comp M' A' ↔
      IsGrading.model q a b w z J comp (M' ∘ g) (A' ∘ g) := by
  have hm := minusDifferential_model_domLCongr_of_matchesDisks h hw
  have hh := hatFloerDifferential_domLCongr_of_matchesDisks h hw hz
  have hcl : ∀ {x y : ↥(torus.model q a ∩ torus.model q b)}
      (φ' : WhitneyClass (torus.model q' a') (torus.model q' b') (g x : X') (g y : X')),
      ∃ φ, E x y φ = φ' := fun φ' => (E _ _).surjective φ'
  unfold IsGrading.model
  refine and_congr ⟨fun H x y φ μ nw h1 h2 => ?_, fun H x' y' φ' μ nw h1 h2 => ?_⟩
    (and_congr ⟨fun H x y φ j nw nz h1 h2 => ?_, fun H x' y' φ' j nw nz h1 h2 => ?_⟩
      (and_congr ⟨?_, ?_⟩ (and_congr ⟨fun H n hn c hc hc0 => ?_, fun H n hn c' hc' hc0 => ?_⟩
        (forall_congr' fun s => ?_))))
  · exact H (g x) (g y) (E x y φ) μ nw (((h x y φ).1 μ).2 h1) fun i => (hw i x y φ _).2 (h2 i)
  · obtain ⟨x, rfl⟩ := g.surjective x'
    obtain ⟨y, rfl⟩ := g.surjective y'
    obtain ⟨φ, rfl⟩ := hcl φ'
    exact H x y φ μ nw (((h x y φ).1 μ).1 h1) fun i => (hw i x y φ _).1 (h2 i)
  · exact H (g x) (g y) (E x y φ) j nw nz (fun i hi => (hw i x y φ _).2 (h1 i hi))
      fun i hi => (hz i x y φ _).2 (h2 i hi)
  · obtain ⟨x, rfl⟩ := g.surjective x'
    obtain ⟨y, rfl⟩ := g.surjective y'
    obtain ⟨φ, rfl⟩ := hcl φ'
    exact H x y φ j nw nz (fun i hi => (hw i x y φ _).1 (h1 i hi))
      fun i hi => (hz i x y φ _).1 (h2 i hi)
  · rintro ⟨c', hc', hc0, hcr⟩
    obtain ⟨c, rfl⟩ := (Finsupp.domLCongr (R := MvPolynomial (Fin l) (ZMod 2)) g).surjective c'
    refine ⟨c, (domLCongr_mem_maslovPiece_iff _ M' 0 c).1 hc', ?_, fun hr => hcr ?_⟩
    · apply (Finsupp.domLCongr (R := MvPolynomial (Fin l) (ZMod 2)) g).injective
      rw [← hm, hc0, map_zero]
    · exact (map_mem_range_iff _ hm c).2 hr
  · rintro ⟨c, hc, hc0, hcr⟩
    refine ⟨_, (domLCongr_mem_maslovPiece_iff _ M' 0 c).2 hc, ?_, fun hr => hcr ?_⟩
    · rw [hm, hc0, map_zero]
    · exact (map_mem_range_iff _ hm c).1 hr
  · refine (map_mem_range_iff _ hm c).1 (H n hn _ ((domLCongr_mem_maslovPiece_iff _ M' n c).2 hc)
      ?_)
    rw [hm, hc0, map_zero]
  · obtain ⟨c, rfl⟩ := (Finsupp.domLCongr (R := MvPolynomial (Fin l) (ZMod 2)) g).surjective c'
    refine (map_mem_range_iff _ hm c).2 (H n hn c ((domLCongr_mem_maslovPiece_iff _ M' n c).1 hc')
      ?_)
    apply (Finsupp.domLCongr (R := MvPolynomial (Fin l) (ZMod 2)) g).injective
    rw [← hm, hc0, map_zero]
  · have hrank : ∀ (n : ℤ) (t : Fin r → ℚ),
        Module.finrank (ZMod 2)
            (bigradedHomology (hatFloerDifferential q' a' b' w' z' J') M' A' n t) =
          Module.finrank (ZMod 2) (bigradedHomology (hatFloerDifferential q a b w z J)
            (M' ∘ g) (A' ∘ g) n t) := fun n t =>
      (bigradedHomologyEquiv g hh M' A' n t).finrank_eq.symm
    simp only [hrank]

include h hw hz in
/-- For two diagrams whose disks are matched, with matched multiplicities at the basepoints,
the hat homology is the same in every bidegree, for corresponding gradings. -/
noncomputable def hatLinkHomologyEquivOfMatchesDisks {r : ℕ}
    (M' : ↥(torus.model q' a' ∩ torus.model q' b') → ℤ)
    (A' : ↥(torus.model q' a' ∩ torus.model q' b') → Fin r → ℚ) (n : ℤ) (s : Fin r → ℚ) :
    hatLinkHomology.model q a b w z J (M' ∘ g) (A' ∘ g) n s ≃ₗ[ZMod 2]
      hatLinkHomology.model q' a' b' w' z' J' M' A' n s :=
  bigradedHomologyEquiv g (hatFloerDifferential_domLCongr_of_matchesDisks h hw hz) M' A' n s

end Correspondence

section Gradings

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d l : ℕ}
  {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [TopologicalSpace X']
  [ChartedSpace (Fin d → ℂ) X'] {q : (Fin d → S) → X} {q' : (Fin d → S) → X'}
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X']
  (Ψ : X ≃ₘ^ω⟮𝓘(ℂ, Fin d → ℂ), 𝓘(ℂ, Fin d → ℂ)⟯ X') (hq : ∀ p, Ψ (q p) = q' p)
  (a b : Fin d → Set S)
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J' : ℝ → ∀ x : X', TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  (h : Intertwines (realDiffeomorph Ψ) J J')

include h in
/-- A biholomorphism of two models of the symmetric product that commutes with the quotient
maps and carries the path `J` to the path `J'` matches the disks of the two models. -/
theorem matchesDisks_classEquiv :
    MatchesDisks (g := generatorEquiv Ψ.toEquiv hq a b)
      (fun x y => classEquiv Ψ.toHomeomorph hq a b (x : X) (y : X)) J J' :=
  fun x y φ => ⟨hasClassMaslovIndex_classEquiv_iff Ψ hq a b φ,
    ncard_unparametrizedModuli_classEquiv Ψ hq a b h (x : X) (y : X) φ⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X'] in
/-- A biholomorphism of two models of the symmetric product that commutes with the quotient
maps matches the multiplicities of the classes at every point of the surface. -/
theorem matchesMultiplicity_classEquiv (p : S) :
    MatchesMultiplicity (g := generatorEquiv Ψ.toEquiv hq a b)
      (fun x y => classEquiv Ψ.toHomeomorph hq a b (x : X) (y : X)) p p :=
  fun _ _ φ n => hasClassMultiplicity_classEquiv_iff Ψ.toHomeomorph hq a b p φ n

include h in
/-- The differential of the hat complex of a model of the symmetric product is carried to the
differential of another model by a biholomorphism of the models that commutes with the
quotient maps and carries the path `J` to the path `J'`. -/
theorem hatFloerDifferential_domLCongr (w z : Fin l → S)
    (v : ↥(torus.model q a ∩ torus.model q b) →₀ ZMod 2) :
    hatFloerDifferential q' a b w z J'
        (Finsupp.domLCongr (R := ZMod 2) (generatorEquiv Ψ.toEquiv hq a b) v) =
      Finsupp.domLCongr (R := ZMod 2) (generatorEquiv Ψ.toEquiv hq a b)
        (hatFloerDifferential q a b w z J v) :=
  hatFloerDifferential_domLCongr_of_matchesDisks (matchesDisks_classEquiv Ψ hq a b h)
    (fun i => matchesMultiplicity_classEquiv Ψ hq a b (w i))
    (fun i => matchesMultiplicity_classEquiv Ψ hq a b (z i)) v

include h in
/-- The gradings of the Heegaard Floer complex in two models of the symmetric product that
correspond under a biholomorphism commuting with the quotient maps and carrying the path `J` to
the path `J'`: a pair of functions on the generators of the second model is a Maslov grading
and an Alexander multi-grading exactly when the corresponding functions on the generators of
the first model are. -/
theorem isGrading_model_iff (w z : Fin l → S) {r : ℕ} (comp : Fin l → Fin r)
    (M' : ↥(torus.model q' a ∩ torus.model q' b) → ℤ)
    (A' : ↥(torus.model q' a ∩ torus.model q' b) → Fin r → ℚ) :
    IsGrading.model q' a b w z J' comp M' A' ↔
      IsGrading.model q a b w z J comp (M' ∘ generatorEquiv Ψ.toEquiv hq a b)
        (A' ∘ generatorEquiv Ψ.toEquiv hq a b) :=
  isGrading_model_iff_of_matchesDisks (matchesDisks_classEquiv Ψ hq a b h)
    (fun i => matchesMultiplicity_classEquiv Ψ hq a b (w i))
    (fun i => matchesMultiplicity_classEquiv Ψ hq a b (z i)) comp M' A'

include h in
/-- The hat homology is the same, in every bidegree, in two models of the symmetric product that
correspond under a biholomorphism commuting with the quotient maps and carrying the path `J` to
the path `J'`, for corresponding gradings. -/
noncomputable def hatLinkHomologyEquiv (w z : Fin l → S) {r : ℕ}
    (M' : ↥(torus.model q' a ∩ torus.model q' b) → ℤ)
    (A' : ↥(torus.model q' a ∩ torus.model q' b) → Fin r → ℚ) (n : ℤ) (s : Fin r → ℚ) :
    hatLinkHomology.model q a b w z J (M' ∘ generatorEquiv Ψ.toEquiv hq a b)
        (A' ∘ generatorEquiv Ψ.toEquiv hq a b) n s ≃ₗ[ZMod 2]
      hatLinkHomology.model q' a b w z J' M' A' n s :=
  hatLinkHomologyEquivOfMatchesDisks (matchesDisks_classEquiv Ψ hq a b h)
    (fun i => matchesMultiplicity_classEquiv Ψ hq a b (w i))
    (fun i => matchesMultiplicity_classEquiv Ψ hq a b (z i)) M' A' n s

include h in
/-- The hat homology has the same dimension, in every bidegree, in two models of the symmetric
product that correspond under a biholomorphism commuting with the quotient maps and carrying the
path `J` to the path `J'`, for corresponding gradings. -/
theorem finrank_hatLinkHomology_model (w z : Fin l → S) {r : ℕ}
    (M' : ↥(torus.model q' a ∩ torus.model q' b) → ℤ)
    (A' : ↥(torus.model q' a ∩ torus.model q' b) → Fin r → ℚ) (n : ℤ) (s : Fin r → ℚ) :
    Module.finrank (ZMod 2) (hatLinkHomology.model q' a b w z J' M' A' n s) =
      Module.finrank (ZMod 2) (hatLinkHomology.model q a b w z J
        (M' ∘ generatorEquiv Ψ.toEquiv hq a b) (A' ∘ generatorEquiv Ψ.toEquiv hq a b) n s) :=
  (hatLinkHomologyEquiv Ψ hq a b h w z M' A' n s).finrank_eq.symm

end Gradings

end ComplexTransport
end HeegaardFloer
