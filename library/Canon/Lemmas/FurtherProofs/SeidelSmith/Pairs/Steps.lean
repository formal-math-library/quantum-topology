import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Invariance
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CoreFrame
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Linked
import Canon.SymplecticKhovanov.Invariant.SpherePower

/-!
# Steps between pairs of submanifolds

The Floer cohomology of two graded Lagrangian products of spheres does not change under isotopies,
under diffeomorphisms, and when a core replaces the pair.  With signs, and with the action of a
smooth function on the manifold, the same steps are used, so the pairs that they connect are
described once.

## Main definitions

* `SeidelSmith.MarkedPair`: two subsets of a manifold with structures, degrees and a function.
* `SeidelSmith.IsSpherePair`, `SeidelSmith.IsPotentialPair`: regular pairs of products of spheres.
* `SeidelSmith.IsPairOf`: the regular pairs of two given graded submanifolds.
* `SeidelSmith.MarkedPair.IsSame`: pairs that are connected by the steps.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov HeegaardFloer Set
open SymplecticKhovanov (IsSpherePower)
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

/-- Two subsets of a manifold with a path of almost complex structures, degrees of their common
points, and a function on the manifold. -/
structure MarkedPair (T : Type) where
  dim : ℕ
  space : Type
  [topologicalSpace : TopologicalSpace space]
  [chartedSpace : ChartedSpace (Fin dim → ℂ) space]
  [isManifold : IsManifold 𝓘(ℝ, Fin dim → ℂ) ∞ space]
  path : EndomorphismPath 𝓘(ℝ, Fin dim → ℂ) space
  fst : Set space
  snd : Set space
  degree : space → ℤ
  mark : space → T

section Pairs

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {M : Type}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- A regular pair of graded exact Lagrangian submanifolds that are products of `n` two-spheres. -/
structure IsSpherePair (n : ℕ) (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) (L₀ : Set E) (a₀ : E → ℝ) (L₁ : Set E)
    (a₁ : E → ℝ) (ι : M → E) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (deg : M → ℤ) : Prop extends
    IsRegularPair (range ι) L₀ a₀ L₁ a₁ ι J deg where
  dim_eq : d = 2 * n
  isVolumeFormOn : IsVolumeFormOn (range ι) η
  isGradedLagrangian_fst : IsGradedLagrangian (range ι) η L₀ a₀
  isGradedLagrangian_snd : IsGradedLagrangian (range ι) η L₁ a₁
  isSpherePower_fst : IsSpherePower n L₀
  isSpherePower_snd : IsSpherePower n L₁

/-- A regular pair of graded products of `n` two-spheres that are exact for the potential `Ψ`, with
structures that are tamed by its Kähler form. -/
structure IsPotentialPair (n : ℕ) (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) (Ψ : E → ℝ) (L₀ : Set E) (a₀ : E → ℝ)
    (L₁ : Set E) (a₁ : E → ℝ) (ι : M → E) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (deg : M → ℤ) :
    Prop where
  dim_eq : d = 2 * n
  isKahlerEmbedding : IsKahlerEmbedding (d := d) ι
  isVolumeFormOn : IsVolumeFormOn (range ι) η
  contDiff : ContDiff ℝ ∞ Ψ
  levi_pos : ∀ y ∈ range ι, ∀ v ∈ tangent (range ι) y, v ≠ 0 → 0 < levi Ψ y v
  flat : ∃ R : ℝ, ∀ y ∈ range ι, R ≤ ‖y‖ → Ψ y = ‖y‖ ^ 2 / 4
  subset_fst : L₀ ⊆ range ι
  subset_snd : L₁ ⊆ range ι
  isSubmanifold_fst : HigherBord.IsSubmanifold d L₀
  isSubmanifold_snd : HigherBord.IsSubmanifold d L₁
  isExactFor_fst : IsExactFor Ψ L₀
  isExactFor_snd : IsExactFor Ψ L₁
  isGrading_fst : IsGrading η L₀ a₀
  isGrading_snd : IsGrading η L₁ a₁
  isSpherePower_fst : IsSpherePower n L₀
  isSpherePower_snd : IsSpherePower n L₁
  inf_eq_bot : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥
  isTamedFor : ∃ C, IsCompact C ∧ IsTamedFor ι Ψ C J
  isRegularFor : IsRegularFor J (ι ⁻¹' L₀) (ι ⁻¹' L₁)
  hasAngleDegree : ∀ x, ι x ∈ L₀ ∩ L₁ → HasAngleDegree (range ι) (ι x) (tangent L₀ (ι x))
    (a₀ (ι x)) (tangent L₁ (ι x)) (a₁ (ι x)) (deg x)

/-- `P` is a regular pair of `A` and a submanifold to which `B` is joined in `Y`, with the mark
`v`. -/
inductive IsPairOf {T : Type} (n : ℕ) (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) (Y A : Set E) (a : E → ℝ)
    (B : Set E) (b : E → ℝ) (v : E → T) : MarkedPair T → Prop
  | mk {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
      [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] {ι : M → E} {B' : Set E}
      {b' : E → ℝ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {deg : M → ℤ} (hY : range ι = Y)
      (hB : AreJoined η (fun _ => Y) B b B' b') (h : IsSpherePair n η A a B' b' ι J deg) :
      IsPairOf n η Y A a B b v ⟨d, M, J, ι ⁻¹' A, ι ⁻¹' B', deg, v ∘ ι⟩

end Pairs

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The two pairs are connected by isotopies, diffeomorphisms and cores, and by homotopies of the
marks through functions with values in `S`.  Degrees of the first pair are moved by the integer. -/
inductive MarkedPair.IsSame (S : Set T) : MarkedPair T → MarkedPair T → ℤ → Prop
  | symm {P Q : MarkedPair T} {c : ℤ} (h : IsSame S P Q c) : IsSame S Q P (-c)
  | trans {P Q R : MarkedPair T} {c c' : ℤ} (h : IsSame S P Q c) (h' : IsSame S Q R c') :
      IsSame S P R (c' + c)
  /-- An isotopy of the second submanifold, with other structures and a homotopy of the mark. -/
  | isotopy {E W M : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {d n : ℕ}
      [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
      [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {G : E → W} {ι : M → E}
      {L₀ L₁ L₁' : Set E} {a₀ a₁ a₁' : E → ℝ} {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
      {deg deg' : M → ℤ} (hY : IsRegularFibre G (range ι))
      (h : IsSpherePair n η L₀ a₀ L₁ a₁ ι J deg) (h' : IsSpherePair n η L₀ a₀ L₁' a₁' ι J' deg')
      (hL : AreJoined η (fun _ => range ι) L₁ a₁ L₁' a₁') {v : ℝ × M → T}
      (hv : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, T) ∞ v) (hS : ∀ p, v p ∈ S) :
      IsSame S ⟨d, M, J, ι ⁻¹' L₀, ι ⁻¹' L₁, deg, fun x => v (0, x)⟩
        ⟨d, M, J', ι ⁻¹' L₀, ι ⁻¹' L₁', deg', fun x => v (1, x)⟩ 0
  /-- A diffeomorphism that carries the structures to each other near the discs. -/
  | diffeomorph {E E' M M' : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E] [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
      [FiniteDimensional ℂ E'] {d n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
      [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [TopologicalSpace M']
      [ChartedSpace (Fin d → ℂ) M'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M']
      [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M'] {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
      {η' : E' → E' [⋀^Fin d]→ₗ[ℂ] ℂ} {ι : M → E} {ι' : M' → E'} {L₀ L₁ : Set E}
      {L₀' L₁' : Set E'} {a₀ a₁ : E → ℝ} {a₀' a₁' : E' → ℝ}
      {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M'}
      {deg : M → ℤ} {deg' : M' → ℤ} (h : IsSpherePair n η L₀ a₀ L₁ a₁ ι J deg)
      (h' : IsSpherePair n η' L₀' a₀' L₁' a₁' ι' J' deg')
      (e : M ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ M') {O : Set M} (hO : IsOpen O)
      (hJ : IntertwinesOn e O J J') (h₀ : e '' (ι ⁻¹' L₀) = ι' ⁻¹' L₀')
      (h₁ : e '' (ι ⁻¹' L₁) = ι' ⁻¹' L₁') (hO₀ : ι ⁻¹' L₀ ⊆ O) (hO₁ : ι ⁻¹' L₁ ⊆ O)
      (hc : ContainsDiscs J (ι ⁻¹' L₀) (ι ⁻¹' L₁) O)
      (hc' : ContainsDiscs J' (ι' ⁻¹' L₀') (ι' ⁻¹' L₁') (e '' O))
      (hdeg : ∀ x ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁, deg' (e x) = deg x) {v : M' → T}
      (hv : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, T) ∞ v) (hS : ∀ p, v p ∈ S) :
      IsSame S ⟨d, M, J, ι ⁻¹' L₀, ι ⁻¹' L₁, deg, v ∘ e⟩
        ⟨d, M', J', ι' ⁻¹' L₀', ι' ⁻¹' L₁', deg', v⟩ 0
  /-- A diffeomorphism that carries the structures to each other. -/
  | transport {E M M' : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E] {d n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
      [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [TopologicalSpace M']
      [ChartedSpace (Fin d → ℂ) M'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M']
      {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {ι : M → E} {L₀ L₁ : Set E} {a₀ a₁ : E → ℝ}
      {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M'}
      {deg : M → ℤ} {deg' : M' → ℤ} (h : IsSpherePair n η L₀ a₀ L₁ a₁ ι J deg)
      (e : M ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ M') (hJ : IntertwinesOn e univ J J')
      (hdeg : ∀ x ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁, deg' (e x) = deg x) {v : M' → T}
      (hv : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, T) ∞ v) (hS : ∀ p, v p ∈ S) :
      IsSame S ⟨d, M, J, ι ⁻¹' L₀, ι ⁻¹' L₁, deg, v ∘ e⟩
        ⟨d, M', J', e '' (ι ⁻¹' L₀), e '' (ι ⁻¹' L₁), deg', v⟩ 0
  /-- The core of two submanifolds that are exact for a potential. -/
  | core {E F Z X : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {m d n n' : ℕ}
      [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z]
      [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
      [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
      {η' : E → E [⋀^Fin m]→ₗ[ℂ] ℂ} {η : F → F [⋀^Fin d]→ₗ[ℂ] ℂ} {Ψ : F → ℝ} {ι' : Z → E}
      {ι : X → F} {A B : Set E} {a₀ a₁ : E → ℝ} {K₀ K₁ : Set F} {b₀ b₁ : F → ℝ}
      {J' : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
      {deg' : Z → ℤ} {deg : X → ℤ} (h : IsPotentialPair n' η Ψ K₀ b₀ K₁ b₁ ι J deg)
      (h' : IsSpherePair n η' A a₀ B a₁ ι' J' deg') {j : C(Z, X)} {π : X → Z} {a : X → ℂ}
      {V : Set X} (hc : IsCore m d j π a V (ι ⁻¹' K₀) (ι ⁻¹' K₁))
      (hJ : IsCoreFor J' J j π a V (ι ⁻¹' K₀) (ι ⁻¹' K₁))
      {ν : Z → (Fin 4 → ℂ) →L[ℂ] (Fin d → ℂ) × (Fin 2 → ℂ)}
      (hν : IsCoreFrame m d j π a V (ι ⁻¹' K₀) (ι ⁻¹' K₁) ν)
      (hπ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x (w : Fin d → ℂ),
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π x w : Fin m → ℂ) = 0 → J s x w = Complex.I • w)
      (hV : ContainsDiscs J (ι ⁻¹' K₀) (ι ⁻¹' K₁) V) (hA : ∀ ζ, ι (j ζ) ∈ K₀ ↔ ι' ζ ∈ A)
      (hB : ∀ ζ, ι (j ζ) ∈ K₁ ↔ ι' ζ ∈ B) {c : ℤ}
      (hdeg : ∀ ζ, ι' ζ ∈ A ∩ B → deg (j ζ) = deg' ζ + c) {v : X → T}
      (hv : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, T) ∞ v) (hS : ∀ p, v p ∈ S) :
      IsSame S ⟨d, X, J, ι ⁻¹' K₀, ι ⁻¹' K₁, deg, v⟩
        ⟨m, Z, J', ι' ⁻¹' A, ι' ⁻¹' B, deg', v ∘ j⟩ c

end SeidelSmith
