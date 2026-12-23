/-
Two systems of orientations of a sutured diagram have one difference.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Matching
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Difference.Laws
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.RealisedDomain

/-!
# Existence and uniqueness of the difference

On a balanced diagram on which every periodic domain is the domain of a class from each generator to
itself, two systems of orientations have at most one difference at the structure of a generator.
When classes join the generators of one structure, they have a difference.

## Main results

* `FurtherNotions.SuturedTransfer.isDifference_unique`: uniqueness.
* `FurtherNotions.SuturedTransfer.exists_isDifference_of_joined`: existence.
-/

open scoped Manifold ContDiff Topology
open Set Sutured Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open SurfaceFloerData (IsDifference)

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {or or' : T.Orientations}
  {δ δ' : γ.Spinc → C(OnePoint ((𝓡∂ 3).interior M), Circle) →* ℤˣ}

/-- **Uniqueness** at the structure of a generator at which every periodic domain is the domain of a
class. -/
theorem isDifference_unique (h : IsDifference or or' δ) (h' : IsDifference or or' δ')
    {x : D.Generator} {s : γ.Spinc} (hs : D.IsGeneratorSpinc x s)
    (hreal : ∀ P, IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) D.outerRegions P →
      ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x,
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ P) : δ s = δ' s := by
  ext1 η
  obtain ⟨P, hP⟩ := exists_isMapDomain D η
  obtain ⟨φ, hφ⟩ := hreal P hP.isPeriodicDomain
  exact SurfaceFloerData.hasSignRatio_unique (isDifference_iff.1 h x s hs φ P η hφ hP)
    (isDifference_iff.1 h' x s hs φ P η hφ hP)

/-- **The ratio character** of two systems multiplies and sees only the domains of the classes from
a generator to itself. -/
theorem exists_ratioCharacter_balanced (hd : 0 < D.size) (or or' : T.Orientations) :
    ∃ χ : ∀ ⦃x y : D.Generator⦄, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) y → ℤˣ,
      (∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) y), HasSignRatio (x := x) (y := y) or or' φ (χ φ)) ∧
      (∀ ⦃x y z : D.Generator⦄ (φ : WhitneyClass (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (x : D.SymProduct) y)
        (φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (y : D.SymProduct) z), χ (x := x) (y := z) (juxtapose φ φ') = χ φ * χ φ') ∧
      ∀ ⦃x : D.Generator⦄ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) x), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ 0 →
          χ (x := x) (y := x) φ = 1 := by
  have : NeZero D.size := ⟨hd.ne'⟩
  obtain ⟨J, hJ, hi⟩ := T.exists_path_eq_I
  obtain ⟨χ, hr, hmul, hconst⟩ := FarFloer.Signs.exists_ratio_character D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun _ h => SurfaceFloerData.isTamedPath h)
    (fun _ h₀ _ h₁ => SurfaceFloerData.exists_joiningPath h₀ h₁) hJ hi or or'
  exact ⟨χ, fun x y φ => hr φ, hmul, fun x φ hφ => hconst x φ 0 0 hφ fun _ _ => rfl⟩

/-- **Existence**: two systems have a difference when every periodic domain is the domain of a class
from each generator to itself and classes join the generators of one structure. -/
theorem exists_isDifference_of_joined (hd : 0 < D.size)
    (hreal : ∀ (x : D.Generator) P, IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper)
      D.outerRegions P → ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) x, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ P)
    (hjoin : ∀ (x y : D.Generator) (s : γ.Spinc), D.IsGeneratorSpinc x s → D.IsGeneratorSpinc y s →
      Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) y)) (or or' : T.Orientations) :
    ∃ δ : γ.Spinc → C(OnePoint ((𝓡∂ 3).interior M), Circle) →* ℤˣ, IsDifference or or' δ := by
  classical
  obtain ⟨χ, hχ, hmul, hzero⟩ := exists_ratioCharacter_balanced hd or or'
  -- the sign of a class from a generator to itself is read from its domain
  have hdom : ∀ {x : D.Generator} (φ φ' : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) x) {P P' : D.Surface → ℤ},
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ P →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' P' →
      (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), P q = P' q) →
      χ (x := x) (y := x) φ = χ (x := x) (y := x) φ' := fun {x} φ φ' P P' hP hP' h => by
    obtain ⟨ψ, -, hψ⟩ := FarFloer.Signs.exists_inverse x.2 x.2 φ'
    have h1 := hzero (juxtapose φ ψ) ((isDomain_juxtapose x.2 x.2 x.2 hP (hψ _ hP')).congr
      fun q hq => by simp [h q hq])
    have h2 := hzero (juxtapose φ' ψ) ((isDomain_juxtapose x.2 x.2 x.2 hP' (hψ _ hP')).congr
      fun q hq => by simp)
    rw [hmul] at h1 h2
    exact mul_right_cancel (h1.trans h2.symm)
  choose p hp using exists_isMapDomain D
  choose l hl using fun (x : D.Generator) (η : C(OnePoint ((𝓡∂ 3).interior M), Circle)) =>
    hreal x (p η) (hp η).isPeriodicDomain
  let f : D.Generator → C(OnePoint ((𝓡∂ 3).interior M), Circle) →* ℤˣ := fun x =>
    MonoidHom.mk' (fun η => χ (x := x) (y := x) (l x η)) fun η ζ => by
      rw [← hmul]
      exact hdom _ _ (hl x _) (isDomain_juxtapose x.2 x.2 x.2 (hl x η) (hl x ζ))
        fun q hq => (hp _).eq ((hp η).mul (hp ζ)) hq
  refine ⟨fun s => if h : ∃ x, D.IsGeneratorSpinc x s then f h.choose else 1,
    isDifference_iff.2 fun x s hs φ P η hφ hη => ?_⟩
  have hex : ∃ x, D.IsGeneratorSpinc x s := ⟨x, hs⟩
  obtain ⟨a⟩ := hjoin hex.choose x s hex.choose_spec hs
  obtain ⟨A, hA⟩ := exists_isDomain a
  obtain ⟨b, -, hb⟩ := FarFloer.Signs.exists_inverse hex.choose.2 x.2 a
  have h1 := hzero (x := hex.choose) (juxtapose a b)
    ((isDomain_juxtapose hex.choose.2 x.2 hex.choose.2 hA (hb A hA)).congr fun q hq => by simp)
  have h2 := hdom (x := hex.choose) (juxtapose (juxtapose a φ) b) (l hex.choose η)
    (isDomain_juxtapose hex.choose.2 x.2 hex.choose.2
      (isDomain_juxtapose hex.choose.2 x.2 x.2 hA hφ) (hb A hA)) (hl _ η) fun q hq => by
        have := hη.eq (hp η) hq
        simp only [Pi.add_apply, Pi.neg_apply, this]
        ring
  rw [hmul] at h1
  rw [hmul, hmul, mul_right_comm, h1, one_mul] at h2
  rw [dif_pos hex, show f hex.choose η = χ (x := x) (y := x) φ from h2.symm]
  exact hχ x x φ

end FurtherNotions.SuturedTransfer

end
