/-
Differences of coherent systems of orientations of a sutured diagram: their laws.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Characters
import Canon.Lemmas.FloerApplications.Sutured.SphereSumDomains
import Canon.Lemmas.FloerAnalysis.Orientation.Twist
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.MapDomain
import Canon.Lemmas.Sutured.CountedSpinc
import Canon.Lemmas.Sutured.Orientations.Equivalent
import Canon.Sutured.Floer.OrientationDifference

/-!
# Differences of systems of orientations

The difference of two coherent systems of a balanced diagram is read from their ratios over the
classes of disks from a generator to itself.  Every homomorphism is the difference of some system
from a given one, differences multiply, and systems with trivial difference are equivalent.

## Main results

* `FurtherNotions.SuturedTransfer.isDual_iff`: the maps dual to a class.
* `FurtherNotions.SuturedTransfer.isDifference_iff`: the difference by ratios.
* `FurtherNotions.SuturedTransfer.isDifference_mul`: differences multiply.
* `FurtherNotions.SuturedTransfer.exists_isDifference`: every homomorphism is a difference.
* `FurtherNotions.SuturedTransfer.isDifference_one_iff`: trivial differences.
-/

open scoped Manifold ContDiff Topology
open Set Sutured Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open SurfaceFloerData (IsDifference)

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {η ζ : C(OnePoint ((𝓡∂ 3).interior M), Circle)}
  {P Q : D.Surface → ℤ}

/-- Maps with one domain have one sign under a homomorphism. -/
theorem IsMapDomain.apply_eq (hP : IsMapDomain D η P) (hQ : IsMapDomain D ζ Q)
    (h : ∀ z ∉ circleSet D.lower ∪ circleSet D.upper, P z = Q z)
    (f : C(OnePoint ((𝓡∂ 3).interior M), Circle) →* ℤˣ) : f η = f ζ := by
  obtain ⟨R, hR⟩ := exists_isMapDomain D (η * ζ⁻¹)
  have h1 : IsMapDomain D η (R + Q) := by
    have := hR.mul hQ
    rwa [inv_mul_cancel_right] at this
  obtain ⟨ξ, hξ⟩ := hR.exists_sq fun z hz => by
    have := h1.eq hP hz
    rw [Pi.add_apply, h z hz] at this
    linarith
  rw [← inv_mul_cancel_right η ζ, hξ, map_mul, map_mul, Int.units_mul_self, one_mul]

variable [Nonempty D.Surface]

/-- **The maps dual to a class** are those whose domain is the domain of the class. -/
theorem isDual_iff {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    (hP : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ P) :
    D.IsDual φ η ↔ IsMapDomain D η P :=
  .trans ⟨fun h k r t u p hk hr ht hu huη hp => h k r t u p _ hk hr ht hu huη hp
      ((hP p (notMem_of_curve hk hr ht hp) _).2 rfl),
    fun h k r t u p n hk hr ht hu huη hp hn => by
      rw [h k r t u p hk hr ht hu huη hp, (hP p (notMem_of_curve hk hr ht hp) n).1 hn]⟩
    isMapDomain_iff_forall_curve.symm

variable {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {or or' or'' : T.Orientations}
  {δ δ' : γ.Spinc → C(OnePoint ((𝓡∂ 3).interior M), Circle) →* ℤˣ}

/-- **The difference by ratios** over the classes from a generator to itself. -/
theorem isDifference_iff : IsDifference or or' δ ↔
    ∀ (x : D.Generator) (s : γ.Spinc), D.IsGeneratorSpinc x s →
      ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x)
        (P : D.Surface → ℤ) (η : C(OnePoint ((𝓡∂ 3).interior M), Circle)),
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ P → IsMapDomain D η P →
        HasSignRatio (x := x) (y := x) or or' φ (δ s η) := by
  refine ⟨fun h x s hs φ P η hP hη J r hJ hr b hb =>
      h x s hs φ η ((isDual_iff hP).2 hη) J hJ r b hr hb,
    fun h x s hs φ η hη J hJ r b hr hb => ?_⟩
  obtain ⟨P, hP⟩ := exists_isDomain φ
  exact h x s hs φ P η hP ((isDual_iff hP).1 hη) J r hJ hr b hb

/-- Differences multiply. -/
theorem isDifference_mul (h : IsDifference or or' δ) (h' : IsDifference or' or'' δ') :
    IsDifference or or'' (δ * δ') := fun x s hs φ θ hθ J hJ r b hr hb => by
  rw [h' x s hs φ θ hθ J hJ r b hr hb, h x s hs φ θ hθ J hJ r b hr hb, Pi.mul_apply,
    MonoidHom.mul_apply, Units.val_mul]
  ring

/-- Every system has trivial difference from itself. -/
theorem isDifference_refl (or : T.Orientations) : IsDifference or or 1 :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp

/-- The difference the other way round is the same. -/
theorem isDifference_symm (h : IsDifference or or' δ) : IsDifference or' or δ :=
  fun x s hs φ θ hθ J hJ r b hr hb => by
    rw [h x s hs φ θ hθ J hJ r b hr hb, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_mul]

/-- **Systems with trivial difference** are the equivalent ones. -/
theorem isDifference_one_iff : IsDifference or or' 1 ↔ T.AreEquivalentOrientations or or' := by
  refine ⟨fun h x φ J r b hJ hr hb => ?_, fun h x s hs φ θ hθ J hJ r b hr hb => ?_⟩
  · obtain ⟨P, hP⟩ := exists_isDomain φ
    obtain ⟨η, hη⟩ := exists_isMapDomain_of_isPeriodicDomain (isPeriodicDomain_of_loop hP)
    obtain ⟨s, hs, -⟩ := D.existsUnique_isGeneratorSpinc x
    simpa using (h x s hs φ η ((isDual_iff hP).2 hη) J hJ r b hr hb).symm
  · simpa using (h x φ J r b hJ hr hb).symm

/-- **Every homomorphism is the difference** of some system from a given one. -/
theorem exists_isDifference (or : T.Orientations)
    (δ : γ.Spinc → C(OnePoint ((𝓡∂ 3).interior M), Circle) →* ℤˣ) :
    ∃ or' : T.Orientations, IsDifference or or' δ := by
  classical
  choose s hs hs' using fun x : D.Generator => D.existsUnique_isGeneratorSpinc x
  choose F hF using fun (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y) =>
      exists_isDomain φ
  choose! m hm using fun P => exists_isMapDomain_of_isPeriodicDomain (D := D) (P := P)
  -- joined generators, and a class from the chosen one of each set of joined generators
  let R : Setoid D.Generator :=
    { r := fun x y => Nonempty
        (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y)
      iseqv := ⟨fun x => ⟨(WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _)⟩,
        fun {x y} ⟨φ⟩ => ⟨(FarFloer.Signs.exists_inverse x.2 y.2 φ).choose⟩,
        fun {x y z} ⟨φ⟩ ⟨φ'⟩ => ⟨juxtapose φ φ'⟩⟩ }
  let r : D.Generator → D.Generator := fun x => (Quotient.mk R x).out
  have hr : ∀ x, Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (r x : D.SymProduct) x) := fun x => Quotient.mk_out (s := R) x
  let C : D.Generator → D.Surface → ℤ := fun x => F (r x) x (hr x).some
  have hspin : ∀ {x y : D.Generator}, WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) y → s x = s y := fun {x y} φ => by
    obtain ⟨S, h1, h2⟩ := BalancedDiagram.exists_isGeneratorSpinc_of_class φ fun u hu n =>
      FarFloer.Sutured.hasClassMultiplicity_iff_of_mem_outerRegions φ hu n
    exact (hs' x S h1).symm.trans (hs' y S h2)
  have hper' : ∀ {x y : D.Generator} (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) y), IsPeriodicDomain univ (circleSet D.lower)
      (circleSet D.upper) D.outerRegions (C x + F x y φ + -C y) := fun {x y} φ => by
    have key : ∀ (z z' : D.Generator), z = z' →
        ∀ (a : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (z : D.SymProduct) x) (b : WhitneyClass (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (z' : D.SymProduct) y), IsPeriodicDomain univ
          (circleSet D.lower) (circleSet D.upper) D.outerRegions
          (F z x a + F x y φ + -F z' y b) := by
      rintro z _ rfl a b
      obtain ⟨ψ, -, hψ⟩ := FarFloer.Signs.exists_inverse z.2 y.2 b
      exact isPeriodicDomain_of_loop (isDomain_juxtapose z.2 y.2 z.2
        (isDomain_juxtapose z.2 x.2 y.2 (hF z x a) (hF x y φ)) (hψ _ (hF z y b)))
    exact key _ _ (congrArg Quotient.out (Quotient.sound (s := R) ⟨φ⟩)) _ _
  let κ : ∀ ⦃x y : D.Generator⦄, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y → ℤˣ := fun x y φ => δ (s x) (m (C x + F x y φ + -C y))
  refine ⟨twist or κ (fun x y z φ φ' ψ ρ ρ' L S h₁ h₂ h₃ h₄ _ h₅ h₆ => ?_)
    (fun x y φ φ' J ρ ρ' n N p v h₁ h₂ h₃ => ?_),
    fun x t ht φ θ hθ J hJ ρ b hρ hb => ?_⟩
  · have h := eq_juxtapose_of_isOver_glue x.2 y.2 z.2 h₁ h₂ h₃ h₄ h₅ h₆
    show δ (s x) _ = δ (s x) _ * δ (s y) _
    rw [← hspin φ, ← map_mul]
    refine (hm _ (hper' ψ)).apply_eq ((hm _ (hper' φ)).mul (hm _ (hper' φ'))) (fun q hq => ?_) _
    have := (hF x z ψ).eqOn (h ▸ isDomain_juxtapose x.2 y.2 z.2 (hF x y φ) (hF y z φ')) hq
    simp only [Pi.add_apply, Pi.neg_apply] at this ⊢
    rw [this]
    ring
  · refine (hm _ (hper' φ')).apply_eq (hm _ (hper' φ)) (fun q hq => ?_) _
    have := FarFloer.Sutured.eq_domain_of_isSphereSum h₁ h₂ h₃ (hF x y φ) (hF x y φ') q hq
    simp only [Pi.add_apply, this]
  · obtain rfl := hs' x t ht
    have hk : κ φ = δ (s x) θ := (hm _ (hper' φ)).apply_eq ((isDual_iff (hF x x φ)).1 hθ)
      (fun q _ => by simp) _
    rw [← hk]
    rfl

end FurtherNotions.SuturedTransfer

end
