/-
Casson's surgery formula with a constant factor in the proofs and in the official library.
-/
import Canon.Bridge.Proofs.Casson.Transfer
import Canon.Bridge.Proofs.Manifold3.YFiltration.Classes
import Canon.Casson.SurgeryFormula
import Canon.Lemmas.Alexander.ConwayNormalized
import Canon.Other.Proofs.Lemmas.Manifold.Casson.FirstCoefficient
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Reachable
import Canon.Published2.Casson.SurgeryFormula

/-!
# The surgery formula of Casson's invariant

In the proofs the change of Casson's invariant under the surgery with coefficient `1 / n` is given
by the Alexander polynomial, officially by the knot.  The proofs also use a surgery formula with a
constant factor for one knot that is presented by a link.  An invariant satisfies it for all knots
exactly if it is a multiple of Casson's invariant.

## Main results

* `Published2.Links.CassonSurgery.isSurgeryChange_iff`,
  `Published2.Links.CassonSurgery.isSurgeryChange_iff_exists`: the changes agree.
* `Published2.Links.CassonSurgery.exists_obeysSurgeryFormula_iff`: an invariant is a multiple of an
  invariant that obeys Casson's surgery formula exactly when it vanishes at the 3-sphere and
  satisfies the formula of the proofs, with this factor, for all presentations of all knots.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Manifold3 (HomologySphereClass)

noncomputable section

namespace Published2.Links.CassonSurgery

/-- For a knot with the normalised Alexander polynomial `Δ` the change of Casson's invariant in the
sense of the proofs is the official one. -/
theorem isSurgeryChange_iff {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) (n d : ℤ) :
    Canon.IsSurgeryChange n Δ d ↔ Published2.Casson.IsSurgeryChange K n d := by
  have e : ∀ p : ℤ[T;T⁻¹], Canon.secondDerivAtOne p = LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
      (LaurentPolynomial.derivative (LaurentPolynomial.derivative p)) := fun p => by
    unfold Canon.secondDerivAtOne
    rw [LaurentPolynomial.eval₂_one_derivative_derivative]
    simp [mul_comm]
  rw [Canon.IsSurgeryChange, e]
  refine ⟨fun h => ⟨Δ, hΔ, h⟩, fun ⟨Δ', hΔ', h⟩ => ?_⟩
  rwa [Alexander.IsConwayNormalized.eq_of_isAlexanderPolynomial hΔ.2 hΔ'.2 hΔ.1 hΔ'.1]

/-- The official change for a knot is the change in the sense of the proofs for its normalised
Alexander polynomial. -/
theorem isSurgeryChange_iff_exists {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} {n d : ℤ} :
    Published2.Casson.IsSurgeryChange K n d ↔
      ∃ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ ∧
        Canon.IsSurgeryChange n Δ d :=
  ⟨fun h => h.elim fun Δ hΔ => ⟨Δ, hΔ.1, (isSurgeryChange_iff hΔ.1 n d).2 h⟩,
    fun ⟨_, hΔ, h⟩ => (isSurgeryChange_iff hΔ n d).1 h⟩

/-- An invariant of the official classes of homology spheres as a function of the homology spheres
of the proofs. -/
def toFun (lam : HomologySphereClass → ℤ) (M : Canon.OrientedHomologySphere) : ℤ :=
  lam (.ofOther M.toClass)

variable {lam : HomologySphereClass → ℤ} {a : ℤ}

/-- An oriented homology sphere as a closed oriented manifold. -/
abbrev closed {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    BordismB.ClosedOrientedManifold 3 :=
  have : CompactSpace M := hM.2.2.1
  { carrier := M, orientation := o }

/-- An invariant of classes obeys Casson's surgery formula exactly when it is a Casson invariant as
a function of the homology spheres themselves. -/
theorem obeysSurgeryFormula_iff : _root_.Casson.ObeysSurgeryFormula lam ↔
    _root_.Casson.IsCassonInvariant fun _ _ _ _ _ o hM => lam (.mk (closed o hM) hM) :=
  ⟨fun ⟨h₁, h₂⟩ => ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ f hf => congrArg lam (Quot.sound ⟨f, hf⟩), h₁,
      fun _ _ _ _ _ o hM K T m n _ _ _ _ _ p hN _ _ _ _ _ q hN' Δ hT hmn h =>
        h₂ (closed o hM) hM K T m n (closed p hN) hN (closed q hN') hN' Δ hT h.2.1 hmn h⟩,
    fun ⟨_, h₂, h₃⟩ => ⟨h₂, fun M hM K T m n N hN N' hN' Δ hT _ =>
      h₃ _ M.orientation hM K T m n _ N.orientation hN _ N'.orientation hN' Δ hT⟩⟩

/-- The value at homology spheres that are positively homeomorphic is the same. -/
theorem toFun_eq {M N : Canon.OrientedHomologySphere}
    (h : Canon.AreOrientedHomeomorphic M.orientation N.orientation) : toFun lam M = toFun lam N :=
  congrArg (fun x => lam (.ofOther x)) (Quot.sound h)

/-- An invariant that obeys Casson's surgery formula is the Casson invariant of the proofs. -/
theorem toFun_eq_of_obeysSurgeryFormula (h : _root_.Casson.ObeysSurgeryFormula lam)
    {l : Canon.OrientedHomologySphere → ℤ} (hl : Canon.IsCassonInvariant l) : toFun lam = l :=
  funext fun M => congrArg (_root_.Casson.ofOurs · M)
    ((obeysSurgeryFormula_iff.1 h).eq_toOurs hl)

/-- An invariant that vanishes at the 3-sphere and changes under the surgeries with coefficient `1`
by `a` times the change of the Casson invariant `l` is the multiple `a l`. -/
theorem eq_mul_of_surgery_one {c l : Canon.OrientedHomologySphere → ℤ}
    (hl : Canon.IsCassonInvariant l) (hi : ∀ M N : Canon.OrientedHomologySphere,
      Canon.AreOrientedHomeomorphic M.orientation N.orientation → c M = c N)
    (hs : c .sphere = 0)
    (h : ∀ (M N : Canon.OrientedHomologySphere) (K : Set M.carrier) (Δ : ℤ[T;T⁻¹]),
      Canon.IsReciprocalSurgery M.orientation N.orientation K 1 →
        Canon.IsNormalizedAlexanderPolynomialIn M.carrier K Δ →
          2 * (c N - c M) = a * Canon.secondDerivAtOne Δ) (M : Canon.OrientedHomologySphere) :
    c M = a * l M := by
  have hm : Canon.IsCassonInvariant fun M => l M + (c M - a * l M) := by
    refine Canon.isCassonInvariant_of_surgery_one (fun M N K Δ hR hΔ => ?_) (fun M hM => ?_)
      fun M N f hf => ?_
    · have h1 := h M N K Δ hR hΔ
      have h2 : 2 * (l N - l M) = 1 * Canon.secondDerivAtOne Δ := hl.surgery M N K 1 Δ hR hΔ
      linear_combination h1 + (1 - a) * h2
    · rw [hl.sphere M hM, hi M _ (Canon.OrientedHomologySphere.areOrientedHomeomorphic_sphere hM),
        hs, mul_zero, sub_zero, add_zero]
    · rw [hl.invariant M N f hf, hi M N ⟨f, hf⟩]
  have h := congrFun (Canon.existsUnique_isCassonInvariant.unique hm hl) M
  linarith

/-- **Casson's surgery formula with a constant factor.** An invariant is `a` times an invariant that
obeys Casson's surgery formula exactly when it vanishes at the 3-sphere and, for every presentation
by a link of a knot in an integral homology sphere, satisfies the formula of the proofs with the
constant `a`. -/
theorem exists_obeysSurgeryFormula_iff :
    (∃ c, _root_.Casson.ObeysSurgeryFormula c ∧ lam = fun x => a * c x) ↔ toFun lam .sphere = 0 ∧
      ∀ (M : Canon.OrientedHomologySphere) (K : Set M.carrier) (L : Canon.Link)
        (k : Fin L.numComponents) (f : Fin L.numComponents → ℤ),
        Canon.IsPairPresentation M K L k f →
          Canon.SatisfiesSurgeryFormula (toFun lam) a M K L k f := by
  obtain ⟨l, hl, -⟩ := Canon.existsUnique_isCassonInvariant
  constructor
  · rintro ⟨c, hc, rfl⟩
    have h : toFun (fun x => a * c x) = fun M => a * l M :=
      funext fun M => congrArg (a * ·) (congrFun (toFun_eq_of_obeysSurgeryFormula hc hl) M)
    refine ⟨?_, fun M K L k f hp N Δ hN hΔ => ?_⟩
    · rw [h]
      dsimp only
      rw [hl.sphere _ ⟨Diffeomorph.refl (𝓡 3) Canon.SphereThree ∞⟩, mul_zero]
    obtain ⟨N₀, hR, hL⟩ := hp.exists_isReciprocalSurgery 1
    have h1 : 2 * (l N₀ - l M) = 1 * Canon.secondDerivAtOne Δ :=
      hl.surgery M N₀ K 1 Δ (by simpa using hR) hΔ
    rw [toFun_eq (hN.areOrientedHomeomorphic (by simpa using hL)), h]
    linear_combination a * h1
  · rintro ⟨hS, h⟩
    have hl' := _root_.Casson.isCassonInvariant_toOurs hl
    obtain ⟨c, hc⟩ : ∃ c, _root_.Casson.ObeysSurgeryFormula c :=
      ⟨Quot.lift (fun M => _root_.Casson.toOurs l M.1.carrier M.1.orientation M.2)
        fun _ _ ⟨f, hf⟩ => hl'.1 _ _ _ _ _ _ f hf, obeysSurgeryFormula_iff.2 hl'⟩
    refine ⟨c, hc, funext fun x => ?_⟩
    have key := eq_mul_of_surgery_one (a := a) hl (fun _ _ => toFun_eq (lam := lam)) hS
      fun M N K Δ hR hΔ => by
        obtain ⟨τ, σ, ψ, hg⟩ := id hR
        obtain ⟨L, k, f, hp⟩ := hg.tube.1.exists_isPairPresentation
        obtain ⟨N₀, hN₀, hL⟩ := hp.exists_isReciprocalSurgery 1
        obtain ⟨φ, hφ⟩ := Canon.IsReciprocalSurgery.exists_diffeomorph_of_unit (ε := 1)
          (by simpa using hR) hN₀
        rw [toFun_eq (N := N₀) ⟨φ.toHomeomorph,
          Canon.isTopologicallyOrientationPreserving_of_mdifferentiable
            (φ.mdifferentiable (by simp)) hφ⟩]
        exact h M K L k f hp N₀ Δ (by simpa using hL) hΔ
    rw [← toFun_eq_of_obeysSurgeryFormula hc hl] at key
    induction x using Quot.ind with | _ M => exact key (.ofBundled M.1 M.2)

end Published2.Links.CassonSurgery
