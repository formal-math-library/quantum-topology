import Canon.Lemmas.Hyperbolic.HoroballLightCone
import Canon.Lemmas.Hyperbolic.SiteCells.CuspSites
import Canon.Lemmas.Links3.Proofs.Hyperbolic.RayPoint
import Canon.Published3.Hyperbolic.LightCone
import Canon.Published3.Hyperbolic.LorentzAction

/-!
# The sites of a hyperbolic manifold as vectors of Minkowski space

The proof of the theorem of Epstein and Penner uses Hermitian matrices in place of the vectors of
Minkowski space. Its sites are the matrices of the horoballs at the cusps, or those of the orbit of
a point, and the group acts on them by congruence. Under the standard isomorphism of the two spaces
these are the official invariant sets of vectors and the linear action of the isometry group. The
vectors of horoballs are normalised differently: the official ones are twice those of the sites.

## Main results

* `vector_linearAction`: the action of the group.
* `pointSiteEquiv`, `range_pointSites`: the sites given by the orbit of a point.
* `cuspSiteEquiv`, `range_cuspSites`: the sites given by the cusps.
-/

noncomputable section

open Hyperbolic.CompleteStructure Hyperbolic.SiteCells Matrix Set
open Published3.HyperboloidModel hiding horoballVector
open Published3.Links.RayPoint (vector)
open scoped MatrixGroups

namespace Published3.Links.OrbitSites

/-- The Hermitian matrix of a point has the official vector of the point. -/
theorem vector_ofPoint (p : Hyperbolic.UpperHalfSpace) :
    vector (ofPoint p) = (ofHalfSpace p).1 := by
  have ht := p.t_pos
  ext i
  fin_cases i <;> simp [vector, ofPoint, ofHalfSpace, Complex.div_ofReal_re] <;> field_simp

variable {X : Type*} [TopologicalSpace X] {S : Hyperbolic.CompleteStructure X}
  (hΓ : S.Γ ≤ Hyperbolic.orientationPreserving)

/-- **The linear action.** An element of the group of an oriented hyperbolic manifold acts on the
vectors of the matrices by its Lorentz transformation. -/
theorem vector_linearAction (γ : S.Γ) (x : Space) :
    vector (S.linearAction hΓ γ x) = (lorentzAction γ.1).1.1 *ᵥ vector x := by
  have h : S.linearAction hΓ γ = vector.symm.toLinearMap ∘ₗ
      (lorentzAction γ.1).1.1.mulVecLin ∘ₗ vector.toLinearMap := by
    refine ext_ofPoint fun p => vector.injective ?_
    rw [S.linearAction_ofPoint, vector_ofPoint]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      mulVecLin_apply, vector_ofPoint]
    rw [← ofHalfSpace_isometryOfLorentz]
    exact congrArg
      (fun f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace => (ofHalfSpace (f p)).1)
      (lorentzAction.symm_apply_apply γ.1).symm
  rw [h]
  simp

/-- **The sites of a point.** The sites that the orbit of a point gives are the official vectors of
the orbit. -/
def pointSiteEquiv (p : Hyperbolic.UpperHalfSpace) : PointSite hΓ p ≃ pointVectors S p :=
  Equiv.ofBijective (fun v => ⟨vector v.vec, by
    obtain ⟨γ, h⟩ := exists_vec_pointSite_eq v
    exact ⟨γ, γ.2, by rw [h, vector_ofPoint]⟩⟩)
    ⟨fun v w h => Orbit.vec_injective (vector.injective (congrArg Subtype.val h)), by
      rintro ⟨_, γ, hγ, rfl⟩
      refine ⟨Orbit.of ⟨γ, hγ⟩ (), Subtype.ext ?_⟩
      change vector (S.linearAction hΓ ⟨γ, hγ⟩ (ofPoint p)) = _
      rw [S.linearAction_ofPoint, vector_ofPoint]⟩

/-- The group acts on the sites of a point as it does on the vectors of the orbit. -/
theorem pointSiteEquiv_smul (p : Hyperbolic.UpperHalfSpace) (γ : S.Γ) (v : PointSite hΓ p) :
    (pointSiteEquiv hΓ p (γ • v)).1 = (lorentzAction γ.1).1.1 *ᵥ (pointSiteEquiv hΓ p v).1 :=
  vector_linearAction hΓ γ v.vec

/-- The system of sites of a compact manifold has the official vectors. -/
theorem range_pointSites (p : Hyperbolic.UpperHalfSpace) {K : Set Hyperbolic.UpperHalfSpace}
    (hK : IsCompact K) (hcov : ∀ q, ∃ γ ∈ S.Γ, γ q ∈ K) :
    range (fun v => vector ((pointSites (hΓ := hΓ) p hK hcov).site v)) = pointVectors S p :=
  ((pointSiteEquiv hΓ p).surjective.range_comp Subtype.val).trans Subtype.range_coe

/-- The triple of a horoball is that of its matrix in the light cone. -/
theorem horoballVector_eq_ofMatrix (g : SL(2, ℂ)) :
    horoballVector g = ofMatrix (Hyperbolic.lightConePoint g) := by
  have h : toMatrix (1, 0, 0) = !![1, 0; 0, 0] := by simp [toMatrix]
  rw [Hyperbolic.lightConePoint, ← h]
  rfl

/-- The official vector of a horoball is twice that of its matrix. -/
theorem two_smul_vector_horoballVector (g : SL(2, ℂ)) :
    (2 : ℝ) • vector (horoballVector g) = HyperboloidModel.horoballVector g := by
  have h : horoballVector g =
      (Complex.normSq (g 0 0), Complex.normSq (g 1 0), g 0 0 * starRingEnd ℂ (g 1 0)) := by
    rw [horoballVector_eq_ofMatrix]
    change ((Hyperbolic.lightConePoint g 0 0).re, (Hyperbolic.lightConePoint g 1 1).re,
      Hyperbolic.lightConePoint g 0 1) = _
    simp [Hyperbolic.lightConePoint, Matrix.mul_apply, Complex.normSq_apply]
  rw [h]
  ext i
  fin_cases i <;> simp [vector, HyperboloidModel.horoballVector] <;> ring

/-- The group moves the matrix of a horoball to that of the translate. -/
theorem linearAction_horoballVector (γ : S.Γ) {g g' : SL(2, ℂ)}
    (h : γ.1 '' Hyperbolic.horoball g = Hyperbolic.horoball g') :
    S.linearAction hΓ γ (horoballVector g) = horoballVector g' := by
  have hA := (MonoidHom.mem_range.1 (hΓ γ.2)).choose_spec
  change congruence (MonoidHom.mem_range.1 (hΓ γ.2)).choose (congruence g _) = _
  rw [← Module.End.mul_apply, ← map_mul]
  refine (horoballVector_eq_ofMatrix _).trans ((congrArg ofMatrix ?_).trans
    (horoballVector_eq_ofMatrix g').symm)
  refine Hyperbolic.lightConePoint_eq_of_horoball_eq ?_
  rw [← Hyperbolic.moebius_image_horoball, hA, h]

/-- **The sites of the cusps.** The sites that the horoballs at the cusps give correspond to the
official null vectors, which are twice the vectors of the sites. -/
def cuspSiteEquiv {k : ℕ} (g : Fin k → SL(2, ℂ)) : CuspSite hΓ g ≃ cuspVectors S g :=
  Equiv.ofBijective (fun v => ⟨(2 : ℝ) • vector v.vec, by
    obtain ⟨γ, i, rfl⟩ := v.exists_of_eq
    obtain ⟨g', h⟩ := Hyperbolic.exists_image_horoball γ.1 (g i)
    refine ⟨g', ⟨i, γ, γ.2, h⟩, ?_⟩
    rw [← two_smul_vector_horoballVector, ← linearAction_horoballVector hΓ γ h]
    rfl⟩)
    ⟨fun v w h => Orbit.vec_injective (vector.injective
      (smul_right_injective _ (two_ne_zero (α := ℝ)) (congrArg Subtype.val h))), by
      rintro ⟨_, g', ⟨i, γ, hγ, h⟩, rfl⟩
      refine ⟨Orbit.of ⟨γ, hγ⟩ i, Subtype.ext ?_⟩
      change (2 : ℝ) • vector (S.linearAction hΓ ⟨γ, hγ⟩ (horoballVector (g i))) =
        HyperboloidModel.horoballVector g'
      rw [← two_smul_vector_horoballVector, linearAction_horoballVector hΓ ⟨γ, hγ⟩ h]⟩

/-- The group acts on the sites of the cusps as it does on the official null vectors. -/
theorem cuspSiteEquiv_smul {k : ℕ} (g : Fin k → SL(2, ℂ)) (γ : S.Γ) (v : CuspSite hΓ g) :
    (cuspSiteEquiv hΓ g (γ • v)).1 = (lorentzAction γ.1).1.1 *ᵥ (cuspSiteEquiv hΓ g v).1 := by
  change (2 : ℝ) • vector (S.linearAction hΓ γ v.vec) = _ *ᵥ ((2 : ℝ) • vector v.vec)
  rw [vector_linearAction, mulVec_smul]

/-- The system of sites of a cusped manifold has the halves of the official vectors. -/
theorem range_cuspSites {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}
    (hk : 0 < k) (h : S.IsCuspCoordinates m l g a b) :
    range (fun v => (2 : ℝ) • vector ((cuspSites (hΓ := hΓ) hk h).site v)) = cuspVectors S g :=
  ((cuspSiteEquiv hΓ g).surjective.range_comp Subtype.val).trans Subtype.range_coe

end Published3.Links.OrbitSites
