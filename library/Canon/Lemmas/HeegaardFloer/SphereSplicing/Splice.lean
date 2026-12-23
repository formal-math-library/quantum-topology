/-
Splicing a small sphere into a strip: the spliced representatives and their framings.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SphereOperator

/-!
# Splicing a sphere into a strip

Let `r` represent a disk with a Cauchy-Riemann operator, and let a sphere `S` be spliced in at a
point `c`, inside a disc of small radius.  The tangent spaces along the sphere have a complex frame
over the plane `ℂ`, in which the frame at infinity is the standard one with first vector multiplied
by a function `P`; for a sphere with first Chern number `n ≥ 0` this is a polynomial of degree `n`
with simple roots, for one with `-n` its inverse.  The sphere's operator is `∂ξ/∂x + i ∂ξ/∂y` in
this frame, on the sections that vanish at infinity, where the sphere is attached.  It is complex
linear, so its complex framings are its orientation.  The operator of the spliced disk is that of
`r` outside the small disc and that of the sphere inside; the equations and unknowns of a framing
of `r` together with those of a complex framing of the sphere are the splicing of the two
orientations.

## Main definitions

* `HeegaardFloer.SphereSplicing.IsNode`: the point at which a sphere is attached.
* `HeegaardFloer.SphereSplicing.IsSplice`: a representative is another with a small sphere spliced
  in.
* `HeegaardFloer.SphereSplicing.spliceBorder`: the two framings together.
* `HeegaardFloer.SphereSplicing.IsOff`: a framing that does not see a disc.
-/

open scoped Manifold ContDiff Topology
open Set Filter SingularInstanton FloerAnalysis.Orientation

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d : ℕ}

/-- The coordinate on the plane of the sphere of the point `q` of the strip, when the disc of
radius `ε` about `c` is read as the unit disc. -/
def zoom (c : ℝ × ℝ) (ε : ℝ) (q : ℝ × ℝ) : ℂ :=
  (Complex.equivRealProd.symm q - Complex.equivRealProd.symm c) / ε

/-- The point of the strip with the coordinate `z` on the plane of the sphere. -/
def unzoom (c : ℝ × ℝ) (ε : ℝ) (z : ℂ) : ℝ × ℝ :=
  c + ε • Complex.equivRealProd z

/-- The distance from a point of the strip is continuous. -/
theorem continuous_distFrom (c : ℝ × ℝ) : Continuous (StripRep.distFrom c) :=
  (Complex.equivRealProdCLM.symm.continuous.sub continuous_const).norm

/-- Discs of the strip are compact. -/
theorem isCompact_disc (c : ℝ × ℝ) (ρ : ℝ) : IsCompact {q | StripRep.distFrom c q ≤ ρ} := by
  have e : {q | StripRep.distFrom c q ≤ ρ} = Complex.equivRealProdCLM.symm ⁻¹'
      Metric.closedBall (Complex.equivRealProdCLM.symm c) ρ := by
    ext q
    rw [mem_preimage, mem_closedBall_iff_norm]
    rfl
  rw [e]
  exact Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)

/-- The coordinate on the plane of the sphere is smooth. -/
theorem contDiff_zoom (c : ℝ × ℝ) (ε : ℝ) : ContDiff ℝ ∞ (zoom c ε) :=
  (Complex.equivRealProdCLM.symm.contDiff.sub contDiff_const).div_const _

/-- The point depends smoothly on the coordinate. -/
theorem contDiff_unzoom (c : ℝ × ℝ) (ε : ℝ) : ContDiff ℝ ∞ (unzoom c ε) :=
  contDiff_const.add (Complex.equivRealProdCLM.contDiff.const_smul ε)

/-- The norm of the coordinate. -/
theorem norm_zoom (c q : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖zoom c ε q‖ = StripRep.distFrom c q / ε := by
  rw [zoom, norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le, StripRep.distFrom]

/-- The coordinate of the point with a given coordinate. -/
theorem zoom_unzoom (c : ℝ × ℝ) {ε : ℝ} (hε : ε ≠ 0) (z : ℂ) : zoom c ε (unzoom c ε z) = z := by
  have h : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  rw [zoom, div_eq_iff h]
  apply Complex.ext <;> simp [unzoom, mul_comm]

/-- The point with the coordinate of a given point. -/
theorem unzoom_zoom (c : ℝ × ℝ) {ε : ℝ} (hε : ε ≠ 0) (q : ℝ × ℝ) :
    unzoom c ε (zoom c ε q) = q := by
  refine Prod.ext ?_ ?_ <;> simp [unzoom, zoom, Complex.div_ofReal_re, Complex.div_ofReal_im] <;>
    field_simp <;> ring

/-- The distance of the point with a given coordinate. -/
theorem distFrom_unzoom (c : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    StripRep.distFrom c (unzoom c ε z) = ε * ‖z‖ := by
  rw [← zoom_unzoom c hε.ne' z, norm_zoom _ _ hε, zoom_unzoom c hε.ne', mul_div_cancel₀ _ hε.ne']

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- A sphere can be attached to `r` at `c`: the closed disc of radius `ρ` about `c` lies in the
interior of the strip, and there the map is constant, the frame is complex and the operator has no
term of order zero. -/
structure IsNode (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (c : ℝ × ℝ)
    (ρ : ℝ) : Prop where
  pos : 0 < ρ
  interior : ∀ q, StripRep.distFrom c q ≤ ρ → q ∈ Ioo (0 : ℝ) 1 ×ˢ univ
  map_eq : ∀ q, StripRep.distFrom c q ≤ ρ → r.map q = r.map c
  complexFrame : ∀ q, StripRep.distFrom c q ≤ ρ → ∀ w,
    r.coframe q (J q.1 (r.map q) (r.frame q w)) = Complex.I • w
  potential_eq : ∀ q, StripRep.distFrom c q ≤ ρ → r.potential q = 0

/-- The representative `r'` is `r` with the sphere `S` spliced in at `c`, at the scale `ε`.  The
sphere is constant outside the disc of radius `R`.  Inside the disc of radius `ρ` about `c` the map
of `r'` is the sphere read at this scale, and `N` is the frame of the sphere over the plane in the
coordinates of `r'`; outside the disc of radius `R ε` map and frame are those of `r`, the first
vector of the latter being multiplied by `P` in the frame `N`.  The operator is that of the sphere
inside, that of `r` outside. -/
structure IsSplice [NeZero d] (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r r' : StripRep d X)
    (S : C(OnePoint ℂ, X)) (P : ℂ → ℂ) (c : ℝ × ℝ) (ρ R ε : ℝ)
    (N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  sphere_eq : ∀ z : ℂ, R ≤ ‖z‖ → S z = r.map c
  map_near : ∀ q, StripRep.distFrom c q < ρ → r'.map q = S (zoom c ε q)
  map_far : ∀ q ∈ strip, ρ ≤ StripRep.distFrom c q → r'.map q = r.map q
  contDiffOn : ContDiffOn ℝ ∞ N {q | StripRep.distFrom c q < ρ}
  bijective : ∀ q, StripRep.distFrom c q < ρ → Function.Bijective (N q)
  complexFrame : ∀ q, StripRep.distFrom c q < ρ → ∀ w,
    r'.coframe q (J q.1 (r'.map q) (r'.frame q (N q w))) = N q (Complex.I • w)
  clutching : ∀ q, R * ε ≤ StripRep.distFrom c q → StripRep.distFrom c q < ρ → ∀ w,
    N q (firstScale d (P (zoom c ε q)) w) = r'.coframe q (r.frame q w)
  operator_near : ∀ η : ℂ → Fin d → ℂ, ContDiff ℝ ∞ η → ∀ q, StripRep.distFrom c q < ρ →
    r'.operator J (fun x => N x (η (zoom c ε x))) q = ε⁻¹ • N q (sphereOperator η (zoom c ε q))
  operator_far : ∀ ξ ∈ stripSections d, ∀ q ∈ strip, R * ε < StripRep.distFrom c q →
    r'.operator J (r.reframe r' 0 ξ) q = r.reframe r' 0 (r.operator J ξ) q

/-- The framing of the spliced disk made of the border `b` of `r`, followed by the border `e` of
the sphere read inside the disc of radius `ρ` about `c`. -/
def spliceBorder (r r' : StripRep d X) (c : ℝ × ℝ) (ρ ε : ℝ)
    (N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (b : StripBorder d)
    (e : Border (ℂ → Fin d → ℂ) (ℂ → Fin d → ℂ)) : StripBorder d :=
  open Classical in
  (b.transport (r.reframe r' 0) (r'.reframe r 0)).append
    ⟨e.m, e.n, fun j q => if StripRep.distFrom c q < ρ then ε⁻¹ • N q (e.ψ j (zoom c ε q)) else 0,
      fun ξ => e.Q fun z => Ring.inverse (N (unzoom c ε z)) (ξ (unzoom c ε z)), e.M⟩

/-- The border does not see the closed disc of radius `ρ` about `c`: its vectors vanish there, and
its equations depend on the values outside alone. -/
def IsOff (b : StripBorder d) (c : ℝ × ℝ) (ρ : ℝ) : Prop :=
  (∀ j q, StripRep.distFrom c q ≤ ρ → b.ψ j q = 0) ∧
    ∀ ξ ξ' : ℝ × ℝ → Fin d → ℂ, (∀ q, ρ < StripRep.distFrom c q → ξ q = ξ' q) → b.Q ξ = b.Q ξ'

end HeegaardFloer.SphereSplicing
