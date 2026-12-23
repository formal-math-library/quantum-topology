/-
Necks in polar coordinates of a product of a surface and a circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckConnected
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckLift
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SliceNeck

/-!
# Necks in polar coordinates

A part of a cylinder over the product of a surface and a circle has polar coordinates, in which the
time is the logarithm of the radius.  Necks which have the same coordinates differ by an element of
the group.

## Main definitions

* `FurtherProofs.PropertyP.SurfaceNeck.IsPolar`: a neck is given by polar coordinates.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsPolar.exists_smul_eq`: necks with the same coordinates.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- Two maps of a part of a neck which differ by elements of the group differ by one of them. -/
theorem SurfaceNeck.exists_smul_eq_of_mem {K : SurfaceNeck} {S : Set ℝ} (hS : S.OrdConnected)
    (hSo : IsOpen S) {W Y : Piece (Fin 2 → ℤˣ) pairTwist} {n : K.piece → W} (hn : Piece.IsPart n)
    {O : Opens W} {hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O} {φ : W.restrict O hO → Y}
    (hφ : Piece.IsPart φ) {k : K.piece → Y} (hk : Piece.IsPart k)
    (hnO : ∀ x, ‖K.plane x‖ ∈ S → n x ∈ O)
    (h : ∀ x (hx : ‖K.plane x‖ ∈ S), ∃ g : Fin 2 → ℤˣ, k x = g • φ ⟨n x, hnO x hx⟩) :
    ∃ g : Fin 2 → ℤˣ, ∀ x (hx : ‖K.plane x‖ ∈ S), k x = g • φ ⟨n x, hnO x hx⟩ := by
  let C : Opens K.piece := ⟨{x | ‖K.plane x‖ ∈ S}, hSo.preimage contMDiff_plane.continuous.norm⟩
  have hC : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ C, g • x ∈ C := fun g x hx => by
    show ‖(K.base (g • x)).1‖ ∈ S
    rwa [base_smul]
  have h1 := (Piece.isEmbedding_val C hC).isPart
  obtain ⟨g, hg⟩ := (SurfaceNeck.isConnected_restrict hS C hC fun _ => Iff.rfl).exists_smul_eq
    (hk.comp h1) (hφ.comp ((hn.comp h1).isPart_codRestrict O hO fun x : C => hnO x x.2))
    fun x : C => h x x.2
  exact ⟨g, fun x hx => hg ⟨x, hx⟩⟩

variable {N : Type} {K : SurfaceNeck} {J : K × ℝ → N}

variable (K J) in
/-- Where its radius is in `S`, the neck `k` is given by `j` and polar coordinates: the time is
`t + ε log r`. -/
def SurfaceNeck.IsPolar {P X : Type*} (b : P → ℝ × N) (j : P → X) (k : K.piece → X) (S : Set ℝ)
    (t ε : ℝ) : Prop :=
  ∀ x, ‖K.plane x‖ ∈ S → ∃ y, j y = k x ∧ b y = annulusMap J t ε (K.base x)

/-- A neck in polar coordinates is given by any part of another piece with the same coordinates, up
to an element of the group. -/
theorem SurfaceNeck.IsPolar.exists_smul_eq {P W Y : Piece (Fin 2 → ℤˣ) pairTwist} {b : P → ℝ × N}
    {j : P → Y} {k : K.piece → Y} {S : Set ℝ} {t ε : ℝ} (h : K.IsPolar J b j k S t ε)
    (hb : ∀ x y, b x = b y → ∃ g : Fin 2 → ℤˣ, j x = g • j y) (hj : Piece.IsPart j)
    (hk : Piece.IsPart k) (hS : S.OrdConnected) (hSo : IsOpen S) {n : K.piece → W}
    (hn : Piece.IsPart n) {O : Opens W} {hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O}
    {φ : W.restrict O hO → P} (hφ : Piece.IsPart φ) (hnO : ∀ x, ‖K.plane x‖ ∈ S → n x ∈ O)
    (hφb : ∀ x hx, b (φ ⟨n x, hnO x hx⟩) = annulusMap J t ε (K.base x)) :
    ∃ g : Fin 2 → ℤˣ, ∀ x (hx : ‖K.plane x‖ ∈ S), k x = g • j (φ ⟨n x, hnO x hx⟩) := by
  refine SurfaceNeck.exists_smul_eq_of_mem hS hSo hn (hj.comp hφ) hk hnO fun x hx => ?_
  obtain ⟨y, hy, hyb⟩ := h x hx
  obtain ⟨g, hg⟩ := hb y _ (hyb.trans (hφb x hx).symm)
  exact ⟨g, hy.symm.trans hg⟩

/-- Points of a cylinder over one point are mapped to one orbit. -/
theorem HoledCylinder.exists_smul_eq_of_base_eq {C : HoledCylinder}
    {σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ)} {Y : Piece (Fin 2 → ℤˣ) pairTwist}
    {f : C.piece.relabel σ → Y} (hf : Piece.IsPart f) (x y : C.piece) (h : C.base x = C.base y) :
    ∃ g : Fin 2 → ℤˣ, f x = g • f y := by
  obtain ⟨g, hg⟩ := base_eq_iff.1 h.symm
  refine ⟨σ.symm g, Eq.trans ?_ (hf.map_smul (σ.symm g) y)⟩
  exact congrArg f (hg.symm.trans (congrArg (· • y) (σ.apply_symm_apply g).symm))

section Frame

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Points of the product of a surface and a circle in polar coordinates. -/
theorem IsCircleProduct.exists_annulusMap_eq {K : SurfaceNeck} {J : K × ℝ → N}
    (hJ : IsCircleProduct J) (t ε : ℝ) (y : N) :
    ∃ x : K.piece, ‖K.plane x‖ = 1 ∧ annulusMap J t ε (K.base x) = (t, y) := by
  obtain ⟨⟨q, θ⟩, rfl⟩ := hJ.surjective y
  have h1 : ((Complex.exp (θ * Complex.I), q) : ℂ × K) ∈ K.region := by
    show Real.exp (-1) < ‖Complex.exp (θ * Complex.I)‖ ∧ ‖Complex.exp (θ * Complex.I)‖ < Real.exp 1
    rw [Complex.norm_exp_ofReal_mul_I]
    simp
  obtain ⟨x, hx⟩ := SurfaceNeck.range_base.symm.subset h1
  refine ⟨x, by rw [SurfaceNeck.plane, hx, Complex.norm_exp_ofReal_mul_I], ?_⟩
  rw [hx]
  refine Prod.ext (by simp [annulusMap, Complex.norm_exp_ofReal_mul_I]) (hJ.eq_iff.2 ⟨rfl, ?_⟩)
  obtain ⟨k, hk⟩ := Complex.log_exp_exists (θ * Complex.I)
  have h5 := congrArg Complex.im hk
  simp only [Complex.log_im, Complex.add_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im] at h5
  refine ⟨-k, ?_⟩
  simp at h5 ⊢
  linarith

namespace SurfaceNeck.IsTurnedFrame

variable {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}
  {K : SurfaceNeck} {J : K × ℝ → N} (h : K.IsTurnedFrame J f v) (hJ : IsCircleProduct J)
include h hJ

theorem contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v := by
  obtain ⟨v', hv', hv'J⟩ := hJ.exists_comp_eq (F := fun q => normalField K.normal q.1)
    (K.isStableFrame.contMDiff_normalField.comp contMDiff_fst) fun _ _ => rfl
  have h1 : v = v' := funext fun y => by
    obtain ⟨q, rfl⟩ := hJ.surjective y
    rw [h.field_eq, hv'J]
  exact h1 ▸ hv'

theorem mul_self (y : N) : v y * v y = -1 := by
  obtain ⟨q, rfl⟩ := hJ.surjective y
  rw [h.field_eq]
  exact K.isStableFrame.normal_mul_self _

end SurfaceNeck.IsTurnedFrame

end Frame

end FurtherProofs.PropertyP
