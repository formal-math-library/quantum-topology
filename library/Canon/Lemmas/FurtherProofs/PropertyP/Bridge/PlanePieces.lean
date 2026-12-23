/-
Coverings of products of parts of the plane and the surface of a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoleRoots
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartInverse
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlaneDeriv
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ProductCollar

/-!
# Parts of the plane

Two functions without zeros on a part of the plane, next to those on the surface of a neck, define a
covering of the product of this part and the surface.  Maps of the plane lift to such coverings.

## Main definitions

* `FurtherProofs.PropertyP.IsPlaneLabelling F O`: functions without zeros on the part `O`.
* `FurtherProofs.PropertyP.SurfaceNeck.planePiece`: the covering.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.exists_planeMap`: maps of the plane lift.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The two functions are smooth and without zeros on the part `O` of the plane. -/
structure IsPlaneLabelling (F : Fin 2 → ℂ → ℂ) (O : Opens ℂ) : Prop where
  contDiffOn (i : Fin 2) : ContDiffOn ℝ ∞ (F i) O
  ne_zero (i : Fin 2) : ∀ w ∈ O, F i w ≠ 0

namespace SurfaceNeck

variable (K : SurfaceNeck) {F F' : Fin 2 → ℂ → ℂ} {O O' : Opens ℂ}

/-- The second and the first function of the neck, times functions of the plane. -/
def planeLabel (F : Fin 2 → ℂ → ℂ) (i : Fin 2) (p : ℂ × K) : ℂ := ![K.right, K.left] i p.2 * F i p.1

/-- The product of a part of the plane with the surface. -/
def planeRegion (O : Opens ℂ) : Opens (ℂ × K) := ⟨{p | p.1 ∈ O}, O.2.preimage continuous_fst⟩

theorem norm_labels (i : Fin 2) (s : K) : ‖![K.right, K.left] i s‖ = 1 := by
  fin_cases i
  exacts [K.norm_right _, K.norm_left _]

theorem isLabelling_plane (h : IsPlaneLabelling F O) :
    IsLabelling (𝓘(ℝ, ℂ).prod (𝓡 2)) (K.planeLabel F) (K.planeRegion O) where
  contMDiffOn i := by
    refine contMDiffOn_complex_mul (ContMDiff.contMDiffOn ?_)
      ((h.contDiffOn i).contMDiffOn.comp contMDiffOn_fst fun _ hp => hp)
    fin_cases i
    exacts [K.contMDiff_right.comp contMDiff_snd, K.contMDiff_left.comp contMDiff_snd]
  ne_zero i p hp := mul_ne_zero (norm_ne_zero_iff.1 (K.norm_labels i p.2 ▸ one_ne_zero))
    (h.ne_zero i _ hp)

/-- **The covering of the product** of a part of the plane and the surface. -/
def planePiece (h : IsPlaneLabelling F O) : Piece (Fin 2 → ℤˣ) pairTwist :=
  (K.isLabelling_plane h).piece finrank_neck K.isLocalFrameOn

/-- The projection of the covering. -/
def planeBase (h : IsPlaneLabelling F O) : K.planePiece h → ℂ × K :=
  (K.isLabelling_plane h).base finrank_neck K.isLocalFrameOn

variable {K} {h : IsPlaneLabelling F O} {h' : IsPlaneLabelling F' O'}

theorem planeBase_mem (x : K.planePiece h) : (K.planeBase h x).1 ∈ O := IsLabelling.base_mem x

@[simp] theorem planeBase_smul (g : Fin 2 → ℤˣ) (x : K.planePiece h) :
    K.planeBase h (g • x) = K.planeBase h x := IsLabelling.base_smul g x

theorem contMDiff_planeBase : ContMDiff (𝓡 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ (K.planeBase h) :=
  IsLabelling.contMDiff_base

theorem planeBase_eq_iff {x y : K.planePiece h} :
    K.planeBase h x = K.planeBase h y ↔ ∃ g : Fin 2 → ℤˣ, g • x = y := IsLabelling.base_eq_iff

theorem exists_planeBase_eq {p : ℂ × K} (hp : p.1 ∈ O) : ∃ x, K.planeBase h x = p :=
  (IsLabelling.range_base (hA := K.isLabelling_plane h) (hE := finrank_neck)
    (he := K.isLocalFrameOn)).superset hp

theorem isCompact_preimage_planeBase {C : Set (ℂ × K)} (hC : IsCompact C) (hCO : ∀ p ∈ C, p.1 ∈ O) :
    IsCompact (K.planeBase h ⁻¹' C) := IsLabelling.isCompact_preimage_base hC hCO

/-- **Maps of the plane lift.**  Up to a positive factor and a small angle, `c` is a square root of
the complex linear part of the derivative. -/
theorem exists_planeMap (h : IsPlaneLabelling F O) (h' : IsPlaneLabelling F' O') {φ c : ℂ → ℂ}
    (hφ : MapsTo φ O O') (hφi : InjOn φ O) (hφs : ContDiffOn ℝ ∞ φ O) (hc : ContDiffOn ℝ ∞ c O)
    (hφc : ∀ w ∈ O, c w ≠ 0 ∧ 0 < (planeDeriv φ w).det ∧
      0 ≤ (planeDeriv φ w * complexMatrix (conj (c w * c w))).trace)
    (hF : ∀ i, IsSquareTimes O (F i) fun w => F' i (φ w)) :
    ∃ m : K.planePiece h → K.planePiece h', Piece.IsPart m ∧
      Piece.CarriesField m (fun x => normalField K.normal (K.planeBase h x).2)
        (fun x => normalField K.normal (K.planeBase h' x).2) ∧
      ∀ x, K.planeBase h' (m x) = (φ (K.planeBase h x).1, (K.planeBase h x).2) := by
  choose r hr hrF using hF
  let g : ℂ × K → ℂ × K := fun p => (φ p.1, p.2)
  have hg : MapsTo g (K.planeRegion O) (K.planeRegion O') := fun p hp => hφ hp
  have hgi : InjOn g (K.planeRegion O) := fun p hp p' hp' he => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    exact Prod.ext (hφi hp hp' h1) h2
  have hgr : ∀ i, ∀ p ∈ K.planeRegion O, K.planeLabel F' i (g p) =
      r i p.1 ^ 2 * K.planeLabel F i p := fun i p hp => by
    have h1 : F' i (φ p.1) = r i p.1 ^ 2 * F i p.1 := (hrF i p.1 hp).2
    show _ * F' i (φ p.1) = _
    rw [h1]
    exact mul_left_comm _ _ _
  have hn : ∀ p : ℂ × K, normalField K.normal p.2 * normalField K.normal p.2 = -1 := fun p =>
    K.isStableFrame.normal_mul_self _
  have hns : ContMDiffOn (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : ℂ × K => normalField K.normal p.2) (K.planeRegion O) :=
    (K.isStableFrame.contMDiff_normalField.comp contMDiff_snd).contMDiffOn
  have hB : ∀ p ∈ K.planeRegion O, IsPlaneAt (stableFrame planeFrame K.normal K.tangent)
      (stableFrame planeFrame K.normal K.tangent) (normalField K.normal p.2) (planeDeriv φ p.1) g
        p := fun p hp =>
    K.isStableFrame.isPlaneAt ((hφs p.1 hp).contDiffAt (O.2.mem_nhds hp)) p.2
  have hrc : ∀ i, ContinuousOn (fun p : ℂ × K => r i p.1) (K.planeRegion O) := fun i =>
    (hr i).comp continuousOn_fst fun _ hp => hp
  refine ⟨IsLabelling.map (K.isLabelling_plane h) finrank_neck K.isLocalFrameOn
    (K.isLabelling_plane h') finrank_neck K.isLocalFrameOn hg hgr, ?_, ?_, fun x =>
      IsLabelling.base_map hg hgr x⟩
  · exact IsLabelling.isPart_map hg hgr (fun p hp => (hB p hp).contMDiffAt.contMDiffWithinAt) hrc
      hgi fun p hp => ⟨_, (det_planeMatrix (hn p) _).symm ▸ (hφc p.1 hp).2.1, (hB p hp).mfderiv_eq⟩
  · exact IsLabelling.carriesField_map_of_plane hg (c := fun p => c p.1) hns (fun p _ => hn p) hB
      hgr hrc (fun p hp => (hφc p.1 hp).2.1) (hc.contMDiffOn.comp contMDiffOn_fst fun _ hp => hp)
      (fun p hp => (hφc p.1 hp).1) (fun p hp => (hφc p.1 hp).2.2)
      (s' := fun p => normalField K.normal p.2) fun _ _ => rfl

end SurfaceNeck

end FurtherProofs.PropertyP
