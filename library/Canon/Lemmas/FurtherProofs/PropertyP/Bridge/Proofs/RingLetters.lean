/-
Letters in a ring of products of the plane and a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Double
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.MovedPoints
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckLift
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RayPlane
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SwappedLabels
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.ConjNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Relabel.Number

/-!
# Letters in a ring

A ring of products of the plane and a surface contains a neck around the surface, for which the two
labels are exchanged.  Insertions at any fibres of the ring may be moved into this neck.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.isPlaneMap_planeBase`: the projection to the plane.
* `FurtherProofs.PropertyP.SurfaceNeck.IsRing.number_places_ne_zero`: the number for the neck.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Function Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- Maps to the plane stay if the group acts through an automorphism. -/
theorem IsPlaneMap.relabel {X : TwistedSpace} {c : X.toPiece → ℂ} {V : Set X.toPiece} {D : Set ℂ}
    (hc : IsPlaneMap c V D) (σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ)) :
    IsPlaneMap (X := (X.relabel σ).toPiece) c V D :=
  { hc with
    smul_mem := fun g => hc.smul_mem (σ g)
    apply_smul := fun g => hc.apply_smul (σ g) }

namespace SurfaceNeck

variable {K : SurfaceNeck}

/-- **The projection to the plane.** -/
theorem isPlaneMap_planeBase {F : Fin 2 → ℂ → ℂ} {O : Opens ℂ} (h : IsPlaneLabelling F O) :
    IsPlaneMap (fun x => (K.planeBase h x).1) univ O where
  isOpen := isOpen_univ
  smul_mem _ _ _ := trivial
  apply_smul g x _ := by rw [planeBase_smul]
  contMDiffOn := (contMDiff_fst.comp contMDiff_planeBase).contMDiffOn
  isCompact {C} hC hCO := by
    have h1 := isCompact_preimage_planeBase (h := h) (hC.prod (isCompact_univ (X := K)))
      fun p hp => hCO hp.1
    convert h1 using 1
    ext x
    simp

/-- The part of the plane for the first piece of a ring is connected. -/
theorem IsRing.isPreconnected {X : TwistedSpace} {O O' : Opens ℂ} {q ρ : ℝ}
    {h : IsPlaneLabelling ![fun w => (1 - w) * (1 - q / w), fun w => w] O}
    {h' : IsPlaneLabelling ![fun w => (1 - w) * (1 - q * w), fun w => w] O'}
    {σ : K.planePiece h → X.toPiece} {τ : K.planePiece h' → X.toPiece} (H : K.IsRing X σ τ ρ) :
    IsPreconnected (O : Set ℂ) := by
  have h1 := (isPreconnected_annulus (X := Unit) (Real.log (q * ρ)) (Real.log ρ⁻¹)).image _
    continuous_fst.continuousOn
  rw [Real.exp_log (mul_pos H.pos H.radius_pos), Real.exp_log (inv_pos.2 H.radius_pos)] at h1
  have h2 : Prod.fst '' {p : ℂ × Unit | q * ρ < ‖p.1‖ ∧ ‖p.1‖ < ρ⁻¹} =
      {z | q * ρ < ‖z‖ ∧ ‖z‖ < ρ⁻¹} := by
    ext z
    simp
  rw [h2] at h1
  convert Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by simp)
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
    h1 (fun _ _ => BoundarylessManifold.isInteriorPoint) (toFinite {1, (q : ℂ)}) using 1
  ext z
  simp [H.mem_iff, and_assoc]

/-- **Letters in a ring.**  Insertions at fibres of the first piece of a ring may be moved into a
neck `k` around the surface, for which the two labels are exchanged. -/
theorem IsRing.number_places_ne_zero {X : TwistedSpace} (hX : X.IsConnected) {O O' : Opens ℂ}
    {q ρ : ℝ}
    {h : IsPlaneLabelling ![fun w => (1 - w) * (1 - q / w), fun w => w] O}
    {h' : IsPlaneLabelling ![fun w => (1 - w) * (1 - q * w), fun w => w] O'}
    {σ : K.planePiece h → X.toPiece} {τ : K.planePiece h' → X.toPiece} (H : K.IsRing X σ τ ρ)
    {k : K.piece → (X.relabel swapSigns).toPiece} (hk : Piece.IsPart k) {e₁ : ℝ} (he : 0 < e₁)
    (hkσ : ∀ x, ∃ y, σ y = k x ∧
      K.planeBase h y = (rayPlane e₁ (Real.log √q) (K.plane x), (K.base x).2))
    {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlσ : ∀ p ∈ l, ∃ w ∈ O,
      p.IsPoint (Function.extend σ (fun x => (K.planeBase h x).1) 0) (range σ) w)
    (h0 : number X l ≠ 0) : number (X.relabel swapSigns) (K.places hk l.length) ≠ 0 := by
  have hXs := hX.relabel (σ := swapSigns)
  have hc := ((K.isPlaneMap_planeBase h).map H.isPart).relabel swapSigns
  rw [image_univ] at hc
  set c := Function.extend σ (fun x => (K.planeBase h x).1) 0
  have hcσ : ∀ y, c (σ y) = (K.planeBase h y).1 := H.isPart.injective.extend_apply _ _
  -- the neck with the opposite frame
  obtain ⟨r, hr, hrs, hrp⟩ := K.exists_conj
  have : Nonempty K.piece := (exists_plane_eq (K := K) (r := 1) (by simp)).nonempty
  obtain ⟨i, hi, hir⟩ := (Piece.isPartOn_univ.2 hr).exists_inverse
  rw [image_univ, hrs.range_eq, Piece.isPartOn_univ] at hi
  have hki := hk.comp hi
  have hip : ∀ x, K.plane (i x) = conj ((K.reframe K.isStableFrame.neg).plane x) := fun x => by
    obtain ⟨x, rfl⟩ := hrs x
    rw [hir x trivial, hrp, Complex.conj_conj]
  have h1 := number_places_reframe_neg isInvariant_number hr hrs hrp hXs hki (l := []) .nil
    (by simp) l.length
  have h2 : ∀ x, k (i x) ∈ range σ ∧
      c (k (i x)) = rayPlane e₁ (Real.log √q) (conj ((K.reframe K.isStableFrame.neg).plane x)) :=
    fun x => by
      obtain ⟨y, hy, hyb⟩ := hkσ (i x)
      exact ⟨⟨y, hy⟩, by rw [← hy, hcσ, hyb, hip]⟩
  have h3 : ∀ x, ∀ y ∈ range σ, c y = c (k (i x)) → y ∈ range (k ∘ i) := by
    rintro x _ ⟨z, rfl⟩ hz
    obtain ⟨y, hy, hyb⟩ := hkσ (i x)
    rw [← hy, hcσ, hcσ, hyb] at hz
    obtain ⟨x', hx'⟩ := K.range_base.ge
      (show (K.plane (i x), (K.planeBase h z).2) ∈ K.region from base_mem (i x))
    obtain ⟨y', hy', hyb'⟩ := hkσ x'
    have h4 : K.planeBase h y' = K.planeBase h z := by
      have h5 : K.plane x' = K.plane (i x) := by rw [plane, hx']
      rw [hyb', h5, hx']
      exact Prod.ext hz.symm rfl
    obtain ⟨g, rfl⟩ := planeBase_eq_iff.1 h4
    refine ⟨r (swapSigns.symm g • x'), ?_⟩
    rw [comp_apply, hir _ trivial, hk.map_smul, ← hy', H.isPart.map_smul]
    exact congrArg (· • σ y') (swapSigns.apply_symm_apply g)
  have h4 : ∀ p ∈ (K.reframe K.isStableFrame.neg).places hki l.length, ∃ w ∈ O,
      Place.IsPoint (X := (X.relabel swapSigns).toPiece) c (range σ) w p := fun p hp => by
    obtain ⟨t, ht, h4⟩ := exists_isPoint_of_mem_places (K := K.reframe K.isStableFrame.neg) hki h2
      ((injOn_rayPlane he.ne').mono fun z hz => norm_pos_iff.1 ((Real.exp_pos _).trans hz.1))
      (fun t ht => by
        have h5 : ((-t : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (neg_ne_zero.2 ((Real.exp_pos _).trans ht.1).ne')
        refine ⟨_, (contDiffAt_rayPlane h5).hasStrictFDerivAt (by simp),
          (planeDeriv_rayPlane (b := Real.log √q) he h5).1.trans_eq ?_⟩
        rw [planeDeriv, Matrix.det_fin_two_of, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring) h3 hp
    refine ⟨_, ?_, h4⟩
    obtain ⟨x, hx⟩ := exists_plane_eq (K := K.reframe K.isStableFrame.neg) ht
    obtain ⟨⟨y, hy⟩, h5⟩ := h2 x
    rw [hx, Complex.conj_ofReal, ← hy, hcσ] at h5
    exact h5 ▸ planeBase_mem y
  have hm : (l.map (Place.relabel swapSigns)).length =
      ((K.reframe K.isStableFrame.neg).places hki l.length).length := by
    rw [List.length_map, SurfaceNeck.places, Slab.length_places, List.length_replicate]
  have h5 := isInvariant_number.eq_of_forall₂_isPoint_of_isPreconnected hXs hc O.2 H.isPreconnected
    (m := l.map (Place.relabel swapSigns))
    (m' := (K.reframe K.isStableFrame.neg).places hki l.length)
    (List.forall₂_iff_zip.2 ⟨hm, fun {p p'} hp => by
      obtain ⟨p, hpl, rfl⟩ := List.mem_map.1 (List.of_mem_zip hp).1
      obtain ⟨w, hw, hpw⟩ := hlσ p hpl
      obtain ⟨w', hw', hpw'⟩ := h4 p' (List.of_mem_zip hp).2
      exact ⟨w, hw, w', hw', ⟨hpw.zeros_eq, hpw.exists_eq⟩, hpw'⟩⟩)
    (hl.relabel (σ := swapSigns)) (isSeparated_places hki _)
  rw [number_relabel swapSigns hX hl] at h5
  rw [List.append_nil, List.append_nil, ← h5] at h1
  have h6 : ∀ {f} (hf : Piece.IsPart f), f = k → K.places hf l.length = K.places hk l.length := by
    rintro _ _ rfl
    rfl
  rw [h6 _ (funext fun x => congrArg k (hir x trivial))] at h1
  exact right_ne_zero_of_mul (h1 ▸ h0)

end SurfaceNeck

end FurtherProofs.PropertyP
