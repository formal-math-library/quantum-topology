/-
Frames and labels of surfaces which are visible in discs with holes.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.ReflectedDisc
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.StableTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.TurnedDisc
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SquareTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.PairingPower

/-!
# Visible surfaces with other frames

Whether a surface is visible in a disc with an odd number of holes depends neither on its stable
frame nor on squares in its two maps to the circle.  Two stable frames differ by a turn about the
normal, if one of them is replaced by the opposite one, and every map to the circle is, up to a
square, the product of at most two maps across bands on which the second label is odd.  So all
surfaces of one complexity whose two labels have an odd product are visible if one of them is.

## Main results

* `FurtherProofs.PropertyP.exists_stableMatrix`: two stable frames.
* `FurtherProofs.PropertyP.SurfaceNeck.IsDiscVisible.reframe`: any stable frame will do.
* `FurtherProofs.PropertyP.SurfaceNeck.IsDiscVisible.of_labels`: other surfaces and labels.
* `FurtherProofs.PropertyP.SurfaceNeck.IsDiscVisible.of_odd`: labels with an odd product.
-/

open scoped Manifold ContDiff ComplexConjugate Quaternion
open Set Function Manifold
open AlgebraicTopology (eulerCharacteristic_eq_of_homeomorph)
open Canon (IsAnnularBand)
open Canon.IsAnnularBand (dualMap)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The map across the image of a band under a diffeomorphism. -/
theorem dualMap_diffeomorph_comp {S S' : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [TopologicalSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] {e : ℝ × ℝ → S} (he : IsAnnularBand (𝓡 2) e)
    (Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S') (s : S) : dualMap (Φ ∘ e) (Φ s) = dualMap e s := by
  by_cases hs : ∃ q, e q = s
  · obtain ⟨q, rfl⟩ := hs
    exact ((he.diffeomorph_comp Φ).dualMap_apply q).trans (he.dualMap_apply q).symm
  · have h1 : dualMap e s = 1 := extend_apply' _ _ _ hs
    exact (extend_apply' _ _ _ fun ⟨q, hq⟩ => hs ⟨q, Φ.injective hq⟩).trans h1.symm

section Frames

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) ∞ S'] {n k : Fin 3 → S → ℝ} {u t : Fin 3 → (r : S) → TangentSpace (𝓡 2) r}

/-- Two stable frames of a connected surface have the same orientation or opposite ones. -/
theorem exists_stableMatrix [ConnectedSpace S] (hn : IsStableFrame (𝓡 2) n u)
    (hk : IsStableFrame (𝓡 2) k t) :
    ∃ M : S → Matrix (Fin 3) (Fin 3) ℝ, ((∀ s, 0 < (M s).det) ∨ ∀ s, (M s).det < 0) ∧
      ∀ s i, n i s = ∑ j, M s i j * k j s ∧ u i s = ∑ j, M s i j • t j s := by
  obtain ⟨B, hB, hB0, hBe⟩ := exists_frameMatrix (g := (id : ℂ × S → ℂ × S))
    (Diffeomorph.refl (𝓘(ℝ, ℂ).prod (𝓡 2)) (ℂ × S) ∞).isLocalDiffeomorph
    (isLocalFrameOn_stableFrame isLocalFrameOn_planeFrame hn)
    (isLocalFrameOn_stableFrame isLocalFrameOn_planeFrame hk)
  have h1 (w : ℂ × S) (i) : stableFrame planeFrame n u i w =
      ((B w i 0 • 1 + (∑ j : Fin 3, B w i j.succ * k j w.2) • Complex.I,
        ∑ j : Fin 3, B w i j.succ • t j w.2) : ℂ × EuclideanSpace ℝ (Fin 2)) := by
    refine Eq.trans ?_ ((hBe w i).trans (sum_smul_stableFrame (B w i) w))
    exact (congrArg (fun L => L (stableFrame planeFrame n u i w)) mfderiv_id).symm
  have h2 (w) : (B w).det = ((B w).submatrix Fin.succ Fin.succ).det := by
    have h3 : (1 : ℂ) = B w 0 0 • 1 + (∑ j : Fin 3, B w 0 j.succ * k j w.2) • Complex.I :=
      congrArg Prod.fst (h1 w 0)
    have h4 (i : Fin 3) : n i w.2 • Complex.I = B w i.succ 0 • 1 +
        (∑ j : Fin 3, B w i.succ j.succ * k j w.2) • Complex.I := congrArg Prod.fst (h1 w i.succ)
    have h5 : B w 0 0 = 1 := by simpa using (congrArg Complex.re h3).symm
    have h6 (i : Fin 3) : B w i.succ 0 = 0 := by simpa using (congrArg Complex.re (h4 i)).symm
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => by
      rw [h6, mul_zero, zero_mul], h5, Fin.succAbove_zero]
    simp
  refine ⟨fun s => (B (0, s)).submatrix Fin.succ Fin.succ, ?_, fun s i => ?_⟩
  · simp only [← h2]
    exact (forall_det_pos_or_neg hB hB0).imp (fun h s => h _) fun h s => h _
  · have h3 : n i s • Complex.I = B (0, s) i.succ 0 • 1 +
        (∑ j : Fin 3, B (0, s) i.succ j.succ * k j s) • Complex.I :=
      congrArg Prod.fst (h1 (0, s) i.succ)
    exact ⟨by simpa using congrArg Complex.im h3, congrArg Prod.snd (h1 (0, s) i.succ)⟩

/-- The stable frame which a diffeomorphism carries to a given one. -/
theorem IsStableFrame.pullback {k : Fin 3 → S' → ℝ} {t : Fin 3 → (r : S') → TangentSpace (𝓡 2) r}
    (h : IsStableFrame (𝓡 2) k t) (Θ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S') :
    IsStableFrame (𝓡 2) (fun i s => k i (Θ s))
      fun i => VectorField.mpullback (𝓡 2) (𝓡 2) Θ (t i) := by
  have h1 (s) (c : Fin 3 → ℝ) : mfderiv (𝓡 2) (𝓡 2) Θ s
      (∑ i, c i • VectorField.mpullback (𝓡 2) (𝓡 2) Θ (t i) s) = ∑ i, c i • t i (Θ s) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, mfderiv_mpullback Θ.isLocalDiffeomorph]
  have h2 (s) : Injective (mfderiv (𝓡 2) (𝓡 2) Θ s) :=
    ((Θ.isLocalDiffeomorph s).mfderivToContinuousLinearEquiv (by simp)).injective
  exact
    { contMDiff_normal := fun i => (h.contMDiff_normal i).comp Θ.contMDiff
      contMDiff_tangent := fun i => ContMDiff.mpullback_vectorField (h.contMDiff_tangent i)
        Θ.contMDiff (n := ∞) (fun s =>
          ⟨(Θ.isLocalDiffeomorph s).mfderivToContinuousLinearEquiv (by simp), rfl⟩) le_rfl
      sum_mul_self := fun s => h.sum_mul_self _
      sum_smul := fun s => h2 s ((h1 s fun i => k i (Θ s)).trans
        ((h.sum_smul _).trans (map_zero _).symm))
      eq_zero := fun s c hc hc' => h.eq_zero _ c hc ((h1 s c).symm.trans
        ((congrArg _ hc').trans (map_zero _)))
      exists_eq := fun s v => (h.exists_eq _ (mfderiv (𝓡 2) (𝓡 2) Θ s v)).imp fun c hc =>
        h2 s ((h1 s c).trans hc) }

end Frames

namespace SurfaceNeck

variable {K K' : SurfaceNeck}

/-- A map to the circle which has an odd pairing with the second label is a square times the map
across a band on which the second label is odd. -/
theorem exists_band_sq_mul (o : Manifold.Orientation (𝓡 2) K) {ψ : K → ℂ}
    (hψ : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ) (hψ1 : ∀ s, ‖ψ s‖ = 1) {m : ℤ} (hm : Odd m)
    (h : circlePairing o ψ K.right = m) :
    ∃ (e : ℝ × ℝ → K) (d : ℤ) (r : K → ℂ), IsAnnularBand (𝓡 2) e ∧ Odd d ∧
      HasDegree K.right (fun t => e (t, 0)) d ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ r ∧ (∀ s, ‖r s‖ = 1) ∧
        ∀ s, ψ s = dualMap e s * (r s * r s) := by
  obtain ⟨e, n, k, he, hn, hd, hk, hk1⟩ :=
    exists_band_hasDegree_odd o hψ hψ1 K.contMDiff_right K.norm_right hm h
  obtain ⟨g, hS⟩ := exists_isOfType o
  obtain ⟨Φ, r, t, hr, ht, hrt⟩ := exists_diffeomorph_sq_mul_eq o o hS hS he.contMDiff_dualMap
    (fun _ => Circle.norm_coe _) K.contMDiff_right K.norm_right hψ hψ1 K.contMDiff_right
    K.norm_right hk hm hk1 h
  have hr1 (s) : ‖r s‖ = 1 := by
    have h1 := congrArg norm (hrt s).1
    rw [norm_mul, Circle.norm_coe, mul_one, hψ1, norm_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have ht1 (s) : ‖t s‖ = 1 := by
    have h1 := congrArg norm (hrt s).2
    rw [norm_mul, K.norm_right, mul_one, K.norm_right, norm_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  obtain ⟨k', hk'⟩ := exists_hasDegree (f := t) (c := fun x => e (x, 0))
    (ht.continuous.comp (he.contMDiff.continuous.comp (by fun_prop))) (fun _ => ht1 _)
    fun x => he.periodic x 0
  refine ⟨Φ ∘ e, k' + k' + n, r ∘ Φ.symm, he.diffeomorph_comp Φ, (Even.add_self k').add_odd hn, ?_,
    hr.comp Φ.symm.contMDiff, fun s => hr1 _, fun s => ?_⟩
  · obtain ⟨θ, h1, h2, h3⟩ := (hk'.mul hk').mul hd
    refine ⟨θ, h1, h2, fun x => ?_⟩
    have h4 := (hrt (e (x, 0))).2
    rw [pow_two] at h4
    exact h4.symm.trans (h3 x)
  · obtain ⟨s, rfl⟩ : ∃ s', Φ s' = s := Φ.surjective s
    rw [dualMap_diffeomorph_comp he, comp_apply, Φ.symm_apply_apply, ← (hrt s).1]
    ring

/-- Necks with equal frames. -/
theorem reframe_congr {n : Fin 3 → K → ℝ} {u u' : Fin 3 → (s : K) → TangentSpace (𝓡 2) s}
    (h : IsStableFrame (𝓡 2) n u) (h' : IsStableFrame (𝓡 2) n u') (huu' : u = u') :
    K.reframe h = K.reframe h' := by
  subst huu'
  rfl

/-- Turns of the frame one after the other. -/
theorem reframe_turned_turned {ψ ψ' φ : K → ℂ} (hψ : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ)
    (hψ1 : ∀ s, ‖ψ s‖ = 1) (hψ' : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ') (hψ1' : ∀ s, ‖ψ' s‖ = 1)
    (hφ : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ φ) (hφ1 : ∀ s, ‖φ s‖ = 1) (h : ∀ s, φ s = ψ s * ψ' s) :
    (K.reframe (K.isStableFrame.turned hψ hψ1)).reframe
      ((K.isStableFrame.turned hψ hψ1).turned hψ' hψ1') =
        K.reframe (K.isStableFrame.turned hφ hφ1) := by
  obtain rfl : φ = fun s => ψ s * ψ' s := funext h
  simp only [reframe, turnedTangent_turnedTangent K.isStableFrame]

section

variable {m : ℕ} {c : Fin m → ℝ}

/-- Parallel copies of a surface in another covering of the same space. -/
theorem discPlaces_comp {X : TwistedSpace} {j : K.disc c → X.toPiece} (hj : Piece.IsPart j)
    {G : K'.disc c → K.disc c} (hG : Piece.IsPart G) (hGs : Surjective G)
    (hGp : ∀ x, K.discPlane c (G x) = K'.discPlane c x) (k : ℕ) :
    discPlaces (hj.comp hG) k = discPlaces hj k := by
  refine List.map_congr_left fun i _ => ?_
  have h1 : (j ∘ G) '' univ = j '' univ := by
    rw [image_univ, image_univ, hGs.range_comp]
  have h2 : extend (j ∘ G) (fun x => K'.discPlane c x - -(slotTime i * Complex.I)) 0 =
      extend j (fun x => K.discPlane c x - -(slotTime i * Complex.I)) 0 := funext fun y => by
    by_cases hy : ∃ x, j x = y
    · obtain ⟨x, rfl⟩ := hy
      obtain ⟨x, rfl⟩ := hGs x
      exact ((hj.comp hG).injective.extend_apply _ _ x).trans (by
        rw [← hGp]
        exact (hj.injective.extend_apply
          (fun x => K.discPlane c x - -(slotTime i * Complex.I)) 0 (G x)).symm)
    · exact (extend_apply' _ _ _ fun ⟨x, hx⟩ => hy ⟨G x, hx⟩).trans (extend_apply' _ _ _ hy).symm
  unfold Place.map
  congr 1

/-- **Visible surfaces on other manifolds**: a diffeomorphism may change the labels by squares. -/
theorem IsDiscVisible.of_diffeomorph {n : Counting} {α : ℝ} (hV : K.IsDiscVisible c n α)
    (Θ : K' ≃ₘ⟮𝓡 2, 𝓡 2⟯ K) {r t : K' → ℂ} (hr : Continuous r) (ht : Continuous t)
    (hl : ∀ s, K.left (Θ s) = r s ^ 2 * K'.left s) (hr' : ∀ s, K.right (Θ s) = t s ^ 2 * K'.right s)
    (hn : ∀ i s, K'.normal i s = K.normal i (Θ s))
    (hu : ∀ i s, mfderiv (𝓡 2) (𝓡 2) Θ s (K'.tangent i s) = K.tangent i (Θ s)) :
    K'.IsDiscVisible c n α := by
  obtain ⟨X, j, hj, l, hX, hl', hlj, hg⟩ := hV
  let g : ℂ × K' → ℂ × K := fun p => (p.1, Θ p.2)
  let ρ : Fin 2 → ℂ × K' → ℂ := ![fun p => r p.2, fun p => t p.2]
  have hgm : MapsTo g (K'.discRegion c) (K.discRegion c) := fun p hp => hp
  have hρ : ∀ i, ∀ p ∈ K'.discRegion c, K.discLabel c i (g p) = ρ i p ^ 2 * K'.discLabel c i p := by
    refine Fin.forall_fin_two.2 ⟨fun p _ => ?_, fun p _ => hr' p.2⟩
    show K.left (Θ p.2) * _ = r p.2 ^ 2 * (K'.left p.2 * _)
    rw [hl, mul_assoc]
  have hgs : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ g :=
    contMDiff_fst.prodMk (Θ.contMDiff.comp contMDiff_snd)
  have hρc : ∀ i, ContinuousOn (ρ i) (K'.discRegion c) := Fin.forall_fin_two.2
    ⟨(hr.comp continuous_snd).continuousOn, (ht.comp continuous_snd).continuousOn⟩
  have hB (i) (p : ℂ × K') : mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) g p
      (stableFrame planeFrame K'.normal K'.tangent i p) =
        stableFrame planeFrame K.normal K.tangent i (g p) := by
    have h1 := mfderiv_prodMap (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) (I' := 𝓡 2) (J' := 𝓡 2) (p := p)
      (mdifferentiableAt_id (x := p.1)) ((Θ.contMDiff p.2).mdifferentiableAt (by simp))
    refine (congrArg (fun L => L (stableFrame planeFrame K'.normal K'.tangent i p)) h1).trans ?_
    refine Fin.cases (Prod.ext ?_ ?_) (fun i => Prod.ext ?_ ?_) i
    · rw [mfderiv_id]
      rfl
    · exact map_zero (mfderiv (𝓡 2) (𝓡 2) Θ p.2)
    · rw [mfderiv_id]
      exact congrArg (fun a : ℝ => a • Complex.I) (hn i p.2)
    · exact hu i p.2
  let G := IsLabelling.map (K'.isLabelling_disc c) finrank_neck K'.isLocalFrameOn
    (K.isLabelling_disc c) finrank_neck K.isLocalFrameOn hgm hρ
  have hG : Piece.IsPart G := IsLabelling.isPart_map hgm hρ hgs.contMDiffOn hρc
    (fun p _ q _ h => Prod.ext (Prod.ext_iff.1 h).1 (Θ.injective (Prod.ext_iff.1 h).2))
    fun p _ => ⟨1, by simp, fun i => by simp [hB, Matrix.one_apply]⟩
  have hGb (x) : K.discBase c (G x) = g (K'.discBase c x) := IsLabelling.base_map hgm hρ x
  have hGs : Surjective G := by
    refine range_eq_univ.1 ((IsLabelling.range_map hgm hρ).trans (eq_univ_of_forall fun y => ?_))
    exact ⟨((K.discBase c y).1, Θ.symm (K.discBase c y).2), IsLabelling.base_mem y,
      Prod.ext rfl (Θ.apply_symm_apply _)⟩
  have hGf : Piece.CarriesField G (fun x => normalField K'.normal (K'.discBase c x).2)
      fun x => normalField K.normal (K.discBase c x).2 :=
    IsLabelling.carriesField_map hgm hρ hgs.contMDiffOn hρc (u := fun _ => 1) (v := fun _ => 1)
      (P := fun _ => 1) contMDiffOn_const contMDiffOn_const (fun _ _ => contMDiffOn_const)
      (fun _ _ => norm_one) (fun _ _ => norm_one) (fun _ _ _ => by simp) (fun _ _ => rfl)
      (fun i p _ => by simp [hB, Matrix.one_apply]) (s := fun p => normalField K'.normal p.2)
      (s' := fun p => normalField K.normal p.2) fun p _ => by
        show normalField K.normal (Θ p.2) = star (1 : ℍ[ℝ]) * normalField K'.normal p.2 * 1
        rw [star_one, one_mul, mul_one]
        simp only [normalField, hn]
        rfl
  have hjp := hj.isPart
  refine ⟨X, j ∘ G, ⟨hjp.comp hG, hj.carriesField.comp hGf hjp hG⟩, l, hX, hl',
    fun p hp => (hlj p hp).mono_right (range_comp_subset_range _ _), ?_⟩
  have hK : K'.complexity = K.complexity :=
    congrArg Neg.neg (eulerCharacteristic_eq_of_homeomorph Θ.toHomeomorph)
  simp only [hK, discPlaces_comp hjp hG hGs fun x => congrArg (fun p => conj p.1) (hGb x)]
  exact hg

end

variable {n : Counting} (hn : IsInvariant n) (hH : HasBandHoles n) {m : ℕ} (hm : Odd m)
  {c : Fin m → ℝ} (hc : Injective c) (hc1 : ∀ i, |c i| < 1) {α : ℝ}

include hn hH hm hc hc1

/-- The frame may be turned by a map which has an odd pairing with the second label. -/
private theorem IsDiscVisible.turned_of_odd (o : Manifold.Orientation (𝓡 2) K) {ψ : K → ℂ}
    (hψ : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ) (hψ1 : ∀ s, ‖ψ s‖ = 1) {k : ℤ} (hk : Odd k)
    (h : circlePairing o ψ K.right = k) (hV : K.IsDiscVisible c n α) :
    (K.reframe (K.isStableFrame.turned hψ hψ1)).IsDiscVisible c n α := by
  obtain ⟨e, d, r, he, hd, hed, hr, hr1, hψr⟩ := exists_band_sq_mul o hψ hψ1 hk h
  have hr2 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => r s * r s :=
    contMDiffOn_univ.1 (contMDiffOn_complex_mul hr.contMDiffOn hr.contMDiffOn)
  have hr3 (s : K) : ‖r s * r s‖ = 1 := by rw [norm_mul, hr1, mul_one]
  rw [← K.reframe_turned_turned he.contMDiff_dualMap (fun _ => Circle.norm_coe _) hr2 hr3 hψ hψ1
    hψr]
  exact IsDiscVisible.turned_sq (K := K.reframe (K.isStableFrame.turned he.contMDiff_dualMap
    fun _ => Circle.norm_coe _)) hn hr hr1 hr2 hr3 (fun _ => rfl)
      (hV.turned hn hH hm hc hc1 he hd hed)

/-- **The frame may be turned by any map to the circle.** -/
theorem IsDiscVisible.turned_of_norm_eq_one {ψ : K → ℂ} (hψ : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ)
    (hψ1 : ∀ s, ‖ψ s‖ = 1) (hV : K.IsDiscVisible c n α) :
    (K.reframe (K.isStableFrame.turned hψ hψ1)).IsDiscVisible c n α := by
  obtain ⟨o, u, k, hu, hu1, hk, h⟩ := K.exists_odd
  obtain ⟨l, hl⟩ := exists_int_circlePairing_eq o hψ hψ1 K.contMDiff_right K.norm_right
  rcases Int.even_or_odd l with hl1 | hl1
  · have hv : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => conj (u s) :=
      Complex.conjCLE.contDiff.comp_contMDiff hu
    have hv1 (s) : ‖conj (u s)‖ = 1 := (Complex.norm_conj _).trans (hu1 s)
    have hφ : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => ψ s * u s :=
      contMDiffOn_univ.1 (contMDiffOn_complex_mul hψ.contMDiffOn hu.contMDiffOn)
    have hφ1 (s) : ‖ψ s * u s‖ = 1 := by rw [norm_mul, hψ1, hu1, mul_one]
    rw [← K.reframe_turned_turned hφ hφ1 hv hv1 hψ hψ1 fun s => by
      rw [mul_assoc, Complex.mul_conj', hu1, Complex.ofReal_one, one_pow, mul_one]]
    refine IsDiscVisible.turned_of_odd (K := K.reframe (K.isStableFrame.turned hφ hφ1)) hn hH hm hc
      hc1 o hv hv1 hk.neg ?_ (hV.turned_of_odd hn hH hm hc hc1 o hφ hφ1 (hl1.add_odd hk) ?_)
    · exact (circlePairing_conj o hu hu1 K.contMDiff_right K.norm_right).trans (by simp [h])
    · rw [circlePairing_mul_left o hψ hψ1 hu hu1 K.contMDiff_right K.norm_right, hl, h,
        Int.cast_add]
  · exact hV.turned_of_odd hn hH hm hc hc1 o hψ hψ1 hl1 hl

/-- The frame may be changed to another one of the same orientation. -/
private theorem IsDiscVisible.reframe_of_det_pos (hV : K.IsDiscVisible c n α) {ν : Fin 3 → K → ℝ}
    {u : Fin 3 → (s : K) → TangentSpace (𝓡 2) s} (h : IsStableFrame (𝓡 2) ν u)
    (hM : ∀ s, ∃ M : Matrix (Fin 3) (Fin 3) ℝ, 0 < M.det ∧
      ∀ i, ν i s = ∑ j, M i j * K.normal j s ∧ u i s = ∑ j, M i j • K.tangent j s) :
    (K.reframe h).IsDiscVisible c n α := by
  obtain ⟨ψ, hψ, hψ1, f, hf, hff, hfb⟩ := K.exists_turned (c := c) h hM
  exact IsDiscVisible.of_isPart (K := K.reframe (K.isStableFrame.turned hψ hψ1)) hn h hf hff hfb
    (hV.turned_of_norm_eq_one hn hH hm hc hc1 hψ hψ1)

omit hH hm hc in
/-- The frame may be changed to the opposite one. -/
private theorem IsDiscVisible.reframe_neg (hV : K.IsDiscVisible c n α) :
    (K.reframe K.isStableFrame.neg).IsDiscVisible c n α := by
  have h1 : turnedTangent (-K.normal) K.tangent (fun _ => -1) = -K.tangent := by
    funext i s
    simp [turnedTangent]
  have h2 := IsDiscVisible.turned_sq (K := K.reframe K.isStableFrame.neg_normal) hn
    (r := fun _ => Complex.I) (ψ := fun _ => -1) contMDiff_const (fun _ => Complex.norm_I)
    contMDiff_const (fun _ => by simp) (fun _ => Complex.I_mul_I.symm) (hV.neg_normal hn hc1)
  refine Eq.mp (congrArg (fun K : SurfaceNeck => K.IsDiscVisible c n α) ?_) h2
  exact K.reframe_congr _ K.isStableFrame.neg h1

/-- **Any stable frame** of a visible surface will do. -/
theorem IsDiscVisible.reframe (hV : K.IsDiscVisible c n α) {ν : Fin 3 → K → ℝ}
    {u : Fin 3 → (s : K) → TangentSpace (𝓡 2) s} (h : IsStableFrame (𝓡 2) ν u) :
    (K.reframe h).IsDiscVisible c n α := by
  obtain ⟨M, hM, hMr⟩ := exists_stableMatrix h K.isStableFrame
  rcases hM with hM | hM
  · exact hV.reframe_of_det_pos hn hH hm hc hc1 h fun s => ⟨M s, hM s, hMr s⟩
  · have h1 (s : K) (i) : ν i s = ∑ j, (-M s) i j * (-K.normal) j s ∧
        u i s = ∑ j, (-M s) i j • (-K.tangent) j s :=
      ⟨(hMr s i).1.trans (Finset.sum_congr rfl fun j _ => (neg_mul_neg _ _).symm),
        (hMr s i).2.trans (Finset.sum_congr rfl fun j _ => (neg_smul_neg _ _).symm)⟩
    have h2 (s : K) : 0 < (-M s).det := by
      rw [Matrix.det_neg, Fintype.card_fin]
      linarith [hM s]
    exact IsDiscVisible.reframe_of_det_pos (K := K.reframe K.isStableFrame.neg) hn hH hm hc hc1
      (hV.reframe_neg hn hc1) h fun s => ⟨-M s, h2 s, h1 s⟩

/-- **Visible surfaces with other labels**: neither the frame matters nor squares in the labels. -/
theorem IsDiscVisible.of_labels (hV : K.IsDiscVisible c n α) (Θ : K' ≃ₘ⟮𝓡 2, 𝓡 2⟯ K) {r t : K' → ℂ}
    (hr : Continuous r) (ht : Continuous t) (hl : ∀ s, K.left (Θ s) = r s ^ 2 * K'.left s)
    (hr' : ∀ s, K.right (Θ s) = t s ^ 2 * K'.right s) : K'.IsDiscVisible c n α := by
  have h := K.isStableFrame.pullback Θ
  have h1 : (K'.reframe h).IsDiscVisible c n α := hV.of_diffeomorph (K' := K'.reframe h) Θ hr ht hl
    hr' (fun _ _ => rfl) fun i s => mfderiv_mpullback Θ.isLocalDiffeomorph _ _
  exact h1.reframe hn hH hm hc hc1 K'.isStableFrame

/-- **Labels with an odd product**: if one surface with such labels is visible then so are all
surfaces of the same complexity with such labels. -/
theorem IsDiscVisible.of_odd (hV : K.IsDiscVisible c n α)
    (hK : ∃ (o : Manifold.Orientation (𝓡 2) K) (k : ℤ), Odd k ∧ circlePairing o K.left K.right = k)
    (hK' : ∃ (o : Manifold.Orientation (𝓡 2) K') (k : ℤ), Odd k ∧
      circlePairing o K'.left K'.right = k)
    (h : K'.complexity = K.complexity) : K'.IsDiscVisible c n α := by
  obtain ⟨o, k, hk, hok⟩ := hK
  obtain ⟨o', k', hk', hok'⟩ := hK'
  obtain ⟨g, hg⟩ := exists_isOfType o
  obtain ⟨g', hg'⟩ := exists_isOfType o'
  obtain rfl : g' = g := by
    have h1 := hg.eulerCharacteristic_eq_of_compact.2
    have h2 := hg'.eulerCharacteristic_eq_of_compact.2
    have h3 : -AlgebraicTopology.eulerCharacteristic K' =
      -AlgebraicTopology.eulerCharacteristic K := h
    omega
  obtain ⟨Θ, r, t, hr, ht, h1⟩ := exists_diffeomorph_sq_mul_eq o' o hg' hg K'.contMDiff_left
    K'.norm_left K'.contMDiff_right K'.norm_right K.contMDiff_left K.norm_left K.contMDiff_right
    K.norm_right hk' hk hok' hok
  exact hV.of_labels hn hH hm hc hc1 Θ hr.continuous ht.continuous (fun s => (h1 s).1.symm)
    fun s => (h1 s).2.symm

end SurfaceNeck

end FurtherProofs.PropertyP
