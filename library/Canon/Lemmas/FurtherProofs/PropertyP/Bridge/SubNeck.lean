/-
Parallel necks in a neck around a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PointLists
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ProductCollar
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RayPlane

/-!
# Necks in necks

A neck around a surface contains parallel copies of itself.

## Main definitions

* `FurtherProofs.PropertyP.subPlane j`: the map of the plane for the copy around the circle of
  radius `exp (2 * j / 3)`.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.exists_subNeck`: the copies.
* `FurtherProofs.PropertyP.SurfaceNeck.number_places_of_isPoint`,
  `FurtherProofs.PropertyP.SurfaceNeck.number_subNeck`: surfaces in the neck and in a copy have
  the same numbers.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold Module Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- A map of the plane along the rays: the logarithm `t` of the radius becomes `(t + 2 * j) / 3`. -/
def subPlane (j : ℝ) (z : ℂ) : ℂ :=
  Real.exp ((2 * j - Real.log (z.re ^ 2 + z.im ^ 2)) / 3) * z

variable {j : ℝ} {z : ℂ}

theorem subPlane_eq_rayPlane (j : ℝ) : subPlane j = rayPlane (1 / 3) (2 * j / 3) :=
  funext fun z => by
    rw [subPlane, rayPlane]
    congr 3
    ring

theorem log_norm_subPlane (hz : z ≠ 0) :
    Real.log ‖subPlane j z‖ = (Real.log ‖z‖ + 2 * j) / 3 := by
  rw [subPlane_eq_rayPlane, log_norm_rayPlane hz]
  ring

theorem contDiffAt_subPlane (hz : z ≠ 0) : ContDiffAt ℝ ∞ (subPlane j) z :=
  subPlane_eq_rayPlane j ▸ contDiffAt_rayPlane hz

theorem planeDeriv_subPlane (hz : z ≠ 0) :
    0 < (planeDeriv (subPlane j) z).det ∧ 0 ≤ (planeDeriv (subPlane j) z).trace :=
  subPlane_eq_rayPlane j ▸ planeDeriv_rayPlane (by norm_num) hz

theorem subPlane_conj : subPlane j (conj z) = conj (subPlane j z) :=
  subPlane_eq_rayPlane j ▸ rayPlane_conj

/-- The map along the rays is injective. -/
theorem injOn_subPlane : InjOn (subPlane j) {0}ᶜ :=
  subPlane_eq_rayPlane j ▸ injOn_rayPlane (by norm_num)

namespace SurfaceNeck

variable (K : SurfaceNeck)

/-- **Copies of a neck in itself.** -/
theorem exists_subNeck (hj : j ∈ Icc (-1 : ℝ) 1) : ∃ σ : K.piece → K.piece, Piece.IsPart σ ∧
    Piece.CarriesField σ (fun x => normalField K.normal (K.base x).2)
      (fun x => normalField K.normal (K.base x).2) ∧
    ∀ x, K.base (σ x) = (subPlane j (K.plane x), (K.base x).2) := by
  have hK : ∀ p ∈ K.region, p.1 ≠ 0 := fun p hp => ne_zero_of_mem hp
  have hg : MapsTo (fun p : ℂ × K => (subPlane j p.1, p.2)) K.region K.region := fun p hp => by
    have h1 := log_norm_subPlane (j := j) (hK p hp)
    have h2 : 0 < ‖subPlane j p.1‖ := norm_pos_iff.2
      (mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (hK p hp))
    have h3 := Real.log_exp (-1) ▸ Real.log_lt_log (Real.exp_pos _) hp.1
    have h4 := Real.log_exp 1 ▸ Real.log_lt_log (norm_pos_iff.2 (hK p hp)) hp.2
    exact ⟨(Real.lt_log_iff_exp_lt h2).1 (by rw [h1]; linarith [hj.1]),
      (Real.log_lt_iff_lt_exp h2).1 (by rw [h1]; linarith [hj.2])⟩
  have hg1 : InjOn (fun p : ℂ × K => (subPlane j p.1, p.2)) K.region := fun p hp q hq h =>
    Prod.ext (injOn_subPlane (hK p hp) (hK q hq) (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  have hA : ∀ i, ∀ p ∈ K.region, 0 < (K.label i (subPlane j p.1, p.2) *
      conj (1 ^ 2 * K.label i p)).re := by
    refine Fin.forall_fin_two.2 ⟨fun p hp => ?_, fun p _ => ?_⟩
    · have h1 : K.label 0 (subPlane j p.1, p.2) * conj (1 ^ 2 * K.label 0 p) =
          (Real.exp ((2 * j - Real.log (p.1.re ^ 2 + p.1.im ^ 2)) / 3) * ‖p.1‖ ^ 2 : ℝ) := by
        have h2 := Complex.mul_conj' (K.left p.2)
        have h3 := Complex.mul_conj' p.1
        rw [K.norm_left] at h2
        simp only [label, subPlane, Matrix.cons_val_zero, map_mul, one_pow, one_mul]
        push_cast at h2 h3 ⊢
        linear_combination Complex.exp ((2 * j - Real.log (p.1.re ^ 2 + p.1.im ^ 2)) / 3) *
          (p.1 * conj p.1 * h2 + h3)
      rw [h1, Complex.ofReal_re]
      have := norm_pos_iff.2 (hK p hp)
      positivity
    · have h1 := Complex.mul_conj' (K.right p.2)
      rw [K.norm_right] at h1
      simp [label, h1]
  obtain ⟨σ, h1, h2, h3⟩ := IsLabelling.exists_map_of_plane (hA := K.isLabelling)
    (hE := finrank_neck) (he := K.isLocalFrameOn) (hA' := K.isLabelling) (hE' := finrank_neck)
    (he' := K.isLocalFrameOn) hg (B := fun p => planeDeriv (subPlane j) p.1)
    (s := fun p => normalField K.normal p.2) (s' := fun p => normalField K.normal p.2)
    (c := fun _ => 1) (a := fun _ _ => 1)
    (K.isStableFrame.contMDiff_normalField.comp contMDiff_snd).contMDiffOn
    (fun p _ => K.isStableFrame.normal_mul_self p.2)
    (fun p hp => K.isStableFrame.isPlaneAt (contDiffAt_subPlane (hK p hp)) p.2)
    hg1 (fun p hp => (planeDeriv_subPlane (hK p hp)).1) contMDiffOn_const
    (fun _ _ => one_ne_zero) (fun p hp => by
      simpa [complexMatrix_one] using (planeDeriv_subPlane (hK p hp)).2) (fun _ _ => rfl)
    (fun _ => continuousOn_const) hA
  exact ⟨σ, h2, h3, h1⟩

/-- The coordinate in the plane, with the opposite orientation, as a map to the plane. -/
theorem isPlaneMap : IsPlaneMap (fun x : K.piece => conj (K.plane x)) univ
    {z | Real.exp (-1) < ‖z‖ ∧ ‖z‖ < Real.exp 1} where
  isOpen := isOpen_univ
  smul_mem _ _ _ := trivial
  apply_smul g x _ := by rw [plane, plane, base_smul]
  contMDiffOn := (Complex.conjCLE.contDiff.contMDiff.comp contMDiff_plane).contMDiffOn
  isCompact {C} hC hCD := by
    have h1 : IsCompact ((conj ⁻¹' C : Set ℂ) ×ˢ (univ : Set K)) :=
      (Complex.conjCLE.toHomeomorph.isCompact_preimage.2 hC).prod isCompact_univ
    convert isCompact_preimage_base h1 fun p hp => ?_ using 1
    · ext x
      simp [plane]
    · have h2 := hCD hp.1
      rwa [mem_ofPred, RCLike.norm_conj] at h2

variable {K}

/-- **Parallel copies of the surface** may be replaced by other fibres of the neck. -/
theorem number_places_of_isPoint {n : Counting} (hn : IsInvariant n) {X : TwistedSpace}
    (hX : X.IsConnected) {k : K.piece → X.toPiece} (hk : Piece.IsPart k)
    {P : List (Place X.toPiece)}
    (hP : ∀ p ∈ P, ∃ r ∈ Ioo (Real.exp (-1)) (Real.exp 1),
      p.IsPoint (Function.extend k (fun x => conj (K.plane x)) 0) (k '' univ) (-r : ℝ))
    (hPs : IsSeparated P) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlk : ∀ p ∈ l, Disjoint p.zeros (range k)) :
    n X (K.places hk P.length ++ l) = n X (P ++ l) := by
  have hc := K.isPlaneMap.map hk
  let S : Set ℂ := (fun r : ℝ => ((-r : ℝ) : ℂ)) '' Ioo (Real.exp (-1)) (Real.exp 1)
  have hS : Convex ℝ S := (convex_Ioo _ _).is_linear_image
    ⟨fun r s => by push_cast; ring, fun a r => by simp⟩
  have hS' : S.Infinite := (Ioo_infinite (Real.exp_lt_exp.2 (by norm_num))).image
    fun r _ s _ h => neg_injective (Complex.ofReal_injective h)
  have h1 : ∀ p ∈ K.places hk P.length, ∃ z ∈ S,
      p.IsPoint (Function.extend k (fun x => conj (K.plane x)) 0) (k '' univ) z := fun p hp => by
    obtain ⟨r, hr, h⟩ := exists_isPoint_of_mem_places hk (V := k '' univ) (κ := id)
      (fun x => ⟨⟨x, trivial, rfl⟩, hk.injective.extend_apply (fun x => conj (K.plane x)) 0 x⟩)
      (injOn_id _) (fun r _ => ⟨ContinuousLinearMap.id ℝ ℂ, hasStrictFDerivAt_id _, by simp⟩)
      (fun x y hy _ => image_subset_range _ _ hy) hp
    exact ⟨_, ⟨r, hr, rfl⟩, h⟩
  have h2 : ∀ p ∈ P, ∃ z ∈ S,
      p.IsPoint (Function.extend k (fun x => conj (K.plane x)) 0) (k '' univ) z := fun p hp => by
    obtain ⟨r, hr, h⟩ := hP p hp
    exact ⟨_, ⟨r, hr, rfl⟩, h⟩
  have h3 : ∀ q : List (Place X.toPiece), (∀ p ∈ q, ∃ z ∈ S,
      p.IsPoint (Function.extend k (fun x => conj (K.plane x)) 0) (k '' univ) z) →
      IsSeparated q → IsSeparated (q ++ l) := fun q hq hq' => by
    refine List.pairwise_append.2 ⟨hq', hl, fun p hp p' hp' => ?_⟩
    obtain ⟨z, -, hz⟩ := hq p hp
    rw [hz.zeros_eq]
    exact (hlk p' hp').symm.mono_left fun x hx => image_subset_range _ _ hx.1
  refine hn.eq_of_isPoint_of_convex hX hc hS hS' ?_ (by simp [places, Slab.length_places]) h1 h2
    (h3 _ h1 (isSeparated_places hk _)) (h3 _ h2 hPs)
    fun p hp x hx hxk => (disjoint_left.1 (hlk p hp) hx (image_subset_range _ _ hxk)).elim
  rintro _ ⟨r, hr, rfl⟩
  rwa [mem_ofPred, Complex.norm_real, norm_neg,
    Real.norm_of_nonneg ((Real.exp_pos _).trans hr.1).le]

/-- **Parallel copies of the surface** may be put into a smaller neck. -/
theorem number_subNeck {n : Counting} (hn : IsInvariant n) {X : TwistedSpace} (hX : X.IsConnected)
    {k : K.piece → X.toPiece} (hk : Piece.IsPart k) {σ : K.piece → K.piece} (hσ : Piece.IsPart σ)
    (hj : j ∈ Icc (-1 : ℝ) 1) (hσb : ∀ x, K.base (σ x) = (subPlane j (K.plane x), (K.base x).2))
    {l : List (Place X.toPiece)} (hl : IsSeparated l) (hlk : ∀ p ∈ l, Disjoint p.zeros (range k))
    (m : ℕ) : n X (K.places hk m ++ l) = n X (K.places (hk.comp hσ) m ++ l) := by
  have h1 : (K.places (hk.comp hσ) m).length = m := by simp [places, Slab.length_places]
  have h2 := number_places_of_isPoint hn hX hk (P := K.places (hk.comp hσ) m) (fun p hp => ?_)
    (isSeparated_places _ m) hl hlk
  · rwa [h1] at h2
  have hkc : ∀ x, Function.extend k (fun x => conj (K.plane x)) 0 (k x) = conj (K.plane x) :=
    fun x => hk.injective.extend_apply _ _ x
  have hσp : ∀ x, K.plane (σ x) = subPlane j (K.plane x) := fun x => congrArg Prod.fst (hσb x)
  have h0 : ∀ {r : ℝ}, r ∈ Ioo (Real.exp (-1)) (Real.exp 1) → ((-r : ℝ) : ℂ) ≠ 0 :=
    fun {r} hr => Complex.ofReal_ne_zero.2 (neg_ne_zero.2 ((Real.exp_pos _).trans hr.1).ne')
  have h3 : ∀ x, ∀ y ∈ k '' univ, Function.extend k (fun x => conj (K.plane x)) 0 y =
      Function.extend k (fun x => conj (K.plane x)) 0 ((k ∘ σ) x) → y ∈ range (k ∘ σ) := by
    rintro x _ ⟨u, -, rfl⟩ h
    rw [Function.comp_apply, hkc, hkc, hσp] at h
    have h4 : (K.plane x, (K.base u).2) ∈ range K.base := by
      have h5 : K.base x ∈ K.region := range_base.subset ⟨x, rfl⟩
      rw [range_base]
      exact h5
    obtain ⟨v, hv⟩ := h4
    obtain ⟨g, hg⟩ := base_eq_iff.1 ((hσb v).trans (by
      rw [plane, hv]
      exact Prod.ext ((starRingEnd ℂ).injective h).symm rfl) : K.base (σ v) = K.base u)
    exact ⟨g • v, congrArg k ((hσ.map_smul g v).trans hg)⟩
  have h4 : {z : ℂ | Real.exp (-1) < ‖z‖ ∧ ‖z‖ < Real.exp 1} ⊆ {0}ᶜ := fun z hz hz0 => by
    rw [mem_singleton_iff.1 hz0, mem_ofPred, norm_zero] at hz
    exact (Real.exp_pos _).not_gt hz.1
  obtain ⟨r, hr, h⟩ := exists_isPoint_of_mem_places (hk.comp hσ) (V := k '' univ)
    (κ := subPlane j) (fun x => ⟨⟨σ x, trivial, rfl⟩, (hkc _).trans (by rw [hσp, subPlane_conj])⟩)
    (injOn_subPlane.mono h4) (fun r hr => ⟨_,
      (contDiffAt_subPlane (h0 hr)).hasStrictFDerivAt (by simp), by
        simpa [planeDeriv, Matrix.det_fin_two_of] using (planeDeriv_subPlane (j := j) (h0 hr)).1⟩)
    h3 hp
  have h5 : 0 < Real.exp ((2 * j - Real.log (r ^ 2)) / 3) * r :=
    mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans hr.1)
  have h6 : subPlane j (-r : ℝ) =
      ((-(Real.exp ((2 * j - Real.log (r ^ 2)) / 3) * r) : ℝ) : ℂ) := by simp [subPlane]
  have h7 := log_norm_subPlane (j := j) (h0 hr)
  rw [h6, Complex.norm_real, norm_neg, Real.norm_of_nonneg h5.le, Complex.norm_real, norm_neg,
    Real.norm_of_nonneg ((Real.exp_pos _).trans hr.1).le] at h7
  have h8 := (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hr.1)).2 hr.1
  have h9 := (Real.log_lt_iff_lt_exp ((Real.exp_pos _).trans hr.1)).2 hr.2
  exact ⟨_, ⟨(Real.lt_log_iff_exp_lt h5).1 (by linarith [hj.1]),
    (Real.log_lt_iff_lt_exp h5).1 (by linarith [hj.2])⟩, h6 ▸ h⟩

end SurfaceNeck

end FurtherProofs.PropertyP
