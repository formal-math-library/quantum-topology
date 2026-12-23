/-
Letters in the tubes at the ends of two joined products of pants and a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.JoinedPants
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.OppositePoints
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SubDisc
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TubePlaces
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.WordNet
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.EndSlab

/-!
# Letters as fibres of the map to the pants

Two copies of the product of the plane without two points and a surface are joined by tubes.  In the
coordinates of the plane a letter in a tube is a fibre over a negative point, maybe with the
opposite orientation.  It may be moved to the beginning of the tube, which lies in one copy.

## Main result

* `FurtherProofs.PropertyP.IsJoinedPants.exists_isPoint`
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Function Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### Negative points of the plane -/

/-- The negative point of the end at zero with the time `t`. -/
private def ray (t : ℝ) : ℝ := -(Real.exp (-(2 * Real.pi * (t + 2))) / 4)

private theorem ray_neg (t : ℝ) : ray t < 0 := neg_neg_iff_pos.2 (by positivity)

private theorem strictMono_ray : StrictMono ray := fun s t h => by
  refine neg_lt_neg (div_lt_div_of_pos_right (Real.exp_lt_exp.2 ?_) four_pos)
  nlinarith [Real.pi_pos]

private theorem endPoint_add_two (t : ℝ) (v : Circle) :
    endPoint (t + 2) v = (-ray t : ℝ) * (v⁻¹ : Circle) := by
  rw [endPoint, ray, neg_neg]

private theorem norm_endPoint_add_two (t : ℝ) (v : Circle) : ‖endPoint (t + 2) v‖ = -ray t := by
  rw [norm_endPoint, ray, neg_neg]

private theorem endPoint_eq_ray_iff {s t : ℝ} {v : Circle} :
    endPoint (s + 2) v = ray t ↔ s = t ∧ ((v⁻¹ : Circle) : ℂ) = -1 := by
  have h1 : ((-ray t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (neg_pos.2 (ray_neg t)).ne'
  constructor
  · intro h
    have h2 := congrArg norm h
    rw [norm_endPoint_add_two, Complex.norm_real, Real.norm_of_nonpos (ray_neg t).le, neg_inj] at h2
    obtain rfl := strictMono_ray.injective h2
    refine ⟨rfl, mul_left_cancel₀ h1 ?_⟩
    rw [← endPoint_add_two, h]
    simp
  · rintro ⟨rfl, h⟩
    rw [endPoint_add_two, h]
    simp

private theorem Place.IsPoint.zeros_subset {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q}
    {c : X → ℂ} {V : Set X} {z : ℂ} {p : Place X} (hp : p.IsPoint c V z) : p.zeros ⊆ V :=
  hp.zeros_eq.subset.trans fun _ hx => hx.1

/-- A letter is a fibre of a map to the plane. -/
private theorem isPoint_letter {N : Type} {Y : Piece (Fin 2 → ℤˣ) pairTwist} {E : ℝ × N → Y} {b : ℝ}
    {C : Y → ℂ} {θ : N → Circle}
    (hC : ∀ z, z.1 ∈ Ioo (-b) b → C (E z) = endPoint (z.1 + b + 2) (θ z.2)) {σ : ℤˣ} {c s r : ℝ}
    (hc : 0 < c * (σ : ℤ)) (hr : 0 < r) (hs : |s| + r ≤ b) {p : Place Y}
    (hp : p.region = E '' {z | |z.1 - s| < r}) (hp' : ∀ z, |z.1 - s| < r →
      p.toFun (E z) = neckRadius (c * ((z.1 - s) / r)) * (θ z.2 ^ (σ : ℤ) : Circle) + 1) :
    p.IsPoint C (E '' {z | z.1 ∈ Ioo (-b) b}) (ray (s + b)) := by
  have h0 : ∀ {t : ℝ}, |t - s| < r → t ∈ Ioo (-b) b := fun {t} ht => by
    rw [abs_lt] at ht
    constructor <;> linarith [neg_abs_le s, le_abs_self s]
  have h1 : ∀ z, |z.1 - s| < r →
      (p.toFun (E z) = 0 ↔ z.1 = s ∧ (((θ z.2)⁻¹ : Circle) : ℂ) = -1) := fun z hz => by
    have h2 := neckRadius_mul_eq_neg_iff (s := c * ((z.1 - s) / r)) (t := 0) (ξ := θ z.2 ^ (σ : ℤ))
    rw [neckRadius_zero, Complex.ofReal_one, ← add_eq_zero_iff_eq_neg, ← hp' z hz,
      mul_eq_zero, or_iff_right (left_ne_zero_of_mul hc.ne'), div_eq_zero_iff,
      or_iff_left hr.ne', sub_eq_zero] at h2
    rw [h2]
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp [inv_eq_iff_eq_inv]
    · simp
  refine ⟨?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, hx0⟩
      rw [hp] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨h2, h3⟩ := (h1 z hz).1 hx0
      exact ⟨⟨z, h0 hz, rfl⟩, (hC z (h0 hz)).trans (endPoint_eq_ray_iff.2 ⟨by rw [h2], h3⟩)⟩
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      obtain ⟨h2, h3⟩ := endPoint_eq_ray_iff.1 ((hC z hz).symm.trans hx)
      have h4 : |z.1 - s| < r := by rwa [add_right_cancel h2, sub_self, abs_zero]
      exact ⟨hp.superset ⟨z, h4, rfl⟩, (h1 z h4).2 ⟨add_right_cancel h2, h3⟩⟩
  · let k : ℝ := -(c / (2 * Real.pi * r))
    obtain ⟨Q, L, hQ, hL, hL', hQC⟩ := exists_polarMap (w := ray (s + b)) (s := -σ)
      (f := fun x => 2 * Real.sigmoid (k * x) - 1) (Complex.ofReal_ne_zero.2 (ray_neg _).ne)
      (((HasDerivAt.comp 0 (Real.hasDerivAt_sigmoid _) ((hasDerivAt_id (0 : ℝ)).const_mul
        k)).const_mul 2).sub_const 1) (by simp [Real.sigmoid_zero]) (by
        refine (show 0 < (4 * Real.pi * r)⁻¹ * (c * (σ : ℤ)) by positivity).trans_eq ?_
        simp [Real.sigmoid_zero, k]
        field_simp
        ring)
    refine ⟨Q, L, hQ, hL, hL', fun x hx => ?_⟩
    filter_upwards [p.isOpen_region.mem_nhds hx.1] with y hy
    rw [hp] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have h2 := hQC (-(2 * Real.pi * (z.1 - s))) (θ z.2)⁻¹
    have h3 : k * -(2 * Real.pi * (z.1 - s)) = c * ((z.1 - s) / r) := by
      simp only [k]
      field_simp
    have h4 : -ray (s + b) * Real.exp (-(2 * Real.pi * (z.1 - s))) = -ray (z.1 + b) := by
      rw [ray, ray, neg_neg, neg_neg, div_mul_eq_mul_div, ← Real.exp_add]
      ring_nf
    rw [Units.val_neg, inv_zpow', neg_neg] at h2
    rw [hp' z hz, hC z (h0 hz), endPoint_add_two, ← h4, neckRadius, ← h3]
    refine h2.symm.trans (congrArg Q ?_)
    push_cast
    ring

section Tube

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]
  [CompactSpace R] {α : Fin 2 → C(R, Circle)} {l : Fin 3} {Y : Piece (Fin 2 → ℤˣ) pairTwist}
  {E : ℝ × (circleProductRoots α l).Cover → Y} {b : ℝ}

/-- The points of a tube, with the angle on the slices, as points of a ring in the plane. -/
private theorem IsCylinderMap.exists_isPlaneMap
    (h : IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) (Ioo (-b) b) E) :
    ∃ C : Y → ℂ, (∀ z, z.1 ∈ Ioo (-b) b →
      C (E z) = endPoint (z.1 + b + 2) ((circleProductRoots α l).proj z.2).1) ∧
      IsPlaneMap C (E '' {z | z.1 ∈ Ioo (-b) b}) {w | -‖w‖ ∈ Ioo (ray 0) (ray (2 * b))} := by
  let F : ℝ × (circleProductRoots α l).Cover → ℂ := fun z =>
    endPoint (z.1 + b + 2) ((circleProductRoots α l).proj z.2).1
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F := by
    have h1 : ContMDiff (𝓡 3) (𝓡 1) ∞ fun y : CircleProduct R => y.1 :=
      contMDiff_fst.comp (CircleProduct.toProd R).contMDiff
    exact contMDiff_endPoint.comp (((contMDiff_fst.add contMDiff_const).add
      contMDiff_const).prodMk (h1.comp (RootData.contMDiff_proj.comp contMDiff_snd)))
  have hU : IsOpen {z : ℝ × (circleProductRoots α l).Cover | z.1 ∈ Ioo (-b) b} :=
    isOpen_Ioo.preimage continuous_fst
  have hΦ := h.isLocalDiffeomorphAt isOpen_Ioo
  obtain ⟨C, hC, -, hCs⟩ := exists_descend hU hΦ hF.contMDiffOn
    (fun z hz z' hz' hzz' => by rw [h.injOn hz hz' hzz']) 0
  refine ⟨C, hC, ?_, ?_, ?_, ?_, ?_⟩
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact image_mem_nhds hU hΦ hz
  · rintro g _ ⟨z, hz, rfl⟩
    exact ⟨(z.1, g • z.2), hz, h.smul g z.1 z.2 hz⟩
  · rintro g _ ⟨z, hz, rfl⟩
    rw [← h.smul g z.1 z.2 hz, hC _ hz]
    exact hC (z.1, g • z.2) hz
  · rintro _ ⟨z, hz, rfl⟩
    exact (hCs z hz).contMDiffWithinAt
  · intro K hK hKD
    have h1 : ∀ z, F z ∈ K → z.1 ∈ Ioo (-b) b := fun z hz => by
      have h2 : -‖endPoint (z.1 + b + 2) _‖ ∈ Ioo (ray 0) (ray (2 * b)) := hKD hz
      rw [norm_endPoint_add_two, neg_neg] at h2
      have h3 := strictMono_ray.lt_iff_lt.1 h2.1
      have h4 := strictMono_ray.lt_iff_lt.1 h2.2
      constructor <;> linarith
    have h2 : {x | x ∈ E '' {z | z.1 ∈ Ioo (-b) b} ∧ C x ∈ K} = E '' (F ⁻¹' K) := by
      ext x
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hx⟩
        exact ⟨z, show F z ∈ K from hC z hz ▸ hx, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, h1 z hz, rfl⟩, mem_of_eq_of_mem (hC z (h1 z hz)) hz⟩
    rw [h2]
    refine IsCompact.image_of_continuousOn ?_ (h.contMDiffOn.continuousOn.mono h1)
    exact ((isCompact_Icc (a := -b) (b := b)).prod isCompact_univ).of_isClosed_subset
      (hK.isClosed.preimage hF.continuous) fun z hz => ⟨Ioo_subset_Icc_self (h1 z hz), trivial⟩

omit [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [CompactSpace R] in
/-- A letter in a tube is a fibre, maybe with the opposite orientation. -/
private theorem exists_isPoint_letter (hb : 2 ≤ b) {C : Y → ℂ} (hC : ∀ z, z.1 ∈ Ioo (-b) b →
      C (E z) = endPoint (z.1 + b + 2) ((circleProductRoots α l).proj z.2).1) {c : ℝ} {p : Place Y}
    (hp : p.IsLetter E fun z =>
      neckRadius (c * z.1) * ((circleProductRoots α l).proj z.2).1 + 1) :
    ∃ s ∈ Ioo 0 (2 * b), (0 < c → p.IsPoint C (E '' {z | z.1 ∈ Ioo (-b) b}) (ray s)) ∧
      (c < 0 → p.IsPoint (fun x => conj (C x)) (E '' {z | z.1 ∈ Ioo (-b) b}) (ray s)) := by
  obtain ⟨s, r, hr, hsr, hreg, hfun⟩ := hp
  let x (y : (circleProductRoots α l).Cover) : Circle := ((circleProductRoots α l).proj y).1
  refine ⟨s + b, ?_, fun hc => isPoint_letter (θ := x) hC (σ := 1) (by simpa) hr (hsr.le.trans hb)
    hreg fun z hz => ?_, fun hc => isPoint_letter (θ := fun y => (x y)⁻¹) (fun z hz => ?_) (σ := -1)
      (by simpa) hr (hsr.le.trans hb) hreg fun z hz => ?_⟩
  · constructor <;> linarith [neg_abs_le s, le_abs_self s]
  · rw [hfun z hz, Units.val_one, zpow_one]
  · rw [hC z hz, endPoint_add_two, endPoint_add_two, map_mul, Complex.conj_ofReal,
      ← Circle.coe_inv_eq_conj]
  · rw [hfun z hz, Units.val_neg, Units.val_one, zpow_neg_one, inv_inv]

variable [T2Space R] [Nonempty R] {n : Fin 3 → R → ℝ} {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}
  {hn : IsStableFrame 𝓘(ℝ, ℂ) n u} {ψ : pantsPiece α hn → Y} {Λ : ℝ}

/-- The points of an end of the pants as points of a tube. -/
private theorem pantsProj_neck {t : ℝ} (ht : 0 < t) (y : (circleProductRoots α l).Cover) :
    (pantsProj ((pantsHalf α hn).neck (t, endInclusion α l y))).1 =
      pantsEnd l (t, ((circleProductRoots α l).proj y).1) := by
  rw [pantsHalf_neck]
  exact congrArg (fun w => (PantsProduct.proj w).1)
    (RootData.proj_liftTube (pantsRoots_pantsTube α) ht)

/-- Fibres at the beginning of a tube are fibres of the map to the pants. -/
private theorem isPoint_pantsEnd (hΛ : 1 < Λ) (hb : 2 ≤ b)
    (h : IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) (Ioo (-b) b) E) (hE : ∀ t y, 0 < t → t ≤ 1 →
      ψ ((pantsHalf α hn).neck (t, endInclusion α l y)) = E (t - b, y)) {C : Y → ℂ} {D : Set ℂ}
    (hC : ∀ z, z.1 ∈ Ioo (-b) b →
      C (E z) = endPoint (z.1 + b + 2) ((circleProductRoots α l).proj z.2).1)
    (hCV : IsPlaneMap C (E '' {z | z.1 ∈ Ioo (-b) b}) D) {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 2)
    {v : Circle} {q : Place Y}
    (hq : q.IsPoint C (E '' {z | z.1 ∈ Ioo (-b) b}) (endPoint (t + 2) v)) {c : Y → ℂ}
    (hc : ∀ y, pantsTime (pantsProj y).1 < Λ → c (ψ y) = (pantsProj y).1) :
    q.IsPoint c (ψ '' {y | pantsTime (pantsProj y).1 < Λ}) (pantsEnd l (t, v)) := by
  have h0 := endPoint_ne_zero (t + 2) v
  have h1 := (hasDerivAt_pantsMap l h0).hasFDerivAt.restrictScalars ℝ
  rw [coe_pantsEnd l (p := (t, v)) ht]
  have h2 : ∀ z, z.1 ∈ Ioo (-b) (1 - b) → E z ∈ ψ '' {y | pantsTime (pantsProj y).1 < Λ} ∧
      c (E z) = pantsMap l (C (E z)) := fun z hz => by
    have h3 : 0 < z.1 + b := by linarith [hz.1]
    have h4 := hE (z.1 + b) z.2 h3 (by linarith [hz.2])
    have h5 := pantsProj_neck (hn := hn) h3 z.2
    have h6 : pantsTime (pantsProj ((pantsHalf α hn).neck
        (z.1 + b, endInclusion α l z.2))).1 < Λ := by
      rw [h5, pantsTime_pantsEnd l (p := (z.1 + b, _)) h3]
      linarith [hz.2]
    rw [add_sub_cancel_right] at h4
    refine ⟨⟨_, h6, h4⟩, ?_⟩
    rw [hC z ⟨hz.1, by linarith [hz.2]⟩, ← coe_pantsEnd l (p := (z.1 + b, _)) h3, ← h5, ← hc _ h6,
      h4]
  refine hq.change ((contDiffAt_pantsMap l h0).hasStrictFDerivAt' h1 (by simp)) ?_ ?_ ?_
  · have h3 : pantsDeriv l (endPoint (t + 2) v) ≠ 0 :=
      right_ne_zero_of_mul_eq_one (pantsDeriv_mul l h0)
    show 0 < (conj ((1 : ℂ) • pantsDeriv l _) * (Complex.I • pantsDeriv l _)).im
    rw [one_smul, smul_eq_mul, mul_left_comm, Complex.conj_mul', Complex.I_mul_im,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    positivity
  · rintro _ ⟨z, hz, rfl⟩ h3
    have h4 : z.1 + b = t := strictMono_ray.injective <| neg_injective <|
      (norm_endPoint_add_two _ _).symm.trans <| (congrArg norm ((hC z hz).symm.trans h3)).trans
        (norm_endPoint_add_two t v)
    have h5 : z.1 ∈ Ioo (-b) (1 - b) := by constructor <;> linarith
    refine ⟨hCV.contMDiffOn.continuousOn.continuousAt (hCV.isOpen.mem_nhds ⟨z, hz, rfl⟩),
      (h2 z h5).1, ?_⟩
    filter_upwards [image_mem_nhds (isOpen_Ioo.preimage continuous_fst) (fun p hp =>
      h.isLocalDiffeomorphAt isOpen_Ioo p ⟨hp.1, by linarith [hp.2]⟩) h5]
    rintro _ ⟨p, hp, rfl⟩
    exact (h2 p hp).2
  · rintro _ ⟨y, hy, rfl⟩ h3
    rw [hc y hy, ← coe_pantsEnd l (p := (t, v)) ht] at h3
    replace h3 := Subtype.ext h3
    have h4 : pantsTime (pantsProj y).1 = t := by rw [h3, pantsTime_pantsEnd l (p := (t, v)) ht]
    obtain ⟨y', hy'⟩ := (pantsHalf α hn).isProductEnd.exists_eq (x := y) (ht.trans_eq h4.symm)
    obtain ⟨l', y', rfl⟩ : ∃ l' y'', endInclusion α l' y'' = y' := ⟨_, mem_range_endInclusion.2 rfl⟩
    replace hy' : (pantsHalf α hn).neck (t, endInclusion α l' y') = y := h4 ▸ hy'
    rw [← hy', pantsProj_neck ht, pantsEnd_eq_iff ht ht] at h3
    obtain ⟨rfl, h3⟩ := h3
    have h5 : t - b ∈ Ioo (-b) b := by constructor <;> linarith
    rw [← hy', hE t y' ht (by linarith), hC _ h5, sub_add_cancel]
    exact ⟨⟨_, h5, rfl⟩, congrArg (endPoint (t + 2)) (congrArg Prod.snd h3)⟩

end Tube

/-- **The letters in one tube** may be replaced by fibres at its beginning. -/
private theorem IsInvariant.exists_early {N : Counting} (hN : IsInvariant N) {Y : TwistedSpace}
    (hY : Y.IsConnected) {C : Y.toPiece → ℂ} {V : Set Y.toPiece} {b : ℝ} (hb : 2 ≤ b)
    (hC : IsPlaneMap C V {w | -‖w‖ ∈ Ioo (ray 0) (ray (2 * b))}) {A : List (Place Y.toPiece)}
    (hA : IsSeparated A) (h : (∀ p ∈ A, ∃ s ∈ Ioo 0 (2 * b), p.IsPoint C V (ray s)) ∨
      ∀ p ∈ A, ∃ s ∈ Ioo 0 (2 * b), p.IsPoint (fun x => conj (C x)) V (ray s)) :
    ∃ B : List (Place Y.toPiece), B.length = A.length ∧ IsSeparated B ∧
      (∀ q ∈ B, ∃ t v, 0 < t ∧ t < 1 / 2 ∧ q.IsPoint C V (endPoint (t + 2) v)) ∧
      ∀ l, IsSeparated l → (∀ p ∈ l, Disjoint p.zeros V) →
        (N Y (A ++ l) ≠ 0 ↔ N Y (B ++ l) ≠ 0) := by
  obtain ⟨v, hv⟩ : ∃ v : Circle, ((v⁻¹ : Circle) : ℂ) = -1 := ⟨Circle.exp Real.pi, by
    rw [Circle.coe_inv, Circle.coe_exp, Complex.exp_pi_mul_I, inv_neg, inv_one]⟩
  let S : Set ℂ := Complex.ofReal '' Ioo (ray 0) (ray (2 * b))
  have hS : Convex ℝ S := (convex_Ioo _ _).linear_image Complex.ofRealCLM.toLinearMap
  have hray {t : ℝ} (ht : t ∈ Ioo 0 (2 * b)) : (ray t : ℂ) ∈ S :=
    ⟨_, ⟨strictMono_ray ht.1, strictMono_ray ht.2⟩, rfl⟩
  have hSD : S ⊆ {w | -‖w‖ ∈ Ioo (ray 0) (ray (2 * b))} := by
    rintro _ ⟨x, hx, rfl⟩
    show -‖(x : ℂ)‖ ∈ Ioo _ _
    rwa [Complex.norm_real, Real.norm_of_nonpos (hx.2.trans (ray_neg _)).le, neg_neg]
  have ht (i : ℕ) : (1 / (i + 3) : ℝ) ∈ Ioo 0 (2 * b) ∧ (1 / (i + 3) : ℝ) < 1 / 2 := by
    have h1 : (1 / (i + 3) : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le three_pos (by simp)
    exact ⟨⟨by positivity, by linarith⟩, by linarith⟩
  let B : List (Place Y.toPiece) :=
    (List.range A.length).map fun i => hC.place (hSD (hray (ht i).1))
  have hB : ∀ q ∈ B, ∃ i : ℕ, q.IsPoint C V (ray (1 / (i + 3))) := fun q hq => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
    exact ⟨i, hC.isPoint_place _⟩
  have hBs : IsSeparated B := List.pairwise_map.2 (List.nodup_range.imp fun hij =>
    (hC.isPoint_place _).disjoint (hC.isPoint_place _) fun h => hij (by
      simpa using strictMono_ray.injective (Complex.ofReal_injective h)))
  refine ⟨B, by simp [B], hBs, fun q hq => ?_, fun l hl hlV => ?_⟩
  · obtain ⟨i, hi⟩ := hB q hq
    rw [← endPoint_eq_ray_iff.2 ⟨rfl, hv⟩] at hi
    exact ⟨_, v, (ht i).1.1, (ht i).2, hi⟩
  have hBS : ∀ q ∈ B, ∃ z ∈ S, q.IsPoint C V z := fun q hq =>
    (hB q hq).elim fun i hi => ⟨_, hray (ht i).1, hi⟩
  have hb0 : ray b ∈ Ioo (ray 0) (ray (2 * b)) :=
    ⟨strictMono_ray (by linarith), strictMono_ray (by linarith)⟩
  have hS' {ρ : ℝ} (hρ : 0 < ρ) : (S ∩ Metric.ball (ray b : ℂ) ρ).Infinite := by
    refine ((infinite_of_mem_nhds (ray b) (Filter.inter_mem (Ioo_mem_nhds hb0.1 hb0.2)
      (Metric.ball_mem_nhds _ hρ))).image Complex.ofReal_injective.injOn).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨⟨y, hy.1, rfl⟩, ?_⟩
    rw [Metric.mem_ball, Complex.isometry_ofReal.dist_eq]
    exact hy.2
  have hsep {D : List (Place Y.toPiece)} (hD : IsSeparated D) (hDV : ∀ p ∈ D, p.zeros ⊆ V) :
      IsSeparated (D ++ l) :=
    List.pairwise_append.2 ⟨hD, hl, fun p hp p' hp' => (hlV p' hp').symm.mono_left (hDV p hp)⟩
  have hBl := hsep hBs fun q hq => (hBS q hq).choose_spec.2.zeros_subset
  obtain ⟨ρ, hρ, hD⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.preimage continuous_norm.neg) (ray b : ℂ)
    (hSD ⟨_, hb0, rfl⟩)
  rcases h with h | h
  · rw [hN.eq_of_isPoint_of_convex hY hC hS ((hS' hρ).mono inter_subset_left) hSD (by simp [B])
      (fun p hp => ?_) hBS (hsep hA fun p hp => ?_) hBl fun p hp x hx hxV => ?_]
    · exact (h p hp).imp' _ fun s hs => ⟨hray hs.1, hs.2⟩
    · exact (h p hp).choose_spec.2.zeros_subset
    · exact (disjoint_left.1 (hlV p hp) hx hxV).elim
  · have h1 : conj (ray b : ℂ) = ray b := Complex.conj_ofReal _
    rw [hN.number_conj hY hC hρ hD hS hSD (hS' hρ) hS (fun z hz => ?_) (by rw [h1]; exact hS' hρ)
      (by simp [B]) hBS (fun p hp => ?_) hBl (hsep hA fun p hp => ?_) hlV]
    · simp
    · obtain ⟨x, hx, rfl⟩ := hz
      rw [Complex.conj_ofReal]
      exact hSD ⟨x, hx, rfl⟩
    · exact (h p hp).imp' _ fun s hs => ⟨hray hs.1, hs.2⟩
    · exact (h p hp).choose_spec.2.zeros_subset

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [T2Space R]
  [CompactSpace R] [Nonempty R] {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {hn : IsStableFrame 𝓘(ℝ, ℂ) n u}
  {Y : TwistedSpace} {ψ : ℤˣ → pantsPiece α hn → Y.toPiece} {Λ : ℝ}

/-- **Letters in the tubes** at the ends of the two copies may be moved into the copies. -/
theorem IsJoinedPants.exists_isPoint (H : IsJoinedPants hn Y ψ Λ) {N : Counting}
    (hN : IsInvariant N) (hY : Y.IsConnected)
    -- the tube `i` begins at the end `l i` of the copy `s i`
    {ι : Type} [Fintype ι] {l : ι → Fin 3} {s : ι → ℤˣ}
    {E : ∀ i, ℝ × (circleProductRoots α (l i)).Cover → Y.toPiece} {b : ℝ} (hb : 2 ≤ b)
    (hE : ∀ i, IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) (Ioo (-b) b) (E i))
    (hEd : Pairwise (Disjoint on fun i => E i '' {z | z.1 ∈ Ioo (-b) b}))
    (hEψ : ∀ i t y, 0 < t → t ≤ 1 →
      ψ (s i) ((pantsHalf α hn).neck (t, endInclusion α (l i) y)) = E i (t - b, y))
    -- the letters
    {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) {m : ι → ℕ} {p : List (Place Y.toPiece)}
    (hp : HasLetters E (fun i z => neckRadius (c i * z.1) *
      ((circleProductRoots α (l i)).proj z.2).1 + 1) m p) (h0 : N Y p ≠ 0) :
    ∃ p' : List (Place Y.toPiece), IsSeparated p' ∧ N Y p' ≠ 0 ∧ p'.length = p.length ∧
      ∀ q ∈ p', ∃ (s : ℤˣ) (l : Fin 3) (t : ℝ) (v : Circle), 0 < t ∧ t < 1 / 2 ∧
        ∀ c : Y.toPiece → ℂ, (∀ y, pantsTime (pantsProj y).1 < Λ → c (ψ s y) = (pantsProj y).1) →
          q.IsPoint c (ψ s '' {y | pantsTime (pantsProj y).1 < Λ}) (pantsEnd l (t, v)) := by
  obtain ⟨hps, P, hP, hPl⟩ := hp
  choose C hC hCV using fun i => (hE i).exists_isPlaneMap
  let V (i : ι) : Set Y.toPiece := E i '' {z | z.1 ∈ Ioo (-b) b}
  let A (i : ι) : List (Place Y.toPiece) := List.ofFn fun k : Fin (m i) => P ⟨i, k⟩
  have hA (i) : (∀ p ∈ A i, ∃ s ∈ Ioo 0 (2 * b), p.IsPoint (C i) (V i) (ray s)) ∨
      ∀ p ∈ A i, ∃ s ∈ Ioo 0 (2 * b), p.IsPoint (fun x => conj (C i x)) (V i) (ray s) := by
    have h1 := fun k => exists_isPoint_letter hb (hC i) (hPl ⟨i, k⟩)
    refine (hc i).lt_or_gt.symm.imp (fun h p hp => ?_) fun h p hp => ?_
    · obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hp
      exact (h1 k).imp fun s hs => ⟨hs.1, hs.2.1 h⟩
    · obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hp
      exact (h1 k).imp fun s hs => ⟨hs.1, hs.2.2 h⟩
  have hpA : p.Perm (Finset.univ.toList.flatMap A) := by
    refine Multiset.coe_eq_coe.1 (hP.trans ?_)
    rw [← Multiset.coe_bind, Finset.coe_toList, ← Finset.univ_sigma_univ]
    refine (Multiset.map_bind _ _ _).trans (Multiset.bind_congr fun i _ => ?_)
    rw [Multiset.map_map, ← Fin.univ_val_map]
    rfl
  have hAs := (List.pairwise_flatMap.1 ((hpA.pairwise_iff fun h => h.symm).1 hps)).1
  choose B hBA hBs hBp hB using fun i =>
    hN.exists_early hY hb (hCV i) (hAs i (Finset.mem_toList.2 (Finset.mem_univ i))) (hA i)
  have hA' (i) : IsSeparated (A i) ∧ ∀ p ∈ A i, p.zeros ⊆ V i :=
    ⟨hAs i (Finset.mem_toList.2 (Finset.mem_univ i)), fun p hp => by
      rcases hA i with h | h
      · exact (h p hp).choose_spec.2.zeros_subset
      · exact (h p hp).choose_spec.2.zeros_subset⟩
  have hB' (i) : IsSeparated (B i) ∧ ∀ p ∈ B i, p.zeros ⊆ V i := ⟨hBs i, fun p hp => by
    obtain ⟨t, v, -, -, h⟩ := hBp i p hp
    exact h.zeros_subset⟩
  have key := apply_flatMap_congr (n := fun l => N Y l ≠ 0) (L := Finset.univ.toList) (l := [])
    (fun h h' => by rw [hN.perm hY h h']) hEd hA' hB' (fun i l hl hlV => propext (hB i l hl hlV))
    (Finset.nodup_toList _) List.Pairwise.nil (by simp)
  have hBs' := isSeparated_flatMap_append hEd hB' (L := Finset.univ.toList) (l := [])
    (Finset.nodup_toList _) List.Pairwise.nil (by simp)
  rw [List.append_nil] at hBs'
  rw [List.append_nil, List.append_nil] at key
  refine ⟨Finset.univ.toList.flatMap B, hBs', key ▸ hN.perm hY hps hpA ▸ h0, ?_, fun q hq => ?_⟩
  · rw [hpA.length_eq, List.length_flatMap, List.length_flatMap]
    simp only [hBA]
  · obtain ⟨i, -, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨t, v, ht, ht', hqt⟩ := hBp i q hq
    exact ⟨s i, l i, t, v, ht, ht', fun c hc =>
      isPoint_pantsEnd H.one_lt hb (hE i) (hEψ i) (hC i) (hCV i) ht ht' hqt hc⟩

end FurtherProofs.PropertyP
