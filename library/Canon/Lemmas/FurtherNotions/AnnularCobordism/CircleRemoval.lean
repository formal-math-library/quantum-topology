/-
Removing a circle that bounds a disc.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Parts
import Canon.Lemmas.FurtherNotions.AnnularCobordism.PlanarCut
import Canon.Lemmas.FurtherNotions.AnnularCobordism.SphereWindow

/-!
# Removing a circle that bounds a disc

Let `D` be the curve `C` together with a round circle that bounds a disc off `C`.  Cutting the neck
over the circle writes the identity of `D` as a sum of two morphisms through `C`: in the category of
Bar-Natan `D` is the sum of two copies of `C`.

## Main results

* `FurtherNotions.AnnularCobordism.exists_birth_death`: the discs that end and begin the circle.
-/

open Set TopologicalSpace Function Manifold
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

/-- The neck around the cylinder over the unit circle between the levels `1 / 4` and `3 / 4`. -/
theorem exists_unitNeck : ∃ (w : ℂ → ℂ) (v : ℝ → ℝ),
    IsWindow (Metric.ball 0 2 ×ˢ Ioo 0 1) (Prod.map w v) ∧ (∀ z, ‖z‖ ≤ 7 / 4 → w z = z) ∧
      (∀ z, 7 / 4 < ‖z‖ → 7 / 4 < ‖w z‖) ∧ (∀ t, |t| ≤ 1 → 4 * v t - 2 = t) ∧
      ∀ t, 1 < |t| → 1 < |4 * v t - 2| := by
  obtain ⟨w, hw, hwi, hwd, hwr, hw1⟩ := exists_embedding_ball (0 : ℂ)
    (show (0 : ℝ) < 7 / 4 by norm_num) (show (7 / 4 : ℝ) < 2 by norm_num)
  obtain ⟨φ, hφ, hφi, hφd, hφr, hφ1⟩ := exists_embedding_ball (1 / 2 : ℝ)
    (show (0 : ℝ) < 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
  have hl : ContDiff ℝ ∞ fun t : ℝ => t / 4 + 1 / 2 := (contDiff_id.div_const _).add contDiff_const
  have hld : ∀ t, HasDerivAt (fun t : ℝ => t / 4 + 1 / 2) (1 / 4) t := fun t =>
    ((hasDerivAt_id t).div_const 4).add_const (1 / 2)
  have hφ1' : ∀ t, |t| ≤ 1 ↔ t / 4 + 1 / 2 ∈ Metric.closedBall (1 / 2 : ℝ) (1 / 4) := fun t => by
    rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_right, abs_div, Nat.abs_ofNat]
    constructor <;> intro h <;> linarith
  refine ⟨w, fun t => φ (t / 4 + 1 / 2), ⟨?_, ?_, fun q => ?_, ?_⟩,
    fun z hz => hw1 z (by simpa using hz), fun z hz => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact (hw.comp contDiff_fst).prodMk ((hφ.comp hl).comp contDiff_snd)
  · refine hwi.prodMap fun s t h => ?_
    have := hφi h
    linarith
  · have h1 : HasFDerivAt (fun t => φ (t / 4 + 1 / 2)) _ q.2 :=
      (hφ.differentiable (by simp) _).hasFDerivAt.comp q.2 (hld q.2).hasFDerivAt
    have h2 : HasFDerivAt (Prod.map w fun t => φ (t / 4 + 1 / 2)) _ q :=
      (hw.differentiable (by simp) q.1).hasFDerivAt.prodMap q h1
    rw [h2.fderiv]
    refine (hwd _).prodMap ((hφd _).comp ?_)
    exact ⟨fun x y h => by simpa using h, fun y => ⟨y * 4, by simp⟩⟩
  · rintro _ ⟨q, rfl⟩
    have h1 := hφr (mem_range_self (q.2 / 4 + 1 / 2))
    rw [Real.ball_eq_Ioo] at h1
    norm_num at h1
    exact ⟨hwr (mem_range_self _), h1⟩
  · by_contra! h
    have h1 := hw1 (w z) (mem_closedBall_zero_iff.2 h)
    exact hz.not_ge (hwi h1 ▸ h)
  · simp only
    rw [hφ1 _ ((hφ1' t).1 ht)]
    ring
  · by_contra! h
    have h1 : φ (t / 4 + 1 / 2) = (4 * φ (t / 4 + 1 / 2) - 2) / 4 + 1 / 2 := by ring
    have h2 := hφ1 _ ((hφ1' _).1 h)
    rw [← h1] at h2
    have h3 := (hφ1' t).2 (hφi h2 ▸ h1 ▸ (hφ1' _).1 h)
    exact ht.not_ge h3

/-- The product of a ball of radius `2` with the line, placed at `p` with the factor `r`. -/
def place (p : ℂ) (r : ℝ) (q : ℂ × ℝ) : ℂ × ℝ := (p + r • q.1, q.2)

/-- The placement of a product with the line is smooth. -/
theorem contDiff_place (p : ℂ) (r : ℝ) : ContDiff ℝ ∞ (place p r) :=
  (contDiff_const.add (contDiff_fst.const_smul r)).prodMk contDiff_snd

/-- The placement of a product with the line is injective, for a positive factor. -/
theorem injective_place (p : ℂ) {r : ℝ} (hr : 0 < r) : Injective (place p r) := fun _ _ h =>
  Prod.ext (smul_right_injective ℂ hr.ne' (add_left_cancel (congrArg Prod.fst h :)))
    (congrArg Prod.snd h :)

/-- The placement of a product with the line has a bijective derivative at each point, for a
positive factor. -/
theorem bijective_fderiv_place (p : ℂ) {r : ℝ} (hr : 0 < r) (q : ℂ × ℝ) :
    Bijective (fderiv ℝ (place p r) q) := by
  have h1 : HasFDerivAt (place p r) _ q :=
    (((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.const_smul r).const_add p).prodMk
      (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt
  rw [h1.fderiv]
  refine ⟨fun v w h => Prod.ext ?_ (congrArg Prod.snd h :), fun w => ⟨(r⁻¹ • w.1, w.2), ?_⟩⟩
  · exact smul_right_injective ℂ hr.ne' (congrArg Prod.fst h :)
  · simp [hr.ne']

variable {M : Opens ℂ} {C D : Curve M} {k : Type*} [CommRing k] {p : ℂ} {r : ℝ}

/-- The placement sends the cylinder over the ball of radius `2` into the cylinder over the closed
disc of radius `2 * r` around `p`. -/
theorem mapsTo_place (hr : 0 < r) : MapsTo (place p r) (Metric.ball 0 2 ×ˢ Ioo 0 1)
    (Metric.closedBall p (2 * r) ×ˢ Ioo 0 1) := fun q hq => by
  refine ⟨?_, hq.2⟩
  have := mem_ball_zero_iff.1 hq.1
  rw [Metric.mem_closedBall, place, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
  nlinarith

/-- **Cutting the cylinder over a circle**: the two surfaces into which it is cut. -/
theorem exists_cutCylinder (hr : 0 < r) (hM : Metric.closedBall p (2 * r) ⊆ M)
    (hC : Disjoint (Metric.closedBall p (2 * r)) C.carrier)
    (hD : D.carrier = C.carrier ∪ Metric.sphere p r) :
    ∃ W₁ W₂ : DottedSurface D D,
      (∀ W ∈ ({W₁, W₂} : Set (DottedSurface D D)), ∀ z t, (z, t) ∈ W.carrier ↔
        z ∈ C.carrier ∨ ‖z - p‖ ^ 2 = r ^ 2 * capProfile (4 * t - 2)) ∧
      W₁.dots = {(p, 9 / 16)} ∧ W₂.dots = {(p, 7 / 16)} ∧
      cls k (cylinder D) = cls k W₁ + cls k W₂ := by
  obtain ⟨w, v, he, hw1, hw2, hv1, hv2⟩ := exists_unitNeck
  have he' := he.comp (contDiff_place p r) (injective_place p hr) (bijective_fderiv_place p hr)
    ((mapsTo_place hr).mono_right (prod_mono hM subset_rfl))
  set e : ℂ × ℝ → ℂ × ℝ := place p r ∘ Prod.map w v with hedef
  have hwC : ∀ z, p + r • w z ∉ C.carrier := fun z =>
    disjoint_left.1 hC (mapsTo_place hr (he.range_subset (mem_range_self (z, 0)))).1
  have hw : ∀ z c, c ≤ 3 → (‖p + r • w z - p‖ ^ 2 = r ^ 2 * c ↔ ‖z‖ ^ 2 = c) := fun z c hc => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, mul_pow,
      mul_right_inj' (pow_pos hr 2).ne']
    rcases le_or_gt ‖z‖ (7 / 4) with h | h
    · rw [hw1 z h]
    · exact iff_of_false (by nlinarith [hw2 z h]) (by nlinarith)
  have hcap : ∀ s, 1 < |s| → capProfile s = 1 := fun s hs => capProfile_of_le_abs (by linarith)
  have hv : ∀ t, capProfile (4 * v t - 2) = capProfile t := fun t => by
    rcases le_or_gt |t| 1 with h | h
    · rw [hv1 t h]
    · rw [hcap _ h, hcap _ (hv2 t h)]
  have hs : ∀ z, ‖z - p‖ = r ↔ ‖z - p‖ ^ 2 = r ^ 2 * 1 := fun z => by
    rw [mul_one, sq_eq_sq₀ (norm_nonneg _) hr.le]
  have hneck : (cylinder D).LooksLike e neck ∅ := by
    refine ⟨?_, rfl⟩
    ext q
    show (p + r • w q.1 ∈ D.carrier ∧ True) ↔ ‖q.1‖ = 1
    rw [and_true, hD, mem_union, or_iff_right (hwC _), mem_sphere_iff_norm, hs,
      hw _ _ (by norm_num), pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  obtain ⟨W₁, W₂, h₁, h₂, a₁, a₂, hW⟩ := exists_neckCut (k := k) (cylinder D) he' hneck
    capCentre_mem.1 (by norm_num) capCentre_mem.2 (by norm_num)
  have hcarrier : ∀ (W : DottedSurface D D) (P : Set (ℂ × ℝ)), W.LooksLike e caps P →
      (cylinder D).AgreeOff e W → ∀ z t, (z, t) ∈ W.carrier ↔
        z ∈ C.carrier ∨ ‖z - p‖ ^ 2 = r ^ 2 * capProfile (4 * t - 2) := by
    intro W P hW ha z t
    by_cases h : (z, t) ∈ range e
    · obtain ⟨q, hq⟩ := h
      have hz : p + r • w q.1 = z := congrArg Prod.fst hq
      have ht : v q.2 = t := congrArg Prod.snd hq
      have h1 : (z, t) ∈ W.carrier ↔ q ∈ caps := by
        rw [← hW.1, mem_preimage, hq]
      rw [h1, ← hz, ← ht, hv, or_iff_right (hwC _), hw _ _ (capProfile_le_three _)]
      rfl
    · have h1 : (z, t) ∈ W.carrier ↔ z ∈ D.carrier := by
        have := Set.ext_iff.1 ha.1 (z, t)
        simpa [h, cylinder] using this.symm
      rw [h1, hD, mem_union, mem_sphere_iff_norm, hs]
      refine or_congr_right ?_
      rcases lt_or_ge 1 |4 * t - 2| with h2 | h2
      · rw [hcap _ h2]
      · have h3 : 7 / 4 * r < ‖z - p‖ := by
          by_contra! h4
          refine h ⟨(r⁻¹ • (z - p), 4 * t - 2), Prod.ext ?_ ?_⟩
          · show p + r • w (r⁻¹ • (z - p)) = z
            rw [hw1, smul_inv_smul₀ hr.ne', add_sub_cancel]
            rwa [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_comm]
          · show v (4 * t - 2) = t
            linarith [hv1 _ h2]
        have h4 : (7 / 4 * r) ^ 2 < ‖z - p‖ ^ 2 := by gcongr
        have h5 := mul_le_mul_of_nonneg_left (capProfile_le_three (4 * t - 2)) (sq_nonneg r)
        exact iff_of_false (by nlinarith) (by nlinarith)
  have hdots : ∀ (W : DottedSurface D D) (q : ℂ × ℝ), W.LooksLike e caps {q} →
      (cylinder D).AgreeOff e W → W.dots = {e q} := fun W q hW ha => by
    ext x
    by_cases h : x ∈ range e
    · obtain ⟨y, rfl⟩ := h
      rw [← mem_preimage, hW.2, mem_singleton_iff, mem_singleton_iff, he'.injective.eq_iff]
    · have := Set.ext_iff.1 ha.2 x
      simp only [cylinder, empty_sdiff, mem_empty_iff_false, mem_sdiff, h, not_false_eq_true,
        and_true, false_iff] at this
      exact iff_of_false this fun h' => h ⟨q, h'.symm⟩
  have hq : ∀ t, |t| ≤ 1 → e (0, t) = (p, (t + 2) / 4) := fun t ht => Prod.ext (by
    show p + r • w 0 = p
    rw [hw1 0 (by norm_num), smul_zero, add_zero]) (by
      show v t = (t + 2) / 4
      linarith [hv1 t ht])
  refine ⟨W₁, W₂, ?_, ?_, ?_, hW⟩
  · rintro W (rfl | rfl)
    exacts [hcarrier _ _ h₁ a₁, hcarrier _ _ h₂ a₂]
  · rw [hdots _ _ h₁ a₁, hq _ (by norm_num [abs_le])]
    norm_num
  · rw [hdots _ _ h₂ a₂, hq _ (by norm_num [abs_le])]
    norm_num

/-- A surface that is, apart from the cylinder over `C`, a pair of caps, is the product of the disc
that ends the circle and the one that begins it. -/
theorem exists_discs (W : DottedSurface D D) (hr : 0 < r)
    (hW : ∀ z t, (z, t) ∈ W.carrier ↔
      z ∈ C.carrier ∨ ‖z - p‖ ^ 2 = r ^ 2 * capProfile (4 * t - 2))
    (hP : ∀ q ∈ W.dots, q.2 ≠ 1 / 2) :
    ∃ (d : DottedSurface D C) (b : DottedSurface C D),
      (∀ z t, (z, t) ∈ d.carrier ↔
        z ∈ C.carrier ∨ t < 1 / 2 ∧ ‖z - p‖ ^ 2 = r ^ 2 * capProfile (4 * t - 2)) ∧
      d.dots = {q ∈ W.dots | q.2 < 1 / 2} ∧
      (∀ z t, (z, t) ∈ b.carrier ↔
        z ∈ C.carrier ∨ 1 / 2 < t ∧ ‖z - p‖ ^ 2 = r ^ 2 * capProfile (4 * t - 2)) ∧
      b.dots = {q ∈ W.dots | 1 / 2 < q.2} ∧ cls k (d.stack b) = cls k W := by
  have hmid : ∀ z t, 1 / 2 - 1 / 16 < t → t < 1 / 2 + 1 / 16 →
      ‖z - p‖ ^ 2 ≠ r ^ 2 * capProfile (4 * t - 2) := fun z t h1 h2 h => by
    rw [capProfile_of_le (by nlinarith)] at h
    have h3 := sq_nonneg ‖z - p‖
    have h4 := mul_neg_of_pos_of_neg (pow_pos hr 2)
      (show 16 * (4 * t - 2) ^ 2 - 1 < 0 by nlinarith)
    linarith
  obtain ⟨d, b, hd, hd', hdP, hb, hb', hbP, h⟩ := W.exists_parts (k := k) C one_half_pos
    one_half_lt_one (show (0 : ℝ) < 1 / 16 by norm_num)
    (fun z t h1 h2 => by rw [hW, or_iff_left (hmid z t h1 h2)]) hP
  refine ⟨d, b, fun z t => ?_, hdP, fun z t => ?_, hbP, h⟩
  · rcases lt_or_ge t (1 / 2) with ht | ht
    · rw [hd z t (by linarith), hW]
      simp only [ht, true_and]
    · rw [hd' z t (by linarith)]
      simp only [ht.not_gt, false_and, or_false]
  · rcases lt_or_ge (1 / 2) t with ht | ht
    · rw [hb z t (by linarith), hW]
      simp only [ht, true_and]
    · rw [hb' z t (by linarith)]
      simp only [ht.not_gt, false_and, or_false]

/-- **Removing a circle that bounds a disc.**  The cylinder over the circle is a sum of two
products of a disc that ends the circle and a disc that begins it, one of them with a dot; the other
way round, the products of a disc that begins the circle and one that ends it are `1` if there is
exactly one dot, and otherwise `0`.  The discs that end the circle are mirror images of those that
begin it. -/
theorem exists_birth_death (hr : 0 < r) (hM : Metric.closedBall p (2 * r) ⊆ M)
    (hC : Disjoint (Metric.closedBall p (2 * r)) C.carrier)
    (hD : D.carrier = C.carrier ∪ Metric.sphere p r) :
    ∃ (d : Bool → DottedSurface D C) (b : Bool → DottedSurface C D),
      cls k ((d false).stack (b true)) + cls k ((d true).stack (b false)) = cls k (cylinder D) ∧
      (∀ i j, Relation k
        (.single ((b i).stack (d j)) 1 - if i = j then 0 else .single (cylinder C) 1)) ∧
      ∀ i j, Nonempty ((b i).carrier ≃ₜ (d j).carrier) ∧
        (b i).dots.ncard = i.toNat ∧ (d j).dots.ncard = j.toNat := by
  obtain ⟨W₁, W₂, hW, hP₁, hP₂, hsum⟩ := exists_cutCylinder (k := k) hr hM hC hD
  obtain ⟨d₀, b₁, hd₀, hd₀P, hb₁, hb₁P, h₁⟩ := exists_discs (k := k) W₁ hr (hW W₁ (Or.inl rfl))
    (by rw [hP₁]; simp; norm_num)
  obtain ⟨d₁, b₀, hd₁, hd₁P, hb₀, hb₀P, h₂⟩ := exists_discs (k := k) W₂ hr (hW W₂ (Or.inr rfl))
    (by rw [hP₂]; simp; norm_num)
  rw [hP₁, sep_eq_empty_iff_mem_false.2 (by rintro _ rfl; norm_num)] at hd₀P
  rw [hP₁, sep_eq_self_iff_mem_true.2 (by rintro _ rfl; norm_num)] at hb₁P
  rw [hP₂, sep_eq_self_iff_mem_true.2 (by rintro _ rfl; norm_num)] at hd₁P
  rw [hP₂, sep_eq_empty_iff_mem_false.2 (by rintro _ rfl; norm_num)] at hb₀P
  refine ⟨fun i => if i then d₁ else d₀, fun i => if i then b₁ else b₀, ?_, ?_, fun i j =>
    ⟨?_, by cases i <;> simp [hb₀P, hb₁P], by cases j <;> simp [hd₀P, hd₁P]⟩⟩
  · simp [h₁, h₂, hsum]
  swap
  · have hb : ∀ z t, (z, t) ∈ (if i then b₁ else b₀).carrier ↔
        z ∈ C.carrier ∨ 1 / 2 < t ∧ ‖z - p‖ ^ 2 = r ^ 2 * capProfile (4 * t - 2) := by
      cases i
      exacts [hb₀, hb₁]
    have hd : ∀ z t, (z, t) ∈ (if j then d₁ else d₀).carrier ↔
        z ∈ C.carrier ∨ t < 1 / 2 ∧ ‖z - p‖ ^ 2 = r ^ 2 * capProfile (4 * t - 2) := by
      cases j
      exacts [hd₀, hd₁]
    refine ⟨((Homeomorph.refl ℂ).prodCongr (Homeomorph.subLeft (1 : ℝ))).subtype fun q => ?_⟩
    refine (hb q.1 q.2).trans (Iff.trans ?_ (hd q.1 (1 - q.2)).symm)
    rw [← capProfile_neg, show -(4 * q.2 - 2) = 4 * (1 - q.2) - 2 by ring]
    exact or_congr_right (and_congr_left' ⟨fun h => by linarith, fun h => by linarith⟩)
  -- the products in the other order are spheres
  obtain ⟨e, he, hes⟩ := exists_sphereWindow
  have he' := he.comp (contDiff_place p r) (injective_place p hr) (bijective_fderiv_place p hr)
    ((mapsTo_place hr).mono_right (prod_mono hM subset_rfl))
  have hes' : ∀ z t, (z, t) ∈ (place p r ∘ e) '' sphere ↔
      |8 * t - 4| < 2 ∧ ‖z - p‖ ^ 2 = r ^ 2 * capProfile (2 - |8 * t - 4|) := fun z t => by
    have h1 : (z, t) = place p r (r⁻¹ • (z - p), t) :=
      Prod.ext (by simp [place, hr.ne']) rfl
    have h2 : ‖z - p‖ ^ 2 = r ^ 2 * ‖r⁻¹ • (z - p)‖ ^ 2 := by
      rw [← mul_pow, ← Real.norm_of_nonneg hr.le, ← norm_smul, Real.norm_of_nonneg hr.le,
        smul_inv_smul₀ hr.ne']
    rw [image_comp, hes, h1, (injective_place p hr).mem_set_image, h2,
      mul_right_inj' (pow_pos hr 2).ne']
    rfl
  have hCe : Disjoint (C.carrier ×ˢ univ) (range (place p r ∘ e)) :=
    disjoint_right.2 fun _ ⟨x, hx⟩ h => disjoint_left.1 hC
      (hx ▸ (mapsTo_place hr (he.range_subset (mem_range_self x))).1) h.1
  have key : ∀ (d : DottedSurface D C) (b : DottedSurface C D),
      (∀ z t, (z, t) ∈ d.carrier ↔
        z ∈ C.carrier ∨ t < 1 / 2 ∧ ‖z - p‖ ^ 2 = r ^ 2 * capProfile (4 * t - 2)) →
      (∀ z t, (z, t) ∈ b.carrier ↔
        z ∈ C.carrier ∨ 1 / 2 < t ∧ ‖z - p‖ ^ 2 = r ^ 2 * capProfile (4 * t - 2)) →
      (∀ q ∈ (b.stack d).dots, q.1 = p) →
      Relation k (.single (b.stack d) 1 -
        if (b.stack d).dots.ncard = 1 then .single (cylinder C) 1 else 0) := by
    intro d b hd hb hP
    have h1 : (b.stack d).carrier = C.carrier ×ˢ univ ∪ (place p r ∘ e) '' sphere := by
      ext ⟨z, t⟩
      rw [mem_union, hes']
      rcases le_total t (1 / 2) with h | h
      · rw [mem_stack_of_le _ _ h, hb, abs_of_nonpos (by linarith),
          show 2 - -(8 * t - 4) = 4 * (2 * t) - 2 by ring]
        exact or_congr (by simp) (and_congr_left' ⟨fun h => by linarith, fun h => by linarith⟩)
      · rw [mem_stack_of_ge _ _ h, hd, abs_of_nonneg (by linarith), ← capProfile_neg,
          show -(4 * (2 * t - 1) - 2) = 2 - (8 * t - 4) by ring]
        exact or_congr (by simp) (and_congr_left' ⟨fun h => by linarith, fun h => by linarith⟩)
    refine relation_of_sphere he' h1 hCe fun q hq => ?_
    have h2 := ((b.stack d).dots_subset hq).1
    rw [h1] at h2
    exact h2.resolve_left fun h => disjoint_left.1 hC
      (hP q hq ▸ Metric.mem_closedBall_self (by positivity)) h.1
  rintro (_ | _) (_ | _)
  · have := key d₀ b₀ hd₀ hb₀ (by simp [stack, hd₀P, hb₀P])
    simpa [stack, hd₀P, hb₀P] using this
  · have := key d₁ b₀ hd₁ hb₀ (by simp [stack, hd₁P, hb₀P, squeeze])
    simpa [stack, hd₁P, hb₀P] using this
  · have := key d₀ b₁ hd₀ hb₁ (by simp [stack, hd₀P, hb₁P, squeeze])
    simpa [stack, hd₀P, hb₁P] using this
  · have := key d₁ b₁ hd₁ hb₁ (by simp [stack, hd₁P, hb₁P, squeeze])
    have h2 : ((b₁.stack d₁).dots).ncard = 2 := by
      simp only [stack, hd₁P, hb₁P, image_singleton, singleton_union]
      exact ncard_pair fun h => by
        have := congrArg Prod.snd h
        norm_num [squeeze] at this
    simpa [h2] using this

end FurtherNotions.AnnularCobordism
