/-
The handlebody filled along its cores bounds the standard surface with any map to the circle.
-/
import Canon.Bridge.Proofs.Spin.FillingCopy
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Filling.Basic
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Filling.HandlebodyData

/-!
# Fillings of the standard surfaces

For a smooth map of the standard surface to the circle with exponents `(aᵢ, cᵢ)` on the two angles
of the `i`-th hole, the handlebody is filled again along the cores so that the angle along the
new core is the primitive combination `A ^ (aᵢ / dᵢ) * h ^ (cᵢ / dᵢ)`; so the map extends.

## Main results

* `Knot.CassonGordon.Filling.nonempty_circleFilling_standard`.
-/

open Set Function Topology Surface.StandardModel
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon.Filling

open _root_.Knot.CassonGordon.Filling

variable {g : ℕ}

/-- A pair of integers is a multiple of the first row of a unimodular matrix. -/
theorem exists_row (a b : ℤ) : ∃ (d : ℤ) (P : Matrix (Fin 2) (Fin 2) ℤ),
    P.det = 1 ∧ a = d * P 0 0 ∧ b = d * P 0 1 := by
  rcases Nat.eq_zero_or_pos (Int.gcd a b) with h | h
  · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 h
    exact ⟨0, 1, Matrix.det_one, by simp, by simp⟩
  obtain ⟨u, v, huv, ha, hb⟩ := Int.exists_gcd_one h
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.2 huv
  refine ⟨Int.gcd a b, !![u, v; -y, x], ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    linarith
  · simpa [mul_comm] using ha
  · simpa [mul_comm] using hb

/-- The open handlebody without the cores. -/
def outerPart (g : ℕ) : TopologicalSpace.Opens E3 :=
  ⟨{q | defect g q < 0} ∩ {q | ∀ i : Fin g, toCore i q ≠ 0},
    (isOpen_lt (Surface.contDiff_defect g).continuous continuous_const).inter (by
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_ne.preimage (continuous_toCore i))⟩

/-- The tubes about the cores together with the seam. -/
def innerPart (g : ℕ) (δ : ℝ) : TopologicalSpace.Opens E3 :=
  ⟨seamSet g δ ∪ {q | ∃ i : Fin g, ‖toCore i q‖ < δ}, (isOpen_seamSet g δ).union (by
    rw [ofPred_exists]
    exact isOpen_iUnion fun i => isOpen_lt (continuous_toCore i).norm continuous_const)⟩

variable {δ : ℝ}

/-- The seam lies in the outer part. -/
theorem mem_outerPart {q : E3} (h : IsThinRadius g δ) (hq : q ∈ seamSet g δ) :
    q ∈ outerPart g :=
  ⟨defect_neg_of_mem_seamSet h hq, toCore_ne_zero_of_mem_seamSet h hq⟩

open Classical in
/-- The map of the outer part to the inner part which reglues the seam. -/
def outerToInner (h : IsThinRadius g δ) (P : Fin g → Matrix (Fin 2) (Fin 2) ℤ)
    (q₀ : seamSet g δ) (x : outerPart g) : innerPart g δ :=
  if hx : x.1 ∈ seamSet g δ then ⟨tubeMap δ P x.1, Or.inl (tubeMap_mem h hx)⟩
  else ⟨q₀.1, Or.inl q₀.2⟩

open Classical in
/-- The map of the inner part to the outer part which reglues the seam. -/
def innerToOuter (h : IsThinRadius g δ) (P : Fin g → Matrix (Fin 2) (Fin 2) ℤ)
    (q₀ : seamSet g δ) (y : innerPart g δ) : outerPart g :=
  if hy : y.1 ∈ seamSet g δ then ⟨tubeMap δ P y.1, mem_outerPart h (tubeMap_mem h hy)⟩
  else ⟨q₀.1, mem_outerPart h q₀.2⟩

/-- The regluing of the seam. -/
theorem coe_outerToInner (h : IsThinRadius g δ) (P : Fin g → Matrix (Fin 2) (Fin 2) ℤ)
    (q₀ : seamSet g δ) {x : outerPart g} (hx : x.1 ∈ seamSet g δ) :
    (outerToInner h P q₀ x).1 = tubeMap δ P x.1 := by
  rw [outerToInner, dif_pos hx]

/-- The regluing of the seam, inwards. -/
theorem coe_innerToOuter (h : IsThinRadius g δ) (P : Fin g → Matrix (Fin 2) (Fin 2) ℤ)
    (q₀ : seamSet g δ) {y : innerPart g δ} (hy : y.1 ∈ seamSet g δ) :
    (innerToOuter h P q₀ y).1 = tubeMap δ P y.1 := by
  rw [innerToOuter, dif_pos hy]

/-- The regluing is smooth on the seam. -/
theorem contMDiffAt_of_coe_eq_tubeMap (h : IsThinRadius g δ)
    {P : Fin g → Matrix (Fin 2) (Fin 2) ℤ} {A B : TopologicalSpace.Opens E3} {f : A → B} {x : A}
    (hx : x.1 ∈ seamSet g δ) (hf : ∀ z : A, z.1 ∈ seamSet g δ → (f z).1 = tubeMap δ P z.1) :
    ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ f x := by
  have h1 : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (fun z => (f z).1) x := by
    refine (ContMDiffAt.comp x (g := tubeMap δ P) (f := fun z : A => z.1)
      (contDiffAt_tubeMap h hx).contMDiffAt
      contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_seamSet g δ).preimage continuous_subtype_val).mem_nhds hx] with z hz
    exact hf z hz
  rw [contMDiffAt_iff_target] at h1 ⊢
  exact ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 h1.1, h1.2⟩

/-- The gluing of the tubes into the handlebody without cores, by integral matrices. -/
def gluing (h : IsThinRadius g δ) (P : Fin g → Matrix (Fin 2) (Fin 2) ℤ)
    (hP : ∀ i, IsUnit (P i).det) (q₀ : seamSet g δ) :
    Manifold.OpenGluing (outerPart g) (innerPart g δ) where
  U := ⟨Subtype.val ⁻¹' seamSet g δ, (isOpen_seamSet g δ).preimage continuous_subtype_val⟩
  V := ⟨Subtype.val ⁻¹' seamSet g δ, (isOpen_seamSet g δ).preimage continuous_subtype_val⟩
  σ := outerToInner h P q₀
  τ := innerToOuter h (fun i => (P i)⁻¹) q₀
  σ_mem x hx := by
    show (outerToInner h P q₀ x).1 ∈ seamSet g δ
    rw [coe_outerToInner h P q₀ hx]
    exact tubeMap_mem h hx
  τ_mem y hy := by
    show (innerToOuter h _ q₀ y).1 ∈ seamSet g δ
    rw [coe_innerToOuter h _ q₀ hy]
    exact tubeMap_mem h hy
  τ_σ x hx := by
    have hσ := coe_outerToInner h P q₀ (x := x) hx
    apply Subtype.ext
    rw [coe_innerToOuter h _ q₀ (by rw [hσ]; exact tubeMap_mem h hx), hσ]
    exact tubeMap_inv_tubeMap h hP hx
  σ_τ y hy := by
    have hτ := coe_innerToOuter h (fun i => (P i)⁻¹) q₀ (y := y) hy
    apply Subtype.ext
    rw [coe_outerToInner h _ q₀ (by rw [hτ]; exact tubeMap_mem h hy), hτ]
    exact tubeMap_tubeMap_inv h hP hy
  continuousOn_σ := fun _ hx => (contMDiffAt_of_coe_eq_tubeMap h hx
    fun _ hz => coe_outerToInner h P q₀ hz).continuousAt.continuousWithinAt
  continuousOn_τ := fun _ hy => (contMDiffAt_of_coe_eq_tubeMap h hy
    fun _ hz => coe_innerToOuter h _ q₀ hz).continuousAt.continuousWithinAt

section Gluing

variable (h : IsThinRadius g δ) (P : Fin g → Matrix (Fin 2) (Fin 2) ℤ)
  (hP : ∀ i, IsUnit (P i).det) (q₀ : seamSet g δ)

/-- The gluing map on the seam. -/
theorem coe_gluing_σ {x : outerPart g} (hx : x.1 ∈ seamSet g δ) :
    ((gluing h P hP q₀).σ x).1 = tubeMap δ P x.1 :=
  coe_outerToInner h P q₀ hx

/-- The gluing map is smooth in both directions. -/
theorem isSmooth_gluing : (gluing h P hP q₀).IsSmooth 𝓘(ℝ, E3) ∞ :=
  ⟨fun _ hx => contMDiffAt_of_coe_eq_tubeMap h hx fun _ hz => coe_outerToInner h P q₀ hz,
    fun _ hy => contMDiffAt_of_coe_eq_tubeMap h hy fun _ hz => coe_innerToOuter h _ q₀ hz⟩

/-- The filled handlebody is Hausdorff. -/
theorem t2Space_gluing : T2Space (gluing h P hP q₀).Space := by
  refine Manifold.OpenGluing.t2Space _ fun x y hx hy => ?_
  refine ⟨Subtype.val ⁻¹' {q | ∀ i : Fin g, δ / 2 < ‖toCore i q‖},
    Subtype.val ⁻¹' {q | ∃ i : Fin g, ‖toCore i q‖ < δ / 2}, ?_, ?_, ?_, ?_, ?_⟩
  · refine IsOpen.preimage continuous_subtype_val ?_
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_toCore i).norm
  · refine IsOpen.preimage continuous_subtype_val ?_
    rw [ofPred_exists]
    exact isOpen_iUnion fun i => isOpen_lt (continuous_toCore i).norm continuous_const
  · intro i
    by_contra hle
    exact hx (Or.inr ⟨i, norm_pos_iff.2 (x.2.2 i),
      (not_lt.1 hle).trans_lt (half_lt_self h.1)⟩)
  · rcases y.2 with hy' | ⟨i, hi⟩
    · exact absurd hy' hy
    · refine ⟨i, lt_of_not_ge fun hge => hy (Or.inr ⟨i, ?_, hi⟩)⟩
      linarith [h.1]
  · rintro x' hx' hU ⟨k, hk⟩
    rw [coe_gluing_σ h P hP q₀ hU] at hk
    rcases show x'.1 ∈ seamSet g δ from hU with hout | ⟨j, hj⟩
    · rw [tubeMap_of_lt hout.2] at hk
      exact (hx' k).not_gt hk
    · rw [tubeMap_of_mem h hj] at hk
      rcases eq_or_ne j k with rfl | hjk
      · rw [norm_toCore_reglue (h.le_coreRadius j) (P j) hj] at hk
        exact (hx' j).not_gt hk
      · have := h.lt_norm_toCore hjk (reglue_mem (h.le_coreRadius j) (P j) hj).2.le
        linarith [h.1]

/-- The gluing keeps the orientation when the regluings have positive Jacobians. -/
theorem preservesAt_gluing
    (hpos : ∀ i, ∀ q ∈ punctured i δ, 0 < (fderiv ℝ (reglue i (P i)) q).det)
    (w₀ : Orientation ℝ E3 (Fin (Module.finrank ℝ E3))) (x : outerPart g)
    (hx : x.1 ∈ seamSet g δ) :
    ((Manifold.Orientation.ofModel 𝓘(ℝ, E3) w₀).restrictOpens (outerPart g)).PreservesAt
      ((Manifold.Orientation.ofModel 𝓘(ℝ, E3) w₀).restrictOpens (innerPart g δ))
      (gluing h P hP q₀).σ x := by
  have hσ : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (gluing h P hP q₀).σ x :=
    ((isSmooth_gluing h P hP q₀).1 x hx).mdifferentiableAt (by simp)
  have ht : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (tubeMap δ P) x.1 :=
    (contDiffAt_tubeMap h hx).contMDiffAt.mdifferentiableAt (by simp)
  have hv : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (Subtype.val : outerPart g → E3) x :=
    contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := 1) one_ne_zero
  refine Manifold.Orientation.PreservesAt.of_comp_left
    (Manifold.Orientation.preserves_iff_forall_preservesAt.1
      (Manifold.Orientation.restrictOpens_preserves _ _) _) ?_
    (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := 1) one_ne_zero) hσ
  refine (((Manifold.Orientation.preservesAt_ofModel_of_det_pos w₀
    (det_fderiv_tubeMap_pos h hpos hx)).comp
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1
        (Manifold.Orientation.restrictOpens_preserves _ _) x) ht hv)).congr_of_eventuallyEq ?_
  filter_upwards [(gluing h P hP q₀).U.isOpen.mem_nhds hx] with z hz
  exact (coe_gluing_σ h P hP q₀ hz).symm

open Classical in
/-- The map on the tubes and the seam: a power of the angle in the tubes. -/
def innerMap (δ : ℝ) (w : E3 → Circle) (d : Fin g → ℤ) (q : E3) : Circle :=
  if h : ∃ i : Fin g, ‖toCore i q‖ < δ then angle h.choose q ^ d h.choose else w q

/-- The map on the tubes and the seam is smooth. -/
theorem contMDiff_innerMap (h : IsThinRadius g δ) {w : E3 → Circle} (d : Fin g → ℤ)
    (hw : ∀ q, defect g q < 0 → (∀ i : Fin g, toCore i q ≠ 0) →
      ContMDiffAt 𝓘(ℝ, E3) (𝓡 1) ∞ w q) :
    ContMDiff 𝓘(ℝ, E3) (𝓡 1) ∞ (fun y : innerPart g δ => innerMap δ w d y.1) := by
  intro y
  refine ContMDiffAt.comp y (g := innerMap δ w d) ?_ contMDiff_subtype_val.contMDiffAt
  by_cases he : ∃ i : Fin g, ‖toCore i y.1‖ < δ
  · obtain ⟨i, hi⟩ := he
    have hax := toAxis_ne_zero_of_norm_toCore_lt (hi.trans_le (h.le_coreRadius i))
    refine ((contMDiffAt_circle_zpow ((Complex.contMDiffAt_circleArg hax).comp y.1
      (contDiff_toAxis i).contDiffAt.contMDiffAt) (d i))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_toCore i).norm continuous_const).mem_nhds hi] with q hq
    have he' : ∃ j : Fin g, ‖toCore j q‖ < δ := ⟨i, hq⟩
    have heq : he'.choose = i := by
      by_contra hne
      exact (h.lt_norm_toCore hne he'.choose_spec.le).not_gt hq
    rw [innerMap, dif_pos he', heq]
    rfl
  · rcases y.2 with hy | hy
    · rcases hy with hy | ⟨i, hi⟩
      · refine (hw y.1 hy.1 fun i h0 =>
          he ⟨i, by rw [h0, norm_zero]; exact h.1⟩).congr_of_eventuallyEq
          ?_
        filter_upwards [Filter.eventually_all.2 fun i =>
          (isOpen_lt continuous_const (continuous_toCore i).norm).mem_nhds (hy.2 i)] with q hq
        exact dif_neg fun ⟨i, hi⟩ => (hq i).not_gt hi
      · exact absurd ⟨i, hi.2⟩ he
    · exact absurd hy he

/-- The two maps agree on the seam. -/
theorem map_eq_innerMap {w : E3 → Circle} {a c d : Fin g → ℤ}
    (hw : ∀ i, ∀ q ∈ punctured i δ, w q = angle i q ^ a i * meridian i q ^ c i)
    (ha : ∀ i, a i = d i * P i 0 0) (hc : ∀ i, c i = d i * P i 0 1) {x : outerPart g}
    (hx : x.1 ∈ seamSet g δ) : w x.1 = innerMap δ w d ((gluing h P hP q₀).σ x).1 := by
  rw [coe_gluing_σ h P hP q₀ hx]
  rcases hx with hout | ⟨i, hi⟩
  · rw [tubeMap_of_lt hout.2, innerMap, dif_neg fun ⟨i, hi⟩ => (hout.2 i).not_gt hi]
  · rw [tubeMap_of_mem h hi]
    have hmem := reglue_mem (h.le_coreRadius i) (P i) hi
    have he : ∃ j : Fin g, ‖toCore j (reglue i (P i) x.1)‖ < δ := ⟨i, hmem.2⟩
    have heq : he.choose = i := by
      by_contra hne
      exact (h.lt_norm_toCore hne he.choose_spec.le).not_gt hmem.2
    rw [innerMap, dif_pos he, heq, hw i _ hi, angle_reglue (h.le_coreRadius i) (P i) hi,
      mul_zpow, ← zpow_mul, ← zpow_mul, ha i, hc i, mul_comm (P i 0 0), mul_comm (P i 0 1)]

end Gluing

/-- Every point of `(-c, 0)` is a value of the time change. -/
theorem exists_shrink_eq {c s : ℝ} (h1 : -c < s) (h2 : s < 0) : ∃ t, shrink c t = s := by
  have hpos : 0 < c / -s - 1 := by
    rw [sub_pos, one_lt_div (neg_pos.2 h2)]
    linarith
  refine ⟨Real.log (c / -s - 1), ?_⟩
  rw [shrink, Real.exp_log hpos, add_sub_cancel, div_div_cancel₀ (by linarith)]
  ring

/-- **The standard surface with a map to the circle has a filling.** -/
theorem nonempty_circleFilling_standard (g : ℕ) (oS : Manifold.Orientation (𝓡 2)
    (Surface.standard g))
    {u : Surface.standard g → Circle} (hu : ContMDiff (𝓡 2) (𝓡 1) ∞ u) :
    Nonempty (CircleFilling oS u) := by
  obtain ⟨a, c, θ, hθ, huθ⟩ := exists_handleMap_mul_exp_contMDiff hu
  obtain ⟨δ₀, hδ₀⟩ := exists_thinRadius g
  obtain ⟨b, hb, hbinj, hbneg, hb0, hbfar⟩ := exists_collar hδ₀
  obtain ⟨η, w, hη, hwb, hw, hwtube⟩ := exists_normalisedMap hδ₀ hb hbinj hb0 hbfar a c hθ
  have hδ : IsThinRadius g (δ₀ / 2) := hδ₀.mono (by linarith [hδ₀.1]) (by linarith [hδ₀.1])
  choose d P₁ hP₁ ha hc using fun i => exists_row (a i) (c i)
  choose P hrow hP hpos using fun i => exists_reglue_det_pos i (hδ.le_coreRadius i)
    (show IsUnit (P₁ i).det by rw [hP₁]; exact isUnit_one)
  have hneg : ∀ p : ℝ × Surface.standard g, p.1 < 0 → defect g (b p) < 0 := fun p hp => by
    refine ((hbneg p).2 hp.le).lt_of_ne fun h0 => ?_
    have hmem : b p ∈ Surface.standard g := sub_eq_zero.1 h0
    exact hp.ne (congrArg Prod.fst (hbinj (hb0 ⟨b p, hmem⟩) : (0, _) = p)).symm
  let κ : ℝ × Surface.standard g → E3 := fun p => b (shrink (η / 2) p.1, p.2)
  have hη2 : (0 : ℝ) < η / 2 := half_pos hη
  have hκA : ∀ p, κ p ∈ seamSet g (δ₀ / 2) := fun p => Or.inl
    ⟨hneg _ (shrink_mem hη2 p.1).2, fun i => by linarith [(hbfar (shrink (η / 2) p.1, p.2) i).2,
      hδ₀.1]⟩
  obtain ⟨y₀, hy₀⟩ := (isPathConnected_carrier g).nonempty
  let D := gluing hδ P hP ⟨κ (0, ⟨y₀, hy₀⟩), hκA _⟩
  have hD : D.IsSmooth 𝓘(ℝ, E3) ∞ := isSmooth_gluing hδ P hP _
  have : IsManifold 𝓘(ℝ, E3) ∞ D.Space := Manifold.OpenGluing.isManifold hD
  have : T2Space D.Space := t2Space_gluing hδ P hP _
  have : SecondCountableTopology D.Space := D.secondCountableTopology
  let κ' : ℝ × Surface.standard g → outerPart g := fun p => ⟨κ p, mem_outerPart hδ (hκA p)⟩
  have hshrink : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (Prod.map (shrink (η / 2)) (id : Surface.standard g → Surface.standard g)) :=
    (isLocalDiffeomorph_shrink hη2).prodMap (Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph
  have hκ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) ∞ κ := fun p =>
    IsLocalDiffeomorphAt.comp 𝓘(ℝ, E3) E3 (hshrink p) (hb _)
  have hκ' : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) ∞ κ' := fun p =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val _ _) (hκ p)
  have hκinj : Injective κ' := fun p q hpq => by
    have h1 := hbinj (congrArg Subtype.val hpq)
    exact Prod.ext ((strictMono_shrink hη2).injective (congrArg Prod.fst h1))
      (congrArg Prod.snd h1 :)
  have := preconnectedSpace_standard g
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, ∀ p, (Manifold.lineOrientation.prod oS).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, E3) w₀) κ p := by
    let w₁ : Orientation ℝ E3 (Fin (Module.finrank ℝ E3)) := (Module.finBasis ℝ E3).orientation
    rcases (Manifold.lineOrientation.prod oS).forall_preservesAt_or_forall_neg
      (Manifold.Orientation.ofModel 𝓘(ℝ, E3) w₁) (n := ∞) (by simp) isPreconnected_univ
      (f := κ) fun p _ => hκ p with hpr | hpr
    · exact ⟨w₁, fun p => hpr p (mem_univ p)⟩
    · refine ⟨-w₁, fun p => ?_⟩
      rw [← Manifold.Orientation.neg_ofModel]
      exact hpr p (mem_univ p)
  obtain ⟨oH, hinl, -⟩ := Manifold.OpenGluing.exists_orientation
    (hD := (⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩ :
      D.IsSmooth 𝓘(ℝ, E3) 1))
    ((Manifold.Orientation.ofModel 𝓘(ℝ, E3) w₀).restrictOpens (outerPart g))
    ((Manifold.Orientation.ofModel 𝓘(ℝ, E3) w₀).restrictOpens (innerPart g (δ₀ / 2)))
    fun x hx => preservesAt_gluing hδ P hP _ hpos w₀ x hx
  have hcompat : ∀ x ∈ D.U, w x.1 = innerMap (δ₀ / 2) w d (D.σ x).1 := fun x hx =>
    map_eq_innerMap hδ P hP _ hwtube (fun i => by rw [hrow]; exact ha i)
      (fun i => by rw [hrow]; exact hc i) hx
  refine ⟨{
    space := D.Space
    orientation := oH
    collar := D.inl ∘ κ'
    map := D.desc (fun x => w x.1) (fun y => innerMap (δ₀ / 2) w d y.1)
    isOpenEmbedding_collar := D.isOpenEmbedding_inl.comp
      (hκ'.isLocalHomeomorph.isOpenEmbedding_of_injective hκinj)
    isLocalDiffeomorph_collar := fun p => IsLocalDiffeomorphAt.comp 𝓘(ℝ, E3) D.Space (hκ' p)
      (Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD _)
    preserves_collar := ?_
    isCompact_core := ?_
    isClosed_collar := ?_
    contMDiff_map := Manifold.OpenGluing.contMDiff_desc hD hcompat
      (fun x => (hw x.1 x.2.1 x.2.2).comp x contMDiff_subtype_val.contMDiffAt)
      (contMDiff_innerMap hδ d hw)
    map_collar := fun p => ?_ }⟩
  · rw [Manifold.Orientation.preserves_iff_forall_preservesAt]
    intro p
    have h1 : (Manifold.lineOrientation.prod oS).PreservesAt
        ((Manifold.Orientation.ofModel 𝓘(ℝ, E3) w₀).restrictOpens (outerPart g)) κ' p :=
      Manifold.Orientation.PreservesAt.of_comp_left
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1
          (Manifold.Orientation.restrictOpens_preserves _ _) _) (hw₀ p)
        (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := 1) one_ne_zero)
        ((hκ' p).mdifferentiableAt (by simp))
    exact (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hinl _).comp h1
      ((Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD _).mdifferentiableAt (by simp))
      ((hκ' p).mdifferentiableAt (by simp))
  · intro t
    set τ := shrink (η / 2) t
    have hτ : τ ∈ Ioo (-(η / 2)) 0 := shrink_mem hη2 t
    let K₁ : Set E3 := ({q | defect g q ≤ 0} \ b '' (Ioo τ 1 ×ˢ univ)) ∩
      {q | ∀ i : Fin g, δ₀ / 4 ≤ ‖toCore i q‖}
    let K₂ : Set E3 := ⋃ i : Fin g, {q | ‖toCore i q‖ ≤ δ₀ / 4}
    have hK₁ : IsCompact K₁ := by
      have h1 : IsCompact {q : E3 | defect g q ≤ 0} := by
        rw [← Manifold3.smoothHandlebody_eq]
        exact Manifold3.isCompact_smoothHandlebody g
      refine (h1.diff (hb.isLocalHomeomorph.isOpenMap _ (isOpen_Ioo.prod isOpen_univ))).inter_right
        ?_
      rw [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_toCore i).norm
    have hsub₁ : K₁ ⊆ outerPart g := fun q hq => by
      refine ⟨(lt_of_le_of_ne hq.1.1 fun h0 => ?_ : defect g q < 0), fun i hi => ?_⟩
      · exact hq.1.2 ⟨(0, ⟨q, sub_eq_zero.1 h0⟩), ⟨⟨hτ.2, one_pos⟩, mem_univ _⟩, hb0 _⟩
      · have := hq.2 i
        rw [hi, norm_zero] at this
        linarith [hδ₀.1]
    have hsub₂ : K₂ ⊆ innerPart g (δ₀ / 2) := fun q hq => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      exact Or.inr ⟨i, lt_of_le_of_lt hi (by linarith [hδ₀.1])⟩
    have hc₁ : IsCompact ((Subtype.val : outerPart g → E3) ⁻¹' K₁) :=
      IsInducing.subtypeVal.isCompact_preimage' hK₁ (by rw [Subtype.range_coe]; exact hsub₁)
    have hc₂ : IsCompact ((Subtype.val : innerPart g (δ₀ / 2) → E3) ⁻¹' K₂) :=
      IsInducing.subtypeVal.isCompact_preimage' (isCompact_iUnion fun i => isCompact_tube i _)
        (by rw [Subtype.range_coe]; exact hsub₂)
    refine ((hc₁.image D.continuous_inl).union (hc₂.image D.continuous_inr)).of_isClosed_subset
      ((D.isOpenEmbedding_inl.comp (hκ'.isLocalHomeomorph.isOpenEmbedding_of_injective
        hκinj)).isOpenMap _ (isOpen_Ioi.prod isOpen_univ)).isClosed_compl ?_
    have houter : ∀ x : outerPart g, D.inl x ∉ (D.inl ∘ κ') '' (Ioi t ×ˢ univ) →
        D.inl x ∈ D.inl '' (Subtype.val ⁻¹' K₁) ∪ D.inr '' (Subtype.val ⁻¹' K₂) := by
      intro x hx
      by_cases hfar : ∀ i : Fin g, δ₀ / 4 ≤ ‖toCore i x.1‖
      · refine Or.inl ⟨x, ⟨⟨(le_of_lt x.2.1 : defect g x.1 ≤ 0), ?_⟩, hfar⟩, rfl⟩
        rintro ⟨⟨s, y⟩, ⟨hs, -⟩, hsy⟩
        have hs0 : s < 0 := by
          refine ((hbneg (s, y)).1 (hsy ▸ x.2.1.le)).lt_of_ne fun h0 => ?_
          have hlt : defect g (b (s, y)) < 0 := hsy ▸ x.2.1
          rw [show (s, y) = (0, y) by rw [show s = 0 from h0], hb0] at hlt
          exact hlt.ne (sub_eq_zero.2 y.2)
        obtain ⟨t', ht'⟩ := exists_shrink_eq (hτ.1.trans hs.1) hs0
        refine hx ⟨(t', y), ⟨?_, mem_univ _⟩, congrArg D.inl (Subtype.ext ?_)⟩
        · exact (strictMono_shrink hη2).lt_iff_lt.1 (show τ < shrink (η / 2) t' from ht' ▸ hs.1)
        · show b (shrink (η / 2) t', y) = x.1
          rw [ht', hsy]
      · push Not at hfar
        obtain ⟨i, hi⟩ := hfar
        have hmem : x.1 ∈ punctured i (δ₀ / 2) :=
          ⟨norm_pos_iff.2 (x.2.2 i), by linarith [hδ₀.1]⟩
        have hU : x ∈ D.U := Or.inr ⟨i, hmem⟩
        refine Or.inr ⟨D.σ x, ?_, D.inr_σ hU⟩
        show (D.σ x).1 ∈ K₂
        rw [coe_gluing_σ hδ P hP _ hU, tubeMap_of_mem hδ hmem]
        refine mem_iUnion.2 ⟨i, ?_⟩
        show ‖toCore i (reglue i (P i) x.1)‖ ≤ δ₀ / 4
        rw [norm_toCore_reglue (hδ.le_coreRadius i) (P i) hmem]
        exact hi.le
    intro z hz
    obtain ⟨x | y, rfl⟩ := D.surjective_proj z
    · exact houter x hz
    · by_cases hy : y ∈ D.V
      · show D.inr y ∈ _
        rw [D.inr_of_mem hy]
        exact houter _ (by rw [← D.inr_of_mem hy]; exact hz)
      · rcases y.2 with hy' | ⟨i, hi⟩
        · exact absurd hy' hy
        · refine Or.inr ⟨y, mem_iUnion.2 ⟨i, (le_of_not_gt fun hgt => hy (Or.inr ⟨i, ?_, hi⟩) :
            ‖toCore i y.1‖ ≤ δ₀ / 4)⟩, rfl⟩
          linarith [hδ₀.1]
  · intro t
    have : CompactSpace (Surface.standard g) := isCompact_iff_compactSpace.1
      (Surface.isCompact_standard g)
    set τ := shrink (η / 2) t
    have hτ : τ ∈ Ioo (-(η / 2)) 0 := shrink_mem hη2 t
    have hB : IsClosed (b '' (Icc τ 0 ×ˢ univ)) :=
      ((isCompact_Icc.prod isCompact_univ).image hb.contMDiff.continuous).isClosed
    -- a point of the closed collar on either side is a point of the end
    have hend : ∀ (s : ℝ) (y : Surface.standard g), τ ≤ s → s < 0 →
        ∃ t', t ≤ t' ∧ κ (t', y) = b (s, y) := fun s y h1 h2 => by
      obtain ⟨t', ht'⟩ := exists_shrink_eq (hτ.1.trans_le h1) h2
      exact ⟨t', (strictMono_shrink hη2).le_iff_le.1 (show τ ≤ shrink (η / 2) t' from ht' ▸ h1),
        show b (shrink (η / 2) t', y) = _ by rw [ht']⟩
    have hmemB : ∀ p : ℝ × Surface.standard g, t ≤ p.1 → κ p ∈ b '' (Icc τ 0 ×ˢ univ) :=
      fun p hp => ⟨(shrink (η / 2) p.1, p.2), ⟨⟨(strictMono_shrink hη2).monotone hp,
        (shrink_mem hη2 p.1).2.le⟩, mem_univ _⟩, rfl⟩
    have hσκ : ∀ (p : ℝ × Surface.standard g), ((D.σ (κ' p)).1 : E3) = κ p := fun p => by
      rw [coe_gluing_σ hδ P hP _ (hκA p)]
      exact tubeMap_of_lt fun i => by
        linarith [(hbfar (shrink (η / 2) p.1, p.2) i).2, hδ₀.1]
    refine isOpen_compl_iff.1 (D.isOpen_iff.2 ⟨?_, ?_⟩) <;>
      rw [preimage_compl, isOpen_compl_iff]
    · convert hB.preimage continuous_subtype_val using 1
      refine Subset.antisymm ?_ ?_
      · rintro x ⟨p, hp, hpx⟩
        rw [← D.inl_injective hpx]
        exact hmemB p hp.1
      · rintro x ⟨⟨s, y⟩, hs, hsx⟩
        have hs0 : s < 0 := hs.1.2.lt_of_ne fun h0 => by
          have hlt : defect g (b (s, y)) < 0 := hsx ▸ x.2.1
          rw [show (s, y) = (0, y) by rw [show s = 0 from h0], hb0] at hlt
          exact hlt.ne (sub_eq_zero.2 y.2)
        obtain ⟨t', ht', hκt⟩ := hend s y hs.1.1 hs0
        exact ⟨(t', y), ⟨ht', mem_univ _⟩, congrArg D.inl (Subtype.ext (hκt.trans hsx))⟩
    · convert hB.preimage continuous_subtype_val using 1
      refine Subset.antisymm ?_ ?_
      · rintro z ⟨p, hp, hpz⟩
        obtain ⟨-, hz⟩ := D.inl_eq_inr_iff.1 hpz
        rw [mem_preimage, ← hz, hσκ]
        exact hmemB p hp.1
      · rintro z ⟨⟨s, y⟩, hs, hsz⟩
        have hfar : ∀ i : Fin g, δ₀ / 2 < ‖toCore i z.1‖ := fun i => by
          rw [← hsz]
          linarith [(hbfar (s, y) i).2, hδ₀.1]
        have hz : defect g z.1 < 0 := by
          rcases z.2 with hz | ⟨i, hi⟩
          · exact defect_neg_of_mem_seamSet hδ hz
          · exact absurd hi (hfar i).le.not_gt
        have hs0 : s < 0 := hs.1.2.lt_of_ne fun h0 => by
          rw [← hsz, show (s, y) = (0, y) by rw [show s = 0 from h0], hb0] at hz
          exact hz.ne (sub_eq_zero.2 y.2)
        obtain ⟨t', ht', hκt⟩ := hend s y hs.1.1 hs0
        exact ⟨(t', y), ⟨ht', mem_univ _⟩, D.inl_eq_inr_iff.2
          ⟨hκA _, Subtype.ext ((hσκ _).trans (hκt.trans hsz))⟩⟩
  · show w (b (shrink (η / 2) p.1, p.2)) = u p.2
    rw [hwb _ (by rw [abs_le]; constructor <;> linarith [(shrink_mem hη2 p.1).1,
      (shrink_mem hη2 p.1).2]), huθ]

end FurtherProofs.RationalSurgery.Knot.CassonGordon.Filling
