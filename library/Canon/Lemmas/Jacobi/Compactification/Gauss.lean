/-
The directions of the edges on the compactified configurations.
-/
import Canon.Lemmas.Jacobi.Compactification.Blowup
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# The directions of the edges on the compactification

Seen from the pole the two ends of an edge give two chords `a` and `b` of the sphere, and the
direction of the edge in space is, by the inversion at the pole, that of
`‖a‖ ^ 2 • b - ‖b‖ ^ 2 • a`.  Written with the directions of the pairs and with the ratio of the
lengths, which the triple determines, it is smooth where the second end is apart from the pole in
the direction of the triple; so is the direction of the reversed edge.

## Main definitions

* `Jacobi.Compactification.gaussOn`: the direction of an edge in blow-up coordinates.

## Main results

* `Jacobi.Compactification.gaussOn_knotBlowupMap`
* `Jacobi.Compactification.exists_gauss_local`
* `Jacobi.Compactification.exists_extension`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter NormedSpace
open scoped Topology ContDiff RealInnerProductSpace Classical

noncomputable section

namespace Jacobi.Compactification

open Convergence (Space)

variable {t s : ℕ} {γ : ℝ → Space}

/-- The first three coordinates. -/
def spatial : Ambient →L[ℝ] Space :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] Space).comp
    (ContinuousLinearMap.pi fun i : Fin 3 => EuclideanSpace.proj (i.castSucc : Fin 4))

theorem spatial_apply (p : Ambient) (i : Fin 3) : spatial p i = p i.castSucc := rfl

theorem norm_spatial {p : Ambient} (h : p 3 = 0) : ‖spatial p‖ = ‖p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Knot.norm_sq_eq_sum_four,
    Knot.norm_sq_eq_sum_three, h]
  simp [spatial_apply]

/-- The inversion at the pole of a point of the sphere is half its projection. -/
theorem inverted_stereoInv (x : Space) :
    spatial ((‖(Knot.stereoInv x : Ambient) - pole‖ ^ 2)⁻¹ •
        ((Knot.stereoInv x : Ambient) - pole)) = (1 / 2 : ℝ) • x ∧
      ((‖(Knot.stereoInv x : Ambient) - pole‖ ^ 2)⁻¹ •
        ((Knot.stereoInv x : Ambient) - pole)) 3 = -(1 / 2) := by
  have hp : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  have hn : ‖(Knot.stereoInv x : Ambient) - pole‖ ^ 2 = 4 / (‖x‖ ^ 2 + 1) := by
    rw [Knot.norm_sq_eq_sum_four, Knot.stereoInv_apply]
    simp [pole]
    field_simp
    linear_combination (-4 : ℝ) * Knot.norm_sq_eq_sum_three x
  rw [hn, Knot.stereoInv_apply]
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;> simp [spatial_apply, pole] <;> field_simp <;> ring
  · simp [pole]
    field_simp
    ring

/-- The direction from one vertex to another in blow-up coordinates. -/
def pairUnit (z : BlowupSpace t s) (i j : Option (Fin t ⊕ Fin s)) : Ambient :=
  normalize (z.2 {i, j} i - z.2 {i, j} j)

theorem pairUnit_of_blowupPoint {z : BlowupSpace t s} (hz : IsBlowupPoint γ z)
    {i j : Option (Fin t ⊕ Fin s)} (hij : i ≠ j) :
    pairUnit z i j = normalize (z.1 i - z.1 j) := by
  rw [pairUnit, hz.2.2, direction_sub (by simp) (by simp),
    normalize_smul_of_pos (inv_pos.2 (spread_pos ⟨i, by simp, j, by simp, hz.2.1.ne hij⟩))]

/-- The direction of an edge in blow-up coordinates. -/
def gaussOn (z : BlowupSpace t s) (i j : Option (Fin t ⊕ Fin s)) : Space :=
  spatial ((⟪z.2 {none, i, j} i - z.2 {none, i, j} none, pairUnit z i none⟫ /
      ‖z.2 {none, i, j} j - z.2 {none, i, j} none‖) •
        (pairUnit z j i - ⟪pairUnit z j i, pairUnit z i none⟫ • pairUnit z i none) -
      ⟪pairUnit z j i, pairUnit z j none⟫ • pairUnit z i none)

/-- Where the direction of an edge can be read. -/
def gaussDomain (i j : Option (Fin t ⊕ Fin s)) : Set (BlowupSpace t s) :=
  {z | z.2 {i, none} i ≠ z.2 {i, none} none ∧ z.2 {j, none} j ≠ z.2 {j, none} none ∧
    z.2 {j, i} j ≠ z.2 {j, i} i ∧ z.2 {none, i, j} j ≠ z.2 {none, i, j} none}

/-- At a configuration it is the direction between the two points. -/
theorem gaussOn_knotBlowupMap {c : (Fin s → ℝ) × (Fin t → Space)}
    (hc : Function.Injective (Diagram.knotPosition γ c)) {v w : Fin t ⊕ Fin s} (hvw : v ≠ w) :
    gaussOn (knotBlowupMap γ c) (some v) (some w) =
      normalize (Diagram.knotPosition γ c w - Diagram.knotPosition γ c v) := by
  have hz : IsBlowupPoint γ (knotBlowupMap γ c) := by
    rw [knotBlowupMap_eq]
    exact ⟨allowed_spherePosition c, injective_spherePosition c hc, rfl⟩
  have hne : (some v : Option (Fin t ⊕ Fin s)) ≠ some w := fun h => hvw (Option.some.inj h)
  set x := Diagram.knotPosition γ c v
  set y := Diagram.knotPosition γ c w
  set a : Ambient := (Knot.stereoInv x : Ambient) - pole
  set b : Ambient := (Knot.stereoInv y : Ambient) - pole
  have hxy : y - x ≠ 0 := sub_ne_zero.2 fun h => hvw (hc h).symm
  have ha : a ≠ 0 := sub_ne_zero.2 (Knot.stereoInv_ne_pole x)
  have hb : b ≠ 0 := sub_ne_zero.2 (Knot.stereoInv_ne_pole y)
  have hba : b - a ≠ 0 := by
    simp only [a, b, sub_sub_sub_cancel_right, ne_eq, sub_eq_zero]
    exact fun h => hxy (sub_eq_zero.2 (Knot.stereoInv_injective (Subtype.ext h)))
  have hpa : (knotBlowupMap γ c).1 (some v) - (knotBlowupMap γ c).1 none = a := rfl
  have hpb : (knotBlowupMap γ c).1 (some w) - (knotBlowupMap γ c).1 none = b := rfl
  have hpd : (knotBlowupMap γ c).1 (some w) - (knotBlowupMap γ c).1 (some v) = b - a := by
    rw [← hpa, ← hpb, sub_sub_sub_cancel_right]
  set A : Finset (Option (Fin t ⊕ Fin s)) := {none, some v, some w}
  set σ := spread A (knotBlowupMap γ c).1
  have hσ : 0 < σ := spread_pos ⟨some v, by simp [A], none, by simp [A],
    hz.2.1.ne (by simp)⟩
  have hwa : (knotBlowupMap γ c).2 A (some v) - (knotBlowupMap γ c).2 A none = σ⁻¹ • a := by
    rw [hz.2.2, direction_sub (by simp [A]) (by simp [A]), hpa]
  have hwb : (knotBlowupMap γ c).2 A (some w) - (knotBlowupMap γ c).2 A none = σ⁻¹ • b := by
    rw [hz.2.2, direction_sub (by simp [A]) (by simp [A]), hpb]
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have hnb : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
  have hnd : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.2 hba
  set q : Ambient := (‖b‖ ^ 2)⁻¹ • b - (‖a‖ ^ 2)⁻¹ • a
  have hq3 : q 3 = 0 := by
    simp only [q, PiLp.sub_apply]
    rw [(inverted_stereoInv x).2, (inverted_stereoInv y).2, sub_self]
  have hqs : spatial q = (1 / 2 : ℝ) • (y - x) := by
    simp only [q, map_sub]
    rw [(inverted_stereoInv x).1, (inverted_stereoInv y).1, smul_sub]
  have hqn : ‖q‖ = ‖b - a‖ / (‖a‖ * ‖b‖) := by
    have h := dist_div_norm_sq_smul hb ha 1
    simp only [one_pow, one_div, inv_pow] at h
    rw [dist_eq_norm, dist_eq_norm] at h
    rw [h]
    field_simp
  have hE : gaussOn (knotBlowupMap γ c) (some v) (some w) =
      (‖a‖ * ‖b‖ / ‖b - a‖) • spatial q := by
    rw [gaussOn, pairUnit_of_blowupPoint hz (i := some v) (j := none) (by simp),
      pairUnit_of_blowupPoint hz (i := some w) (j := none) (by simp),
      pairUnit_of_blowupPoint hz hne.symm, hwa, hwb, hpa, hpb, hpd, ← map_smul]
    congr 1
    simp only [NormedSpace.normalize, q, real_inner_smul_left, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hσ.le), inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm b a]
    have := hσ.ne'
    match_scalars <;> field_simp <;> ring
  rw [hE, show ‖a‖ * ‖b‖ / ‖b - a‖ = ‖spatial q‖⁻¹ by rw [norm_spatial hq3, hqn, inv_div]]
  change normalize (spatial q) = _
  rw [hqs, normalize_smul_of_pos (by norm_num)]

/-- The direction is smooth where it can be read. -/
theorem contDiffOn_gaussOn (i j : Option (Fin t ⊕ Fin s)) :
    ContDiffOn ℝ ∞ (fun z => gaussOn z i j) (gaussDomain i j) := by
  have hd : ∀ (A : Finset (Option (Fin t ⊕ Fin s))) a b,
      ContDiff ℝ ∞ fun z : BlowupSpace t s => z.2 A a - z.2 A b := fun A a b =>
    (((contDiff_apply ℝ Ambient a).comp
      (contDiff_apply ℝ (Option (Fin t ⊕ Fin s) → Ambient) A)).comp contDiff_snd).sub
    (((contDiff_apply ℝ Ambient b).comp
      (contDiff_apply ℝ (Option (Fin t ⊕ Fin s) → Ambient) A)).comp contDiff_snd)
  have hu : ∀ a b, ContDiffOn ℝ ∞ (fun z : BlowupSpace t s => pairUnit z a b)
      {z | z.2 {a, b} a ≠ z.2 {a, b} b} := fun a b =>
    (((hd _ a b).contDiffOn.norm ℝ fun z hz => sub_ne_zero.2 hz).inv
      fun z hz => norm_ne_zero_iff.2 (sub_ne_zero.2 hz)).smul (hd _ a b).contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun z : BlowupSpace t s => pairUnit z i none) (gaussDomain i j) :=
    (hu i none).mono fun z hz => hz.1
  have h2 : ContDiffOn ℝ ∞ (fun z : BlowupSpace t s => pairUnit z j none) (gaussDomain i j) :=
    (hu j none).mono fun z hz => hz.2.1
  have h3 : ContDiffOn ℝ ∞ (fun z : BlowupSpace t s => pairUnit z j i) (gaussDomain i j) :=
    (hu j i).mono fun z hz => hz.2.2.1
  refine spatial.contDiff.comp_contDiffOn (((ContDiffOn.div ((hd _ i none).contDiffOn.inner ℝ h1)
    ((hd _ j none).contDiffOn.norm ℝ fun z hz => sub_ne_zero.2 hz.2.2.2) fun z hz =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 hz.2.2.2)).smul
    (h3.sub ((h3.inner ℝ h1).smul h1))).sub ((h3.inner ℝ h2).smul h1))

theorem isOpen_gaussDomain (i j : Option (Fin t ⊕ Fin s)) : IsOpen (gaussDomain i j) := by
  have h : ∀ (A : Finset (Option (Fin t ⊕ Fin s))) a b,
      IsOpen {z : BlowupSpace t s | z.2 A a ≠ z.2 A b} := fun A a b =>
    isOpen_ne_fun ((continuous_apply a).comp ((continuous_apply A).comp continuous_snd))
      ((continuous_apply b).comp ((continuous_apply A).comp continuous_snd))
  exact (h _ _ _).inter ((h _ _ _).inter ((h _ _ _).inter (h _ _ _)))

/-- Near every limit the direction of an edge is that of a smooth function. -/
theorem exists_gauss_local (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    {v w : Fin t ⊕ Fin s} (hvw : v ≠ w) {z : BlowupSpace t s}
    (hz : z ∈ knotCompactification t s γ) :
    ∃ O, IsOpen O ∧ z ∈ O ∧ ∃ G : BlowupSpace t s → Space, ContDiffOn ℝ ∞ G O ∧
      ∀ c, Function.Injective (Diagram.knotPosition γ c) → knotBlowupMap γ c ∈ O →
        G (knotBlowupMap γ c) =
          normalize (Diagram.knotPosition γ c w - Diagram.knotPosition γ c v) := by
  obtain ⟨-, -, hnorm, -⟩ := closure_facts hγ hper hz
  have hpair : ∀ a b : Option (Fin t ⊕ Fin s), a ≠ b → z.2 {a, b} a ≠ z.2 {a, b} b := by
    intro a b hab h
    obtain ⟨i, hi, j, hj, hij⟩ := (hnorm {a, b} (by rw [Finset.card_pair hab])).exists_ne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp_all
  have hne : (some v : Option (Fin t ⊕ Fin s)) ≠ some w := fun h => hvw (Option.some.inj h)
  by_cases hw : z.2 {none, some v, some w} (some w) ≠ z.2 {none, some v, some w} none
  · exact ⟨_, isOpen_gaussDomain (some v) (some w),
      ⟨hpair _ _ (by simp), hpair _ _ (by simp), hpair _ _ hne.symm, hw⟩, _,
      contDiffOn_gaussOn (some v) (some w), fun c hc _ => gaussOn_knotBlowupMap hc hvw⟩
  · have hA : ({none, some w, some v} : Finset (Option (Fin t ⊕ Fin s))) =
        {none, some v, some w} := by
      rw [Finset.pair_comm (some w)]
    have hv : z.2 {none, some w, some v} (some v) ≠ z.2 {none, some w, some v} none := by
      rw [hA]
      intro h
      obtain ⟨i, hi, j, hj, hij⟩ := (hnorm {none, some v, some w}
        (Finset.one_lt_card.2 ⟨none, by simp, some v, by simp, by simp⟩)).exists_ne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      simp only [ne_eq, not_not] at hw
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> simp_all
    refine ⟨_, isOpen_gaussDomain (some w) (some v),
      ⟨hpair _ _ (by simp), hpair _ _ (by simp), hpair _ _ hne, hv⟩,
      fun z => -gaussOn z (some w) (some v), (contDiffOn_gaussOn _ _).neg, fun c hc _ => ?_⟩
    simp only [gaussOn_knotBlowupMap hc hvw.symm, ← normalize_neg, neg_sub]

/-- A function of the configurations that is near every limit that of a continuous one extends to
the compactification, with the values in a closed set that has all the given values. -/
theorem exists_extension {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {P : (Fin s → ℝ) × (Fin t → Space) → W}
    (h : ∀ z ∈ knotCompactification t s γ, ∃ O, IsOpen O ∧ z ∈ O ∧
      ∃ G : BlowupSpace t s → W, ContDiffOn ℝ ∞ G O ∧
        ∀ c, Function.Injective (Diagram.knotPosition γ c) → knotBlowupMap γ c ∈ O →
          G (knotBlowupMap γ c) = P c) {Q : Set W} (hQ : IsClosed Q)
    (hPQ : ∀ c, Function.Injective (Diagram.knotPosition γ c) → P c ∈ Q) :
    ∃ F : knotCompactification t s γ → W, (∀ z, F z ∈ Q) ∧
      (∀ z : knotCompactification t s γ, ∃ O, IsOpen O ∧ (z : BlowupSpace t s) ∈ O ∧
        ∃ G : BlowupSpace t s → W, ContDiffOn ℝ ∞ G O ∧
          ∀ z' : knotCompactification t s γ, (z' : BlowupSpace t s) ∈ O → F z' = G z') ∧
      ∀ c, Function.Injective (Diagram.knotPosition γ c) →
        ∀ z : knotCompactification t s γ, z.1 = knotBlowupMap γ c → F z = P c := by
  choose O hO hzO G hG hGP using fun z : knotCompactification t s γ => h z z.2
  have hcl : ∀ (z : BlowupSpace t s) (U : Set (BlowupSpace t s)), IsOpen U → z ∈ U →
      z ∈ knotCompactification t s γ →
      z ∈ closure (U ∩ knotBlowupMap γ '' knotTupleDomain γ) := fun z U hU hzU hz =>
    hU.inter_closure ⟨hzU, hz⟩
  refine ⟨fun z => G z z, fun z => ?_, fun z => ⟨O z, hO z, hzO z, G z, hG z, fun z' hz' => ?_⟩,
    fun c hc z hzc => ?_⟩
  · refine hQ.closure_subset ((((hG z).continuousOn z (hzO z)).mono inter_subset_left).mem_closure
      (hcl z _ (hO z) (hzO z) z.2) ?_)
    rintro _ ⟨hw, c, hc, rfl⟩
    rw [hGP z c hc.2 hw]
    exact hPQ c hc.2
  · have hmem := hcl z' (O z' ∩ O z) ((hO z').inter (hO z)) ⟨hzO z', hz'⟩ z'.2
    have := mem_closure_iff_nhdsWithin_neBot.1 hmem
    refine tendsto_nhds_unique_of_eventuallyEq
      (l := 𝓝[O z' ∩ O z ∩ knotBlowupMap γ '' knotTupleDomain γ] (z' : BlowupSpace t s))
      (((hG z').continuousOn z' (hzO z')).mono fun w hw => hw.1.1)
      (((hG z).continuousOn z' hz').mono fun w hw => hw.1.2)
      (eventually_nhdsWithin_of_forall ?_)
    rintro _ ⟨hw, c, hc, rfl⟩
    rw [hGP z' c hc.2 hw.1, hGP z c hc.2 hw.2]
  · change G z z.1 = P c
    rw [hzc, hGP z c hc (hzc ▸ hzO z)]

end Jacobi.Compactification
