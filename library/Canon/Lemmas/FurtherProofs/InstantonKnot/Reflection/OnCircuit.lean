/-
Reflections of the four-manifold of a surgery triangle, with their lifts to the bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Agree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Carry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.EmbeddedSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.OfficialReflection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.LineOf
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Bordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Cut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.SideBundle

/-!
# Reflections of the four-manifold of a surgery triangle

The four-manifold of a surgery triangle contains the projective plane up to one point.  A
neighbourhood of a line of the plane is a common part of this manifold and the projective plane,
and the odd bundles agree over it.  So the reflection in the line, which is complex conjugation of
the plane near the line and moves nothing far from it, is a symmetry of the manifold and its bundle.
It reverses orientations.

## Main definitions

* `FurtherProofs.InstantonKnot.Circuit.nearLine hτ i b`: the points near a line of the plane.
* `FurtherProofs.InstantonKnot.Circuit.IsReflectionOn`: reflections in a line of a manifold of
  which only a part is known to lie in the four-manifold of the triangle.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.plane_mem_between`: the lines lie between the levels.
* `FurtherProofs.InstantonKnot.Circuit.eventually_isCompact_nearLine`: the points near a line.
* `FurtherProofs.InstantonKnot.Circuit.IsReflectionOn.apply_comm`: reflections correspond.
* `FurtherProofs.InstantonKnot.IsTriangle.IsBundle.eventually_exists_isReflectionOn`,
  `FurtherProofs.InstantonKnot.IsTriangle.IsBundle.eventually_exists_isReflection`: **the
  reflection in a line**, on every part of the four-manifold which contains the line.
* `FurtherProofs.InstantonKnot.Circuit.IsLevelSum.eventually_exists_eq`: the points near the line
  are off the circle of latitude.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Filter Manifold
open Kirby (ProjectivePlane)

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit

namespace Circuit

/-- The times of the closed arcs. -/
private theorem exists_clock_eq {k : Fin 3} {z : Circle}
    (hz : ((z : ℂ) * conj (root k : ℂ)).re ≤ -1 / 2) :
    ∃ t : ℝ, |t| ≤ 1 ∧ clock (k + t / 2) = z := by
  have h0 := Real.pi_pos
  set w : Circle := (root k)⁻¹ * z * (Circle.exp Real.pi)⁻¹ with hw
  refine ⟨3 / Real.pi * Complex.arg w, ?_, ?_⟩
  · have h1 : Real.cos (Real.pi / 3) ≤ Real.cos |Complex.arg w| := by
      have h2 : (w : ℂ) = -((z : ℂ) * conj (root k : ℂ)) := by
        rw [hw, Circle.coe_mul, Circle.coe_mul, Circle.coe_inv_eq_conj, Circle.coe_inv,
          Circle.coe_exp, Complex.exp_pi_mul_I]
        ring
      rw [Real.cos_abs, Complex.cos_arg (Circle.coe_ne_zero w), Circle.norm_coe, div_one, h2,
        Complex.neg_re, Real.cos_pi_div_three]
      linarith
    have h2 := (Real.strictAntiOn_cos.le_iff_ge ⟨by positivity, by linarith⟩
      ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩).1 h1
    rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_one h0]
    linarith
  · rw [clock_add_half, ← mul_assoc (Real.pi / 3), div_mul_div_cancel₀ (by norm_num),
      div_self h0.ne', one_mul, Circle.exp_add, Circle.exp_arg, hw]
    group

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {τ : Circle × ℂ → Y} (hτ : IsTube τ)

/-- A neighbourhood of a line of the plane in the closed four-manifold. -/
private theorem exists_planeMap_of_line (i : Fin 3) :
    ∃ J : PartialDiffeomorph (𝓡 4) (𝓡 4) ProjectivePlane (Circuit hτ) ∞,
      {p | share i p = 0} ⊆ J.source ∧
        ∀ p ∈ J.source, ∃ q : planePart, J p = plane hτ q ∧ q = p := by
  obtain ⟨J, h1, h2⟩ := exists_planeMap hτ (i + 1)
  refine ⟨J, fun p hp => ?_, fun p hp => ⟨⟨p, (h1.le hp).1⟩, h2 ⟨p, (h1.le hp).1⟩, rfl⟩⟩
  rw [h1]
  refine imbalance_ne_zero_and_angle_ne_iff.2 fun ⟨h3, h4⟩ => ?_
  have h5 : ∀ i : Fin 3, i + 1 + 2 = i ∧ i + 1 + 1 = i + 2 := by decide
  have h6 := sum_share p
  rw [(h5 i).1, (h5 i).2, show share i p = 0 from hp] at h3
  rw [(h5 i).2, h3] at h4
  rw [sum_eq _ i, h3, show share i p = 0 from hp] at h6
  linarith

/-- **The line** `i` of the plane lies between the times `i - 1 / 2` and `i + 1 / 2`. -/
theorem plane_mem_between {i : Fin 3} {q : planePart} (hq : share i q = 0) {a b u : ℝ}
    (hu : clock u = clock i) (ha : a < u - 1 / 2) (hb : u + 1 / 2 < b) :
    plane hτ q ∈ between hτ a b := by
  have h1 : ∑ l, (1 - share l q) ^ 2 ≤ 2 := by
    have h1 := sum_share q
    rw [sum_eq _ i, hq] at h1 ⊢
    nlinarith [share_nonneg (i + 1) q, share_nonneg (i + 2) q]
  have h2 : 0 < ∑ l, (1 - share l q) ^ 2 :=
    (Finset.sum_pos' (fun l _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by norm_num [hq]⟩)
  obtain ⟨t, ht, ht'⟩ := exists_clock_eq (k := i) (z := angle q) (by
    rw [re_angle_of_share_eq_zero i q.2 hq, hq]
    have : 3 / 2 ≤ 3 * (1 - 0) ^ 2 / ∑ l, (1 - share l q) ^ 2 := by
      rw [le_div_iff₀ h2]
      linarith
    linarith)
  obtain ⟨n, rfl⟩ := clock_eq_clock_iff.1 hu
  have h3 := abs_le.1 ht
  exact ⟨i + n * 3 + t / 2, ⟨by linarith [h3.1], by linarith [h3.2]⟩,
    (clock_eq_clock_iff.2 ⟨n, by ring⟩).trans ht'⟩

/-- The points near the line `i` of the plane; the larger `b`, the nearer. -/
def nearLine (i : Fin 3) (b : ℝ) : Set (Circuit hτ) := plane hτ '' {q | b * share i q ≤ 1 / 5}

variable {hτ}

theorem nearLine_subset {i : Fin 3} {b b' : ℝ} (h : b ≤ b') : nearLine hτ i b' ⊆ nearLine hτ i b :=
  image_mono fun q hq => (mul_le_mul_of_nonneg_right h (share_nonneg i q)).trans hq

/-- The points near a line have a neighbourhood of such points. -/
theorem nearLine_subset_interior (i : Fin 3) {b b' : ℝ} (h : b < b') :
    nearLine hτ i b' ⊆ interior (nearLine hτ i b) := by
  have h1 : IsOpen (plane hτ '' {q | b * share i (q : ProjectivePlane) < 1 / 5}) :=
    (isLocalDiffeomorph_plane hτ).isLocalHomeomorph.isOpenMap _ (isOpen_lt (continuous_const.mul
      ((continuous_share _).comp continuous_subtype_val)) continuous_const)
  refine Subset.trans (image_mono fun q (hq : b' * share i q ≤ 1 / 5) => ?_)
    (interior_maximal (image_mono fun q (hq : b * share i q < 1 / 5) => hq.le) h1)
  show b * share i q < 1 / 5
  obtain h2 | h2 := (share_nonneg i (q : ProjectivePlane)).eq_or_lt
  · rw [← h2]
    norm_num
  · exact (mul_lt_mul_of_pos_right h h2).trans_le hq

section IsReflectionOn

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  {a : OpenPartialHomeomorph M (Circuit hτ)} {i : Fin 3} {b : ℝ} {r : M → M}

/-- In the coordinates `a`, which are defined on a part of `M`, the map `r` is the reflection in the
line `i` of the plane.  It moves only points of this part near the line; the larger `b`, the
nearer. -/
structure IsReflectionOn (a : OpenPartialHomeomorph M (Circuit hτ)) (i : Fin 3) (b : ℝ)
    (r : M → M) : Prop where
  exists_apply_eq {x : M} {q : planePart} : x ∈ a.source → a x = plane hτ q →
    b * share i q ≤ 1 / 5 → r x ∈ a.source ∧ ∃ q' : planePart, a (r x) = plane hτ q' ∧
      (q' : ProjectivePlane) = planeEquiv i (fun s => phase 1 (b * s)) q
  apply_eq_self {x : M} :
    (x ∈ a.source → ∀ q : planePart, a x = plane hτ q → 1 / 5 ≤ b * share i q) → r x = x

/-- Far from the line the reflection of the plane moves nothing. -/
private theorem planeEquiv_eq_self {p : ProjectivePlane} (hp : 1 / 5 ≤ b * share i p) :
    planeEquiv i (fun s => phase 1 (b * s)) p = p := by
  have h1 : share i p ≠ 0 := fun h => by norm_num [h] at hp
  exact planeTurn_eq_self (u := fun s => phase 1 (b * s)) (share_ne_zero_iff.1 h1) (phase_one hp)

/-- A reflection of a manifold which lies in the four-manifold of the triangle. -/
theorem IsReflectionOn.isReflection (h : IsReflectionOn a i b r) (ha : a.source = univ) :
    IsReflection hτ a i b r where
  apply_eq {x q q'} hx hq := by
    by_cases hb : b * share i q ≤ 1 / 5
    · obtain ⟨-, q₁, h1, h2⟩ := h.exists_apply_eq (ha.ge (mem_univ x)) hx hb
      exact h1.trans (congrArg (plane hτ) (Subtype.ext (h2.trans hq.symm)))
    · have hb := (not_le.1 hb).le
      rw [h.apply_eq_self fun _ q₁ h1 => injective_plane hτ (hx.symm.trans h1) ▸ hb, hx]
      exact congrArg (plane hτ) (Subtype.ext (hq.trans (planeEquiv_eq_self hb)).symm)
  apply_eq_self hx := h.apply_eq_self fun _ => hx

/-- **Reflections of two manifolds correspond** if they are the same in the coordinates. -/
theorem IsReflectionOn.apply_comm (h : IsReflectionOn a i b r) {f : OpenPartialHomeomorph M' M}
    {r' : M' → M'} (h' : IsReflectionOn (f.trans a) i b r') {x : M'}
    (hx : x ∈ (f.trans a).source) : r (f x) = f (r' x) := by
  by_cases hq : ∃ q : planePart, a (f x) = plane hτ q ∧ b * share i q ≤ 1 / 5
  · obtain ⟨q, h1, h2⟩ := hq
    obtain ⟨h3, q₁, h4, h5⟩ := h.exists_apply_eq hx.2 h1 h2
    obtain ⟨h6, q₂, h7, h8⟩ := h'.exists_apply_eq hx h1 h2
    exact a.injOn h3 h6.2
      (h4.trans ((congrArg (plane hτ) (Subtype.ext (h5.trans h8.symm))).trans h7.symm))
  · push Not at hq
    rw [h.apply_eq_self fun _ q hq' => (hq q hq').le, h'.apply_eq_self fun _ q hq' => (hq q hq').le]

end IsReflectionOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {e : OpenPartialHomeomorph ProjectivePlane M}
  {V : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {a : OpenPartialHomeomorph M (Circuit hτ)}

/-- A neighbourhood of a line contains the points near the line. -/
private theorem eventually_mul_share_subset {i : Fin 3} {O : Set ProjectivePlane} (hO : IsOpen O)
    (hi : {p | share i p = 0} ⊆ O) (c : ℝ) : ∀ᶠ b : ℝ in atTop, {p | b * share i p ≤ c} ⊆ O := by
  obtain h | h := Oᶜ.eq_empty_or_nonempty
  · exact .of_forall fun b p _ => by_contra fun hp => h.le hp
  · obtain ⟨q, hq, hq'⟩ :=
      hO.isClosed_compl.isCompact.exists_isMinOn h (continuous_share i).continuousOn
    have h0 : 0 < share i q := (share_nonneg i q).lt_of_ne' fun h => hq (hi h)
    filter_upwards [eventually_gt_atTop (c / share i q), eventually_ge_atTop 0] with b hb hb0 p hp
    by_contra hpO
    have h1 : share i q ≤ share i p := hq' hpO
    rw [div_lt_iff₀ h0] at hb
    exact (hb.trans_le (mul_le_mul_of_nonneg_left h1 hb0)).not_ge hp

/-- The points near a line are those of the plane. -/
private theorem image_eq_nearLine {i : Fin 3} {b : ℝ}
    {J : PartialDiffeomorph (𝓡 4) (𝓡 4) ProjectivePlane (Circuit hτ) ∞}
    (hJ : ∀ p ∈ J.source, ∃ q : planePart, J p = plane hτ q ∧ q = p)
    (hb : {p | b * share i p ≤ 1 / 5} ⊆ J.source) :
    J.toOpenPartialHomeomorph '' {p | b * share i p ≤ 1 / 5} = nearLine hτ i b := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, h1, rfl⟩ := hJ p (hb hp)
    exact ⟨q, hp, h1.symm⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨q', h1, h2⟩ := hJ q (hb hq)
    exact ⟨q, hq, h1.trans (congrArg (plane hτ) (Subtype.ext h2))⟩

/-- **The points near a line** are a compact set, which lies in a given neighbourhood of the
line. -/
theorem eventually_isCompact_nearLine {i : Fin 3} {U : Set (Circuit hτ)} (hU : IsOpen U)
    (hi : ∀ q : planePart, share i q = 0 → plane hτ q ∈ U) :
    ∀ᶠ b : ℝ in atTop, IsCompact (nearLine hτ i b) ∧ nearLine hτ i b ⊆ U := by
  obtain ⟨J, h1, h2⟩ := exists_planeMap_of_line hτ i
  filter_upwards [eventually_mul_share_subset (i := i)
    (J.toOpenPartialHomeomorph.isOpen_inter_preimage hU) (fun p hp => ⟨h1 hp, by
      obtain ⟨q, h3, rfl⟩ := h2 p (h1 hp)
      exact (congrArg (· ∈ U) h3).mpr (hi q hp)⟩) (1 / 5)] with b hb
  rw [← image_eq_nearLine h2 fun p hp => (hb hp).1]
  exact ⟨(isClosed_le (continuous_const.mul (continuous_share i))
    continuous_const).isCompact.image_of_continuousOn
      (J.toOpenPartialHomeomorph.continuousOn.mono fun p hp => (hb hp).1),
    image_subset_iff.2 fun p hp => (hb hp).2⟩

/-- **The reflection in a line of the plane** on a four-manifold which contains the points near the
line. -/
private theorem exists_isReflectionOn {i : Fin 3} {b : ℝ}
    (hb : {p | b * share i p ≤ 1 / 5} ⊆ e.source) (he : latitudeFrame.IsPositive T e)
    (hV : ∀ x p q, V x (p * q) = V x p * V x q)
    (hc : latitudeBundle.IsCovered F.toMetricBundle e V) (hea : e.target ⊆ a.source)
    (hae : ∀ p ∈ e.source, ∃ q : planePart, a (e p) = plane hτ q ∧ q = p) :
    ∃ (r : Equiv.Perm M) (R : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (hC : IsCompact (e '' {p | b * share i p ≤ 1 / 5}))
      (h : F.IsSymmetry (fun _ : ℝ => r) (fun _ => R) (e '' {p | b * share i p ≤ 1 / 5})),
      IsReflectionOn a i b r ∧ (h.isEquivalence 0 hC).HasSign (-1) := by
  set u : ℝ → Circle := fun t => phase 1 (b * t)
  have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (u q.2 : ℂ) :=
    contDiff_phase.comp (contDiff_const.prodMk (contDiff_const.mul contDiff_snd))
  have h4 (l : ℝ) : ∀ᶠ q in 𝓝 (l, (0 : ℝ)), (u q.2 : ℂ) = -1 := by
    have h5 : Continuous fun q : ℝ × ℝ => b * q.2 := by fun_prop
    filter_upwards [(h5.tendsto' (l, 0) 0 (mul_zero b)).eventually_lt_const
      (by norm_num : (0 : ℝ) < 1 / 10)] with q hq using phase_of_le 1 hq.le
  have h6 : IsCompact {p | b * share i p ≤ 1 / 5} :=
    (isClosed_le (continuous_const.mul (continuous_share i)) continuous_const).isCompact
  obtain ⟨r, R, h7, h8⟩ := (isSymmetry_planeLift (k := i) (u := fun _ : ℝ => u)
    (U := fun _ => .refl ℝ ℍ[ℝ]) (fun _ _ _ => rfl) projectsOnto_latitudeVector
      (LineBundle.isSmooth_ofPair_I _) isSmooth_latitudeVector h3 h4
        fun _ p hp => phase_one (not_le.1 hp).le).exists_carry h6 hb he hV hc
  have hC := h6.image_of_continuousOn (e.continuousOn.mono hb)
  have h11 := h7.comp (f := fun _ : ℝ => (0 : ℝ)) contDiff_const
  refine ⟨r 0, R 0, hC, h11, ⟨fun {x q} hxa hx hq => ?_, fun {x} hx => ?_⟩,
    hasSign_reflection he hV hc hb (image_subset_iff.2 fun p hp => e.map_source (hb hp)) h11 hC
      (fun p hp => h8 0 p hp) 0⟩
  · obtain ⟨q₁, h9, h10⟩ := hae q (hb hq)
    obtain rfl : x = e q := a.injOn hxa (hea (e.map_source (hb hq)))
      (hx.trans ((congrArg (plane hτ) (Subtype.ext h10)).symm.trans h9.symm))
    have h12 : planeEquiv i u q ∈ e.source :=
      hb ((congrArg (b * · ≤ 1 / 5) (share_planeTurn i u q)).mpr hq)
    rw [(h8 0 q (hb hq)).1]
    exact ⟨hea (e.map_source h12), hae _ h12⟩
  · by_cases hxC : x ∈ e '' {p | b * share i p ≤ 1 / 5}
    · obtain ⟨p, hp, rfl⟩ := hxC
      obtain ⟨q, h9, rfl⟩ := hae p (hb hp)
      rw [(h8 0 q (hb hp)).1, planeEquiv_eq_self (hx (hea (e.map_source (hb hp))) q h9)]
    · exact h7.apply_eq 0 hxC

end Circuit

namespace IsTriangle.IsBundle

variable {N : Fin 3 → FloerSlice} {κ : ℝ × ℂ → (N 0).Space} {f : (N 0).Space → (N 1).Space}
  {ν : ℝ × ℂ → (N 1).Space} {f' : (N 0).Space → (N 2).Space} {ν' : ℝ × ℂ → (N 2).Space}
  {hτ : IsTube (unroll κ)}
  {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
  {τ' : ∀ k, Circle × ℂ → (N k).Space} {h : IsTriangle N κ f ν f' ν' hτ ψ τ'}
  {T : MetricFrame (𝓡 4) (Circuit hτ) 4} {F : QuaternionBundle T} (hF : h.IsBundle F)
  {T₀ : MetricFrame (𝓡 4) ProjectivePlane 4} {F₀ : QuaternionBundle T₀}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T₁ : MetricFrame I M 4} {F₁ : QuaternionBundle T₁}
  {a : OpenPartialHomeomorph M (Circuit hτ)} {S : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {i : Fin 3}

include hF

/-- **A neighbourhood of a line of the plane** in a part of the closed four-manifold, with its
bundle. -/
private theorem exists_isCovered (hT₀ : T₀.IsOriented (-Kirby.ProjectivePlane.orientation))
    (hF₀ : F₀.IsOfLine tautological) (ha : T₁.IsPositive T a)
    (hS : ∀ x p q, S x (p * q) = S x p * S x q) (hc : F₁.IsCovered F.toMetricBundle a S)
    {J : PartialDiffeomorph (𝓡 4) (𝓡 4) ProjectivePlane (Circuit hτ) ∞}
    (hJ : ∀ p ∈ J.source, ∃ q : planePart, J p = plane hτ q ∧ q = p) :
    ∃ V : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
      T₀.IsPositive T₁ (J.toOpenPartialHomeomorph.trans a.symm) ∧
        (∀ x p q, V x (p * q) = V x p * V x q) ∧
          F₀.IsCovered F₁.toMetricBundle (J.toOpenPartialHomeomorph.trans a.symm) V := by
  obtain ⟨W, h3, h4⟩ := hF.exists_isCovered_plane hF₀ (J := J.toOpenPartialHomeomorph)
    J.contMDiffOn_toFun (e := .refl _) fun p hp => by
      obtain ⟨q, h3, h4⟩ := hJ p hp
      exact ⟨fun _ => 0, q, h3, h4.trans monomial_refl.symm⟩
  obtain ⟨o, h5, -, h6⟩ := hF.exists_isOriented
  have h7 : T₀.IsPositive T J.toOpenPartialHomeomorph := by
    refine hT₀.isPositive h6 J.contMDiffOn_toFun J.contMDiffOn_invFun fun p hp => ?_
    obtain ⟨q, h8, rfl⟩ := hJ p hp
    have h9 : MDifferentiableAt (𝓡 4) (𝓡 4) J q :=
      (J.isLocalDiffeomorphAt _ _ _ hp).contMDiffAt.mdifferentiableAt (by simp)
    refine ((-Kirby.ProjectivePlane.orientation).restrictOpens_preserves planePart q).of_comp_right
      ((h5 q).congr_of_eventuallyEq (g := J ∘ Subtype.val) ?_) h9
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    filter_upwards [continuous_subtype_val.continuousAt.eventually (J.open_source.mem_nhds hp)]
      with q' hq'
    obtain ⟨q₁, h10, h11⟩ := hJ q' hq'
    exact (h10.trans (congrArg (plane hτ) (Subtype.ext h11))).symm
  exact ⟨_, h7.trans ha.symm,
    fun x p q => (S (a.symm (J.toOpenPartialHomeomorph x))).injective (by simp [h3, hS]),
      MetricBundle.IsCovered.trans h4 (hc.symm ha.contMDiffOn_symm) J.contMDiffOn_toFun⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (hT₀ : latitudeFrame.IsOriented (-Kirby.ProjectivePlane.orientation))
include hT₀

/-- **The reflection in a line of the plane** on a manifold of which a part with the points near the
line lies in the closed four-manifold.  The frames and the bundle of this part may be identified
with the given ones by any isomorphism. -/
theorem eventually_exists_isReflectionOn (i : Fin 3) : ∀ᶠ b : ℝ in atTop,
    ∀ {a : OpenPartialHomeomorph M (Circuit hτ)} {T₁ : MetricFrame I M 4} {F₁ : QuaternionBundle T₁}
      {S : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}, nearLine hτ i b ⊆ a.target → T₁.IsPositive T a →
      (∀ x p q, S x (p * q) = S x p * S x q) → F₁.IsCovered F.toMetricBundle a S →
        ∃ (r : Equiv.Perm M) (R : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
          (hC : IsCompact (a.source ∩ a ⁻¹' nearLine hτ i b)) (h : F₁.IsSymmetry (fun _ : ℝ => r)
            (fun _ => R) (a.source ∩ a ⁻¹' nearLine hτ i b)),
          IsReflectionOn a i b r ∧ (h.isEquivalence 0 hC).HasSign (-1) := by
  obtain ⟨J, h1, h2⟩ := exists_planeMap_of_line hτ i
  filter_upwards [eventually_mul_share_subset J.open_source h1 (1 / 5)]
    with b hJb a T₁ F₁ S hba ha hS hc
  set e := J.toOpenPartialHomeomorph.trans a.symm
  have hea : e.target ⊆ a.source := fun x hx => hx.1
  have h3 : ∀ p ∈ e.source, ∃ q : planePart, a (e p) = plane hτ q ∧ q = p := fun p hp => by
    obtain ⟨q, h3, rfl⟩ := h2 p hp.1
    exact ⟨q, (a.right_inv hp.2).trans h3, rfl⟩
  have hb : {p | b * share i p ≤ 1 / 5} ⊆ e.source := fun p hp =>
    ⟨hJb hp, hba (image_eq_nearLine h2 hJb ▸ mem_image_of_mem _ hp)⟩
  obtain ⟨V, h5, hV, h6⟩ := hF.exists_isCovered hT₀ isOfLine_latitudeBundle ha hS hc h2
  have h7 : a.source ∩ a ⁻¹' nearLine hτ i b = e '' {p | b * share i p ≤ 1 / 5} := by
    ext x
    constructor
    · rintro ⟨hxa, q, hq, hx⟩
      obtain ⟨q', h7, h8⟩ := h3 q (hb hq)
      exact ⟨q, hq, a.injOn (hea (e.map_source (hb hq))) hxa
        (h7.trans ((congrArg (plane hτ) (Subtype.ext h8)).trans hx))⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, h7, rfl⟩ := h3 p (hb hp)
      exact ⟨hea (e.map_source (hb hp)), q, hp, h7.symm⟩
  rw [h7]
  exact exists_isReflectionOn hb h5 hV h6 hea h3

/-- **The reflection in a line of the plane** on a part of the closed four-manifold which contains
the line. -/
theorem eventually_exists_isReflection (hi : ∀ q : planePart, share i q = 0 → plane hτ q ∈ a.target)
    (has : a.source = univ) :
    ∀ᶠ b : ℝ in atTop, ∀ {T₁ : MetricFrame I M 4} {F₁ : QuaternionBundle T₁}
      {S : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}, T₁.IsPositive T a → (∀ x p q, S x (p * q) = S x p * S x q) →
        F₁.IsCovered F.toMetricBundle a S → ∃ (r : Equiv.Perm M) (R : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
          (hC : IsCompact (a ⁻¹' (plane hτ '' {q | b * share i q ≤ 1 / 5})))
          (h : F₁.IsSymmetry (fun _ : ℝ => r) (fun _ => R)
            (a ⁻¹' (plane hτ '' {q | b * share i q ≤ 1 / 5}))),
          IsReflection hτ a i b r ∧ (h.isEquivalence 0 hC).HasSign (-1) := by
  filter_upwards [hF.eventually_exists_isReflectionOn (I := I) (M := M) hT₀ i,
    eventually_isCompact_nearLine a.open_target hi] with b hb hb' T₁ F₁ S ha hS hc
  have h1 := hb hb'.2 ha hS hc
  rw [has, univ_inter] at h1
  obtain ⟨r, R, hC, h, h2, h3⟩ := h1
  exact ⟨r, R, hC, h, h2.isReflection has, h3⟩

end IsTriangle.IsBundle

section LatitudeSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {D : LatitudeSum W} {j k : Fin 3}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  [IsManifold (𝓡 3) ∞ Y] {τ : Circle × ℂ → Y} {hτ : IsTube τ}
  {χ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y N.Slice ∞} {c : ℝ → Circle} {a : M → Circuit hτ}

/-- **The points near a line** which does not meet the level are off the circle of latitude. -/
theorem Circuit.IsLevelSum.eventually_exists_eq (h : IsLevelSum hτ χ k c a D.sum)
    (ha : Function.Injective a) (hj : j ≠ 2) : ∀ᶠ b : ℝ in atTop, ∃ C, IsCompact C ∧
      Disjoint C (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ 4 * D.width}) ∧
        a ⁻¹' (plane hτ '' {q | b * share (k + 2 - j) q ≤ 1 / 5}) = D.sum.inner '' C := by
  obtain ⟨s, hs⟩ := h.exists_apply_inner_eq
  have he : Equiv.subLeft (k + 2) (k + 2 - j) = j := by
    rw [Equiv.subLeft_apply, sub_sub_cancel]
  generalize Equiv.subLeft (k + 2) = e at hs he
  set i := k + 2 - j
  have hw : D.sum.radius 2 ≤ 4 * D.width := by
    have h1 := D.sum.radius_pos.trans (D.sum.strictMono_radius (by decide : (0 : Fin 3) < 2))
    linarith [D.radius_lt]
  generalize hm : (monomialDiffeomorph e s).toHomeomorph = m
  replace hm (p : ProjectivePlane) : m p = monomial e s p := hm ▸ rfl
  have h1 : {p | share i p = 0} ⊆ {p | share j (m.symm p) < 1 / 8} := by
    rintro p (hp : _ = _)
    have h2 : share (e i) (m.symm p) = 0 := by
      rwa [← share_monomial_eq_zero_iff (r := s), ← hm, m.apply_symm_apply]
    exact (he ▸ h2).trans_lt (by norm_num)
  filter_upwards [eventually_mul_share_subset (isOpen_lt ((continuous_share j).comp
    m.symm.continuous) continuous_const) h1 (1 / 5)] with b hb
  have h2 {p : ProjectivePlane} (hp : b * share i (m p) ≤ 1 / 5) :
      p ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ 4 * D.width} := by
    rintro ⟨v, hv, rfl⟩
    have h3 : share j (m.symm (m _)) < 1 / 8 := hb hp
    rw [m.symm_apply_apply] at h3
    exact h3.not_ge (D.isLatitudeMotion.le_share hv hj)
  have h3 {p : ProjectivePlane} (hp : b * share i (m p) ≤ 1 / 5) :
      ∃ q : planePart, a (D.sum.inner p) = plane hτ q ∧ q = m p :=
    hm p ▸ hs p fun ⟨v, hv, h3⟩ => h2 hp ⟨v, hv.trans hw, h3⟩
  refine ⟨m ⁻¹' {p | b * share i p ≤ 1 / 5}, ((isClosed_le (continuous_const.mul
    (continuous_share _)) continuous_const).preimage m.continuous).isCompact,
    disjoint_left.2 fun p hp => h2 hp, ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq, hx⟩
    obtain ⟨p, hp⟩ := m.surjective q
    have h4 : b * share i (m p) ≤ 1 / 5 := hp ▸ hq
    obtain ⟨q', h5, h6⟩ := h3 h4
    exact ⟨p, h4, ha (h5.trans ((congrArg (plane hτ) (Subtype.ext (h6.trans hp))).trans hx))⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q, h5, h6⟩ := h3 hp
    exact ⟨q, (congrArg (b * share i · ≤ 1 / 5) h6).mpr hp, h5.symm⟩

end LatitudeSum

end FurtherProofs.InstantonKnot
