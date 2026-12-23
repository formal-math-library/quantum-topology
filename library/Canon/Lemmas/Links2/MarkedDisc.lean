/-
The closed unit disc with four marked points, and links in it made of two arcs.
-/
import Canon.Lemmas.Skein.PlaneCrossing
import Canon.Published2.ClosedBall.Basic
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The closed unit disc with four marked points

The closed unit disc `Published2.ClosedBall 2` with the marked points `1`, `i`, `-1`, `-i`, arcs of
it along paths of the plane, and links made of two arcs one of which is above the other.
-/

open Set Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

noncomputable section

namespace Published2.MarkedDisc

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The complex number of a vector of the plane. -/
def toComplex : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

/-- The norm is kept. -/
theorem norm_toComplex (v : EuclideanSpace ℝ (Fin 2)) : ‖toComplex v‖ = ‖v‖ :=
  Complex.orthonormalBasisOneI.repr.symm.norm_map v

/-- The coordinate of the disc. -/
def coord (x : ClosedBall 2) : ℂ := toComplex x.val

/-- The four marked points. -/
def marked : Set (ClosedBall 2) := {x | coord x ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ)}

theorem norm_of_mem {z : ℂ} (hz : z ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ)) : ‖z‖ = 1 := by
  simp only [mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> simp

/-- The point of the disc with the coordinate `z`. -/
def point (z : ℂ) (hz : ‖z‖ ≤ 1) : ClosedBall 2 :=
  ⟨toComplex.symm z, by
    rw [mem_closedBall_zero_iff, ← norm_toComplex, toComplex.apply_symm_apply]
    exact hz⟩

theorem coord_point (z : ℂ) (hz : ‖z‖ ≤ 1) : coord (point z hz) = z :=
  toComplex.apply_symm_apply z

theorem coord_injective : Function.Injective coord := fun _ _ h =>
  Subtype.ext (toComplex.injective h)

theorem norm_coord_le (x : ClosedBall 2) : ‖coord x‖ ≤ 1 :=
  (norm_toComplex _).trans_le (mem_closedBall_zero_iff.1 x.2)

/-- The inclusion realises the closed disc as a smooth domain of the plane. -/
theorem isSmoothDomain : Manifold.IsSmoothDomain (𝓡∂ 2) (ClosedBall.val : ClosedBall 2 → _) :=
  Manifold.DomainChart.isSmoothDomain _

/-- The differential of the inclusion is injective. -/
theorem injective_mfderiv_val (p : ClosedBall 2) :
    Function.Injective (mfderiv (𝓡∂ 2) (𝓡 2) (ClosedBall.val : ClosedBall 2 → _) p) :=
  Manifold.DomainChart.injective_mfderiv_val _ p

theorem contMDiff_coord : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ coord :=
  toComplex.contDiff.contMDiff.comp isSmoothDomain.contMDiff

/-- The differential of the coordinate is injective. -/
theorem injective_mfderiv_coord (p : ClosedBall 2) :
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) coord p) := by
  have h := mfderiv_comp p (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (g := toComplex)
    toComplex.differentiableAt.mdifferentiableAt
    ((isSmoothDomain.contMDiff p).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, toComplex.fderiv] at h
  exact h ▸ toComplex.injective.comp (injective_mfderiv_val p)

/-- The coordinate as a homeomorphism onto the closed unit disc of the complex plane. -/
def homeo : ClosedBall 2 ≃ₜ Metric.closedBall (0 : ℂ) 1 where
  toFun x := ⟨coord x, mem_closedBall_zero_iff.2 (norm_coord_le x)⟩
  invFun z := point z (mem_closedBall_zero_iff.1 z.2)
  left_inv _ := coord_injective (coord_point _ _)
  right_inv _ := Subtype.ext (coord_point _ _)
  continuous_toFun := contMDiff_coord.continuous.subtype_mk _
  continuous_invFun := (toComplex.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem coe_homeo (x : ClosedBall 2) : (homeo x : ℂ) = coord x :=
  rfl

/-! ### Arcs along paths of the plane -/

section Arc

variable (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv f t ≠ 0)
  (hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ 1)

/-- The path `f`, followed on `[0, 1]`, in the disc. -/
def path (t : ℝ) : ClosedBall 2 :=
  point (f (projIcc 0 1 zero_le_one t)) (hn _ (projIcc 0 1 zero_le_one t).2)

theorem coord_path {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : coord (path f hn t) = f t := by
  rw [path, coord_point, projIcc_of_mem _ ht]

include hf in
theorem contMDiffOn_path : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (path f hn) (Icc 0 1) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have h : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ fun t : Icc (0 : ℝ) 1 => point (f t) (hn t t.2) :=
    isSmoothDomain.contMDiff_of_comp
      ((toComplex.symm.contDiff.comp hf).contMDiff.comp contMDiff_subtypeVal_Icc)
  exact contMDiffOn_comp_projIcc_iff.2 h

/-- The differential of the coordinate. -/
def dcoord (p : ClosedBall 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) coord p

include hf in
/-- The velocity of the path in the disc is that of the path in the plane. -/
theorem dcoord_path {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dcoord (path f hn t) (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (path f hn) (Icc 0 1) t (1 : ℝ)) =
      deriv f t := by
  have hu := uniqueDiffOn_Icc zero_lt_one t ht
  have h := mfderiv_comp_mfderivWithin t (I := 𝓘(ℝ)) (I' := 𝓡∂ 2) (I'' := 𝓘(ℝ, ℂ)) (s := Icc 0 1)
    ((contMDiff_coord (path f hn t)).mdifferentiableAt (by simp))
    ((contMDiffOn_path f hf hn t ht).mdifferentiableWithinAt (by simp))
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)
  have h' : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, ℂ) (coord ∘ path f hn) (Icc 0 1) t = fderiv ℝ f t := by
    rw [mfderivWithin_eq_fderivWithin,
      ← (hf.differentiable (by simp)).differentiableAt.fderivWithin hu]
    exact fderivWithin_congr (fun u hu => coord_path f hn hu) (coord_path f hn ht)
  exact (congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) (h'.symm.trans h)).symm

/-- The arc of the disc along the path `f`, which runs inside the disc between marked points. -/
def arc (h0 : f 0 ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ))
    (h1 : f 1 ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ)) (hM : ∀ t ∈ Ioo (0 : ℝ) 1, ‖f t‖ < 1) :
    MarkedCurve (𝓡∂ 2) (ClosedBall 2) marked :=
  ⟨(false, path f hn), fun h => absurd h Bool.false_ne_true,
    fun _ t => by simp only [path, projIcc_val],
    contMDiffOn_path f hf hn, fun t ht h => hd t ht (by
      rw [← dcoord_path f hf hn ht]
      exact (congrArg _ (congrArg (fun L : ℝ →L[ℝ] _ => L 1) h)).trans (map_zero _)),
    fun _ => ⟨by rwa [marked, mem_ofPred_eq, coord_path f hn (left_mem_Icc.2 zero_le_one)],
      by rwa [marked, mem_ofPred_eq, coord_path f hn (right_mem_Icc.2 zero_le_one)]⟩, by
      rintro t (h | ht) hm
      · exact absurd h Bool.false_ne_true
      · rw [marked, mem_ofPred_eq, coord_path f hn (Ioo_subset_Icc_self ht)] at hm
        exact (hM t ht).ne (norm_of_mem hm)⟩

variable {f hf hd hn} {h0 : f 0 ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ)}
  {h1 : f 1 ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ)} {hM : ∀ t ∈ Ioo (0 : ℝ) 1, ‖f t‖ < 1}

theorem coord_arc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    coord ((arc f hf hd hn h0 h1 hM).toFun t) = f t :=
  coord_path f hn ht

end Arc

/-- The vector along which an arc leaves a point, in the coordinate. -/
theorem dcoord_outward {c : MarkedCurve (𝓡∂ 2) (ClosedBall 2) marked} {f : ℝ → ℂ}
    (hl : c.loop = false) (hf : ContDiff ℝ ∞ f)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, coord (c.toFun t) = f t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dcoord (c.toFun t) (c.outward t) = (if t = 1 then -1 else 1 : ℝ) • deriv f t := by
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ 1 := fun t ht => h t ht ▸ norm_coord_le _
  have e : ∀ u ∈ Icc (0 : ℝ) 1, c.toFun u = path f hn u := fun u hu =>
    coord_injective ((h u hu).trans (coord_path f hn hu).symm)
  obtain ⟨v, hv, hv'⟩ : ∃ v : EuclideanSpace ℝ (Fin 2), dcoord (c.toFun t) v = deriv f t ∧
      c.outward t = if t = 1 then -v else v := by
    refine ⟨mfderivWithin 𝓘(ℝ) (𝓡∂ 2) c.toFun (MarkedCurve.domain c.loop) t (1 : ℝ), ?_, rfl⟩
    rw [hl, e t ht, ← dcoord_path f hf hn ht]
    refine congrArg _ (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) ?_)
    exact mfderivWithin_congr e (e t ht)
  rw [hv']
  split_ifs
  · rw [map_neg, hv, neg_one_smul]
  · rw [hv, one_smul]

/-! ### Links made of two arcs -/

section Pair

variable {c d : MarkedCurve (𝓡∂ 2) (ClosedBall 2) marked}
  (hc : c.loop = false) (hd : d.loop = false) (hcd : c ≠ d) (hic : InjOn c.toFun (Icc 0 1))
  (hid : InjOn d.toFun (Icc 0 1)) (ht : IsTransverseMulticurve {c, d})

open Classical in
/-- Two arcs that form a transverse multicurve as a link, the first one above the second. -/
def pairLink : MulticurveLink (𝓡∂ 2) marked where
  curves := {c, d}
  transverse := ht
  Over a b := (∃ p, a ∈ multicurveStrands _ p ∧ b ∈ multicurveStrands _ p) ∧
    (b.1.1 = c → a.1.1 = c)
  mem_of_over _ _ h := h.1
  over_total p a ha b hb := by
    by_cases h : a.1.1 = c
    · exact Or.inl ⟨⟨p, ha, hb⟩, fun _ => h⟩
    · exact Or.inr ⟨⟨p, hb, ha⟩, fun e => absurd e h⟩
  over_trans a b c := by
    rintro ⟨⟨p, ha, hb⟩, h₁⟩ ⟨⟨q, hb', hc⟩, h₂⟩
    exact ⟨⟨p, ha, (hb.2.symm.trans hb'.2 : p = q) ▸ hc⟩, h₁ ∘ h₂⟩
  over_antisymm p _ a ha b hb h h' := by
    refine CrossArcs.injOn_strands_pair hc hd hcd hic hid p ha hb ?_
    rcases CrossArcs.eq_or_eq_of_pair a.1 with e | e <;>
      rcases CrossArcs.eq_or_eq_of_pair b.1 with e' | e'
    · exact e.trans e'.symm
    · exact e.trans (h'.2 e).symm
    · exact (h.2 e').trans e'.symm
    · exact e.trans e'.symm

end Pair

/-! ### The diameters -/

/-- The diameter on the real (`true`) or on the imaginary axis, as a path. -/
def diameterPath (b : Bool) (t : ℝ) : ℂ :=
  ((2 * t - 1 : ℝ) : ℂ) * if b then 1 else Complex.I

theorem norm_diameterPath (b : Bool) (t : ℝ) : ‖diameterPath b t‖ = |2 * t - 1| := by
  cases b <;> simp [diameterPath, -Complex.ofReal_sub, -Complex.ofReal_mul, -Complex.ofReal_ofNat]

theorem contDiff_diameterPath (b : Bool) : ContDiff ℝ ∞ (diameterPath b) :=
  (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    contDiff_const

theorem deriv_diameterPath (b : Bool) (t : ℝ) :
    deriv (diameterPath b) t = 2 * if b then 1 else Complex.I :=
  CrossArcs.deriv_segment _ t

theorem norm_diameterPath_le (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖diameterPath b t‖ ≤ 1 := by
  rw [norm_diameterPath]
  exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The diameter on the real (`true`) or on the imaginary axis. -/
def diameter (b : Bool) : MarkedCurve (𝓡∂ 2) (ClosedBall 2) marked :=
  arc (diameterPath b) (contDiff_diameterPath b)
    (fun t _ => by rw [deriv_diameterPath]; cases b <;> simp)
    (fun _ ht => norm_diameterPath_le b ht) (by cases b <;> norm_num [diameterPath])
    (by cases b <;> norm_num [diameterPath])
    fun t ht => by
      rw [norm_diameterPath]
      exact abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem coord_diameter (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    coord ((diameter b).toFun t) = diameterPath b t :=
  coord_arc ht

theorem injOn_diameter (b : Bool) : InjOn (diameter b).toFun (Icc 0 1) := by
  intro t ht u hu h
  have h' := congrArg coord h
  rw [coord_diameter b ht, coord_diameter b hu] at h'
  have := Complex.ofReal_inj.1 (mul_right_cancel₀ (by cases b <;> simp) h')
  linarith

/-- The two diameters meet at the centre only. -/
theorem eq_half_of_diameter_eq {b : Bool} {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (h : (diameter b).toFun t = (diameter !b).toFun u) :
    t = 1 / 2 ∧ u = 1 / 2 := by
  have h' := congrArg coord h
  rw [coord_diameter b ht, coord_diameter _ hu] at h'
  cases b <;> simp [diameterPath, Complex.ext_iff] at h' <;> constructor <;> linarith [h'.1, h'.2]

theorem diameter_ne (b : Bool) : diameter b ≠ diameter !b := fun h => by
  have := (eq_half_of_diameter_eq (b := b) (left_mem_Icc.2 zero_le_one)
    (left_mem_Icc.2 zero_le_one) (by rw [h])).1
  norm_num at this

theorem transverse_diameters (b : Bool) :
    IsTransverseMulticurve
      ({diameter b, diameter !b} : Multiset (MarkedCurve (𝓡∂ 2) (ClosedBall 2) marked)) := by
  refine CrossArcs.isTransverseMulticurve_pair rfl rfl (diameter_ne b) (injOn_diameter b)
    (injOn_diameter _) fun t ht u hu h => ?_
  obtain ⟨rfl, rfl⟩ := eq_half_of_diameter_eq ht hu h
  refine ⟨fun hm => ?_, fun hs => ?_⟩
  · have hm' : diameterPath b (1 / 2) ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ) :=
      coord_diameter b ht ▸ hm
    rw [show diameterPath b (1 / 2) = 0 by cases b <;> norm_num [diameterPath]] at hm'
    simp [eq_comm] at hm'
  · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hs ▸ Submodule.mem_span_singleton_self _)
    have h1 := dcoord_outward rfl (contDiff_diameterPath b) (fun _ => coord_diameter b) ht
    have h2 := dcoord_outward rfl (contDiff_diameterPath !b) (fun _ => coord_diameter !b) ht
    rw [← hr, map_smul, h, h2, deriv_diameterPath, deriv_diameterPath, if_neg (by norm_num),
      one_smul, one_smul] at h1
    cases b <;> simp [Complex.ext_iff] at h1

/-- The link on the two diameters, of which the one on the axis `b` is above. -/
def crossing (b : Bool) : MulticurveLink (𝓡∂ 2) marked :=
  pairLink rfl rfl (diameter_ne b) (injOn_diameter b) (injOn_diameter !b) (transverse_diameters b)

/-! ### The arcs of the smoothings -/

open CrossingModel

/-- The path of an arc of a resolution, shrunk to the unit disc. -/
def smoothPath (isA : Bool) (τ t : ℝ) : ℂ := resPath isA τ (param t) / 3

theorem contDiff_smoothPath (isA : Bool) (τ : ℝ) : ContDiff ℝ ∞ (smoothPath isA τ) :=
  ((contDiff_resPath isA τ).comp contDiff_param).div_const 3

theorem deriv_smoothPath_ne_zero (isA : Bool) (τ t : ℝ) : deriv (smoothPath isA τ) t ≠ 0 := by
  unfold smoothPath
  rw [deriv_div_const, deriv_comp_param (contDiff_resPath isA τ)]
  exact div_ne_zero (smul_ne_zero (by norm_num) (deriv_resPath_ne_zero isA τ _)) (by norm_num)

theorem norm_smoothPath (isA : Bool) (τ t : ℝ) :
    ‖smoothPath isA τ t‖ = ‖resPath isA τ (param t)‖ / 3 := by
  simp [smoothPath]

theorem norm_smoothPath_lt (isA : Bool) {τ t : ℝ} (hτ : τ = 1 ∨ τ = -1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖smoothPath isA τ t‖ < 1 := by
  rw [norm_smoothPath, div_lt_one (by norm_num), norm_resPath_lt_iff isA hτ]
  exact abs_lt.2 ⟨by unfold param; linarith [ht.1], by unfold param; linarith [ht.2]⟩

theorem smoothPath_ends (isA : Bool) {τ t : ℝ} (hτ : τ = 1 ∨ τ = -1) (ht : t = 0 ∨ t = 1) :
    smoothPath isA τ t ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ) := by
  have h : resPath isA τ (param t) ∈ CrossingModel.marked :=
    resPath_ends isA hτ (by rcases ht with rfl | rfl <;> norm_num [param])
  simp only [CrossingModel.marked, mem_insert_iff, mem_singleton_iff] at h ⊢
  rw [smoothPath]
  rcases h with h | h | h | h <;> rw [h]
  · exact Or.inl (by norm_num)
  · exact Or.inr (Or.inr (Or.inl (by norm_num)))
  · exact Or.inr (Or.inl (by ring))
  · exact Or.inr (Or.inr (Or.inr (by ring)))

/-- An arc of a resolution, in the disc. -/
def smoothArc (isA : Bool) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) :
    MarkedCurve (𝓡∂ 2) (ClosedBall 2) marked :=
  arc (smoothPath isA τ) (contDiff_smoothPath isA τ)
    (fun t _ => deriv_smoothPath_ne_zero isA τ t)
    (fun t ht => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with h | h | h
      · exact (norm_of_mem (smoothPath_ends isA hτ (Or.inl h))).le
      · exact (norm_of_mem (smoothPath_ends isA hτ (Or.inr h))).le
      · exact (norm_smoothPath_lt isA hτ h).le)
    (smoothPath_ends isA hτ (Or.inl rfl)) (smoothPath_ends isA hτ (Or.inr rfl))
    fun t ht => norm_smoothPath_lt isA hτ ht

section Meet

attribute [local instance] Complex.finrank_real_complex_fact

variable {isA : Bool} {τ τ' : ℝ} {hτ : τ = 1 ∨ τ = -1} {hτ' : τ' = 1 ∨ τ' = -1} {t u : ℝ}

/-- Points of arcs which are equal in the disc are equal in the plane. -/
theorem resArc_eq_of_smoothArc_eq (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (h : (smoothArc isA τ hτ).toFun t = (smoothArc isA τ' hτ').toFun u) :
    (resArc isA τ hτ).toFun t = (resArc isA τ' hτ').toFun u := by
  have h' : smoothPath isA τ t = smoothPath isA τ' u :=
    (coord_arc ht).symm.trans ((congrArg coord h).trans (coord_arc hu))
  rw [resArc_apply ht, resArc_apply hu]
  exact (div_left_inj' (by norm_num)).1 h'

/-- An arc of a resolution does not meet itself. -/
theorem injOn_smoothArc : InjOn (smoothArc isA τ hτ).toFun (Icc 0 1) := fun _ ht _ hu h =>
  injOn_resArc ht hu (resArc_eq_of_smoothArc_eq ht hu h)

/-- The two arcs of a resolution do not meet. -/
theorem smoothArc_disjoint (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    (smoothArc isA 1 (Or.inl rfl)).toFun t ≠ (smoothArc isA (-1) (Or.inr rfl)).toFun u := fun h =>
  resArc_disjoint ht hu (resArc_eq_of_smoothArc_eq ht hu h)

end Meet

end Published2.MarkedDisc
