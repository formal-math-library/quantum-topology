/-
Motions of framed curves in a box as isotopies.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Raw
import Canon.Lemmas.HigherFusion.Ribbon.EndedMotion

/-!
# Motions of framed curves in a box as isotopies

## Main statements

* `FurtherTheorems.FramedCurves.isIsotopic_of_isEnded`: framed tangles with the same class that are
  vertical over the same points near the faces are isotopic.
-/

open Set Filter Topology HigherBord Module
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

open HigherFusion.Ribbon (IsRawFamily PointConfig IsFibreField SlicesMatch IsEnded IsStill)

/-- A change of the heights that squeezes the line into an interval. -/
theorem exists_heights : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
    (∀ t, θ t ∈ Ioo (-1 : ℝ) 2) ∧ (∀ t ≤ 0, θ t < 0) ∧ ∀ t ≥ 1, 1 < θ t := by
  have hπ := Real.pi_pos
  let θ : ℝ → ℝ := fun t => 1 / 2 + 29 / 10 / Real.pi * Real.arctan (2 * t - 1)
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.add (contDiff_const.mul
    (Real.contDiff_arctan.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hd : ∀ t, 0 < deriv θ t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
    have h2 : HasDerivAt θ _ t := ((h1.arctan).const_mul (29 / 10 / Real.pi)).const_add (1 / 2)
    rw [h2.deriv]
    positivity
  have hm := strictMono_of_deriv_pos hd
  have e1 : θ 1 = 49 / 40 := by
    simp only [θ]
    rw [show (2 * 1 - 1 : ℝ) = 1 by norm_num, Real.arctan_one]
    field_simp
    norm_num
  have e0 : θ 0 = -9 / 40 := by
    simp only [θ]
    rw [show (2 * 0 - 1 : ℝ) = -1 by norm_num, Real.arctan_neg, Real.arctan_one]
    field_simp
    norm_num
  refine ⟨θ, hθ, hd, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h1 := Real.neg_pi_div_two_lt_arctan (2 * t - 1)
    have h2 := Real.arctan_lt_pi_div_two (2 * t - 1)
    have h3 : 0 < 29 / 10 / Real.pi := by positivity
    have h4 : 29 / 10 / Real.pi * (Real.pi / 2) = 29 / 20 := by
      field_simp
      norm_num
    have h5 := mul_lt_mul_of_pos_left h1 h3
    have h6 := mul_lt_mul_of_pos_left h2 h3
    rw [h4] at h6
    rw [mul_neg, h4] at h5
    constructor <;> simp only [θ] <;> linarith
  · have := hm.monotone ht
    rw [e0] at this
    linarith
  · have := hm.monotone ht
    rw [e1] at this
    linarith

variable {G G' : Set (Space × ℝ)} {v o v' o' : Space × ℝ → Space} {m n : ℕ} {θ : ℝ → ℝ}
    {a b : List Bool}

/-- A family in the box after a change of the heights. -/
def longSet (θ : ℝ → ℝ) (G : Set (Space × ℝ)) : Set (EuclideanSpace ℝ (Fin (1 + 2)) × ℝ) :=
  {y | (fromCube (raise (fun q => θ q.1) y), y.2) ∈ G}

/-- The bases of a family in the box after a change of the heights. -/
def longFrame (θ : ℝ → ℝ) (v o : Space × ℝ → Space) (y : EuclideanSpace ℝ (Fin (1 + 2)) × ℝ) :
    Fin (1 + 1) → EuclideanSpace ℝ (Fin (1 + 2)) :=
  raiseFrame (fun q => θ q.1) y (rawFrame v o (raise (fun q => θ q.1) y, y.2))

theorem normals_smul_add {v o : Space} {c : ℝ} (hc : 0 < c) (hv : v ≠ 0) (s : ℝ) :
    normals (c • v) (o + s • v) = normals v o := by
  have h : ⟪v, v⟫ ≠ 0 := inner_self_ne_zero.2 hv
  have h1 : perp (c • v) (o + s • v) = perp v o := by
    simp only [perp, real_inner_smul_left, real_inner_smul_right, inner_add_right, smul_smul]
    rw [show (c * ⟪v, o⟫ + s * (c * ⟪v, v⟫)) / (c * (c * ⟪v, v⟫)) * c = ⟪v, o⟫ / ⟪v, v⟫ + s by
      field_simp,
      add_smul]
    abel
  have h2 : (-‖c • v‖⁻¹) • cross (c • v) (perp v o) = (-‖v‖⁻¹) • cross v (perp v o) := by
    rw [cross_smul_left, smul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv]
    congr 1
    field_simp
  rw [normals, h1, h2, normals]

theorem fderiv_heights (hθ : ContDiff ℝ ∞ θ) (q : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => θ q.1) q (1, 0) = deriv θ q.1 := by
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => θ q.1) _ q :=
    ((hθ.differentiable (by simp) q.1).hasDerivAt.hasFDerivAt).comp q hasFDerivAt_fst
  rw [h2.fderiv]
  simp

theorem curves_eq_of_slicesMatch (hθ : ContDiff ℝ ∞ θ) (hG : IsFibreField G v)
    (hT : IsFamily a b (longSet θ G) (longFrame θ v o))
    (hT' : IsFamily a b (longSet θ G') (longFrame θ v' o')) {u u' : ℝ}
    (h : SlicesMatch G v o u G' v' o' u') : hT.curves u = hT'.curves u' := by
  have hr : ∀ x : EuclideanSpace ℝ (Fin (1 + 2)), raise (fun q => θ q.1) (x, u) =
      raise (fun q => θ q.1) (x, u') := fun _ => rfl
  have hm : ∀ x, (x, u) ∈ longSet θ G ↔ (x, u') ∈ longSet θ G' := fun x => h.mem_iff _
  refine (hT.has_curves u).eq ⟨fun x => (hm x).trans ((hT'.has_curves u').1 x), fun x hx => ?_⟩
  rw [← (hT'.has_curves u').2 x hx]
  have hx' : (fromCube (raise (fun q => θ q.1) (x, u)), u) ∈ G :=
    (hm x).2 (((hT'.has_curves u').1 x).2 hx)
  obtain ⟨c, hc, hv⟩ := h.tangent _ hx'
  obtain ⟨s, hs⟩ := h.framing _ hx'
  have e : rawFrame v o (raise (fun q => θ q.1) (x, u), u) = rawFrame v' o'
    (raise (fun q => θ q.1) (x, u'), u') := by
    funext j
    change cubeVec (normals (v (fromCube (raise (fun q => θ q.1) (x, u)), u))
      (o (fromCube (raise (fun q => θ q.1) (x, u)), u)) j) =
      cubeVec (normals (v' (fromCube (raise (fun q => θ q.1) (x, u)), u'))
        (o' (fromCube (raise (fun q => θ q.1) (x, u)), u')) j)
    rw [hv, hs, normals_smul_add hc (hG.2 _ hx').1]
  change raiseFrame _ (x, u) (rawFrame v o (raise (fun q => θ q.1) (x, u), u)) = _
  rw [e]
  exact raiseFrame_congr (by rw [fderiv_heights hθ, fderiv_heights hθ])

theorem linearIndependent_raiseFrame {k : ℕ} {ψ : ℝ × ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ}
    {g : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))} (hg : LinearIndependent ℝ g)
    (hd : fderiv ℝ ψ (y.1 height, y.2) (1, 0) ≠ 0) : LinearIndependent ℝ (raiseFrame ψ y g) := by
  set c := fderiv ℝ ψ (y.1 height, y.2) (1, 0) with hc
  let L : EuclideanSpace ℝ (Fin (k + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
    LinearMap.id + ((c - 1) • (EuclideanSpace.proj (𝕜 := ℝ) height).toLinearMap).smulRight (up k)
  have hL : ∀ x, L x = x + ((c - 1) * x height) • up k := fun x => by simp [L]
  have h1 : raiseFrame ψ y g = L ∘ g := funext fun j => (hL _).symm
  rw [h1]
  refine hg.map' L (LinearMap.ker_eq_bot'.2 fun x hx => ?_)
  rw [hL] at hx
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x height) hx
  simp only [up, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one,
    PiLp.zero_apply] at h2
  have h3 : x height = 0 := (mul_eq_zero.1 (show c * x height = 0 by linarith)).resolve_left hd
  simpa [h3] using hx

theorem raiseFrame_lerp {k : ℕ} {ψ : ℝ × ℝ → ℝ} {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ}
    (g g' : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) (s : ℝ) (j : Fin (k + 1)) :
    (1 - s) • raiseFrame ψ y g j + s • raiseFrame ψ y g' j =
      raiseFrame ψ y (fun j => (1 - s) • g j + s • g' j) j := by
  simp only [raiseFrame, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  module

theorem cubeVec_add_smul (α β : ℝ) (a b : Space) :
    cubeVec (α • a + β • b) = α • cubeVec a + β • cubeVec b := by
  ext i
  fin_cases i <;> simp [cubeVec]
  ring

theorem linearIndependent_pair {E : Type*} [AddCommGroup E] [Module ℝ E] {g : Fin 2 → E}
    (hg : LinearIndependent ℝ g) {γ δ : ℝ} (hγ : γ ≠ 0) :
    LinearIndependent ℝ ![g 0, γ • g 1 + δ • g 0] := by
  have h := LinearIndependent.pair_iff.1 (by simpa [List.ofFn] using (show g = ![g 0, g 1] by
    funext i; fin_cases i <;> rfl) ▸ hg : LinearIndependent ℝ ![g 0, g 1])
  rw [LinearIndependent.pair_iff]
  intro s t hst
  obtain ⟨h1, h2⟩ := h (s + t * δ) (t * γ) (by rw [← hst]; module)
  obtain rfl := (mul_eq_zero.1 h2).resolve_right hγ
  exact ⟨by simpa using h1, rfl⟩

/-- **A framed tangle and its picture in the box.** -/
theorem isIsotopic_raw (hθ : ContDiff ℝ ∞ θ) (hd : ∀ t, 0 < deriv θ t)
    (hr : ∀ t, θ t ∈ Ioo (-1 : ℝ) 2)
    (h0 : ∀ t ≤ 0, θ t < 0) (h1 : ∀ t ≥ 1, 1 < θ t) {M : FramedCurves 1 a b}
    (hT : IsFamily a b (longSet θ G) (longFrame θ v o)) {u : ℝ}
    (h : SlicesMatch (boxPart M.still) (boxTangent fun y => M.frameAt y.1)
      (boxFraming fun y => M.frameAt y.1) 0 G v o u) : M.IsIsotopic (hT.curves u) := by
  set ψ : ℝ × ℝ → ℝ := fun q => θ q.1
  have hψ : ContDiff ℝ ∞ ψ := hθ.comp contDiff_fst
  have hψd : ∀ q : ℝ × ℝ, fderiv ℝ ψ q (1, 0) = deriv θ q.1 := fderiv_heights hθ
  have hK := M.isFamily_still.raise' hψ (fun t ht _ => (h0 t ht).le) (fun t ht _ => (h1 t ht).le)
    fun y _ h => by
      rw [hψd] at h
      exact absurd h (hd _).ne'
  refine (isIsotopic_raise (θ := ψ) hψ (fun t ht => (h0 t ht).le) (fun t ht => (h1 t ht).le)
    (fun t _ => by rw [hψd]; exact hd _) hK (u := 0) fun x => ⟨Iff.rfl, fun _ => rfl⟩).trans ?_
  have hm : ∀ x, (x, u) ∈ longSet θ G ↔ x ∈ (hK.curves 0).carrier := fun x => by
    refine (h.mem_iff _).symm.trans (Iff.trans ?_ ((hK.has_curves 0).1 x))
    change toCube (fromCube (raise ψ (x, u))) ∈ M.carrier ∧ _ ↔ raise ψ (x, 0) ∈ M.carrier
    rw [toCube_fromCube]
    refine and_iff_left ?_
    change raise ψ (x, u) height ∈ Ioo (-1 : ℝ) 2
    rw [raise_height]
    exact hr _
  refine isIsotopic_of_frames hT hm fun x hx s hs => ?_
  have hx' := (hm x).2 hx
  have hxM : raise ψ (x, 0) ∈ M.carrier := ((hK.has_curves 0).1 x).2 hx
  have hxb := (h.mem_iff (fromCube (raise ψ (x, u)))).2 hx'
  obtain ⟨c, hc, hv⟩ := h.tangent _ hxb
  obtain ⟨t, ht⟩ := h.framing _ hxb
  set g := M.frameAt (raise ψ (x, 0))
  have hg : LinearIndependent ℝ g :=
    (M.isFamily_still.framed (raise ψ (x, 0), 0) hxM).linearIndependent
  have hb : ∀ j, boxFrame (fun y => M.frameAt y.1) (fromCube (raise ψ (x, u)), 0) j = boxVec
    (g j) := fun j => by
    change boxVec (M.frameAt (toCube (fromCube (raise ψ (x, u)))) j) = _
    rw [toCube_fromCube]
    rfl
  have hgb : LinearIndependent ℝ ![boxVec (g 0), boxVec (g 1)] := by
    rw [← hb, ← hb]
    exact linearIndependent_boxFrame M.isFamily_still hxb
  have e1 : (hK.curves 0).frameAt x = raiseFrame ψ (x, 0) g := by
    rw [frameAt_eq _ hx, ← (hK.has_curves 0).2 x hx]
  have e2 : longFrame θ v o (x, u) = raiseFrame ψ (x, 0) (rawFrame v o (raise ψ (x, u), u)) :=
    raiseFrame_congr (by rw [hψd, hψd])
  obtain ⟨α, β, hα, hn⟩ := normals_of_basis hgb (t := t / c) hc
  have e3 : ∀ j, rawFrame v o (raise ψ (x, u), u) j = ![g 0, α • g 1 + β • g 0] j := fun j => by
    change cubeVec
      (normals (v (fromCube (raise ψ (x, u)), u)) (o (fromCube (raise ψ (x, u)), u)) j) = _
    rw [hv, ht, boxTangent, boxFraming, hb, hb]
    have e4 : t • (-2 : ℝ) • cross (boxVec (g 0)) (boxVec (g 1)) =
        (t / c) • c • (-2 : ℝ) • cross (boxVec (g 0)) (boxVec (g 1)) := by
      rw [smul_smul (t / c), div_mul_cancel₀ _ hc.ne']
    rw [e4, hn]
    fin_cases j
    · exact cubeVec_boxVec _
    · refine (cubeVec_add_smul _ _ _ _).trans ?_
      rw [cubeVec_boxVec, cubeVec_boxVec]
      rfl
  simp only [e1, e2, raiseFrame_lerp]
  refine linearIndependent_raiseFrame ?_ (by rw [hψd]; exact (hd _).ne')
  have hγ : 1 - s + s * α ≠ 0 := by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · have := mul_pos h hα
      have := hs.2
      linarith
  convert linearIndependent_pair hg hγ (δ := s * β) using 1
  funext j
  rw [e3]
  fin_cases j
  · change (1 - s) • g 0 + s • g 0 = g 0
    module
  · change (1 - s) • g 1 + s • (α • g 1 + β • g 0) = (1 - s + s * α) • g 1 + (s * β) • g 0
    module

/-- **Equal classes**, for framed tangles that are vertical lines over the same points next to the
faces. -/
theorem isIsotopic_of_isEnded {M N : FramedCurves 1 a b} {P₀ : PointConfig m} {P₁ : PointConfig n}
    (h₀ : P₀.IsLine) (h₁ : P₁.IsLine) (e₀ : h₀.straightening.word = a)
    (e₁ : h₁.straightening.word = b)
    (hM : IsEnded (boxPart M.still) (boxTangent fun y => M.frameAt y.1) (boxFraming fun y =>
      M.frameAt y.1) P₀ P₁)
    (hN : IsEnded (boxPart N.still) (boxTangent fun y => N.frameAt y.1) (boxFraming fun y =>
      N.frameAt y.1) P₀ P₁)
    {g : TangleB.FramedHom a b} (hMg : M.HasClass g) (hNg : N.HasClass g) : M.IsIsotopic N := by
  subst e₀ e₁
  have hstill : ∀ M : FramedCurves 1 h₀.straightening.word h₁.straightening.word,
      IsStill (boxPart M.still) (boxTangent fun y => M.frameAt y.1) (boxFraming fun y =>
        M.frameAt y.1) :=
    fun M => ⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hclass : ∀ {M : FramedCurves 1 h₀.straightening.word h₁.straightening.word},
      IsEnded (boxPart M.still) (boxTangent fun y => M.frameAt y.1) (boxFraming fun y =>
        M.frameAt y.1) P₀ P₁ →
      M.HasClass g → HigherFusion.Ribbon.IsEndsClass (boxPart M.still) (boxTangent fun y =>
        M.frameAt y.1)
        (boxFraming fun y => M.frameAt y.1) h₀.straightening h₁.straightening 0 g :=
        fun {M} hM hg => by
    obtain ⟨f, hf⟩ := hM.exists_isEndsClass h₀.straightening h₁.straightening (u := 0) (by simp)
    obtain rfl : f = g := HasClass.unique (hf.of_line h₀ h₁) hg
    exact hf
  obtain ⟨μ, μ', hA, hB, hC⟩ :=
    HigherFusion.Ribbon.exists_fixedEndsMotion h₀ h₁ (hstill M) (hstill N)
    (hclass hM hMg) (hclass hN hNg)
  obtain ⟨θ, hθ, hd, hr, h0, h1⟩ := exists_heights
  have key : ∀ {G : Set (Space × ℝ)} {s o : Space × ℝ → Space}, IsRawFamily G s o →
      P₀.IsAlong (Ioo (-1) 0) G s o → P₁.IsAlong (Ioo 1 2) G s o →
      IsFamily h₀.straightening.word h₁.straightening.word (longSet θ G) (longFrame θ s o) :=
    fun hG hP₀ hP₁ => isFamily_raw hG h₀ h₁ hP₀ hP₁ hθ hr (fun t ht => ⟨(hr t).1, h0 t ht⟩)
      (fun t ht => ⟨h1 t ht, (hr t).2⟩) hd
  obtain ⟨G₁, s₁, o₁, hG₁, a₁, b₁, c₁, d₁⟩ := hA
  obtain ⟨G₂, s₂, o₂, hG₂, a₂, b₂, c₂, d₂⟩ := hB
  obtain ⟨G₃, s₃, o₃, hG₃, a₃, b₃, c₃, d₃⟩ := hC
  have T₁ := key hG₁ a₁ b₁
  have T₂ := key hG₂ a₂ b₂
  have T₃ := key hG₃ a₃ b₃
  have i₁ := isIsotopic_raw hθ hd hr h0 h1 T₁ c₁.symm
  have i₂ := isIsotopic_raw hθ hd hr h0 h1 T₃ c₃.symm
  have j₁ := T₁.isIsotopic (T₁.has_curves 0) (T₁.has_curves 1)
  have j₂ := T₂.isIsotopic (T₂.has_curves 0) (T₂.has_curves 1)
  have j₃ := T₃.isIsotopic (T₃.has_curves 0) (T₃.has_curves 1)
  rw [curves_eq_of_slicesMatch hθ hG₁.tangent T₁ T₂ (d₁.trans c₂.symm)] at j₁
  rw [curves_eq_of_slicesMatch hθ hG₂.tangent T₂ T₃ (d₂.trans d₃.symm)] at j₂
  exact i₁.trans (j₁.trans (j₂.trans (j₃.symm.trans i₂.symm)))

end FurtherTheorems.FramedCurves
