/-
The discs between the two short chords of a point near a straight piece of a knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.FlatUnique
import Canon.Lemmas.FurtherProofs.KnotContact.Point.HalfTurnDisc
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedEdges
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ProductLimits

/-!
# The half turns are the only discs

Let a disc for the standard structure have two positive ends, at the chords from a point to a
straight piece of a knot and back, and stay where the knot is straight.  Then it is a half turn: the
parts of its points and of its covectors in a direction across the chord are conjugate functions,
for the length of the covectors as weight, and one of them vanishes on each edge.

## Main definitions

* `KnotContact.IsStraightIn K U q τ`: in the set `U` the knot is part of a line.

## Main results

* `KnotContact.LinkDisc.exists_isSame_of_isStraightIn`
-/

open Bornology Filter Set Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

open Compactness (halfLog_eq_log stripEnd)
open StructureModels (standard standard_apply)

variable {K : SpaceKnot} {p : Space}

/-- In the set `U` the knot is part of the line through `q` in the direction `τ`. -/
def IsStraightIn (K : SpaceKnot) (U : Set Space) (q τ : Space) : Prop :=
  ∀ s, K 0 s ∈ U → ∃ r m : ℝ, K 0 s = q + r • τ ∧ deriv (K 0) s = m • τ

/-- A chord to a straight piece of the knot is normal to it. -/
theorem IsStraightIn.inner_eq_zero {U : Set Space} {τ : Space} {c : LinkChord K p}
    (h : IsStraightIn K U c.finish.1 τ) (hc : c.IsToKnot) (hq : c.finish.1 ∈ U) :
    τ ≠ 0 ∧ ⟪c.start.2, τ⟫ = 0 := by
  obtain ⟨s, hs, -, hs'⟩ := hc.2
  obtain ⟨-, m, -, h1⟩ := h s (hs ▸ hq)
  have h2 := K.deriv_ne_zero 0 s
  rw [h1, smul_ne_zero_iff] at h2
  rw [h1, real_inner_smul_right] at hs'
  exact ⟨h2.2, (mul_eq_zero.1 hs').resolve_left h2.1⟩

/-- The Cauchy-Riemann equations for the two parts of a function. -/
theorem differentiableAt_of_hasFDerivAt {φ f : ℂ → ℝ} {φ' f' : ℂ →L[ℝ] ℝ} {z : ℂ}
    (hφ : HasFDerivAt φ φ' z) (hf : HasFDerivAt f f' z) (h1 : φ' 1 = f' Complex.I)
    (h2 : φ' Complex.I = -f' 1) : DifferentiableAt ℂ (fun z => (φ z + f z * Complex.I : ℂ)) z := by
  have h3 := (Complex.ofRealCLM.hasFDerivAt.comp z hφ).add
    ((Complex.ofRealCLM.hasFDerivAt.comp z hf).mul_const Complex.I)
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h3.differentiableAt, ?_⟩
  refine (congrArg (· Complex.I) h3.fderiv).trans
    (.trans ?_ (congrArg (Complex.I • · 1) h3.fderiv).symm)
  apply Complex.ext <;> simp [h1, h2]

namespace LinkDisc

/-- The derivatives of a disc for the standard structure. -/
theorem fderiv_of_standard (D : LinkDisc K p standard) {z : ℂ} (hz : 0 < z.im) :
    (fderiv ℝ D.toFun z 1).2 = ‖(D.toFun z).2‖ • (fderiv ℝ D.toFun z Complex.I).1 ∧
      (fderiv ℝ D.toFun z Complex.I).2 = -(‖(D.toFun z).2‖ • (fderiv ℝ D.toFun z 1).1) := by
  have hm := mem_puncturedHalf_of_pos D.puncture hz
  have h := D.holomorphic z hm
  rw [Compactness.fderivWithin_upperHalf hz, standard_apply, Prod.ext_iff] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h2), ?_⟩
  rw [eq_neg_of_add_eq_zero_left h1, smul_neg, neg_neg,
    smul_inv_smul₀ (norm_ne_zero_iff.2 (D.fibre_ne_zero z hm))]

/-- For the standard structure the components of the covectors of a disc are conjugate to those of
its points. -/
theorem isConjugate (D : LinkDisc K p standard) (q v : Space) :
    IsConjugate D.puncture (fun z => ‖(D.toFun z).2‖) (fun z => ⟪(D.toFun z).1 - q, v⟫)
      fun z => ⟪(D.toFun z).2, v⟫ := by
  have key (z : ℂ) (hz : 0 < z.im) (a : ℂ) :
      fderiv ℝ (fun z => ⟪(D.toFun z).1 - q, v⟫) z a = ⟪(fderiv ℝ D.toFun z a).1, v⟫ ∧
        fderiv ℝ (fun z => ⟪(D.toFun z).2, v⟫) z a = ⟪(fderiv ℝ D.toFun z a).2, v⟫ := by
    have h : HasFDerivAt D.toFun (fderiv ℝ D.toFun z) z :=
      ((D.contDiffOn.contDiffAt (mem_of_superset ((isOpen_lt continuous_const
        Complex.continuous_im).mem_nhds hz) fun w => mem_puncturedHalf_of_pos
          D.puncture)).differentiableAt (by simp)).hasFDerivAt
    rw [((h.fst.sub_const q).inner ℝ (hasFDerivAt_const v z)).fderiv,
      (h.snd.inner ℝ (hasFDerivAt_const v z)).fderiv]
    simp
  refine ⟨D.contDiffOn.snd.norm ℝ D.fibre_ne_zero,
    fun z hz => norm_pos_iff.2 (D.fibre_ne_zero z hz),
    (D.contDiffOn.fst.sub contDiffOn_const).inner ℝ contDiffOn_const,
    D.contDiffOn.snd.inner ℝ contDiffOn_const, fun z hz => ?_, fun z hz => ?_⟩
  · rw [(key z hz _).1, (key z hz _).2, (D.fderiv_of_standard hz).1, real_inner_smul_left]
  · rw [(key z hz _).1, (key z hz _).2, (D.fderiv_of_standard hz).2, inner_neg_left,
      real_inner_smul_left]

/-- At an end the part of a disc across the chord tends to that of the chord. -/
theorem _root_.KnotContact.IsAsymptoticToCylinder.tendsto_inner {u : ℂ → Phase} {a σ : ℝ}
    {c : LinkChord K p} {b : Bool} (h : IsAsymptoticToCylinder u a σ (c.cylinder b)) {q v : Space}
    (hv : ⟪c.start.2, v⟫ = 0) (hq : ⟪c.start.1 - q, v⟫ = 0) :
    Tendsto (fun w => ⟪(u (a + Complex.exp w)).1 - q, v⟫) (stripEnd σ) (𝓝 0) := by
  obtain ⟨s, -, h⟩ := h
  have h1 := h.tendsto.1.fst_nhds.inner (𝕜 := ℝ) (tendsto_const_nhds (x := v))
  rw [Prod.fst_zero, inner_zero_left] at h1
  refine h1.congr fun w => ?_
  rw [inner_sub_left] at hq
  simp only [LinkChord.cylinder, flowCylinder, inner_sub_left, inner_add_left, real_inner_smul_left,
    hv]
  linarith

section

variable {c c' : LinkChord K p}

/-- The chord back from the foot of a point. -/
theorem _root_.KnotContact.LinkChord.eq_neg (hc : c.IsToKnot) (hc' : c'.IsFromKnot)
    (h : c'.start.1 = c.finish.1) : c'.start.2 = -c.start.2 ∧ c'.length = c.length := by
  have h1 : c'.length • c'.start.2 = c.length • -c.start.2 := by
    have h2 : c'.start.1 + c'.length • c'.start.2 = p := hc'.2.1
    have h3 : c.finish.1 = p + c.length • c.start.2 := congrArg (· + _) hc.1.1
    rw [h, h3, add_assoc, add_eq_left] at h2
    rw [smul_neg, eq_neg_of_add_eq_zero_right h2]
  have h2 : c'.length = c.length := by
    simpa [norm_smul, c.norm_start, c'.norm_start, abs_of_pos, c.length_pos, c'.length_pos] using
      congrArg norm h1
  rw [h2] at h1
  exact ⟨smul_right_injective _ c.length_pos.ne' h1, h2⟩

variable {D : LinkDisc K p standard} {U : Set Space} {τ : Space} (hp : ∀ s, K 0 s ≠ p)
  (hc : c.IsToKnot) (hc' : c'.IsFromKnot) (h : c'.start.1 = c.finish.1) (hD : D.HasTwoTops c c')
  (hU : ∀ z ∈ puncturedHalf D.puncture, (D.toFun z).1 ∈ U) (hq : c.finish.1 ∈ U)
  (hK : IsStraightIn K U c.finish.1 τ)

include hp hc hc' h hD hU hq hK

omit h hq in
/-- The edges of the disc. -/
theorem edge_of_isStraightIn (i : Fin D.arity) (t : ℝ) : (D.puncture i < t → (D.toFun t).1 = p) ∧
    (t < D.puncture i → (∃ r : ℝ, (D.toFun t).1 = p + c.length • c.start.2 + r • τ) ∧
      ⟪(D.toFun t).2, τ⟫ = 0) := by
  obtain ⟨h1, h2⟩ := hD.boundary_mem hp hc' i t
  refine ⟨fun ht => (h1 ht).1, fun ht => ?_⟩
  obtain ⟨-, s, hs, hs'⟩ := h2 ht
  have hm : (t : ℂ) ∈ puncturedHalf D.puncture := ⟨by simp, fun j hj => ht.ne
    ((Complex.ofReal_injective hj).trans (congrArg _ (Fin.ext (by have := hD.2.1; omega))))⟩
  obtain ⟨r, m, h3, h4⟩ := hK s (hs ▸ hU _ hm)
  rw [h4, real_inner_smul_right] at hs'
  refine ⟨⟨r, ?_⟩, (mul_eq_zero.1 hs').resolve_left fun h0 =>
    K.deriv_ne_zero 0 s (by simp [h4, h0])⟩
  rw [← hs, h3, LinkChord.finish, reebFlow, hc.1.1]

/-- The disc lies over the line through the chord. -/
theorem inner_fst_eq_zero {v : Space} (hv : ⟪c.start.2, v⟫ = 0) {z : ℂ}
    (hz : z ∈ puncturedHalf D.puncture) : ⟪(D.toFun z).1 - p, v⟫ = 0 := by
  have hedge := edge_of_isStraightIn hp hc hc' hD hU hK
  obtain ⟨hd, hl⟩ := LinkChord.eq_neg hc hc' h
  have hf : c.finish.1 = p + c.length • c.start.2 := by rw [LinkChord.finish, reebFlow, hc.1.1]
  -- one component
  have key {v : Space} (hv : ⟪c.start.2, v⟫ = 0) (hτ : ⟪τ, v⟫ = 0 ∨ v = τ) :
      ⟪(D.toFun z).1 - p, v⟫ = 0 := by
    refine (D.isConjugate p v).eq_zero (fun t ht => ?_) ?_ (fun i => ?_) hz
    · have i : Fin D.arity := ⟨0, hD.2.1 ▸ one_pos⟩
      rcases (ht i).lt_or_gt with h1 | h1
      · rcases hτ with hτ | rfl
        · obtain ⟨⟨r, h2⟩, -⟩ := (hedge i t).2 h1
          left
          rw [h2, add_assoc, add_sub_cancel_left, inner_add_left, real_inner_smul_left,
            real_inner_smul_left, hv, hτ, mul_zero, mul_zero, add_zero]
        · exact .inr ((gt_mem_nhds h1).mono fun s hs => ((hedge i s).2 hs).2)
      · left
        rw [(hedge i t).1 h1, sub_self, inner_zero_left]
    · have h1 := D.asymptotic_top.tendsto_inner (q := p) (v := v) (by rw [hD.1, hv])
        (by rw [hD.1, hc.1.1, sub_self, inner_zero_left])
      simpa using h1
    · refine (D.asymptotic i).tendsto_inner ?_ ?_ <;> rw [(hD.2.2 i).1]
      · rw [hd, inner_neg_left, hv, neg_zero]
      · rw [h, hf, add_sub_cancel_left, real_inner_smul_left, hv, mul_zero]
  obtain ⟨hτ0, hτ⟩ := hK.inner_eq_zero hc hq
  have h1 : ⟪τ, τ⟫ ≠ 0 := inner_self_ne_zero.2 hτ0
  have h2 := key hτ (.inr rfl)
  have h3 := key (v := v - (⟪τ, v⟫ / ⟪τ, τ⟫) • τ)
    (by rw [inner_sub_right, hv, real_inner_smul_right, hτ, mul_zero, sub_zero])
    (.inl (by rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ h1, sub_self]))
  rwa [inner_sub_right, real_inner_smul_right, h2, mul_zero, sub_zero] at h3

/-- The covectors of the disc have a constant part across the chord. -/
theorem exists_eq_of_isStraightIn : ∃ b : Space, ⟪c.start.2, b⟫ = 0 ∧ ⟪τ, b⟫ = 0 ∧
    ∀ z ∈ puncturedHalf D.puncture, D.toFun z = (p + ⟪(D.toFun z).1 - p, c.start.2⟫ • c.start.2,
      ⟪(D.toFun z).2, c.start.2⟫ • c.start.2 + b) := by
  have he : ⟪c.start.2, c.start.2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, c.norm_start, one_pow]
  have hline {x : Space} (hx : ∀ v, ⟪c.start.2, v⟫ = 0 → ⟪x, v⟫ = 0) :
      x = ⟪x, c.start.2⟫ • c.start.2 := by
    have h1 : ⟪c.start.2, x - ⟪x, c.start.2⟫ • c.start.2⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, he, mul_one, real_inner_comm, sub_self]
    refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
    rw [inner_sub_left, hx _ h1, real_inner_smul_left, h1, mul_zero, sub_zero]
  have h0 {v : Space} (hv : ⟪c.start.2, v⟫ = 0) {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) :
      ⟪(D.toFun z).1 - p, v⟫ = 0 := inner_fst_eq_zero hp hc hc' h hD hU hq hK hv hz
  have hI : Complex.I ∈ puncturedHalf D.puncture := mem_puncturedHalf_of_pos _ (by simp)
  -- the parts across the chord do not depend on the point
  have h1 {v : Space} (hv : ⟪c.start.2, v⟫ = 0) {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) :
      ⟪(D.toFun z).2, v⟫ = ⟪(D.toFun Complex.I).2, v⟫ := by
    obtain ⟨a, ha⟩ := (D.isConjugate p v).exists_eq fun z hz => h0 hv hz
    rw [ha z hz, ha _ hI]
  refine ⟨(D.toFun Complex.I).2 - ⟪(D.toFun Complex.I).2, c.start.2⟫ • c.start.2, ?_, ?_,
    fun z hz => Prod.ext ?_ ?_⟩
  · rw [inner_sub_right, real_inner_smul_right, he, mul_one, real_inner_comm, sub_self]
  · obtain ⟨-, hτ⟩ := hK.inner_eq_zero hc hq
    have i : Fin D.arity := ⟨0, hD.2.1 ▸ one_pos⟩
    have h2 : D.puncture i - 1 < D.puncture i := sub_one_lt _
    have h3 : ((D.puncture i - 1 : ℝ) : ℂ) ∈ puncturedHalf D.puncture := ⟨by simp, fun j hj => h2.ne
      ((Complex.ofReal_injective hj).trans (congrArg _ (Fin.ext (by have := hD.2.1; omega))))⟩
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm c.start.2 τ, hτ, mul_zero, sub_zero,
      real_inner_comm, ← h1 hτ h3]
    exact ((edge_of_isStraightIn hp hc hc' hD hU hK i _).2 h2).2
  · exact eq_add_of_sub_eq' (hline fun v hv => h0 hv hz)
  · have h2 := hline (x := (D.toFun z).2 - (D.toFun Complex.I).2) fun v hv => by
      rw [inner_sub_left, h1 hv hz, sub_self]
    rw [inner_sub_left, sub_smul] at h2
    change (D.toFun z).2 = _
    rw [← sub_eq_zero] at h2 ⊢
    rw [← h2]
    module

omit hp hU hq hK in
/-- The part across the chord is not zero, as the covectors turn about. -/
private theorem ne_zero_of_isStraightIn {b : Space}
    (hb : ∀ z ∈ puncturedHalf D.puncture, D.toFun z = (p + ⟪(D.toFun z).1 - p, c.start.2⟫ •
      c.start.2, ⟪(D.toFun z).2, c.start.2⟫ • c.start.2 + b)) : b ≠ 0 := by
  rintro rfl
  have hconn : IsPreconnected (puncturedHalf D.puncture) :=
    (convex_halfSpace_im_gt 0).isPreconnected.subset_closure
      (fun z => mem_puncturedHalf_of_pos _) fun z hz => by
        rw [Complex.closure_setOfPred_lt_im]
        exact hz.1
  have hI : Complex.I ∈ puncturedHalf D.puncture := mem_puncturedHalf_of_pos _ (by simp)
  -- otherwise all covectors have one direction
  have key {e : Space} (he : e = c.start.2 ∨ e = -c.start.2)
      (h1 : 0 < ⟪(D.toFun Complex.I).2, e⟫) : False := by
    have hne : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp [c.norm_start]
    have h2 {z} (hz : z ∈ puncturedHalf D.puncture) :
        (D.toFun z).1 = p + ⟪(D.toFun z).1 - p, e⟫ • e ∧
          (D.toFun z).2 = ⟪(D.toFun z).2, e⟫ • e := by
      have h2 := Prod.ext_iff.1 (hb z hz)
      rw [add_zero] at h2
      rcases he with rfl | rfl
      · exact h2
      · rwa [inner_neg_right, neg_smul_neg, inner_neg_right, neg_smul_neg]
    have h3 {z} (hz : z ∈ puncturedHalf D.puncture) : 0 < ⟪(D.toFun z).2, e⟫ := by
      by_contra! h3
      obtain ⟨y, hy, hy0 : ⟪(D.toFun y).2, e⟫ = 0⟩ := hconn.intermediate_value hz hI
        (D.isConjugate p e).contDiffOn_conjugate.continuousOn ⟨h3, h1.le⟩
      exact D.fibre_ne_zero y hy (by rw [(h2 hy).2, hy0, zero_smul])
    have h4 {x σ : ℝ} {d : LinkChord K p} {b : Bool} (hσ : σ ≠ 0)
        (hd : IsAsymptoticToCylinder D.toFun x σ (d.cylinder b)) : d.start.2 = e := by
      obtain ⟨R, hR⟩ := exists_mem_puncturedHalf D.puncture x hσ
      refine (line_of_isAsymptotic hσ hd hne (R₀ := R) (q := p - ⟪p, e⟫ • e)
        fun w hw hr => ?_).1
      have h5 := h2 (hR w hw hr)
      refine ⟨?_, ?_⟩
      · rw [h5.2, norm_smul, hne, mul_one, Real.norm_of_nonneg (h3 (hR w hw hr)).le, ← h5.2]
      · rw [h5.1]
        simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hne]
        module
    have i : Fin D.arity := ⟨0, hD.2.1 ▸ one_pos⟩
    have h5 := h4 one_ne_zero D.asymptotic_top
    have h6 := h4 (neg_ne_zero.2 one_ne_zero) (D.asymptotic i)
    rw [hD.1] at h5
    rw [(hD.2.2 i).1, (LinkChord.eq_neg hc hc' h).1, h5] at h6
    have h7 := congrArg (⟪·, e⟫) h6
    norm_num [real_inner_self_eq_norm_sq, hne] at h7
  have h1 : ⟪(D.toFun Complex.I).2, c.start.2⟫ ≠ 0 := fun h0 =>
    D.fibre_ne_zero _ hI (by rw [congrArg Prod.snd (hb _ hI), h0, zero_smul, zero_add])
  rcases h1.lt_or_gt with h1 | h1
  · exact key (.inr rfl) (by rwa [inner_neg_right, neg_pos])
  · exact key (.inl rfl) h1

/-- **The half turns are the only discs** between the two short chords of a point near a straight
piece of the knot. -/
theorem exists_isSame_of_isStraightIn : ∃ b : Space, b ≠ 0 ∧ ⟪c.start.2, b⟫ = 0 ∧ ⟪τ, b⟫ = 0 ∧
    ∀ (r : ℝ) (H : LinkDisc K p standard), 0 < r → H.HasTwoTops c c' → (∀ i, H.puncture i = 0) →
      H.toFun = c.halfTurn (r • b) → D.IsSame H := by
  obtain ⟨b, hb, hτb, hDb⟩ := exists_eq_of_isStraightIn hp hc hc' h hD hU hq hK
  have hb0 := ne_zero_of_isStraightIn hc hc' h hD hDb
  refine ⟨b, hb0, hb, hτb, fun r H hr hH hH0 hHb => ?_⟩
  have hn := norm_pos_iff.2 hb0
  have hπ := Real.pi_pos
  have hl := c.length_pos
  have hτ := (hK.inner_eq_zero hc hq).2
  set e := c.start.2
  have he : ‖e‖ = 1 := c.norm_start
  let i : Fin D.arity := ⟨0, hD.2.1 ▸ one_pos⟩
  have hi (j : Fin D.arity) : j = i := Fin.ext (by have := hD.2.1; omega)
  -- the difference of the coordinates
  let φ (z : ℂ) : ℝ := Real.arsinh (⟪(D.toFun z).2, e⟫ * ‖b‖⁻¹)
  let f (z : ℂ) : ℝ := ⟪(D.toFun z).1 - p, e⟫
  have hD1 {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) : (D.toFun z).1 = p + f z • e :=
    congrArg Prod.fst (hDb z hz)
  have hD2 {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) :
      (D.toFun z).2 = ⟪(D.toFun z).2, e⟫ • e + b := congrArg Prod.snd (hDb z hz)
  have hsq {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) :
      ‖(D.toFun z).2‖ = √(1 + (⟪(D.toFun z).2, e⟫ * ‖b‖⁻¹) ^ 2) * ‖b‖ := by
    have h1 := norm_add_sq_real (⟪(D.toFun z).2, e⟫ • e) b
    rw [← hD2 hz, real_inner_smul_left, hb, norm_smul, he, mul_one, Real.norm_eq_abs,
      sq_abs] at h1
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), h1, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hconj := D.isConjugate p e
  have hsub {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) : 0 ≤ (z - D.puncture i).im ∧
      z - D.puncture i ≠ 0 := ⟨by simpa using hz.1, sub_ne_zero.2 (hz.2 i)⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ z ∈ puncturedHalf D.puncture, (φ z + f z * Complex.I : ℂ) -
      (c.length / Real.pi : ℝ) * halfLog (z - D.puncture i) = k := by
    obtain ⟨C, hC⟩ := D.exists_norm_le
    refine exists_eq_ofReal_of_puncturedHalf (C := C + ‖p‖ + c.length) (fun z hz => ?_) ?_
      (fun t ht => ?_) fun z hz => ?_
    · have hm := mem_puncturedHalf_of_pos D.puncture hz
      have hn : puncturedHalf D.puncture ∈ 𝓝 z := mem_of_superset ((isOpen_lt continuous_const
        Complex.continuous_im).mem_nhds hz) fun w => mem_puncturedHalf_of_pos D.puncture
      have h1 := ((hconj.contDiffOn.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
      have h2 := ((hconj.contDiffOn_conjugate.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
      have h3 := (h2.mul_const ‖b‖⁻¹).arsinh
      have h4 (y : ℝ) : (√(1 + (⟪(D.toFun z).2, e⟫ * ‖b‖⁻¹) ^ 2))⁻¹ * (‖b‖⁻¹ *
          (‖(D.toFun z).2‖ * y)) = y := by
        have h4 : √(1 + (⟪(D.toFun z).2, e⟫ * ‖b‖⁻¹) ^ 2) ≠ 0 := by positivity
        rw [hsq hm]
        field_simp
      refine ((differentiableAt_of_hasFDerivAt h3 h1 ?_ ?_).sub (((hasDerivAt_halfLog (hsub hm).1
        (hsub hm).2).comp z ((hasDerivAt_id z).sub_const _)).differentiableAt.const_mul
          _)).differentiableWithinAt
      · simpa [hconj.fderiv_one z hz] using h4 _
      · simpa [hconj.fderiv_I z hz] using h4 _
    · refine ((Complex.continuous_ofReal.comp_continuousOn
        (hconj.contDiffOn_conjugate.continuousOn.mul continuousOn_const).arsinh).add
          ((Complex.continuous_ofReal.comp_continuousOn hconj.contDiffOn.continuousOn).mul
            continuousOn_const)).sub (continuousOn_const.mul fun z hz => ?_)
      exact (ContinuousAt.comp (f := fun z => z - (D.puncture i : ℂ))
        (hasDerivAt_halfLog (hsub hz).1 (hsub hz).2).continuousAt
          (continuous_sub_right _).continuousAt).continuousWithinAt
    · have hm : (t : ℂ) ∈ puncturedHalf D.puncture :=
        ⟨by simp, fun j hj => ht j (Complex.ofReal_injective hj)⟩
      have h1 := edge_of_isStraightIn hp hc hc' hD hU hK i t
      rw [halfLog_eq_log (hsub hm).1 (hsub hm).2, ← Complex.ofReal_sub]
      rcases (ht i).lt_or_gt with h2 | h2
      · obtain ⟨⟨s, h3 : _ = p + c.length • e + s • τ⟩, -⟩ := h1.2 h2
        have h4 : f t = c.length := by
          rw [real_inner_comm] at hτ
          simp [f, h3, add_assoc, inner_add_left, real_inner_smul_left, he, hτ]
        simp [-Complex.ofReal_sub, h4, Complex.arg_ofReal_of_neg (sub_neg.2 h2), Complex.log_im,
          hπ.ne']
      · have h4 : f t = 0 := by simp [f, h1.1 h2]
        simp [-Complex.ofReal_sub, h4, Complex.arg_ofReal_of_nonneg (sub_nonneg.2 h2.le),
          Complex.log_im]
    · rw [halfLog_eq_log (hsub hz).1 (hsub hz).2]
      have h1 : |f z| ≤ C + ‖p‖ := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [he, mul_one]
        exact (norm_sub_le _ _).trans (by gcongr; exact hC z hz)
      have h2 : |c.length / Real.pi * (z - D.puncture i).arg| ≤ c.length := by
        rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ hπ]
        gcongr
        exact Complex.abs_arg_le_pi _
      rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.log_im]
      simpa using (abs_sub _ _).trans (add_le_add h1 h2)
  -- the disc in its coordinate
  obtain ⟨a, ha, hak⟩ : ∃ a : ℝ, 0 < a ∧ c.length / Real.pi * Real.log a = -k :=
    ⟨Real.exp (-k * (Real.pi / c.length)), Real.exp_pos _, by rw [Real.log_exp]; field_simp⟩
  refine ⟨a, ha, D.puncture i, r, hr, hD.2.1.trans hH.2.1.symm, hD.1.trans hH.1.symm, fun j =>
    ⟨(hH.2.2 _).1.trans (hD.2.2 j).1.symm, (hH.2.2 _).2.trans (hD.2.2 j).2.symm, by
      rw [hH0, mul_zero, zero_add, hi j]⟩, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := by simpa [hH0] using hz.2 (Fin.cast (hD.2.1.trans hH.2.1.symm) i)
  have hm : a * z + D.puncture i ∈ puncturedHalf D.puncture :=
    ⟨by simpa using mul_nonneg ha.le hz.1, fun j hj => by
      rw [hi j, add_eq_right, mul_eq_zero] at hj
      exact hj.elim (Complex.ofReal_ne_zero.2 ha.ne') hz0⟩
  have h1 := hk _ hm
  rw [halfLog_eq_log (hsub hm).1 (hsub hm).2, add_sub_cancel_right, Complex.log_ofReal_mul ha hz0,
    ← sub_eq_zero] at h1
  have h2 : φ (a * z + D.puncture i) = c.length / Real.pi * Real.log ‖z‖ := by
    have h2 := congrArg Complex.re h1
    rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul] at h2
    simp [mul_add, hak, Complex.log_re] at h2
    linarith
  have h3 : f (a * z + D.puncture i) = c.length / Real.pi * z.arg := by
    have h3 := congrArg Complex.im h1
    rw [Complex.sub_im, Complex.sub_im, Complex.im_ofReal_mul] at h3
    simp [Complex.log_im] at h3
    linarith
  have h4 := congrArg (fun y => Real.sinh y * ‖b‖) h2
  simp only [φ, Real.sinh_arsinh, inv_mul_cancel_right₀ hn.ne'] at h4
  rw [hHb, hD1 hm, hD2 hm, h3, h4, LinkChord.halfTurn, hc.1.1, norm_smul, Real.norm_of_nonneg hr.le,
    smul_add, smul_smul, mul_assoc, mul_comm ‖b‖]

end

end LinkDisc

end KnotContact

end
