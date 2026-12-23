/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveMap
import Canon.Lemmas.KTheory.FHT.Twisting.Datum
import Canon.Lemmas.Lie.CompactStrata.Conjugator
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The twisting of a datum

Over a point `a` of the alcove the component of the centraliser acts on the frames; the pairs of
an element of the group, a point of the alcove and a frame, modulo this action, are the frames of
a twisting of the group acting on itself by conjugation.  Near an element over `a₀` all
conjugators lie in cosets of the component at `a₀` with continuous representatives, and the
extended action at `a₀` turns the frames there into frames of the fields.

## Main definitions

* `LieStrata.TwistingDatum.Frames`: the frames.
* `LieStrata.TwistingDatum.twisting`: the twisting.

## Main results

* `LieStrata.TwistingDatum.smul_framesMk`: the group moves the frames through the first entry.
* `LieStrata.TwistingDatum.framesMk_mul`: the elements of a component act by the datum.
-/

open Module LieAlgebra KTheory Set Topology Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {τ : L →ₛₗ[starRingEnd ℂ] L}
  {F : LinearMap.BilinForm ℝ (ι → ℝ)} {hF : IsCompactFrame (matrixSubmonoid G) φ b τ}

namespace IsCompactFrame

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- An element of the component at a point of the alcove fixes its torus point. -/
theorem smul_torusElement_of_mem (hF : IsCompactFrame (matrixSubmonoid G) φ b τ) {x : ι → ℝ}
    {g : G} (hg : toMatrix G g ∈ centralizerComponent φ τ (torusPoint b φ x)) :
    g • Conjugation.mk (hF.torusElement x) = Conjugation.mk (hF.torusElement x) := by
  refine toMatrix_injective ?_
  show toMatrix G (g • Conjugation.mk (hF.torusElement x)).out = toMatrix G (hF.torusElement x)
  rw [toMatrix_smul, hF.toMatrix_torusElement, ← hF.adjugate_toMatrix]
  exact (congrArg (fun M => toMatrix G g * M * (toMatrix G g).adjugate)
    (hF.toMatrix_torusElement x)).trans
      (hF.conj_eq_self_of_commute (toMatrix_mem_matrixSubmonoid g)
        (commute_of_mem_centralizerComponent hg))

/-- An element that fixes the torus point of a point of the alcove lies in its component. -/
theorem mem_component_of_smul_eq (hF : IsCompactFrame (matrixSubmonoid G) φ b τ) {x : ι → ℝ}
    (hx : x ∈ hF.alcoveSystem.alcove) {g : G}
    (hg : g • Conjugation.mk (hF.torusElement x) = Conjugation.mk (hF.torusElement x)) :
    toMatrix G g ∈ centralizerComponent φ τ (torusPoint b φ x) := by
  refine (hF.mem_centralizerComponent_iff hx).2 ⟨toMatrix_mem_matrixSubmonoid g, ?_⟩
  have h1 := congrArg (fun p : Conjugation G => toMatrix G p.out * toMatrix G g) hg
  rw [toMatrix_smul] at h1
  change toMatrix G g * toMatrix G (hF.torusElement x) * toMatrix G g⁻¹ * toMatrix G g =
    toMatrix G (hF.torusElement x) * toMatrix G g at h1
  rw [hF.toMatrix_torusElement, mul_assoc _ (toMatrix G g⁻¹),
    show toMatrix G g⁻¹ * toMatrix G g = toMatrix G (g⁻¹ * g) from rfl, inv_mul_cancel,
    show toMatrix G (1 : G) = 1 from rfl, mul_one] at h1
  exact h1.symm

/-- The point of the alcove of an element. -/
def basePoint (hF : IsCompactFrame (matrixSubmonoid G) φ b τ) (h : Conjugation G) :
    hF.alcoveSystem.alcove :=
  ⟨hF.classPoint h, hF.classPoint_mem h⟩

end IsCompactFrame

namespace TwistingDatum

variable (D : TwistingDatum hF F)
  (hFr : ∀ α ∈ rootForms b, ∃ q : ℤ, ∀ x, F x (corootOf b τ α) = q * α x)

/-- The pairs of an element, a point of the alcove and a frame. -/
abbrev PreFrames : Type _ :=
  G × hF.alcoveSystem.alcove × Frame (StepSpace D.Index)

/-- The action commutes with that of the unitary operators. -/
theorem move_act (a₀ : ι → ℝ) (a : hF.alcoveSystem.alcove) (g : Matrix n n ℂ)
    (ψ : Frame (StepSpace D.Index)) (u : unitary (StepSpace D.Index →L[ℂ] StepSpace D.Index)) :
    D.move a₀ a g (ψ.act u) = (D.move a₀ a g ψ).act u :=
  rfl

include hFr in
/-- Moving by an element and by its inverse is the identity. -/
theorem move_inv_move {a₀ : ι → ℝ} {a : hF.alcoveSystem.alcove} (ha : D.Adapted a₀ a) {h : G}
    (hh : toMatrix G h ∈ centralizerComponent φ τ (torusPoint b φ a₀))
    (ψ : Frame (StepSpace D.Index)) :
    D.move a₀ a (toMatrix G h⁻¹) (D.move a₀ a (toMatrix G h) ψ) = ψ := by
  rw [← move_mul hFr ha ((hF.faceGroup a₀).inv_mem hh) hh,
    show toMatrix G h⁻¹ * toMatrix G h = toMatrix G (h⁻¹ * h) from rfl, inv_mul_cancel,
    show toMatrix G (1 : G) = 1 from rfl, move_one hFr ha]

/-- The pairs up to the components. -/
def setoid : Setoid D.PreFrames where
  r p q := p.2.1 = q.2.1 ∧ ∃ h : G,
    toMatrix G h ∈ centralizerComponent φ τ (torusPoint b φ (p.2.1 : ι → ℝ)) ∧ q.1 = p.1 * h ∧
      p.2.2 = D.move p.2.1 p.2.1 (toMatrix G h) q.2.2
  iseqv :=
    { refl := fun p => ⟨rfl, 1, (hF.faceGroup _).one_mem, (mul_one _).symm,
        (move_one hFr (D.adapted_self p.2.1.2) _).symm⟩
      symm := fun {p q} ⟨ha, h, hh, hq, hψ⟩ => by
        refine ⟨ha.symm, h⁻¹, ?_, by rw [hq, mul_inv_cancel_right], ?_⟩
        · rw [← ha]
          exact (hF.faceGroup _).inv_mem hh
        · rw [← ha, hψ]
          exact (D.move_inv_move hFr (D.adapted_self p.2.1.2) hh _).symm
      trans := fun {p q r} ⟨ha, h, hh, hq, hψ⟩ ⟨ha', h', hh', hr, hψ'⟩ => by
        rw [← ha] at hh'
        refine ⟨ha.trans ha', h * h', (hF.faceGroup _).mul_mem hh hh',
          by rw [hr, hq, mul_assoc], ?_⟩
        rw [hψ, hψ', ← ha, show toMatrix G (h * h') = toMatrix G h * toMatrix G h' from rfl,
          move_mul hFr (D.adapted_self p.2.1.2) hh hh'] }

/-- **The frames of the twisting.** -/
def Frames : Type _ :=
  Quotient (D.setoid hFr)

/-- The topology of the frames is the quotient one. -/
instance : TopologicalSpace (D.Frames hFr) :=
  inferInstanceAs (TopologicalSpace (Quotient (D.setoid hFr)))

/-- The frame of an element, a point of the alcove and a frame of the fields. -/
def framesMk (k : G) (a : hF.alcoveSystem.alcove) (ψ : Frame (StepSpace D.Index)) :
    D.Frames hFr :=
  Quotient.mk (D.setoid hFr) (k, a, ψ)

/-- The frames are a quotient of the pairs. -/
theorem isQuotientMap_framesMk :
    IsQuotientMap fun p : D.PreFrames => D.framesMk hFr p.1 p.2.1 p.2.2 :=
  isQuotientMap_quotient_mk'

/-- **The elements of a component act by the datum.** -/
theorem framesMk_mul (k : G) (a : hF.alcoveSystem.alcove) {h : G}
    (hh : toMatrix G h ∈ centralizerComponent φ τ (torusPoint b φ (a : ι → ℝ)))
    (ψ : Frame (StepSpace D.Index)) :
    D.framesMk hFr (k * h) a ψ = D.framesMk hFr k a (D.move a a (toMatrix G h) ψ) :=
  (Quotient.sound (s := D.setoid hFr)
    (show (D.setoid hFr).r (k, a, D.move a a (toMatrix G h) ψ) (k * h, a, ψ) from
      ⟨rfl, h, hh, rfl, rfl⟩)).symm

/-- The point below a frame. -/
def framesProj : D.Frames hFr → Conjugation G :=
  Quotient.lift (fun p : D.PreFrames => p.1 • Conjugation.mk (hF.torusElement p.2.1))
    fun p q ⟨ha, h, hh, hq, _⟩ => by
      show p.1 • Conjugation.mk (hF.torusElement p.2.1) =
        q.1 • Conjugation.mk (hF.torusElement q.2.1)
      rw [hq, mul_smul, ← ha, hF.smul_torusElement_of_mem hh]

/-- The point below a frame depends continuously on it. -/
theorem continuous_framesProj : Continuous (D.framesProj hFr) :=
  (D.isQuotientMap_framesMk hFr).continuous_iff.2 <|
    continuous_fst.smul (hF.continuous_torusElement.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))

/-- The right action of the unitary operators. -/
def framesAct (p : D.Frames hFr)
    (u : unitary (StepSpace D.Index →L[ℂ] StepSpace D.Index)) : D.Frames hFr :=
  Quotient.map' (s₁ := D.setoid hFr) (s₂ := D.setoid hFr)
    (fun q : D.PreFrames => (q.1, q.2.1, q.2.2.act u))
    (fun q r ⟨ha, h, hh, hr, hψ⟩ => ⟨ha, h, hh, hr, by
      show q.2.2.act u = _
      rw [hψ, ← D.move_act]⟩) p

/-- The left action of the group on the frames. -/
instance : MulAction G (D.Frames hFr) where
  smul g := Quotient.map' (fun q : D.PreFrames => (g * q.1, q.2.1, q.2.2))
    fun q r ⟨ha, h, hh, hr, hψ⟩ => ⟨ha, h, hh, by
      show g * r.1 = g * q.1 * h
      rw [hr, mul_assoc], hψ⟩
  one_smul p := by
    refine Quotient.inductionOn' p fun q => congrArg (Quotient.mk'' : D.PreFrames → _) ?_
    exact Prod.ext (one_mul _) rfl
  mul_smul g g' p := by
    refine Quotient.inductionOn' p fun q => congrArg (Quotient.mk'' : D.PreFrames → _) ?_
    exact Prod.ext (mul_assoc _ _ _) rfl

/-- The group moves the frames through the first entry. -/
theorem smul_framesMk (g k : G) (a : hF.alcoveSystem.alcove) (ψ : Frame (StepSpace D.Index)) :
    g • D.framesMk hFr k a ψ = D.framesMk hFr (g * k) a ψ :=
  rfl

/-- The group acts continuously. -/
theorem continuous_smul_frames [CompactSpace G] :
    Continuous fun q : G × D.Frames hFr => q.1 • q.2 := by
  refine (D.isQuotientMap_framesMk hFr).continuous_lift_prod_right ?_
  exact (D.isQuotientMap_framesMk hFr).continuous.comp
    ((continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))

/-- A chart: on `U` the matrices `c` bring every conjugator into the component at `a₀`, and the
components of the points below `U` lie in it. -/
def IsChart (a₀ : ι → ℝ) (U : Set (Conjugation G)) (c : Conjugation G → Matrix n n ℂ) : Prop :=
  ∀ (k : G) (a : hF.alcoveSystem.alcove), k • Conjugation.mk (hF.torusElement a) ∈ U →
    c (k • Conjugation.mk (hF.torusElement a)) * toMatrix G k ∈
        centralizerComponent φ τ (torusPoint b φ a₀) ∧
      D.Adapted a₀ a ∧
      centralizerComponent φ τ (torusPoint b φ (a : ι → ℝ)) ≤
        centralizerComponent φ τ (torusPoint b φ a₀)

/-- There is a chart at every point. -/
theorem exists_isChart (x₀ : Conjugation G) :
    ∃ (U : Set (Conjugation G)) (c : Conjugation G → Matrix n n ℂ),
      IsOpen U ∧ x₀ ∈ U ∧ ContinuousOn c U ∧ D.IsChart (hF.classPoint x₀) U c := by
  obtain ⟨U', hU', hx₀', κ, hκ, hκU⟩ := hF.exists_continuousOn_conjugator (formPoint x₀.out)
  obtain ⟨O, hOad, hO, ha₀O⟩ := mem_nhds_iff.1
    (D.eventually_adapted (hF.classPoint_mem x₀))
  have hform : Continuous fun h : Conjugation G => formPoint h.out :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun g : G =>
      toMatrix_mem_matrixSubmonoid g
  refine ⟨(fun h => formPoint h.out) ⁻¹' U' ∩ hF.classPoint ⁻¹' O,
    fun h => (κ (formPoint h.out) : Matrix n n ℂ).adjugate,
    (hU'.preimage hform).inter (hO.preimage hF.continuous_classPoint), ⟨hx₀', ha₀O⟩,
    (continuous_subtype_val.matrix_adjugate).comp_continuousOn
      (hκ.comp hform.continuousOn fun h hh => hh.1), ?_⟩
  intro k a hh
  have ha := hF.classPoint_smul_torusElement k a.2
  obtain ⟨hroots, hκk⟩ := hκU _ hh.1
  refine ⟨hκk (formPoint k) ?_, hOad (show (a : ι → ℝ) ∈ O by rw [← ha]; exact hh.2),
    hF.centralizerComponent_mono fun α hα hk => hroots α hα ?_⟩
  · show hF.orbitMap (formPoint k, hF.classPoint _) = _
    rw [ha]
    refine Subtype.ext ?_
    show toMatrix G k * torusPoint b φ a * (toMatrix G k).adjugate =
      toMatrix G (k • Conjugation.mk (hF.torusElement a)).out
    rw [toMatrix_smul, hF.adjugate_toMatrix]
    exact congrArg (fun M => toMatrix G k * M * toMatrix G k⁻¹)
      (hF.toMatrix_torusElement a).symm
  · show ∃ j : ℤ, α (hF.classPoint (k • Conjugation.mk (hF.torusElement a))) = j
    rwa [ha]

open Classical in
/-- The coordinate of a representative in a chart. -/
def preCoord (a₀ : ι → ℝ) (U : Set (Conjugation G)) (c : Conjugation G → Matrix n n ℂ)
    (p : D.PreFrames) : Frame (StepSpace D.Index) :=
  if p.1 • Conjugation.mk (hF.torusElement p.2.1) ∈ U then
    D.move a₀ p.2.1 (c (p.1 • Conjugation.mk (hF.torusElement p.2.1)) * toMatrix G p.1) p.2.2
  else Frame.one

/-- The frame with a coordinate in a chart, for a conjugator `k`. -/
def chartBack (a₀ : ι → ℝ) (c : Conjugation G → Matrix n n ℂ) (k : G) (h : Conjugation G)
    (ψ : Frame (StepSpace D.Index)) : D.Frames hFr :=
  D.framesMk hFr k (hF.basePoint h)
    (D.move a₀ (hF.basePoint h) (c h * toMatrix G k).adjugate ψ)

variable {D} {a₀ : ι → ℝ} {U : Set (Conjugation G)} {c : Conjugation G → Matrix n n ℂ}

include hFr in
/-- The coordinate does not depend on the representative. -/
theorem IsChart.preCoord_eq (hc : D.IsChart a₀ U c) {p q : D.PreFrames}
    (hpq : (D.setoid hFr).r p q) : D.preCoord a₀ U c p = D.preCoord a₀ U c q := by
  obtain ⟨k, a, ψ⟩ := p
  obtain ⟨k', a', ψ'⟩ := q
  obtain ⟨ha, h, hh, hk', hψ⟩ := hpq
  simp only at ha hh hk' hψ
  subst ha hk' hψ
  have hfix : (k * h) • Conjugation.mk (hF.torusElement a) =
      k • Conjugation.mk (hF.torusElement a) := by
    rw [mul_smul, hF.smul_torusElement_of_mem hh]
  by_cases hU₁ : k • Conjugation.mk (hF.torusElement a) ∈ U
  · obtain ⟨hm, had, hle⟩ := hc k a hU₁
    rw [preCoord, preCoord, if_pos hU₁, if_pos (hfix.symm ▸ hU₁), hfix,
      show toMatrix G (k * h) = toMatrix G k * toMatrix G h from rfl, ← mul_assoc,
      move_mul hFr had hm (hle hh), move_eq_of_le hFr had (D.adapted_self a.2) hle hh]
  · rw [preCoord, preCoord, if_neg hU₁, if_neg (hfix.symm ▸ hU₁)]

/-- The coordinate in a chart. -/
def IsChart.coord (hc : D.IsChart a₀ U c) : D.Frames hFr → Frame (StepSpace D.Index) :=
  Quotient.lift (D.preCoord a₀ U c) fun _ _ h => hc.preCoord_eq hFr h

/-- The coordinate of a frame over the chart. -/
theorem IsChart.coord_mk (hc : D.IsChart a₀ U c) {k : G} {a : hF.alcoveSystem.alcove}
    (h : k • Conjugation.mk (hF.torusElement a) ∈ U) (ψ : Frame (StepSpace D.Index)) :
    hc.coord hFr (D.framesMk hFr k a ψ) =
      D.move a₀ a (c (k • Conjugation.mk (hF.torusElement a)) * toMatrix G k) ψ :=
  if_pos h

/-- A frame is recovered from its coordinate and any conjugator. -/
theorem IsChart.chartBack_coord (hc : D.IsChart a₀ U c) {k : G} {a : hF.alcoveSystem.alcove}
    (hh : k • Conjugation.mk (hF.torusElement a) ∈ U) (ψ : Frame (StepSpace D.Index)) {k' : G}
    (hk' : k' • Conjugation.mk (hF.torusElement a) = k • Conjugation.mk (hF.torusElement a)) :
    D.chartBack hFr a₀ c k' (k • Conjugation.mk (hF.torusElement a))
      (hc.coord hFr (D.framesMk hFr k a ψ)) = D.framesMk hFr k a ψ := by
  have ha : hF.basePoint (k • Conjugation.mk (hF.torusElement a)) = a :=
    Subtype.ext (hF.classPoint_smul_torusElement k a.2)
  obtain ⟨hm₁, had, hle⟩ := hc k a hh
  obtain ⟨hm₂, -, -⟩ := hc k' a (by rwa [hk'])
  rw [hk'] at hm₂
  have hm : toMatrix G (k'⁻¹ * k) ∈ centralizerComponent φ τ (torusPoint b φ (a : ι → ℝ)) :=
    hF.mem_component_of_smul_eq a.2 (by rw [mul_smul, ← hk', inv_smul_smul])
  rw [hc.coord_mk hFr hh, chartBack, ha,
    ← move_mul hFr had (hF.adjugate_mem_centralizerComponent hm₂) hm₁]
  conv_rhs => rw [← mul_inv_cancel_left k' k, D.framesMk_mul hFr k' a hm]
  refine congrArg (D.framesMk hFr k' a) ?_
  rw [move_eq_of_le hFr had (D.adapted_self a.2) hle hm]
  refine congrArg (fun g => D.move a₀ a g ψ) ?_
  calc (c (k • Conjugation.mk (hF.torusElement a)) * toMatrix G k').adjugate *
        (c (k • Conjugation.mk (hF.torusElement a)) * toMatrix G k)
      = (c (k • Conjugation.mk (hF.torusElement a)) * toMatrix G k').adjugate *
          ((c (k • Conjugation.mk (hF.torusElement a)) * toMatrix G k') *
            (toMatrix G k'⁻¹ * toMatrix G k)) := by
        congr 1
        rw [mul_assoc, ← mul_assoc (toMatrix G k'),
          show toMatrix G k' * toMatrix G k'⁻¹ = toMatrix G (k' * k'⁻¹) from rfl, mul_inv_cancel,
          show toMatrix G (1 : G) = 1 from rfl, one_mul]
    _ = toMatrix G (k'⁻¹ * k) := by
        rw [← mul_assoc, hF.adjugate_mul (hF.centralizerComponent_le _ hm₂), one_mul]
        rfl

/-- A coordinate is recovered from its frame. -/
theorem IsChart.coord_chartBack (hc : D.IsChart a₀ U c) {k : G} {h : Conjugation G} (hh : h ∈ U)
    (hk : k • Conjugation.mk (hF.torusElement (hF.classPoint h)) = h)
    (ψ : Frame (StepSpace D.Index)) :
    hc.coord hFr (D.chartBack hFr a₀ c k h ψ) = ψ := by
  have hk' : k • Conjugation.mk (hF.torusElement (hF.basePoint h)) = h := hk
  obtain ⟨hm, had, -⟩ := hc k (hF.basePoint h) (by rwa [hk'])
  rw [hk'] at hm
  rw [chartBack, hc.coord_mk hFr (by rwa [hk']), hk',
    ← move_mul hFr had hm (hF.adjugate_mem_centralizerComponent hm),
    hF.mul_adjugate (hF.centralizerComponent_le _ hm), move_one hFr had]

/-- The coordinate is continuous. -/
theorem IsChart.continuous_coord (hc : D.IsChart a₀ U c) (hU : IsOpen U)
    (hcc : ContinuousOn c U) :
    Continuous fun p : D.framesProj hFr ⁻¹' U => hc.coord hFr p.1 := by
  have hq : IsQuotientMap ((D.framesProj hFr ⁻¹' U).restrictPreimage
      fun p : D.PreFrames => D.framesMk hFr p.1 p.2.1 p.2.2) :=
    (D.isQuotientMap_framesMk hFr).restrictPreimage_isOpen
      (hU.preimage (D.continuous_framesProj hFr))
  refine hq.continuous_iff.2 ?_
  let Q := (fun p : D.PreFrames => D.framesMk hFr p.1 p.2.1 p.2.2) ⁻¹' (D.framesProj hFr ⁻¹' U)
  have harg : Continuous fun p : Q =>
      c (p.1.1 • Conjugation.mk (hF.torusElement p.1.2.1)) * toMatrix G p.1.1 :=
    (hcc.comp_continuous ((D.continuous_framesProj hFr).comp
      ((D.isQuotientMap_framesMk hFr).continuous.comp continuous_subtype_val))
        fun p => p.2).mul
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val)))
  have hmove : Continuous fun p : Q =>
      D.move a₀ p.1.2.1 (c (p.1.1 • Conjugation.mk (hF.torusElement p.1.2.1)) *
        toMatrix G p.1.1) p.1.2.2 :=
    (D.continuous_move hFr a₀).comp
      ((((continuous_fst.comp continuous_snd).comp continuous_subtype_val).subtype_mk
          fun p : Q => (hc p.1.1 p.1.2.1 p.2).2.1).prodMk
        ((harg.subtype_mk fun p : Q => (hc p.1.1 p.1.2.1 p.2).1).prodMk
          ((continuous_snd.comp continuous_snd).comp continuous_subtype_val)))
  exact hmove.congr fun p => (hc.coord_mk hFr p.2 _).symm

/-- The frame depends continuously on the point and the coordinate. -/
theorem IsChart.continuous_chartBack [CompactSpace G] (hc : D.IsChart a₀ U c)
    (hcc : ContinuousOn c U) {K : Conjugation G → G}
    (hK : ∀ h, K h • Conjugation.mk (hF.torusElement (hF.classPoint h)) = h) :
    Continuous fun q : U × Frame (StepSpace D.Index) =>
      D.chartBack hFr a₀ c (K q.1) q.1 q.2 := by
  let R : Set (G × U) :=
    {x | x.1 • Conjugation.mk (hF.torusElement (hF.classPoint x.2)) = x.2}
  have hR : IsClosed R := isClosed_eq
    (continuous_fst.smul (hF.continuous_torusElement.comp
      (hF.continuous_classPoint.comp (continuous_subtype_val.comp continuous_snd))))
    (continuous_subtype_val.comp continuous_snd)
  let π : R → U := fun x => x.1.2
  have hπ : IsProperMap π :=
    isProperMap_snd_of_compactSpace.comp hR.isClosedEmbedding_subtypeVal.isProperMap
  have hπq : IsQuotientMap (Prod.map π (id : Frame (StepSpace D.Index) → _)) :=
    (hπ.prodMap isProperMap_id).isClosedMap.isQuotientMap
      (hπ.continuous.prodMap continuous_id)
      (Function.Surjective.prodMap (fun h => ⟨⟨(K h, h), hK h⟩, rfl⟩) Function.surjective_id)
  refine hπq.continuous_iff.2 ?_
  have hbase : Continuous fun x : R × Frame (StepSpace D.Index) => hF.basePoint x.1.1.2.1 :=
    (hF.continuous_classPoint.comp (continuous_subtype_val.comp
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))).subtype_mk _
  have hmem : ∀ x : R, c x.1.2 * toMatrix G x.1.1 ∈
      centralizerComponent φ τ (torusPoint b φ a₀) ∧ D.Adapted a₀ (hF.basePoint x.1.2.1) :=
    fun x => by
      have hx : x.1.1 • Conjugation.mk (hF.torusElement (hF.basePoint x.1.2.1)) =
        (x.1.2 : Conjugation G) := x.2
      obtain ⟨h₁, h₂, -⟩ := hc x.1.1 (hF.basePoint x.1.2.1) (by rw [hx]; exact x.1.2.2)
      rw [hx] at h₁
      exact ⟨h₁, h₂⟩
  have harg : Continuous fun x : R × Frame (StepSpace D.Index) =>
      (c x.1.1.2 * toMatrix G x.1.1.1).adjugate :=
    ((hcc.comp_continuous (continuous_subtype_val.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_fst))) fun x => x.1.1.2.2).mul
      (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_fst.comp
        (continuous_subtype_val.comp continuous_fst))))).matrix_adjugate
  have hψ : Continuous fun x : R × Frame (StepSpace D.Index) =>
      D.chartBack hFr a₀ c x.1.1.1 x.1.1.2 x.2 :=
    (D.isQuotientMap_framesMk hFr).continuous.comp
      (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
        (hbase.prodMk ((D.continuous_move hFr a₀).comp
          ((hbase.subtype_mk fun x => (hmem x.1).2).prodMk
            ((harg.subtype_mk fun x =>
              hF.adjugate_mem_centralizerComponent (hmem x.1).1).prodMk continuous_snd)))))
  refine hψ.congr fun x => ?_
  obtain ⟨⟨⟨k, h, hh⟩, hk⟩, ψ⟩ := x
  have hk' : k • Conjugation.mk (hF.torusElement (hF.basePoint h)) = h := hk
  have hb := hc.chartBack_coord hFr (k := k) (a := hF.basePoint h) (by rwa [hk'])
    (D.move a₀ (hF.basePoint h) (c h * toMatrix G k).adjugate ψ) (k' := K h)
    (by rw [hk']; exact hK h)
  rw [hk'] at hb
  rw [show D.framesMk hFr k (hF.basePoint h) _ = D.chartBack hFr a₀ c k h ψ from rfl,
    hc.coord_chartBack hFr hh hk] at hb
  exact hb.symm

variable (D)

/-- Near every point the frames are a product. -/
theorem exists_trivialization_frames [CompactSpace G] (x₀ : Conjugation G) :
    ∃ U : Set (Conjugation G), IsOpen U ∧ x₀ ∈ U ∧
      ∃ e : D.framesProj hFr ⁻¹' U ≃ₜ U × Frame (StepSpace D.Index),
        (∀ p, ((e p).1 : Conjugation G) = D.framesProj hFr p.1) ∧
        ∀ (p : D.framesProj hFr ⁻¹' U) (u : unitary (StepSpace D.Index →L[ℂ] StepSpace D.Index))
          (h : D.framesAct hFr p.1 u ∈ D.framesProj hFr ⁻¹' U),
            (e ⟨D.framesAct hFr p.1 u, h⟩).2 = (e p).2.act u := by
  obtain ⟨U, c, hU, hx₀, hcc, hc⟩ := D.exists_isChart x₀
  choose K hK using hF.exists_smul_torusElement
  have hproj : ∀ (h : Conjugation G) ψ,
      D.framesProj hFr (D.chartBack hFr (hF.classPoint x₀) c (K h) h ψ) = h := fun h _ => hK h
  let e : D.framesProj hFr ⁻¹' U ≃ₜ U × Frame (StepSpace D.Index) :=
    { toFun := fun p => (⟨D.framesProj hFr p.1, p.2⟩, hc.coord hFr p.1)
      invFun := fun q => ⟨D.chartBack hFr (hF.classPoint x₀) c (K q.1) q.1 q.2, by
        show D.framesProj hFr _ ∈ U
        rw [hproj]
        exact q.1.2⟩
      left_inv := fun ⟨p, hp⟩ => Subtype.ext (by
        induction p using Quotient.inductionOn' with
        | h q =>
          obtain ⟨k, a, ψ⟩ := q
          have h := hK (k • Conjugation.mk (hF.torusElement a))
          rw [hF.classPoint_smul_torusElement k a.2] at h
          exact hc.chartBack_coord hFr hp ψ h)
      right_inv := fun q => Prod.ext (Subtype.ext (hproj q.1 q.2))
        (hc.coord_chartBack hFr q.1.2 (hK q.1) q.2)
      continuous_toFun := (Continuous.subtype_mk (p := (· ∈ U))
        ((D.continuous_framesProj hFr).comp continuous_subtype_val)
          fun p : D.framesProj hFr ⁻¹' U => p.2).prodMk (hc.continuous_coord hFr hU hcc)
      continuous_invFun := Continuous.subtype_mk (hc.continuous_chartBack hFr hcc hK)
        fun q : U × Frame (StepSpace D.Index) => by
          show D.framesProj hFr _ ∈ U
          rw [hproj]
          exact q.1.2 }
  refine ⟨U, hU, hx₀, e, fun p => rfl, ?_⟩
  rintro ⟨p, hp⟩ u h
  induction p using Quotient.inductionOn' with
  | h q =>
    obtain ⟨k, a, ψ⟩ := q
    show hc.coord hFr (D.framesMk hFr k a (ψ.act u)) =
      (hc.coord hFr (D.framesMk hFr k a ψ)).act u
    rw [hc.coord_mk hFr hp, hc.coord_mk hFr hp, D.move_act]

/-- **The twisting of a datum.** -/
def twisting [CompactSpace G] :
    CompactOperatorBundle G (Conjugation G) (StepSpace D.Index) (D.Frames hFr) where
  proj := D.framesProj hFr
  continuous_proj := D.continuous_framesProj hFr
  act := D.framesAct hFr
  act_one p := by
    refine Quotient.inductionOn' p fun ⟨k, a, ψ⟩ => ?_
    exact congrArg (D.framesMk hFr k a) (Frame.act_one ψ)
  act_mul p u v := by
    refine Quotient.inductionOn' p fun ⟨k, a, ψ⟩ => ?_
    exact congrArg (D.framesMk hFr k a) (Frame.act_mul ψ u v)
  proj_act p u := by
    refine Quotient.inductionOn' p fun _ => ?_
    rfl
  exists_trivialization := D.exists_trivialization_frames hFr
  proj_smul g p := by
    refine Quotient.inductionOn' p fun ⟨k, a, ψ⟩ => ?_
    exact mul_smul g k (Conjugation.mk (hF.torusElement a))
  smul_act g p u := by
    refine Quotient.inductionOn' p fun _ => ?_
    rfl
  continuous_smul := D.continuous_smul_frames hFr

/-- The right action on a frame of the twisting. -/
theorem act_twisting [CompactSpace G] (k : G) (a : hF.alcoveSystem.alcove)
    (ψ : Frame (StepSpace D.Index))
    (u : unitary (StepSpace D.Index →L[ℂ] StepSpace D.Index)) :
    (D.twisting hFr).act (D.framesMk hFr k a ψ) u = D.framesMk hFr k a (ψ.act u) :=
  rfl

end TwistingDatum

end LieStrata
