/-
Planar isotopy and diffeomorphisms of tangles.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.IsotopicDrawings
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Loops
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.PictureRegions
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Strands

/-!
# Planar isotopy and diffeomorphisms of tangles

Every picture in standard form stands for a tangle of the planar operad. Two pictures are isotopic,
that is, related by the moves of planar isotopy, exactly when an orientation-preserving
diffeomorphism of the plane that fixes the boundary of the outer disc carries the tangle of one
picture onto the tangle of the other.

## Main definitions

* `FurtherNotions.PlanarIsotopy.IsRoundDrawing.diagram`: the discs and strings.
* `FurtherNotions.PlanarIsotopy.IsTangleMap`: a diffeomorphism carries one tangle onto another one.
* `FurtherNotions.PlanarIsotopy.tangleClass`: the class in the planar operad of the tangle of a picture.

## Main results

* `FurtherNotions.PlanarIsotopy.IsRoundDrawing.exists_isCutOut`: the tangle of a drawing with discs.
* `FurtherNotions.PlanarIsotopy.exists_isTangleOf`: the tangle of a picture.
* `FurtherNotions.PlanarIsotopy.IsCutOut.exists_isTangleMap`: a diffeomorphism that fixes the boundary
  of the unit disc carries tangles of isotopic pictures onto each other.
* `FurtherNotions.PlanarIsotopy.IsTangleOf.isotopic_iff`: isotopy of pictures and diffeomorphisms which
  fix the boundary of the outer disc.
* `FurtherNotions.PlanarIsotopy.isotopic_iff_tangleClass_eq`: isotopy of pictures and equality in the
  planar operad.
-/

open Set Metric Filter Topology ShadedPlanar
open PlanarAlgebra hiding Colour

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### The tangle of a picture exists

Discs about the vertices are cut out of a drawing of a picture. The strings, the shading and the
stars of the picture make a tangle of the planar operad out of the rest. -/

section Existence

variable {ι : Type} {X : ι → Colour} {Y : Colour} {T : Picture X Y} {v : ι → ℂ} {ρ : ι → ℝ}
  {S : Set ℂ} {n : ℕ} {C : CurveSystem}

/-- The homothety from the unit disc to a round disc. -/
theorem image_affineHomeomorph (c : ℂ) {r : ℝ} (hr : 0 < r) :
    PlaneDiffeo.affineHomeomorph 0 c r hr.ne' '' closedBall 0 1 = closedBall c r ∧
      PlaneDiffeo.affineHomeomorph 0 c r hr.ne' '' sphere 0 1 = sphere c r := by
  have h : ∀ z, PlaneDiffeo.affineHomeomorph 0 c r hr.ne' z = c + r * z := fun z => by
    rw [PlaneDiffeo.affineHomeomorph_apply, sub_zero, Complex.real_smul]
  constructor
  · ext p
    obtain ⟨z, rfl, -⟩ := IsSameDisc.exists_eq hr c p
    rw [← h, Homeomorph.injective _ |>.mem_set_image, h, mem_closedBall_zero_iff, mem_closedBall,
      IsSameDisc.dist_eq hr, mul_le_iff_le_one_right hr]
  · ext p
    obtain ⟨z, rfl, -⟩ := IsSameDisc.exists_eq hr c p
    rw [← h, Homeomorph.injective _ |>.mem_set_image, h, IsSameDisc.mem_sphere_iff hr]

/-- The centres of the discs of the tangle: the origin and the vertices. -/
def discCentre (v : ι → ℂ) (e : ι ≃ Fin n) : Fin (n + 1) → ℂ :=
  Fin.cons 0 (v ∘ e.symm)

/-- The radii of the discs of the tangle. -/
def discRadius (ρ : ι → ℝ) (e : ι ≃ Fin n) : Fin (n + 1) → ℝ :=
  Fin.cons 1 (ρ ∘ e.symm)

/-- The colours of the discs of the tangle. -/
def discColour (X : ι → Colour) (Y : Colour) (e : ι ≃ Fin n) : Fin (n + 1) → Colour :=
  Fin.cons Y (X ∘ e.symm)

/-- The boundary circles of the discs of the tangle. -/
theorem iUnion_sphere (v : ι → ℂ) (ρ : ι → ℝ) (e : ι ≃ Fin n) :
    ⋃ k, sphere (discCentre v e k) (discRadius ρ e k) = sphere 0 1 ∪ ⋃ i, sphere (v i) (ρ i) := by
  ext z
  rw [mem_iUnion, Fin.exists_fin_succ, mem_union, ← e.symm.surjective.iUnion_comp, mem_iUnion]
  rfl

namespace IsRoundDrawing

variable (h : IsRoundDrawing T v ρ S) (e : ι ≃ Fin n)
include h

/-- The radii of the discs of the tangle are positive. -/
theorem discRadius_pos : ∀ k, 0 < discRadius ρ e k :=
  Fin.cases one_pos fun _ => h.pos _

/-- The number of marked points of a disc of the tangle. -/
theorem ncard_marks : ∀ k, (S ∩ sphere (discCentre v e k) (discRadius ρ e k)).ncard =
    2 * (discColour X Y e k).2 :=
  Fin.cases h.ncard_inter_unit_sphere fun _ => h.ncard_inter_sphere _

/-- The boundary circles belong to the boundary of the rest of the unit disc. -/
theorem sphere_subset_closure_punctured : ∀ k,
    sphere (discCentre v e k) (discRadius ρ e k) ⊆ closure (punctured v ρ) :=
  have : Finite ι := .of_equiv _ e.symm
  Fin.cases h.sphere_zero_subset_closure fun _ => h.sphere_subset_closure _

/-- A point of the boundary circle of a disc next to a white region. On its left there is no marked
point or, if the picture has a shaded region on the left, one. -/
theorem exists_white : ∀ k, (discColour X Y e k).2 ≠ 0 →
    ∃ z ∈ sphere (discCentre v e k) (discRadius ρ e k) \ S, (discCentre v e k).im < z.im ∧
      {a ∈ S ∩ sphere (discCentre v e k) (discRadius ρ e k) | a.re < z.re}.ncard =
        (discColour X Y e k).1.toNat ∧ ¬IsShadedAt Y.1 S z := by
  have hle : ∀ c : Colour, c.2 ≠ 0 → c.1.toNat ≤ 2 * c.2 := fun c hc => by
    have := c.1.toNat_le
    omega
  have hwhite : ∀ b : Bool, shade b b.toNat ≠ true := by decide
  refine Fin.cases (fun hY => ?_) fun k hk => ?_
  · obtain ⟨z, hz, hzS, him, hcard, hleft⟩ := h.exists_gap (hle Y hY)
    refine ⟨z, ⟨hz, hzS⟩, (one_half_pos (α := ℝ)).trans him, hcard, fun hsh => ?_⟩
    obtain ⟨y, hy, hy'⟩ := (hsh.and self_mem_nhdsWithin).exists
    rw [hleft y (him.trans hy').le] at hy
    exact hwhite _ hy
  · have h1 := hle _ hk
    exact ⟨_, (h.gapDir_spec h1).1, (h.gapDir_spec h1).2.1, (h.gapDir_spec h1).2.2, fun hsh =>
      hwhite _ ((h.isShadedAt_gap _ h1).1 hsh)⟩

open ComplexConjugate in
/-- The strings cross the boundary circles of the discs. -/
theorem transversal (hC : C.support = S ∩ holed v ρ) (x : Fin C.m × Bool) : ∀ k,
    C.endpoint x ∈ sphere (discCentre v e k) (discRadius ρ e k) →
      (conj (C.endpoint x - discCentre v e k) *
        deriv (C.curve (.inl x.1)) (bif x.2 then 1 else 0)).re ≠ 0 := by
  refine Fin.cases (fun hx => ?_) fun k hx => h.transversal_disc hC hx
  have h1 := h.transversal_unit hC hx
  rwa [← sub_zero (C.endpoint x)] at h1

/-- The discs and strings of the tangle of a picture. -/
def diagram (hC : C.support = S ∩ holed v ρ)
    (hE : BijOn C.endpoint univ (S ∩ (sphere 0 1 ∪ ⋃ i, sphere (v i) (ρ i)))) : PlanarDiagram :=
  have hfin (k : Fin (n + 1)) : (S ∩ sphere (discCentre v e k) (discRadius ρ e k)).Finite := by
    refine (hE.image_eq ▸ finite_univ.image C.endpoint).subset ?_
    rw [← iUnion_sphere v ρ e]
    exact inter_subset_inter_right _
      (subset_iUnion (fun k => sphere (discCentre v e k) (discRadius ρ e k)) k)
  { n := n
    chart k := PlaneDiffeo.affineHomeomorph 0 (discCentre v e k) (discRadius ρ e k)
      (h.discRadius_pos e k).ne'
    chart_diffeo k := isOrientedDiffeo_iff.2
      (PlaneDiffeo.isOrientedDiffeo_affineHomeomorph _ _ (h.discRadius_pos e k))
    chart_zero := Homeomorph.ext fun z => by
      simp [PlaneDiffeo.affineHomeomorph_apply, discCentre, discRadius]
    inside k := by
      rw [(image_affineHomeomorph _ (h.discRadius_pos e _)).1]
      exact fun z hz => mem_ball_zero_iff.2 (h.norm_lt_one hz)
    disjoint k l hkl := by
      simp only [(image_affineHomeomorph _ (h.discRadius_pos e _)).1]
      have h1 : ∀ i, closedBall (v i) (ρ i) ⊆ closedBall (v i) (2 * ρ i) := fun i =>
        closedBall_subset_closedBall (by linarith [h.pos i])
      exact (h.disjoint (e.symm.injective.ne hkl)).mono (h1 _) (h1 _)
    colour k := (discColour X Y e k).2
    marks k := (hfin k).toFinset
    card_marks k := by rw [← ncard_eq_toFinset_card _ (hfin k), h.ncard_marks]
    marks_sub k := by
      rw [(image_affineHomeomorph _ (h.discRadius_pos e _)).2, Finite.coe_toFinset]
      exact inter_subset_right
    curves := C
    interior := by
      rintro z ⟨hz, hz'⟩
      rw [hC] at hz
      rw [← image_univ, hE.image_eq] at hz'
      simp only [(image_affineHomeomorph _ (h.discRadius_pos e _)).1]
      refine ⟨mem_ball.2 (lt_of_le_of_ne hz.2.1 fun h1 => hz' ⟨hz.1, Or.inl h1⟩), fun h1 => ?_⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 h1
      rcases (mem_closedBall.1 hk).lt_or_eq with h2 | h2
      · exact hz.2.2 (mem_iUnion_of_mem (e.symm k) h2)
      · exact hz' ⟨hz.1, Or.inr (mem_iUnion_of_mem (e.symm k) h2)⟩
    transversal x k hx := by
      have hr := h.discRadius_pos e k
      rw [(image_affineHomeomorph _ hr).2] at hx
      have h1 := h.transversal e hC x k hx
      have h2 : HasFDerivAt (PlaneDiffeo.affineHomeomorph 0 (discCentre v e k) (discRadius ρ e k)
          hr.ne').symm ((discRadius ρ e k)⁻¹ • ContinuousLinearMap.id ℝ ℂ) (C.endpoint x) :=
        (((hasFDerivAt_id _).sub_const _).const_smul _).const_add 0
      have h3 : (PlaneDiffeo.affineHomeomorph 0 (discCentre v e k) (discRadius ρ e k)
          hr.ne').symm (C.endpoint x) = (discRadius ρ e k)⁻¹ • (C.endpoint x - discCentre v e k) :=
        zero_add _
      rw [h2.fderiv, h3, smul_apply, ContinuousLinearMap.id_apply, Complex.real_smul,
        Complex.real_smul, map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul]
      exact mul_ne_zero (mul_pos (inv_pos.2 hr) (inv_pos.2 hr)).ne' h1
    ends := by
      convert hE using 1
      rw [← iUnion_sphere v ρ e, inter_iUnion]
      ext z
      simp }

/-- **A tangle of the planar operad is cut out of every drawing of a picture with discs.** -/
theorem exists_isCutOut : ∃ R, IsCutOut T e v ρ S R := by
  classical
  have hfin : Finite ι := .of_equiv _ e.symm
  have hσ : IsShaded X Y.1 T.word := (valid_iff.1 T.valid).2
  obtain ⟨C, hC, hE⟩ := h.exists_curveSystem
  set D := h.diagram e hC hE with hD
  have hdisc : ∀ k, D.disc k = closedBall (discCentre v e k) (discRadius ρ e k) := fun k =>
    (image_affineHomeomorph _ (h.discRadius_pos e k)).1
  have hsphere : ∀ k, D.chart k '' sphere 0 1 = sphere (discCentre v e k) (discRadius ρ e k) :=
    fun k => (image_affineHomeomorph _ (h.discRadius_pos e k)).2
  have hmarks : ∀ k, (D.marks k : Set ℂ) = S ∩ sphere (discCentre v e k) (discRadius ρ e k) :=
    fun k => Finite.coe_toFinset _
  have hO : D.complement = punctured v ρ \ S := by
    have h1 : ⋃ k : Fin D.n, D.disc k.succ = ⋃ i, closedBall (v i) (ρ i) :=
      (iUnion_congr fun k => hdisc _).trans
        (e.symm.surjective.iUnion_comp fun i => closedBall (v i) (ρ i))
    have h2 : D.curves.support = S ∩ holed v ρ := hC
    ext a
    rw [PlanarDiagram.complement, h1, h2, punctured]
    constructor
    · rintro ⟨ha, ha'⟩
      refine ⟨⟨ha, fun h3 => ha' (Or.inr h3)⟩, fun h3 => ha' (Or.inl ⟨h3, ball_subset_closedBall ha,
        fun h4 => ha' (Or.inr (iUnion_mono (fun i => ball_subset_closedBall) h4))⟩)⟩
    · rintro ⟨⟨ha, ha'⟩, haS⟩
      exact ⟨ha, fun h3 => h3.elim (fun h4 => haS h4.1) ha'⟩
  have hdisj : Disjoint D.complement S := hO ▸ disjoint_sdiff_left
  choose! z hz him hcard hwhite using h.exists_white e
  have hI : ∀ k, D.chart k '' sphere 0 1 \ ↑(D.marks k) =
      sphere (discCentre v e k) (discRadius ρ e k) \ S := fun k => by
    rw [hsphere, hmarks, inter_comm, sdiff_self_inter]
  refine ⟨⟨D, {a ∈ D.complement | IsShadedAt Y.1 S a}, fun a ha => ha.1, fun x hx y hy => ?_,
    fun x hx y hy hne hxy => ?_, fun k => if D.colour k = 0 then ∅ else
      connectedComponentIn (D.chart k '' sphere 0 1 \ ↑(D.marks k)) (z k), fun k hk => if_pos hk,
    fun k hk => ?_⟩, ?_⟩
  · exact ⟨connectedComponentIn_subset _ _ hy, (h.isDrawing.isShadedAt_iff hσ hdisj hy).1 hx.2⟩
  · obtain ⟨q, hqx, hqy⟩ := hxy
    obtain ⟨W, hW, h1⟩ := h.exists_region q
    obtain ⟨a, haW, ha⟩ := mem_closure_iff_nhds.1 hqx W hW
    obtain ⟨b, hbW, hb⟩ := mem_closure_iff_nhds.1 hqy W hW
    have h2 : ¬(IsShadedAt Y.1 S x ↔ IsShadedAt Y.1 S y) := fun h2 => by
      refine hne ?_
      rw [connectedComponentIn_eq ha, connectedComponentIn_eq hb]
      rw [hO] at ha hb ⊢
      refine connectedComponentIn_eq (h1 a haW b hbW (connectedComponentIn_subset _ _ ha)
        (connectedComponentIn_subset _ _ hb) ?_)
      rw [← hO] at ha hb
      exact (h.isDrawing.isShadedAt_iff hσ hdisj ha).symm.trans
        (h2.trans (h.isDrawing.isShadedAt_iff hσ hdisj hb))
    have h3 : ∀ a ∈ D.complement, a ∈ {a ∈ D.complement | IsShadedAt Y.1 S a} ↔
        IsShadedAt Y.1 S a := fun a ha => and_iff_right ha
    rw [h3 x hx, h3 y hy]
    tauto
  · have hk' : (discColour X Y e k).2 ≠ 0 := hk
    rw [if_neg hk]
    refine ⟨⟨z k, hI k ▸ hz k hk', rfl⟩, ?_⟩
    rw [hI, hO]
    have h1 : connectedComponentIn (sphere (discCentre v e k) (discRadius ρ e k) \ S) (z k) ⊆
        closure (punctured v ρ) \ S := fun a ha =>
      have h2 := connectedComponentIn_subset _ _ ha
      ⟨h.sphere_subset_closure_punctured e k h2.1, h2.2⟩
    obtain ⟨x, hx, h2, h3⟩ := h.exists_region_of_isPreconnected
      isPreconnected_connectedComponentIn h1 (mem_connectedComponentIn (hz k hk'))
    exact ⟨x, ⟨hx, fun h4 => hwhite k hk' (h2.1 h4.2)⟩, h3⟩
  have hz' : ∀ k, (discColour X Y e k).2 ≠ 0 →
      z k ∈ (if D.colour k = 0 then ∅ else
        connectedComponentIn (D.chart k '' sphere 0 1 \ ↑(D.marks k)) (z k)) ∧
      {a ∈ D.marks k | a.re < (z k).re}.card = (discColour X Y e k).1.toNat := fun k hk => by
    have h1 : D.colour k ≠ 0 := hk
    rw [if_neg h1, ← hcard k hk, ← ncard_coe_finset, Finset.coe_filter]
    exact ⟨mem_connectedComponentIn (hI k ▸ hz k hk),
      congrArg ncard (ext fun a => and_congr_left fun _ => Set.ext_iff.1 (hmarks k) a)⟩
  have hcons : ∀ i, discCentre v e (e i).succ = v i ∧ discRadius ρ e (e i).succ = ρ i ∧
      discColour X Y e (e i).succ = X i := fun i => by
    simp [discCentre, discRadius, discColour]
  refine ⟨⟨h, rfl, hC, fun a ha => and_iff_right ha, fun i j hj => ?_⟩, fun i j hj hX => ?_,
    fun hY => ⟨z 0, (hz' 0 hY).1, him 0 hY, (hz' 0 hY).2⟩⟩
  · obtain rfl : j = (e i).succ := Fin.ext hj
    exact (hdisc _).trans (by rw [(hcons i).1, (hcons i).2.1])
  · obtain rfl : j = (e i).succ := Fin.ext hj
    have hX' : (discColour X Y e (e i).succ).2 ≠ 0 := by rwa [(hcons i).2.2]
    refine ⟨_, (hz' _ hX').1, ?_, (hz' _ hX').2.trans ?_⟩
    · rw [← (hcons i).1]
      exact him _ hX'
    · rw [(hcons i).2.2]

end IsRoundDrawing

/-- **Every picture stands for a tangle of the planar operad.** -/
theorem exists_isTangleOf (T : Picture X Y) (e : ι ≃ Fin n) : ∃ R, IsTangleOf T e R :=
  have ⟨v, ρ, S, h⟩ := exists_isRoundDrawing T
  have ⟨R, hR⟩ := h.exists_isCutOut e
  ⟨R, v, ρ, S, hR⟩

end Existence

/-! ### Tangles of isotopic pictures -/

section Invariant

variable {ι : Type} {X : ι → Colour} {Y : Colour} {n : ℕ} {T T' : Picture X Y} {e : ι ≃ Fin n}
  {v v' : ι → ℂ} {ρ ρ' : ι → ℝ} {S S' : Set ℂ} {R R' : PlanarTangle}

/-- The orientation-preserving diffeomorphism `φ` of the plane carries the tangle `R` onto the
tangle `R'`. Two tangles are equivalent when there is such a diffeomorphism. -/
def IsTangleMap (R R' : PlanarTangle) (φ : ℂ ≃ₜ ℂ) : Prop :=
  IsOrientedDiffeo φ ∧ φ '' closedBall 0 1 = closedBall 0 1 ∧ R.diagram.n = R'.diagram.n ∧
    (∀ (j : Fin (R.diagram.n + 1)) (j' : Fin (R'.diagram.n + 1)), (j : ℕ) = j' →
      φ '' R.diagram.disc j = R'.diagram.disc j' ∧ R.diagram.colour j = R'.diagram.colour j' ∧
        φ '' ↑(R.diagram.marks j) = ↑(R'.diagram.marks j') ∧ φ '' R.star j = R'.star j') ∧
    φ '' R.diagram.curves.support = R'.diagram.curves.support ∧ φ '' R.black = R'.black

/-- Two tangles are equivalent exactly when some diffeomorphism carries one onto the other. -/
theorem equiv_iff_exists_isTangleMap : R.Equiv R' ↔ ∃ φ, IsTangleMap R R' φ :=
  Iff.rfl

/-- A homeomorphism that carries a disc onto another one, and its boundary circle in the obvious
way, carries its marked points and its star onto the corresponding ones. -/
theorem IsSameDisc.image_eq {j : Fin (R.diagram.n + 1)} {j' : Fin (R'.diagram.n + 1)} {c c' : ℂ}
    {r r' : ℝ} (h : IsSameDisc R R' j j' c c' r r') {φ : ℂ ≃ₜ ℂ}
    (hd : φ '' closedBall c r = closedBall c' r')
    (hφ : ∀ z ∈ sphere (0 : ℂ) 1, φ (c + r * z) = c' + r' * z)
    (hs : φ '' R.diagram.curves.support = R'.diagram.curves.support) :
    φ '' R.diagram.disc j = R'.diagram.disc j' ∧ R.diagram.colour j = R'.diagram.colour j' ∧
      φ '' ↑(R.diagram.marks j) = ↑(R'.diagram.marks j') ∧ φ '' R.star j = R'.star j' := by
  have hm : φ '' ↑(R.diagram.marks j) = ↑(R'.diagram.marks j') := by
    rw [coe_marks, coe_marks, image_inter φ.injective, hs, image_sphere h.pos h.disc_eq,
      image_sphere h.pos' h.disc_eq', ← frontier_closedBall c h.pos.ne', φ.image_frontier, hd,
      frontier_closedBall c' h.pos'.ne']
  have hc := StarTensor.colour_eq_of_marks hm
  refine ⟨by rw [h.disc_eq, hd, h.disc_eq'], hc, hm, ?_⟩
  obtain ⟨σ, -, hσ, -, -, hσs⟩ := h.exists_similarity_image hc
  rw [← hσs]
  refine image_congr fun p hp => ?_
  have h1 := (star_eq R hp).1.1
  rw [image_sphere h.pos h.disc_eq] at h1
  obtain ⟨z, rfl, -⟩ := exists_eq h.pos c p
  rw [hσ, hφ z ((mem_sphere_iff h.pos).1 h1)]

namespace IsDiagramCutOut

variable {D D' : PlanarDiagram} {B B' : Set ℂ}

/-- The complement of the discs and strings that are cut out of a drawing. -/
theorem complement_eq (h : IsDiagramCutOut T e v ρ S D B) :
    D.complement = ball 0 1 \ (S ∪ ⋃ i, closedBall (v i) (ρ i)) := by
  have hd : ⋃ k : Fin D.n, D.disc k.succ = ⋃ i, closedBall (v i) (ρ i) := by
    refine subset_antisymm (iUnion_subset fun k => ?_) (iUnion_subset fun i => ?_)
    · refine subset_iUnion_of_subset (e.symm (k.cast h.card_eq)) (h.disc_eq _ _ ?_).subset
      rw [e.apply_symm_apply]
      rfl
    · exact subset_iUnion_of_subset ((e i).cast h.card_eq.symm) (h.disc_eq i _ rfl).superset
  rw [PlanarDiagram.complement, hd, h.support_eq]
  ext z
  refine and_congr_right fun hz => not_congr ?_
  constructor
  · rintro (hz' | hz')
    · exact Or.inl hz'.1
    · exact Or.inr hz'
  · rintro (hz' | hz')
    · by_cases hi : z ∈ ⋃ i, closedBall (v i) (ρ i)
      · exact Or.inr hi
      · exact Or.inl ⟨hz', ball_subset_closedBall hz, fun h => hi (iUnion_mono (fun i =>
          ball_subset_closedBall) h)⟩
    · exact Or.inr hz'

/-- **Isotopic pictures are diffeomorphic**: a diffeomorphism that fixes all points outside the open
unit disc carries strings, discs and shading onto those of the other picture. -/
theorem exists_image_eq (h : IsDiagramCutOut T e v ρ S D B)
    (h' : IsDiagramCutOut T' e v' ρ' S' D' B') (hB : B ⊆ D.complement) (hB' : B' ⊆ D'.complement)
    (hT : Isotopic T T') : ∃ φ, IsOrientedDiffeo φ ∧ (∀ z, 1 ≤ ‖z‖ → φ z = z) ∧
      φ '' D.curves.support = D'.curves.support ∧ φ '' B = B' ∧
      ∀ i, φ '' closedBall (v i) (ρ i) = closedBall (v' i) (ρ' i) ∧
        ∀ z : ℂ, ‖z‖ ≤ 1 → φ (v i + ρ i * z) = v' i + ρ' i * z := by
  obtain ⟨φ, hφ, hφ1, hS, hd⟩ := h.exists_image_eq_of_isotopic hT h'.toIsRoundDrawing
  obtain ⟨hb, hb'⟩ := image_ball_of_forall_eq hφ1
  refine ⟨φ, hφ, hφ1, ?_, ?_, hd⟩
  · rw [h.support_eq, h'.support_eq, image_inter φ.injective, hS,
      h.image_holed h'.toHasRoundDiscs hb' fun i => (hd i).1]
  have hcompl : φ '' D.complement = D'.complement := by
    rw [h.complement_eq, h'.complement_eq, image_sdiff φ.injective, image_union, image_iUnion, hb,
      hS]
    simp_rw [(hd _).1]
  have hI : -Complex.I ∉ S := fun hI => (h.isDrawing.below (-Complex.I) (by norm_num)).1 hI
  ext p
  obtain ⟨p, rfl⟩ := φ.surjective p
  have hmem : φ p ∈ D'.complement ↔ p ∈ D.complement := by
    rw [← hcompl, φ.injective.mem_set_image]
  rw [φ.injective.mem_set_image]
  by_cases hp : p ∈ D.complement
  · have hpS : p ∉ S := fun hpS => by
      rw [h.complement_eq] at hp
      exact hp.2 (Or.inl hpS)
    rw [h.mem_black p hp, h'.mem_black _ (hmem.2 hp)]
    refine h.isDrawing.isShadedAt_apply_iff h'.isDrawing (valid_iff.1 T.valid).2
      (valid_iff.1 T'.valid).2 hS (fun i _ => ⟨T.mem i, by simpa using (hd i).2 0⟩) hI ?_ hpS
    rw [hφ1 _ (by simp), h.isDrawing.isShadedAt_of_im_lt (by norm_num),
      h'.isDrawing.isShadedAt_of_im_lt (by norm_num)]
  · exact iff_of_false (fun h => hp (hB h)) fun h => hp (hmem.1 (hB' h))

end IsDiagramCutOut

/-- **Tangles of isotopic pictures are diffeomorphic**, by a diffeomorphism of the unit disc that
fixes the points of its boundary. -/
theorem IsCutOut.exists_isTangleMap (h : IsCutOut T e v ρ S R) (h' : IsCutOut T' e v' ρ' S' R')
    (hT : Isotopic T T') : ∃ φ, IsTangleMap R R' φ ∧ ∀ z, 1 ≤ ‖z‖ → φ z = z := by
  obtain ⟨φ, hφ, hφ1, hsupp, hblack, hd⟩ := h.exists_image_eq h'.toIsDiagramCutOut R.black_sub
    R'.black_sub hT
  have hb := (image_ball_of_forall_eq hφ1).2
  refine ⟨φ, ⟨hφ, hb, h.card_eq.trans h'.card_eq.symm, fun j j' hj => ?_, hsupp, hblack⟩, hφ1⟩
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · obtain rfl : j = 0 := Fin.ext h0
    obtain rfl : j' = 0 := Fin.ext hj.symm
    exact (h.isSameDisc_zero h').image_eq hb (fun z hz => by
      simpa using hφ1 z (mem_sphere_zero_iff_norm.1 hz).ge) hsupp
  · obtain ⟨i, hi⟩ : ∃ i, (e i : ℕ) = j - 1 := by
      have h1 : (j : ℕ) < n + 1 := j.2.trans_eq (congrArg (· + 1) h.card_eq)
      exact ⟨e.symm ⟨j - 1, by omega⟩, by rw [e.apply_symm_apply]⟩
    exact (h.isSameDisc h' (i := i) (by omega) (by omega)).image_eq (hd i).1 (fun z hz =>
      (hd i).2 z (mem_sphere_zero_iff_norm.1 hz).le) hsupp

end Invariant

/-! ### Planar isotopy and diffeomorphisms of tangles

Every picture in standard form stands for a tangle of the planar operad. Two pictures are isotopic,
that is, related by the moves of planar isotopy, exactly when an orientation-preserving
diffeomorphism of the plane that fixes the boundary of the outer disc carries the tangle of one
picture onto the tangle of the other. -/

section Tangles

variable {ι : Type} {X : ι → Colour} {Y : Colour} {n : ℕ} {T T' : Picture X Y} {e : ι ≃ Fin n}
  {R R' : PlanarTangle}

namespace IsTangleOf

/-- Pictures with equivalent tangles are isotopic. -/
theorem isotopic_of_equiv (h : IsTangleOf T e R) (h' : IsTangleOf T' e R') (hR : R.Equiv R') :
    Isotopic T T' := by
  obtain ⟨v, ρ, S, h⟩ := h
  obtain ⟨v', ρ', S', h'⟩ := h'
  obtain ⟨φ, hφ⟩ := h.exists_isPictureMap h' hR
  obtain ⟨r, hr, hr'⟩ := hφ.exists_carries h.toIsRoundDrawing h'.toIsRoundDrawing
  exact isotopic_iff.2 (isoIn_of_carries (valid_iff.1 T.valid).1 (valid_iff.1 T'.valid).1 T.nodup
    T'.nodup (fun i => iff_of_true (T.mem i) (T'.mem i)) hr hr')

/-- **Planar isotopy of pictures in standard form is planar isotopy of tangles**: two pictures are
isotopic exactly when an orientation-preserving diffeomorphism of the plane that fixes all points of
the unit circle carries the tangle of one picture onto the tangle of the other. -/
theorem isotopic_iff (h : IsTangleOf T e R) (h' : IsTangleOf T' e R') :
    Isotopic T T' ↔ ∃ φ, IsTangleMap R R' φ ∧ ∀ z ∈ sphere (0 : ℂ) 1, φ z = z := by
  refine ⟨fun hT => ?_, fun ⟨φ, hφ, _⟩ => h.isotopic_of_equiv h' ⟨φ, hφ⟩⟩
  obtain ⟨v, ρ, S, h⟩ := h
  obtain ⟨v', ρ', S', h'⟩ := h'
  obtain ⟨φ, hφ, hφ1⟩ := h.exists_isTangleMap h' hT
  exact ⟨φ, hφ, fun z hz => hφ1 z (mem_sphere_zero_iff_norm.1 hz).ge⟩

/-- Two pictures are isotopic exactly when their tangles are equivalent. -/
theorem isotopic_iff_equiv (h : IsTangleOf T e R) (h' : IsTangleOf T' e R') :
    Isotopic T T' ↔ R.Equiv R' := by
  refine ⟨fun hT => ?_, h.isotopic_of_equiv h'⟩
  obtain ⟨φ, hφ, -⟩ := (h.isotopic_iff h').1 hT
  exact equiv_iff_exists_isTangleMap.2 ⟨φ, hφ⟩

end IsTangleOf

/-- Tangles have one class in the planar operad exactly when they are equivalent. -/
theorem mk_eq_iff : (Quot.mk _ R : PlanarOperad) = Quot.mk _ R' ↔ R.Equiv R' := by
  refine Equivalence.quot_mk_eq_iff ⟨fun R => ?_, fun {R R'} h => ?_, fun {R R' R''} h h' => ?_⟩
    R R'
  · refine ⟨Homeomorph.refl ℂ, isOrientedDiffeo_iff.2 .refl, Set.image_id _, rfl, fun i j hij => ?_,
      Set.image_id _, Set.image_id _⟩
    obtain rfl := Fin.ext hij
    exact ⟨Set.image_id _, rfl, Set.image_id _, Set.image_id _⟩
  · obtain ⟨φ, hφ, hB, hn, hi, hs, hb⟩ := h
    have h1 : ∀ {s t : Set ℂ}, φ '' s = t → φ.symm '' t = s := fun {s t} h => by
      rw [← h, ← Set.image_comp, φ.symm_comp_self, Set.image_id]
    exact ⟨φ.symm, isOrientedDiffeo_iff.2 (isOrientedDiffeo_iff.1 hφ).symm, h1 hB, hn.symm,
      fun i j hij => ⟨h1 (hi j i hij.symm).1, (hi j i hij.symm).2.1.symm,
        h1 (hi j i hij.symm).2.2.1, h1 (hi j i hij.symm).2.2.2⟩, h1 hs, h1 hb⟩
  · obtain ⟨φ, hφ, hB, hn, hi, hs, hb⟩ := h
    obtain ⟨ψ, hψ, hB', hn', hi', hs', hb'⟩ := h'
    have h1 : ∀ {s t u : Set ℂ}, φ '' s = t → ψ '' t = u → φ.trans ψ '' s = u := fun h h' => by
      rw [← h', ← h, ← Set.image_comp]
      rfl
    refine ⟨φ.trans ψ, isOrientedDiffeo_iff.2 ((isOrientedDiffeo_iff.1 hφ).trans
      (isOrientedDiffeo_iff.1 hψ)), h1 hB hB', hn.trans hn', fun i j hij => ?_, h1 hs hs',
      h1 hb hb'⟩
    have h2 := hi i ⟨i, i.2.trans_eq (congrArg (· + 1) hn)⟩ rfl
    have h3 := hi' ⟨i, i.2.trans_eq (congrArg (· + 1) hn)⟩ j hij
    exact ⟨h1 h2.1 h3.1, h2.2.1.trans h3.2.1, h1 h2.2.2.1 h3.2.2.1, h1 h2.2.2.2 h3.2.2.2⟩

/-- The class in the planar operad of the tangles of the picture `T`, the disc `i` being the disc
number `e i`. -/
def tangleClass (T : Picture X Y) (e : ι ≃ Fin n) : PlanarOperad :=
  Quot.mk _ (exists_isTangleOf T e).choose

/-- All tangles of a picture have the same class. -/
theorem tangleClass_eq (h : IsTangleOf T e R) : tangleClass T e = Quot.mk _ R :=
  mk_eq_iff.2 (((exists_isTangleOf T e).choose_spec.isotopic_iff_equiv h).1 (.refl T))

/-- **Two pictures are isotopic exactly when their tangles are equal in the planar operad.** -/
theorem isotopic_iff_tangleClass_eq (e : ι ≃ Fin n) :
    Isotopic T T' ↔ tangleClass T e = tangleClass T' e :=
  ((exists_isTangleOf T e).choose_spec.isotopic_iff_equiv
    (exists_isTangleOf T' e).choose_spec).trans mk_eq_iff.symm

end Tangles

end FurtherNotions.PlanarIsotopy
