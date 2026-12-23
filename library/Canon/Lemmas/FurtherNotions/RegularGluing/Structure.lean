/-
The hyperbolic structure of a regular gluing.
-/
import Canon.Lemmas.Coxeter.ArtinKPiOne.TwoDim.Triangle
import Canon.Lemmas.KnotResurgence.FigureEightCusp
import Canon.Lemmas.KnotResurgence.IdealDeveloping.Develop
import Canon.Lemmas.FurtherTheorems.FigureEightComplement.Volume
import Canon.Lemmas.FurtherNotions.RegularGluing.Developing

/-!
# The hyperbolic structure of a regular gluing

When six tetrahedra lie around each edge, regular ideal tetrahedra give the space of an oriented
ideal triangulation a complete hyperbolic structure of finite volume.

## Main definitions

* `FurtherNotions.RegularGluing.regularDecoration`: null vectors at the vertices of regular tetrahedra.

## Main results

* `FurtherNotions.RegularGluing.IsRegular.exists_isDevelopment`
-/

noncomputable section

open Equiv Hyperbolic Hyperbolic.UpperHalfSpace TuraevViro TuraevViro.GluedTetrahedra
open TuraevViro.IdealDeveloping Topology
open TuraevViro.GluedTetrahedra.FigureEightCusp (ω)
open FurtherTheorems.FigureEight (form frame coord coord_injective form_coord sum_coord_pos
  exists_pos_pos pairing_frame frame_coord continuous_coord body body_eq)
open _root_.UpperHalfSpace (minkowskiPairing minkowskiPairing_smul_left minkowskiPairing_smul_right
  minkowskiPairing_sum_left minkowskiPairing_sum_right)

namespace FurtherNotions.RegularGluing

/-- A complete structure from its projection. -/
theorem exists_structure {X : Type*} [TopologicalSpace X]
    {Γ : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
    (free : ∀ g ∈ Γ, ∀ p : Hyperbolic.UpperHalfSpace, g p = p → g = 1)
    (finite : ∀ (c : Hyperbolic.UpperHalfSpace) (r : ℝ),
      {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace |
        g ∈ Γ ∧ (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite)
    {D : Hyperbolic.UpperHalfSpace → X} (hD : IsQuotientMap D)
    (hfib : ∀ p q, D p = D q ↔ ∃ g ∈ Γ, g q = p) :
    ∃ S : CompleteStructure X, S.Γ = Γ ∧ S.proj = D := by
  have hrel : ∀ p q, MulAction.orbitRel Γ Hyperbolic.UpperHalfSpace p q ↔ D p = D q := fun p q =>
    (hfib p q).trans ⟨fun ⟨g, hg, h⟩ => ⟨⟨g, hg⟩, h⟩, fun ⟨g, h⟩ => ⟨g.1, g.2, h⟩⟩ |>.symm
  let f : MulAction.orbitRel.Quotient Γ Hyperbolic.UpperHalfSpace → X :=
    Quotient.lift D fun p q h => (hrel p q).1 h
  have hf : Function.Bijective f :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun p q h => Quotient.sound ((hrel p q).2 h),
      fun x => let ⟨p, hp⟩ := hD.surjective x; ⟨Quotient.mk _ p, hp⟩⟩
  let e := Equiv.ofBijective f hf
  have he : ∀ p, e.symm (D p) = Quotient.mk _ p := fun p => e.symm_apply_apply (Quotient.mk _ p)
  exact ⟨⟨Γ, free, finite, ⟨e.symm, hD.continuous_iff.2 (continuous_quotient_mk'.congr fun p =>
    (he p).symm), hD.continuous.quotient_lift _⟩⟩, rfl, rfl⟩

variable {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}

/-- The null vectors at the vertices of a regular ideal tetrahedron, scaled to equal pairings. -/
theorem pairing_nullVector (a b : Fin 4) :
    minkowskiPairing (√3 • nullVector (idealVertices ω a)) (√3 • nullVector (idealVertices ω b)) =
      if a = b then 0 else 3 / 2 := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [minkowskiPairing_smul_left, minkowskiPairing_smul_right, ← mul_assoc, h]
  fin_cases a <;> fin_cases b <;> simp [idealVertices, ω, Complex.normSq_apply] <;> nlinarith

variable (T) in
/-- The decoration of all tetrahedra of a gluing by regular ideal tetrahedra. -/
def regularDecoration : FittedDecoration T fun _ => ω where
  scale _ _ := √3
  scale_pos _ _ := Real.sqrt_pos.2 (by norm_num)
  im_pos _ := div_pos (Real.sqrt_pos.2 (by norm_num)) two_pos
  pairing_eq f b c _ _ := by
    simp only [pairing_nullVector, EmbeddingLike.apply_eq_iff_eq]

/-- An isometry carries the straightened tetrahedra to the first one of the tessellation. -/
theorem exists_coord_straighten (t₀ : T.Tet) :
    ∃ g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace, ∀ t x, ∃ c : ℝ, 0 < c ∧
      coord (g (straighten ((regularDecoration T).isDecoration t) x)) = c • weight x := by
  let B := basisOfLinearIndependentOfCardEqFinrank
    ((regularDecoration T).linearIndependent_vec t₀) (by simp)
  have hB : ∀ a, B a = √3 • nullVector (idealVertices ω a) := fun a => by
    simp [B, FittedDecoration.vec, regularDecoration]
  have hv : ∀ t x, ∃ c : ℝ, 0 < c ∧ B.equivFun (sheetVector
      (straighten ((regularDecoration T).isDecoration t) x)) = c • weight x := fun t x => by
    refine ⟨_, inv_pos.2 (Real.sqrt_pos.2
      (combination_sq_pos ((regularDecoration T).isDecoration t) x)), ?_⟩
    have h : combination ((regularDecoration T).vec t) x = ∑ a, weight x a • B a := by
      simp only [hB]
      rfl
    rw [sheetVector_straighten, map_smul]
    nth_rw 3 [h]
    rw [← B.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
  have hL : ∀ X Y, minkowskiPairing (frame (B.equivFun X)) (frame (B.equivFun Y)) =
      minkowskiPairing X Y := fun X Y => by
    have hp : ∀ a b, minkowskiPairing (B a) (B b) = if a = b then 0 else 3 / 2 := fun a b => by
      rw [hB, hB, pairing_nullVector]
    conv_rhs => rw [← B.sum_equivFun X, ← B.sum_equivFun Y]
    simp only [minkowskiPairing_sum_left, minkowskiPairing_sum_right, minkowskiPairing_smul_left,
      minkowskiPairing_smul_right, hp]
    simp [pairing_frame, Fin.sum_univ_four]
    ring
  have h0 : 0 < frame (B.equivFun (sheetVector
      (straighten ((regularDecoration T).isDecoration t₀) middle))) 0 := by
    obtain ⟨c, hc, h⟩ := hv t₀ middle
    rw [h]
    simp [frame, weight, middle]
    positivity
  obtain ⟨g, hg⟩ := exists_isometryEquiv_linearOf_eq
    (L := frame.toLinearMap ∘ₗ B.equivFun.toLinearMap) hL h0
  refine ⟨g, fun t x => ?_⟩
  obtain ⟨c, hc, h⟩ := hv t x
  refine ⟨c, hc, ?_⟩
  rw [coord, ← linearOf_sheetVector, hg]
  show frame.symm (frame (B.equivFun _)) = _
  rw [LinearEquiv.symm_apply_apply, h]

/-- Finitely many tetrahedra of the tessellation contain a point. -/
theorem finite_parabolicSubgroup {y : Fin 4 → ℝ} (hy : 0 ≤ y) (hf : 0 < form y) :
    Finite (bonds.toCoxeterSystem.parabolicSubgroup (CoxeterMatrix.zeroSet y)) := by
  obtain ⟨a, b, hab, ha, hb⟩ := exists_pos_pos hy hf
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin 4, ∀ k, k = a ∨ k = b ∨ k = i ∨ k = j := by
    clear ha hb
    revert a b
    decide
  refine bonds.finite_parabolicSubgroup_of_subset (T := {i, j}) (fun k hk => ?_)
    (bonds.finite_parabolicSubgroup_pair ?_)
  · rcases hij k with rfl | rfl | h
    · exact absurd hk ha.ne'
    · exact absurd hk hb.ne'
    · exact h
  · show (if i = j then 1 else 3) ≠ 0
    split_ifs <;> norm_num

/-- **The tetrahedron at the end of a path** is placed by an isometry. -/
theorem exists_placement {t₀ t : T.Tet} {L : Module.End ℝ (Fin 4 → ℝ)} (hL : IsPath T t₀ L t) :
    ∃ G : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace, ∀ x, ∃ c : ℝ, 0 < c ∧
      coord (G (straighten ((regularDecoration T).isDecoration t) x)) = c • L (weight x) := by
  obtain ⟨g, hg⟩ := exists_coord_straighten t₀
  obtain ⟨k, hk⟩ := hL.exists_isometry
  refine ⟨k * g, fun x => ?_⟩
  obtain ⟨c, hc, h⟩ := hg t x
  exact ⟨c, hc, by rw [IsometryEquiv.mul_apply, hk, h, map_smul]⟩

/-- The points of a placed tetrahedron have coordinates in it that are not negative. -/
theorem exists_straighten_eq_of_nonneg {t₀ t : T.Tet} {L : Module.End ℝ (Fin 4 → ℝ)}
    (hL : IsPath T t₀ L t) {G : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hG : ∀ x, ∃ c : ℝ, 0 < c ∧
      coord (G (straighten ((regularDecoration T).isDecoration t) x)) = c • L (weight x))
    {q : Hyperbolic.UpperHalfSpace} {y : Fin 4 → ℝ} (hy : 0 ≤ y) (e : L y = coord q) :
    ∃ x, G (straighten ((regularDecoration T).isDecoration t) x) = q := by
  obtain ⟨a, b, hab, ha, hb⟩ := exists_pos_pos hy (by
    rw [← hL.form_apply, e, form_coord]
    norm_num)
  obtain ⟨x, μ, hμ, hx⟩ := exists_weight_eq hy hab ha hb
  obtain ⟨c, hc, h⟩ := hG x
  refine ⟨x, eq_of_coord_eq_smul (mul_pos hc hμ) ?_⟩
  rw [h, show weight x = μ • y from funext hx, map_smul, e, smul_smul]

namespace IsRegular

variable (h : IsRegular T) {t₀ : T.Tet} {D : Hyperbolic.UpperHalfSpace → InteriorSpace T}
  (hD : ∀ p t x, LiesOver t₀ p t x → D p = interiorPoint h.oriented.1 t x)
include hD

/-- The developing map on a placed tetrahedron. -/
theorem apply_eq_interiorPoint {t : T.Tet} {L : Module.End ℝ (Fin 4 → ℝ)} (hL : IsPath T t₀ L t)
    {G : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} (hG : ∀ x, ∃ c : ℝ, 0 < c ∧
      coord (G (straighten ((regularDecoration T).isDecoration t) x)) = c • L (weight x))
    (x : OpenTruncated) : D (G (straighten ((regularDecoration T).isDecoration t) x)) =
      interiorPoint h.oriented.1 t x := by
  obtain ⟨c, hc, e⟩ := hG x
  exact hD _ _ _ ⟨L, hL, c⁻¹, inv_pos.2 hc, by
    rw [e, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩

/-- **The developing map is continuous.** -/
theorem continuous_of_liesOver : Continuous D := by
  have hon : ∀ w, ContinuousOn D {q | 0 ≤ chamberMap w (coord q)} := fun w => by
    have hL := h.isPath t₀ w⁻¹
    obtain ⟨G, hG⟩ := exists_placement hL
    set t := (h.action w⁻¹⁻¹ (t₀, 1)).1
    set π := (h.action w⁻¹⁻¹ (t₀, 1)).2
    have hE := G.toHomeomorph.isClosedEmbedding.comp (isClosedEmbedding_straighten
      ((regularDecoration T).isDecoration t) ((regularDecoration T).linearIndependent_vec t))
    have h1 := hE.isInducing.continuousOn_image_iff (g := D) (s := Set.univ) |>.2 <| by
      rw [continuousOn_univ]
      exact (continuous_interiorPoint h.oriented.1 t).congr fun x =>
        (h.apply_eq_interiorPoint hD hL hG x).symm
    refine h1.mono fun q hq => ?_
    obtain ⟨x, hx⟩ := exists_straighten_eq_of_nonneg hL hG (q := q)
      (y := chamberMap w (coord q) ∘ π.symm) (nonneg_comp hq _) (by
        rw [Module.End.mul_apply, reorder_apply, Function.comp_assoc, Equiv.symm_comp_self,
          Function.comp_id, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
          Module.End.one_apply])
    exact ⟨x, trivial, hx⟩
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hf : 0 < form (coord p) := by rw [form_coord]; norm_num
  obtain ⟨w, hw⟩ := exists_nonneg (sum_coord_pos p) hf
  have hJ := finite_parabolicSubgroup hw (by rwa [form_chamberMap])
  have h1 := ((bonds.continuous_dualTitsRepresentation w).comp continuous_coord).continuousAt
    (x := p) |>.eventually (bonds.eventually_exists_nonneg hw hJ)
  refine fun U hU => show ∀ᶠ q in 𝓝 p, D q ∈ U from ?_
  have h2 : ∀ᶠ q in 𝓝 p, ∀ v : bonds.toCoxeterSystem.parabolicSubgroup
      (CoxeterMatrix.zeroSet (chamberMap w (coord p))),
      0 ≤ chamberMap (v * w) (coord q) → D q ∈ U := by
    refine Filter.eventually_all.2 fun v => eventually_nhdsWithin_iff.1 (hon (v * w) p ?_ hU)
    rw [Set.mem_ofPred_eq, map_mul, Module.End.mul_apply]
    exact (bonds.dualTitsRepresentation_eq_self v.2).symm ▸ hw
  filter_upwards [h1, h2] with q ⟨v, hv, hv', _⟩ hq
  exact hq ⟨v, hv⟩ (by rwa [map_mul, Module.End.mul_apply])

omit hD in
/-- **A regular gluing is hyperbolic**: regular ideal tetrahedra give its space an oriented complete
structure of finite volume. -/
theorem exists_isDevelopment (t₀ : T.Tet) (hc : ∀ t, ∃ L, IsPath T t₀ L t) :
    ∃ (S : CompleteStructure (InteriorSpace T))
      (G : T.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
      S.volume < ⊤ ∧ IsDevelopment h.oriented.1 (regularDecoration T) S G := by
  choose t x hx using h.exists_liesOver t₀
  let D := fun p => interiorPoint h.oriented.1 (t p) (x p)
  have hD : ∀ p t x, LiesOver t₀ p t x → D p = interiorPoint h.oriented.1 t x :=
    fun p t' x' hp => h.interiorPoint_eq (hx p) hp
  choose L hL using hc
  choose G hG using fun t => exists_placement (hL t)
  have hGD := fun t => h.apply_eq_interiorPoint hD (hL t) (hG t)
  have hq : IsQuotientMap D := by
    refine ⟨isCoinducing_iff.2 fun U =>
      ⟨fun hU => (isOpen_iff_interiorPoint h.oriented.1).2 fun t => ?_,
        fun hU => hU.preimage (h.continuous_of_liesOver hD)⟩, fun y => ?_⟩
    · rw [← show D ∘ G t ∘ straighten ((regularDecoration T).isDecoration t) =
        interiorPoint h.oriented.1 t from funext (hGD t)]
      exact hU.preimage ((G t).continuous.comp (continuous_straighten _))
    · obtain ⟨t, x, e⟩ := exists_interiorPoint_eq h.oriented.1 y
      exact ⟨_, (hGD t x).trans e⟩
  obtain ⟨S, hΓ, hproj⟩ := exists_structure (fun g hg p hp => h.eq_one_of_isometry hg hp)
    h.finite_group hq fun p q => ⟨exists_mem_group h.oriented.1 (hx p) (hx q), fun ⟨g, hg, e⟩ =>
      e ▸ hD _ _ _ ((hx q).of_mem_group hg)⟩
  have hP : IsPlacement h.oriented.1 (regularDecoration T) S G := fun t x => by rw [hproj, hGD]
  obtain ⟨S', G', hvol, hS'⟩ := hP.exists_development h.oriented.2
  have hcl : ∀ t, IsClosed (G t '' Set.range
      (straighten ((regularDecoration T).isDecoration t))) := fun t =>
    (G t).toHomeomorph.isClosedMap _ (isClosedEmbedding_straighten
      ((regularDecoration T).isDecoration t) ((regularDecoration T).linearIndependent_vec t)
      ).isClosed_range
  refine ⟨S', G', hvol.trans_lt ((S.volume_le_of_forall_exists_mem
    (MeasurableSet.iUnion fun t => (hcl t).measurableSet) fun p => ?_).trans_lt
    ((MeasureTheory.measure_iUnion_fintype_le _ _).trans_lt
      (ENNReal.sum_lt_top.2 fun t _ => ?_))), hS'⟩
  · have e : S.proj p = S.proj (G (t p)
        (straighten ((regularDecoration T).isDecoration (t p)) (x p))) := by rw [hproj, hGD]
    obtain ⟨g, hg, e⟩ := S.proj_eq_iff_exists_mem.1 e
    exact ⟨g, hg, Set.mem_iUnion.2 ⟨t p, _, ⟨x p, rfl⟩, e.symm⟩⟩
  · obtain ⟨g, hg⟩ := exists_coord_straighten t
    rw [volume_image_isometryEquiv, ← volume_image_isometryEquiv g]
    refine (MeasureTheory.measure_mono (t := body) ?_).trans_lt ?_
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ j
      obtain ⟨c, hc, e⟩ := hg t x
      exact e ▸ mul_nonneg hc.le (weight_nonneg x j)
    · rw [body_eq, TetrahedronAux.volume_tetrahedron]
      exact ENNReal.ofReal_lt_top

end IsRegular

end FurtherNotions.RegularGluing

end
