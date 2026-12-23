/-
Flat surfaces in an adapted exterior.
-/
import Canon.Lemmas.Manifold3.MoebiusCompact
import Canon.Lemmas.SkeinStructure.Sector.HalfSheet
import Canon.Lemmas.SkeinStructure.StateSurface.ExteriorManifold
import Canon.Lemmas.SkeinStructure.StateSurface.RadialPush
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Flat surfaces in an adapted exterior

Let `F` be flat away from the link, that is a coordinate plane in a chart at each such point, and
`E` an exterior adapted to `F`. Then `F ∩ E` is a vertical plane in a half-space chart of `E` at
each of its points. Off the tori this is the chart of `F`. At a torus the tube gives coordinates in
which `E` is `0 ≤ im` and `F` is `re = 0` below, and the part of `F` above is straightened without
moving the part below.  If every component of `F` meets the link, then every component of `F ∩ E`
reaches the boundary of `E`.

## Main results

* `FurtherTheory.exists_halfSpaceChart_exterior`
* `FurtherTheory.isProperSubmanifold_exterior`
* `FurtherTheory.connectedComponentIn_inter_frontier_nonempty`
* `FurtherTheory.connectedComponentIn_inter_carrier_nonempty_of_tube`
-/

noncomputable section

open scoped Manifold
open Metric Set Topology

namespace FurtherTheory

open SkeinStructure

/-- The coordinates `(im, y, re)` of a point of `ℂ × ℝ`. -/
private def halfSpaceCoord : (ℂ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p.1.im, p.2, p.1.re]
  invFun v := ((v 2 : ℂ) + (v 0 : ℂ) * Complex.I, v 1)
  left_inv p := by simp
  right_inv v := PiLp.ext fun i => by fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- An ambient chart in which a subspace is `0 ≤ im` and, in it, a set is `re = 0` gives a half-space
chart of the subspace in which the set is a vertical plane. -/
private theorem exists_halfSpaceChart_of_ambient {Z : Type*} [TopologicalSpace Z] {A F : Set Z}
    (Φ : OpenPartialHomeomorph Z (ℂ × ℝ)) (hA : ∀ z ∈ Φ.source, z ∈ A ↔ 0 ≤ (Φ z).1.im)
    (hF : ∀ z ∈ Φ.source, z ∈ A → (z ∈ F ↔ (Φ z).1.re = 0)) (a : A) (ha : (a : Z) ∈ Φ.source) :
    ∃ e : OpenPartialHomeomorph A (EuclideanHalfSpace 3),
      (∀ b ∈ e.source, (b : Z) ∈ F ↔ (e b).1 2 = 0) ∧ a ∈ e.source := by
  let K := Φ.transHomeomorph halfSpaceCoord
  let V : Set A := Subtype.val ⁻¹' Φ.source
  have hK : ∀ z ∈ Φ.source, z ∈ A ↔ 0 ≤ K z 0 := fun z hz => by
    simpa [K, halfSpaceCoord] using hA z hz
  let g : V → EuclideanHalfSpace 3 := fun b => ⟨K b.1.1, (hK _ b.2).1 b.1.2⟩
  have hg : IsOpenEmbedding g := by
    have hi : IsEmbedding fun b : V => (⟨b.1.1, b.2⟩ : Φ.source) :=
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict _ _
    have hc : Continuous fun b : V => K b.1.1 :=
      K.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        fun b => b.2
    refine ⟨IsEmbedding.of_comp (hc.subtype_mk fun b => (hK _ b.2).1 b.1.2) continuous_subtype_val
      (K.isOpenEmbedding_restrict.isEmbedding.comp hi), ?_⟩
    have hr : range g = Subtype.val ⁻¹' K.target := by
      refine Subset.antisymm ?_ fun v hv => ?_
      · rintro _ ⟨b, rfl⟩
        exact K.map_source b.2
      · exact ⟨⟨⟨K.symm v.1, (hK _ (K.map_target hv)).2 (by rw [K.right_inv hv]; exact v.2)⟩,
          K.map_target hv⟩, Subtype.ext (K.right_inv hv)⟩
    rw [hr]
    exact K.open_target.preimage continuous_subtype_val
  have : Nonempty V := ⟨⟨a, ha⟩⟩
  let ι := (Φ.open_source.preimage (continuous_subtype_val (p := (· ∈ A))))
    |>.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : V → A)
  have hι : ∀ b : V, ι.symm b.1 = b := fun b =>
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _
  refine ⟨ι.symm.trans (hg.toOpenPartialHomeomorph g), fun b hb => ?_, ?_⟩
  · obtain ⟨b, rfl⟩ : b ∈ range (Subtype.val : V → A) := by simpa [ι] using hb.1
    show (b.1 : Z) ∈ F ↔ (g (ι.symm b.1)).1 2 = 0
    rw [hι, hF _ b.2 b.1.2]
    simp [g, K, halfSpaceCoord]
  · refine ⟨?_, ?_⟩ <;> simp [ι, V, ha]

/-- **Coordinates at a point of a torus** `ν (a, σ a)`: near it the tube is parametrised by
`(w, y)`, `im w` being the logarithm of the distance from the core and `re w` the angle from the
radius `σ`. -/
theorem exists_tubeChart {Z : Type*} [TopologicalSpace Z] {ν : Circle × ℂ → Z}
    (hν : IsOpenEmbedding ν) (σ : C(Circle, Circle)) (a₀ : Circle) :
    ∃ P : OpenPartialHomeomorph (ℂ × ℝ) Z, (0 : ℂ × ℝ) ∈ P.source ∧
      P 0 = ν (a₀, (σ a₀ : ℂ)) ∧ ∀ p ∈ P.source, ∃ (a : Circle) (w : ℂ), P p = ν (a, w) ∧
        ‖w‖ = Real.exp p.1.im ∧ (w = (‖w‖ : ℂ) * (σ a : ℂ) ↔ p.1.re = 0) := by
  let m : Circle × ℂ ≃ₜ Circle × ℂ :=
    { toFun := fun q => (a₀ * q.1, (σ (a₀ * q.1) : ℂ) * q.2)
      invFun := fun q => (a₀⁻¹ * q.1, ((σ q.1)⁻¹ : Circle) * q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp [← mul_assoc]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let P₀ : ℂ × ℝ → Z := fun p =>
    ν (m (Circle.exp p.2, Complex.exp ((p.1.im : ℂ) + (p.1.re : ℂ) * Complex.I)))
  let κ : ℂ ≃ₜ ℂ :=
    { toFun := fun z => (z.im : ℂ) + (z.re : ℂ) * Complex.I
      invFun := fun z => (z.im : ℂ) + (z.re : ℂ) * Complex.I
      left_inv := fun z => by apply Complex.ext <;> simp
      right_inv := fun z => by apply Complex.ext <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hPo : IsOpenMap P₀ := hν.isOpenMap.comp (m.isOpenMap.comp
    ((isLocalHomeomorph_circleExp.isOpenMap.prodMap (Complex.isOpenMap_exp.comp κ.isOpenMap)).comp
      (Homeomorph.prodComm ℂ ℝ).isOpenMap))
  have hPc : Continuous P₀ := by fun_prop (disch := exact hν.continuous)
  let U : Set (ℂ × ℝ) := {p | |p.1.re| < 1 ∧ |p.2| < 1}
  have hUo : IsOpen U := (isOpen_lt (f := fun p : ℂ × ℝ => |p.1.re|) (by fun_prop)
    continuous_const).inter (isOpen_lt (f := fun p : ℂ × ℝ => |p.2|) (by fun_prop) continuous_const)
  have hπ : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hlog : ∀ p ∈ U, ∀ z : ℂ, z = (p.1.im : ℂ) + (p.1.re : ℂ) * Complex.I →
      Complex.log (Complex.exp z) = z := by
    rintro p ⟨hp, -⟩ z rfl
    rw [abs_lt] at hp
    exact Complex.log_exp (by simp; linarith) (by simp; linarith)
  have hPi : InjOn P₀ U := by
    intro p hp q hq h
    have h' := m.injective (hν.injective h)
    simp only [Prod.mk.injEq] at h'
    have hp2 := abs_lt.1 hp.2
    have hq2 := abs_lt.1 hq.2
    have h2 := congrArg (fun z : Circle => Complex.arg z) h'.1
    simp only [Circle.arg_exp (show -Real.pi < p.2 by linarith) (show p.2 ≤ Real.pi by linarith),
      Circle.arg_exp (show -Real.pi < q.2 by linarith) (show q.2 ≤ Real.pi by linarith)] at h2
    have h1 := congrArg Complex.log h'.2
    rw [hlog p hp _ rfl, hlog q hq _ rfl] at h1
    exact Prod.ext (κ.injective h1) h2
  refine ⟨.ofContinuousOpen (hPi.toPartialEquiv P₀ U) hPc.continuousOn hPo hUo, ?_, ?_,
    fun p (hp : p ∈ U) => ⟨_, _, rfl, ?_, ?_⟩⟩
  · show |(0 : ℂ × ℝ).1.re| < 1 ∧ |(0 : ℂ × ℝ).2| < 1
    simp
  · show P₀ 0 = _
    simp [P₀, m]
  · simp [Complex.norm_exp, Circle.norm_coe]
  · show _ = (‖(m (Circle.exp p.2, _)).2‖ : ℂ) * (σ (m (Circle.exp p.2, _)).1 : ℂ) ↔ _
    simp only [m, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, norm_mul, Circle.norm_coe,
      one_mul, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    rw [mul_comm ((Real.exp p.1.im : ℝ) : ℂ), mul_right_inj' (Circle.coe_ne_zero _),
      Complex.ofReal_exp]
    refine ⟨fun h => ?_, fun h => by simp [h]⟩
    have h1 := congrArg (fun z => (Complex.log z).im) h
    simp only [hlog p hp _ rfl] at h1
    rw [Complex.log_exp (by simp; exact Real.pi_pos) (by simp; exact Real.pi_pos.le)] at h1
    simpa using h1

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- **The surface in an adapted exterior has half-space charts.** If `F` is a coordinate plane in a
chart at each of its points off the link, then its part in the exterior is a vertical plane in a
half-space chart at each of its points. -/
theorem exists_halfSpaceChart_exterior (h : L.IsExteriorAdaptedTo F E)
    (hflat : ∀ x ∈ F, x ∉ L.carrier →
      ∃ e : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ℂ × ℝ),
        x ∈ e.source ∧ ∀ q ∈ e.source, q ∈ F ↔ (e q).2 = 0) :
    ∀ x ∈ (Subtype.val ⁻¹' F : Set E), ∃ e : OpenPartialHomeomorph E (EuclideanHalfSpace 3),
      (∀ y ∈ e.source, (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ F ↔ (e y).1 2 = 0) ∧
        x ∈ e.source := by
  intro x hx
  obtain ⟨e, hxe, he⟩ := hflat x hx (exterior_subset_compl_carrier h x.2)
  obtain ⟨ν, hν, -, hdisj, hray, hE⟩ := h
  rcases Tubes.exists_eq_or_mem_compl hν hdisj hE x.2 with ⟨i, ⟨a₀, w₀⟩, hw₀, hi⟩ | hout
  · obtain ⟨σ, hσ⟩ := hray i
    replace hw₀ : ‖w₀‖ = 1 := hw₀
    have hw : w₀ = (σ a₀ : ℂ) := by
      simpa [hw₀] using (hσ a₀ w₀ hw₀.le).1 (hi ▸ hx)
    obtain ⟨P, hP0, hPa, hP⟩ := exists_tubeChart (hν i) σ a₀
    have hPx : P 0 = x := by rw [hPa, ← hw, hi]
    have hmem : ∀ p ∈ P.source, (P p ∈ E ↔ 0 ≤ p.1.im) ∧
        (p.1.im ≤ 0 → (P p ∈ F ↔ p.1.re = 0)) := fun p hp => by
      obtain ⟨a, w, hpw, hn, hr⟩ := hP p hp
      refine ⟨?_, fun hi => ?_⟩
      · rw [hpw, Tubes.mem_exterior_iff hν hdisj hE, hn]
        exact Real.one_le_exp_iff
      · rw [hpw, hσ a w (by rw [hn]; exact Real.exp_le_one_iff.2 hi), hr]
    obtain ⟨Ψ, hΨ0, hΨs, hΨ⟩ := exists_straighten_upper (P.trans e)
      ⟨hP0, by show P 0 ∈ e.source; rw [hPx]; exact hxe⟩ (S := P ⁻¹' F) (fun q hq => he _ hq.2)
      fun q hq hi => (hmem q hq.1).2 hi
    refine exists_halfSpaceChart_of_ambient (P.symm.trans Ψ.symm) (fun z hz => ?_) (fun z hz hzE => ?_)
      x ⟨hPx ▸ P.map_source hP0, by
        show P.symm x ∈ Ψ.target; rw [← hPx, P.left_inv hP0]; exact hΨ0⟩
    · obtain ⟨hz1, hz2⟩ : z ∈ P.target ∧ P.symm z ∈ Ψ.target := hz
      obtain ⟨h1, -⟩ := hΨ _ (Ψ.map_target hz2)
      rw [Ψ.right_inv hz2, ← (hmem _ (P.map_target hz1)).1, P.right_inv hz1] at h1
      exact h1
    · obtain ⟨hz1, hz2⟩ : z ∈ P.target ∧ P.symm z ∈ Ψ.target := hz
      obtain ⟨h1, h2⟩ := hΨ _ (Ψ.map_target hz2)
      rw [Ψ.right_inv hz2] at h1 h2
      rw [← (hmem _ (P.map_target hz1)).1, P.right_inv hz1] at h1
      have h3 := h2 (h1.1 hzE)
      rw [mem_preimage, P.right_inv hz1] at h3
      exact h3
  · let W := e.restrOpen _ (Tubes.isClosed_iUnion_image_closedBall hν).isOpen_compl
    let t : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
      { toFun := fun p =>
          ((p.2 : ℂ) + ((p.1.re - (e x).1.re + 1 : ℝ) : ℂ) * Complex.I, p.1.im)
        invFun := fun p => (((p.1.im + (e x).1.re - 1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I, p.1.re)
        left_inv := fun p => Prod.ext (Complex.ext (by simp; ring) (by simp)) (by simp)
        right_inv := fun p => Prod.ext (Complex.ext (by simp) (by simp; ring)) (by simp)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      (W.transHomeomorph t).source ∩ W.transHomeomorph t ⁻¹' {p | 0 < p.1.im}
    have hV : IsOpen V := (W.transHomeomorph t).isOpen_inter_preimage
      (isOpen_lt continuous_const (by fun_prop))
    refine exists_halfSpaceChart_of_ambient ((W.transHomeomorph t).restrOpen V hV) (fun z hz => ?_)
      (fun z hz _ => ?_) x ⟨⟨hxe, hout⟩, ⟨hxe, hout⟩, ?_⟩
    · exact iff_of_true (Tubes.compl_closedBundle_subset hE hz.1.2) (le_of_lt hz.2.2)
    · rw [he z hz.1.1]
      simp [W, t]
    · show 0 < (t (e x)).1.im
      simp [t]

/-- The model plane of dimension `2` in `ℝ³` is where the last coordinate vanishes. -/
private theorem mem_coordPlane_three_two (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ TopManifold.coordPlane 3 2 ↔ v 2 = 0 :=
  ⟨fun hv => hv 2 le_rfl, fun hv i hi => by
    obtain rfl : i = 2 := Fin.ext (by have := i.2; show (i : ℕ) = 2; omega)
    exact hv⟩

/-- **A flat surface is properly embedded in an adapted exterior.** If the closed set `F` is a
coordinate plane in a chart at each of its points off the link, then its part in the exterior is a
proper surface. -/
theorem isProperSubmanifold_exterior (h : L.IsExteriorAdaptedTo F E) (hF : IsClosed F)
    (hflat : ∀ x ∈ F, x ∉ L.carrier →
      ∃ e : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ℂ × ℝ),
        x ∈ e.source ∧ ∀ q ∈ e.source, q ∈ F ↔ (e q).2 = 0) :
    TopManifold.IsProperSubmanifold 3 2 (Subtype.val ⁻¹' F : Set E) := by
  refine ⟨by norm_num, hF.preimage continuous_subtype_val, fun x hx => ?_⟩
  obtain ⟨e, he, hxe⟩ := exists_halfSpaceChart_exterior h hflat x hx
  have hS : ∀ y ∈ e.source, y ∈ (Subtype.val ⁻¹' F : Set E) ↔
      (e y).1 ∈ TopManifold.coordPlane 3 2 := fun y hy =>
    (he y hy).trans (mem_coordPlane_three_two _).symm
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (e x).1 0 from (e x).2) with h0 | h0
  · exact Or.inr ⟨by norm_num, e, hxe, h0.symm,
      TopManifold.image_source_inter_eq_of_mem_iff _ _ _ hS⟩
  · exact Or.inl ⟨e.trans (TopManifold.halfSpaceInteriorChart 3), ⟨hxe, h0⟩,
      TopManifold.image_source_inter_eq_of_mem_iff _ _ _ fun y hy => hS y hy.1⟩

/-- If every component of the closed set `F` leaves the closed set `E`, then every component of
`F ∩ E` has points on the frontier of `E`. -/
theorem connectedComponentIn_inter_frontier_nonempty {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (h : ∀ x ∈ A, ¬ connectedComponentIn A x ⊆ B) {x : X} (hx : x ∈ A ∩ B) :
    (connectedComponentIn (A ∩ B) x ∩ frontier B).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have : CompactSpace ↥(A ∩ B) := isCompact_iff_compactSpace.1 (hA.inter hB).isCompact
  let C : Set ↥(A ∩ B) := {a | a.1 ∈ frontier B}
  have hC : IsClosed C := isClosed_frontier.preimage continuous_subtype_val
  have hCx : C ∩ connectedComponent (⟨x, hx⟩ : ↥(A ∩ B)) = ∅ := by
    refine eq_empty_of_forall_notMem fun a ha => ?_
    have : a.1 ∈ connectedComponentIn (A ∩ B) x ∩ frontier B := by
      rw [connectedComponentIn_eq_image hx]
      exact ⟨mem_image_of_mem _ ha.2, ha.1⟩
    rw [hne] at this
    exact this
  rw [connectedComponent_eq_iInter_isClopen] at hCx
  obtain ⟨u, hu⟩ : ∃ u : Finset {s : Set ↥(A ∩ B) // IsClopen s ∧ (⟨x, hx⟩ : ↥(A ∩ B)) ∈ s},
      C ∩ ⋂ i ∈ u, i.1 = ∅ := by
    by_contra hcon
    push Not at hcon
    have := hC.isCompact.inter_iInter_nonempty (fun i : {s : Set ↥(A ∩ B) // IsClopen s ∧
      (⟨x, hx⟩ : ↥(A ∩ B)) ∈ s} => i.1) (fun i => i.2.1.isClosed) hcon
    rw [hCx] at this
    exact this.ne_empty rfl
  set V : Set ↥(A ∩ B) := ⋂ i ∈ u, i.1
  have hV : IsClopen V := u.finite_toSet.isClopen_biInter fun i _ => i.2.1
  have hxV : (⟨x, hx⟩ : ↥(A ∩ B)) ∈ V := mem_iInter₂.2 fun i _ => i.2.2
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 hV.isOpen
  have hmem : ∀ a : A, a.1 ∈ Subtype.val '' V ↔ a.1 ∈ O ∩ interior B := by
    refine fun a => ⟨?_, fun ha => ⟨⟨a.1, a.2, interior_subset ha.2⟩, hOV ▸ ha.1, rfl⟩⟩
    rintro ⟨v, hv, hva⟩
    rw [← hva]
    refine ⟨(hOV ▸ hv : v ∈ Subtype.val ⁻¹' O), by_contra fun hi => ?_⟩
    have : v ∈ C ∩ V := ⟨hB.frontier_eq.superset ⟨v.2.2, hi⟩, hv⟩
    rw [hu] at this
    exact this
  have hW : IsClopen {a : A | a.1 ∈ Subtype.val '' V} := by
    refine ⟨(hV.isClosed.isCompact.image continuous_subtype_val).isClosed.preimage
      continuous_subtype_val, ?_⟩
    rw [show {a : A | a.1 ∈ Subtype.val '' V} = Subtype.val ⁻¹' (O ∩ interior B) from
      Set.ext hmem]
    exact (hO.inter isOpen_interior).preimage continuous_subtype_val
  refine h x hx.1 fun y hy => ?_
  rw [connectedComponentIn_eq_image hx.1] at hy
  obtain ⟨b, hb, rfl⟩ := hy
  have := hW.connectedComponent_subset (x := ⟨x, hx.1⟩) ⟨_, hxV, rfl⟩ hb
  exact interior_subset ((hmem b).1 this).2

/-- If every component of the closed set `F` meets the link, then every component of its part in an
exterior adapted to it reaches the boundary of the exterior. -/
theorem connectedComponentIn_exterior_inter_frontier_nonempty (h : L.IsExteriorAdaptedTo F E)
    (hF : IsClosed F) (hcomp : ∀ x ∈ F, (connectedComponentIn F x ∩ L.carrier).Nonempty) :
    ∀ x ∈ F ∩ E, (connectedComponentIn (F ∩ E) x ∩ frontier E).Nonempty := by
  have := compactSpace_exterior h
  exact fun x hx => connectedComponentIn_inter_frontier_nonempty hF
    (isCompact_iff_compactSpace.2 this).isClosed (fun y hy hsub => by
      obtain ⟨z, hz, hzL⟩ := hcomp y hy
      exact exterior_subset_compl_carrier h (hsub hz) hzL) hx

/-- A point of `F` that is not interior to an exterior adapted to `F` is joined to the link in `F`,
by a radius of the tube. -/
theorem connectedComponentIn_inter_carrier_nonempty_of_tube (h : L.IsExteriorAdaptedTo F E)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ F) (hxE : x ∉ interior E) :
    (connectedComponentIn F x ∩ L.carrier).Nonempty := by
  obtain ⟨ν, hν, hcore, -, hray, rfl⟩ := h
  rw [interior_compl, mem_compl_iff, not_not] at hxE
  have hsub : (⋃ i, ν i '' {p | ‖p.2‖ < 1}) ⊆ ⋃ i, ν i '' {p | ‖p.2‖ ≤ 1} :=
    iUnion_mono fun i => image_mono fun p hp => le_of_lt (mem_ofPred_eq ▸ hp)
  have hcl := Tubes.isClosed_iUnion_image_closedBall hν
  obtain ⟨i, ⟨z, w⟩, hw, rfl⟩ := mem_iUnion.1 (closure_minimal hsub hcl hxE)
  obtain ⟨σ, hσ⟩ := hray i
  let c : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun t => ν i (z, (t : ℂ) * (σ z : ℂ))
  have hc : Continuous c := (hν i).continuous.comp (by fun_prop)
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * (σ z : ℂ)‖ = t := fun t ht => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1]
  have hcF : c '' Icc 0 1 ⊆ F := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hσ z _ (by rw [hn t ht]; exact ht.2)).2 (by rw [hn t ht])
  have hwc : ν i (z, w) ∈ c '' Icc 0 1 :=
    ⟨‖w‖, ⟨norm_nonneg w, hw⟩, by simp only [c]; rw [← (hσ z w hw).1 hx]⟩
  refine ⟨c 0, (isPreconnected_Icc.image c hc.continuousOn).subset_connectedComponentIn hwc hcF
    (mem_image_of_mem c ⟨le_rfl, zero_le_one⟩), mem_iUnion.2 ⟨i, hcore i ▸ ⟨_, ?_, rfl⟩⟩⟩
  simp

/-- If a set with an exterior adapted to it is connected off the link, then every component of it
has points of the link. -/
theorem connectedComponentIn_inter_carrier_nonempty_of_isPreconnected [Nonempty (Fin n)]
    (h : L.IsExteriorAdaptedTo F E) (hF : IsPreconnected (F \ L.carrier))
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ F) :
    (connectedComponentIn F x ∩ L.carrier).Nonempty := by
  by_cases hxL : x ∈ L.carrier
  · exact ⟨x, mem_connectedComponentIn hx, hxL⟩
  by_cases hxE : x ∈ interior E
  · obtain ⟨y, hy, hyE⟩ : ∃ y ∈ F \ L.carrier, y ∉ interior E := by
      obtain ⟨ν, hν, hcore, hdisj, hray, hE⟩ := h
      obtain ⟨i⟩ := ‹Nonempty (Fin n)›
      obtain ⟨σ, hσ⟩ := hray i
      have hn : ‖((1 / 2 : ℝ) : ℂ) * (σ 1 : ℂ)‖ = 1 / 2 := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      refine ⟨ν i (1, ((1 / 2 : ℝ) : ℂ) * (σ 1 : ℂ)), ⟨(hσ 1 _ (by rw [hn]; norm_num)).2
        (by rw [hn]), fun hL => ?_⟩, fun hi => ?_⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hL
        rw [← hcore j] at hj
        obtain ⟨q, hq, hqy⟩ := hj
        rcases eq_or_ne j i with rfl | hji
        · have h2 := congrArg (fun p : Circle × ℂ => ‖p.2‖) ((hν j).injective hqy)
          simp only [show q.2 = 0 from hq, norm_zero, hn] at h2
          norm_num at h2
        · exact disjoint_left.1 (hdisj hji) (mem_range_self q) (hqy ▸ mem_range_self _)
      · have := (Tubes.mem_exterior_iff hν hdisj hE i _).1 (interior_subset hi)
        rw [hn] at this
        norm_num at this
    have hxy := (hF.subset_connectedComponentIn ⟨hx, hxL⟩ sdiff_subset) hy
    rw [connectedComponentIn_eq hxy]
    exact connectedComponentIn_inter_carrier_nonempty_of_tube h hy.1 hyE
  · exact connectedComponentIn_inter_carrier_nonempty_of_tube h hx hxE

end FurtherTheory
