/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.AgreeingLinks
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.Paths
import Canon.Lemmas.Tangle.ArcInCurve

/-!
# The arcs of a link over the square of a saddle

Before and after a saddle the link of the frame lies, over the region of the saddle, at a constant
height over a curve `p ^ 2 = γ q`, which runs through the square or is cut.  So it consists there of
two arcs, which join the four points over the boundary in pairs.

## Main definitions

* `FurtherTheorems.TangleCobordism.IsCurveOver`: a link over a curve of the square.

## Main results

* `FurtherTheorems.TangleCobordism.IsCurveOver.hasArcs_of_through`,
  `FurtherTheorems.TangleCobordism.IsCurveOver.hasArcs_of_cut`: the two arcs.
-/

open Set Function

namespace FurtherTheorems.TangleCobordism

variable {X : Σ P : Diagram.PD, P.Orientation} {F : Knot.Frame X}
  {e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)} {γ : ℝ → ℝ}

/-- The points of the plane at which the points of a link are drawn depend continuously on them. -/
theorem continuous_planePoint (F : Knot.Frame X) : Continuous (planePoint F) :=
  continuous_sigma fun i => continuous_coinduced_dom.2 (F.diagram.contDiff i).continuous

/-- The square is a product of intervals. -/
theorem unitSquare_eq : Knot.unitSquare = PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ) ⁻¹'
    univ.pi fun _ => Icc (-1) 1 := by
  ext z
  rw [mem_preimage, mem_univ_pi, Fin.forall_fin_two]
  exact and_congr abs_le abs_le

/-- The image of the square is closed. -/
theorem isClosed_image_unitSquare
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsClosed (e '' Knot.unitSquare) := by
  refine (AffineEquiv.toContinuousAffineEquiv e).toHomeomorph.isClosedMap _ ?_
  rw [unitSquare_eq]
  exact (isClosed_set_pi fun _ _ => isClosed_Icc).preimage (Homeomorph.continuous _)

/-- The open square is mapped to the interior of the image of the square. -/
theorem mem_interior_image_unitSquare
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) {z : EuclideanSpace ℝ (Fin 2)} :
    e z ∈ interior (e '' Knot.unitSquare) ↔ |z 0| < 1 ∧ |z 1| < 1 := by
  rw [show (e : _ → _) = (AffineEquiv.toContinuousAffineEquiv e).toHomeomorph from rfl,
    ← Homeomorph.image_interior, (Homeomorph.injective _).mem_set_image, unitSquare_eq,
    ← Homeomorph.preimage_interior, interior_pi_set finite_univ, mem_preimage, mem_univ_pi,
    Fin.forall_fin_two, interior_Icc]
  exact and_congr abs_lt.symm abs_lt.symm

/-- The four points in which the curve `p ^ 2 = γ q` meets the boundary of the square, in their
order. -/
noncomputable def corner (γ : ℝ → ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[-√(γ (-1)), -1], !₂[√(γ (-1)), -1], !₂[√(γ 1), 1], !₂[-√(γ 1), 1]]

/-- They are points of the curve in the square. -/
theorem corner_mem (h : ∀ q, |q| = 1 → 0 ≤ γ q ∧ γ q ≤ 1) (i : Fin 4) :
    corner γ i ∈ Knot.unitSquare ∧ corner γ i 0 ^ 2 = γ (corner γ i 1) := by
  obtain ⟨h1, h2⟩ := h 1 abs_one
  obtain ⟨h3, h4⟩ := h (-1) (by simp)
  have h5 := Real.sqrt_le_one.2 h2
  have h6 := Real.sqrt_le_one.2 h4
  fin_cases i <;>
    simp [corner, Knot.unitSquare, h1, h3, h5, h6, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- If the curve does not meet the middle of two sides, these are four points. -/
theorem corner_injective (h1 : 0 < γ 1) (h2 : 0 < γ (-1)) : Injective (corner γ) := by
  have h1 := Real.sqrt_pos.2 h1
  have h2 := Real.sqrt_pos.2 h2
  intro i j hij
  have h3 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hij
  have h4 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [corner] at h3 h4; linarith)

/-- The points are on the lower and the upper side. -/
theorem abs_corner (i : Fin 4) : |corner γ i 1| = 1 := by
  fin_cases i <;> simp [corner]

/-- A curve that is cut meets the lower and the upper side. -/
theorem pos_of_isCutProfile (hγ : Knot.IsCutProfile γ) {q : ℝ} (hq : |q| = 1) : 0 < γ q := by
  obtain ⟨a, b, ha, hab, hb, hγ⟩ := hγ
  obtain ⟨h1, h2⟩ := hγ q (abs_le.1 hq.le)
  have h3 : ¬ (a ≤ q ∧ q ≤ b) := by
    rcases (abs_eq zero_le_one).1 hq with rfl | rfl <;> rintro ⟨h3, h4⟩ <;> linarith
  refine (not_lt.1 fun h4 => h3 ?_).lt_of_ne fun h4 => h3 ?_
  · exact (h1.1 h4).imp le_of_lt le_of_lt
  · rcases h2.1 h4.symm with rfl | rfl
    exacts [⟨le_rfl, hab.le⟩, ⟨hab.le, le_rfl⟩]

/-- Over the image of the square under `e` the link of the frame `F` has the points of the curve
`p ^ 2 = γ q`, each once; the curve misses two sides of the square. -/
structure IsCurveOver (F : Knot.Frame X)
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (γ : ℝ → ℝ) : Prop where
  /-- The curve misses two sides. -/
  lt_one : ∀ q ∈ Icc (-1 : ℝ) 1, γ q < 1
  /-- The points of the link are over the curve. -/
  sq_eq : ∀ w, ∀ z ∈ Knot.unitSquare, planePoint F w = e z → z 0 ^ 2 = γ (z 1)
  /-- The points of the curve are below the link. -/
  exists_eq : ∀ z ∈ Knot.unitSquare, z 0 ^ 2 = γ (z 1) → ∃ w, planePoint F w = e z
  /-- There is only one point of the link over each of them. -/
  eq_of_eq : ∀ w w', planePoint F w ∈ e '' Knot.unitSquare → planePoint F w = planePoint F w' →
    w = w'

/-- If the link is over the square at a constant height over a curve that misses two sides, it has
the points of this curve. -/
theorem isCurveOver_of_mem_carrier {a : ℝ} (hγ : ∀ q ∈ Icc (-1 : ℝ) 1, γ q < 1)
    (h : ∀ x ∈ Knot.vertCylinder (e '' Knot.unitSquare), x ∈ F.link.carrier ↔
      x 2 = a ∧ ∃ z, e z = Diagram.vertProj x ∧ z 0 ^ 2 = γ (z 1)) : IsCurveOver F e γ := by
  have key : ∀ w, planePoint F w ∈ e '' Knot.unitSquare →
      linkPoint F w 2 = a ∧ ∃ z, e z = planePoint F w ∧ z 0 ^ 2 = γ (z 1) := fun w hw => by
    rw [← vertProj_linkPoint] at hw ⊢
    refine (h _ hw).1 ?_
    obtain ⟨i, s, rfl⟩ := exists_circlePoint_eq w
    exact mem_iUnion.2 ⟨i, s, (linkPoint_circlePoint F i s).symm⟩
  refine ⟨hγ, fun w z hz hw => ?_, fun z hz hzγ => ?_, fun w w' hw hww => ?_⟩
  · obtain ⟨-, z', h1, h2⟩ := key w ⟨z, hz, hw.symm⟩
    rwa [← e.injective (h1.trans hw)]
  · have h1 : Diagram.vertProj !₂[e z 0, e z 1, a] = e z := by
      ext k
      fin_cases k <;> simp [Diagram.vertProj]
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((h !₂[e z 0, e z 1, a] ⟨z, hz, h1.symm⟩).2
      ⟨rfl, z, h1.symm, hzγ⟩)
    exact ⟨circlePoint i s, by rw [planePoint_circlePoint, F.isProjectionOf.1, hs, h1]⟩
  · refine linkPoint_injective F (Diagram.eq_of_vertProj_eq_of_apply_two_eq ?_
      ((key w hw).1.trans (key w' (hww ▸ hw)).1.symm))
    rw [vertProj_linkPoint, vertProj_linkPoint, hww]

namespace IsCurveOver

variable (h : IsCurveOver F e γ)
include h

/-- There is no crossing over the square. -/
theorem dartPoint_notMem (d : X.1.Dart) : F.dartPoint d ∉ e '' Knot.unitSquare := by
  intro hd
  have h1 := dartPoint_eq_of_fst_eq F (d := X.1.rot d) (e := d) rfl
  rw [← planePoint_dartPoint] at hd
  rw [← planePoint_dartPoint, ← planePoint_dartPoint] at h1
  exact Diagram.PD.marking_not_sameParam F.isMarking.1 F.isMarking.2.1 d.1 d.2
    (circlePoint_eq_iff.1 (h.eq_of_eq _ _ hd h1.symm))

/-- A branch of the curve is below a path on the link. -/
theorem exists_path {σ : ℝ} (hσ : σ * σ = 1) {a b : ℝ} (hab : a ≤ b)
    (hI : Icc a b ⊆ Icc (-1 : ℝ) 1) (hγ : ∀ q ∈ Icc a b, 0 ≤ γ q) :
    ∃ g : ℝ → CirclePoint F.n, ContinuousOn g (Icc a b) ∧
      ∀ q ∈ Icc a b, planePoint F (g q) = e !₂[σ * √(γ q), q] := by
  have hsq : ∀ q ∈ Icc a b, !₂[σ * √(γ q), q] ∈ Knot.unitSquare ∧ (σ * √(γ q)) ^ 2 = γ q := by
    intro q hq
    have h1 : (σ * √(γ q)) ^ 2 = γ q := by
      rw [mul_pow, Real.sq_sqrt (hγ q hq), sq, hσ, one_mul]
    exact ⟨⟨abs_le_of_sq_le_sq (b := 1) (by simpa [h1] using (h.lt_one q (hI hq)).le) zero_le_one,
      abs_le.2 (hI hq)⟩, h1⟩
  have hex : ∀ q ∈ Icc a b, ∃ w, planePoint F w = e !₂[σ * √(γ q), q] := fun q hq =>
    h.exists_eq _ (hsq q hq).1 (hsq q hq).2
  have : Nonempty (CirclePoint F.n) := ⟨(hex a (left_mem_Icc.2 hab)).choose⟩
  let c : CirclePoint F.n → EuclideanSpace ℝ (Fin 2) := fun w => e.symm (planePoint F w)
  have hc : Continuous c := (e.symm.continuous_of_finiteDimensional).comp (continuous_planePoint F)
  have := Fact.mk Real.two_pi_pos
  have hK : IsCompact (c ⁻¹' {z | z ∈ Knot.unitSquare ∧ z 1 ∈ Icc a b ∧ 0 ≤ σ * z 0}) := by
    refine IsClosed.isCompact (IsClosed.preimage hc ?_)
    have h0 : ∀ i : Fin 2, Continuous fun z : EuclideanSpace ℝ (Fin 2) => z i := fun i => by
      fun_prop
    exact ((isClosed_le (h0 0).abs continuous_const).inter
      (isClosed_le (h0 1).abs continuous_const)).inter ((isClosed_Icc.preimage (h0 1)).inter
        (isClosed_le continuous_const (continuous_const.mul (h0 0))))
  have hroot : ∀ w ∈ c ⁻¹' {z | z ∈ Knot.unitSquare ∧ z 1 ∈ Icc a b ∧ 0 ≤ σ * z 0},
      c w = !₂[σ * √(γ (c w 1)), c w 1] := by
    rintro w ⟨h1, h2, h3⟩
    have h4 := h.sq_eq w _ h1 (e.apply_symm_apply _).symm
    have h5 : √(γ (c w 1)) = σ * c w 0 := by
      rw [← h4, show c w 0 ^ 2 = (σ * c w 0) ^ 2 by rw [mul_pow, sq σ, hσ, one_mul],
        Real.sqrt_sq h3]
    ext i
    fin_cases i
    · simp [h5, ← mul_assoc, hσ]
    · simp
  have hinj : InjOn (fun w => c w 1)
      (c ⁻¹' {z | z ∈ Knot.unitSquare ∧ z 1 ∈ Icc a b ∧ 0 ≤ σ * z 0}) := by
    intro w hw w' hw' (hww : c w 1 = c w' 1)
    have h3 : c w = c w' := by rw [hroot w hw, hroot w' hw', hww]
    exact h.eq_of_eq w w' ⟨_, hw.1, e.apply_symm_apply _⟩ (e.symm.injective h3)
  have hsub : ∀ q ∈ Icc a b, q ∈ (fun w => c w 1) ''
      (c ⁻¹' {z | z ∈ Knot.unitSquare ∧ z 1 ∈ Icc a b ∧ 0 ≤ σ * z 0}) := by
    intro q hq
    obtain ⟨w, hw⟩ := hex q hq
    have h1 : c w = !₂[σ * √(γ q), q] := by
      show e.symm (planePoint F w) = _
      rw [hw, e.symm_apply_apply]
    refine ⟨w, ?_, by simp [h1]⟩
    rw [mem_preimage, h1]
    exact ⟨(hsq q hq).1, hq, by simp [← mul_assoc, hσ, Real.sqrt_nonneg]⟩
  obtain ⟨g, hg, hg'⟩ := TangleB.exists_continuousOn_lift hK subset_rfl
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hc).continuousOn hinj
    continuousOn_id hsub fun _ _ _ ht _ => ht
  refine ⟨g, hg, fun q hq => ?_⟩
  obtain ⟨h1, h2⟩ := hg' q hq
  have h3 := hroot _ h1
  rw [show c (g q) 1 = q from h2] at h3
  rw [← h3]
  exact (e.apply_symm_apply _).symm

/-- The ends of a branch of the curve are joined past its points. -/
theorem joins_branch {σ : ℝ} (hσ : σ * σ = 1) {a b : ℝ} (hab : a < b)
    (hI : Icc a b ⊆ Icc (-1 : ℝ) 1) (hγ : ∀ q ∈ Icc a b, 0 ≤ γ q) {x y : CirclePoint F.n}
    (hx : planePoint F x = e !₂[σ * √(γ a), a]) (hy : planePoint F y = e !₂[σ * √(γ b), b]) :
    Joins (planePoint F ⁻¹' (interior (e '' Knot.unitSquare))ᶜ)
      {w | ∃ q ∈ Ioo a b, planePoint F w = e !₂[σ * √(γ q), q]} x y := by
  obtain ⟨g, hg, hg'⟩ := h.exists_path hσ hab.le hI hγ
  have hlt : ∀ q ∈ Icc a b, |σ * √(γ q)| < 1 := fun q hq => by
    rw [← sq_lt_one_iff_abs_lt_one, mul_pow, Real.sq_sqrt (hγ q hq), sq, hσ, one_mul]
    exact h.lt_one q (hI hq)
  have heq : ∀ q ∈ Icc a b, ∀ w, planePoint F w = e !₂[σ * √(γ q), q] → g q = w := fun q hq w hw =>
    h.eq_of_eq _ _ ⟨_, ⟨by simpa using (hlt q hq).le, by simpa using abs_le.2 (hI hq)⟩,
      (hg' q hq).symm⟩ ((hg' q hq).trans hw.symm)
  have hi : InjOn g (Icc a b) := fun s hs t ht hst => by
    have h1 := (hg' s hs).symm.trans ((congrArg (planePoint F) hst).trans (hg' t ht))
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) (e.injective h1)
  have key := runsPast_or hab hg hi (S := planePoint F ⁻¹' (interior (e '' Knot.unitSquare))ᶜ)
    fun q hq hm => hm ?_
  · rw [heq a (left_mem_Icc.2 hab.le) x hx, heq b (right_mem_Icc.2 hab.le) y hy] at key
    have hW : {w | ∃ q ∈ Ioo a b, planePoint F w = e !₂[σ * √(γ q), q]} = g '' Ioo a b := by
      ext w
      exact exists_congr fun q => and_congr_right fun hq =>
        ⟨heq q (Ioo_subset_Icc_self hq) w, fun hw => hw ▸ hg' q (Ioo_subset_Icc_self hq)⟩
    rw [hW]
    exact key
  · have hq' := Ioo_subset_Icc_self hq
    rw [hg' q hq', mem_interior_image_unitSquare]
    exact ⟨by simpa using hlt q hq', by
      simpa using abs_lt.2 ⟨(hI (left_mem_Icc.2 hab.le)).1.trans_lt hq.1,
        hq.2.trans_le (hI (right_mem_Icc.2 hab.le)).2⟩⟩

/-- A point of the link over the open square has its place in the square on a branch. -/
theorem exists_of_notMem {w : CirclePoint F.n}
    (hw : w ∉ planePoint F ⁻¹' (interior (e '' Knot.unitSquare))ᶜ) :
    ∃ q ∈ Ioo (-1 : ℝ) 1, 0 ≤ γ q ∧
      (planePoint F w = e !₂[1 * √(γ q), q] ∨ planePoint F w = e !₂[-1 * √(γ q), q]) := by
  rw [mem_preimage, mem_compl_iff, not_not, ← e.apply_symm_apply (planePoint F w),
    mem_interior_image_unitSquare] at hw
  set z := e.symm (planePoint F w) with hz
  have h1 := h.sq_eq w z ⟨hw.1.le, hw.2.le⟩ (e.apply_symm_apply _).symm
  refine ⟨z 1, abs_lt.1 hw.2, h1 ▸ sq_nonneg _, ?_⟩
  rw [← h1, Real.sqrt_sq_eq_abs, ← e.apply_symm_apply (planePoint F w), ← hz]
  refine (le_total 0 (z 0)).imp (fun h2 => ?_) fun h2 => ?_ <;> congr 1 <;> ext k <;> fin_cases k
  · simp [abs_of_nonneg h2]
  · simp
  · simp [abs_of_nonpos h2]
  · simp

/-- Over a curve that runs through the square the link joins the lower points to the upper ones. -/
theorem hasArcs_of_through (hγ : Knot.IsThroughProfile γ) {p : Fin 4 → CirclePoint F.n}
    (hp : ∀ i, planePoint F (p i) = e (corner γ i)) :
    HasArcs (planePoint F ⁻¹' (interior (e '' Knot.unitSquare))ᶜ) fun i => p (i + 1) := by
  have h0 : ∀ q ∈ Icc (-1 : ℝ) 1, 0 ≤ γ q := fun q hq => (hγ q hq).le
  refine ⟨_, _, h.joins_branch (σ := 1) (one_mul 1) (by norm_num) subset_rfl h0 ?_ ?_,
    (h.joins_branch (σ := -1) (by norm_num) (by norm_num) subset_rfl h0 ?_ ?_).symm,
    fun w hw => ?_⟩
  · simpa [corner] using hp 1
  · simpa [corner] using hp 2
  · simpa [corner] using hp 0
  · simpa [corner] using hp 3
  · obtain ⟨q, hq, -, h1⟩ := h.exists_of_notMem hw
    exact h1.imp (fun h1 => ⟨q, hq, h1⟩) fun h1 => ⟨q, hq, h1⟩

/-- Over a curve that is cut the link joins the two lower points and the two upper ones. -/
theorem hasArcs_of_cut (hγ : Knot.IsCutProfile γ) {p : Fin 4 → CirclePoint F.n}
    (hp : ∀ i, planePoint F (p i) = e (corner γ i)) :
    HasArcs (planePoint F ⁻¹' (interior (e '' Knot.unitSquare))ᶜ) p := by
  have hinj : Injective p := fun i j hij => corner_injective (pos_of_isCutProfile hγ abs_one)
    (pos_of_isCutProfile hγ (by simp)) (e.injective ((hp i).symm.trans ((congrArg _ hij).trans
      (hp j))))
  obtain ⟨a, b, ha, hab, hb, hγ⟩ := hγ
  have hlow : Icc (-1) a ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc_right (by linarith)
  have hhigh : Icc b 1 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc_left (by linarith)
  have h0 : ∀ q ∈ Icc (-1 : ℝ) 1, 0 ≤ γ q ↔ q ≤ a ∨ b ≤ q := fun q hq => by
    rw [← not_lt, (hγ q hq).1, not_and_or, not_lt, not_lt]
  have hz : ∀ q, q = a ∨ q = b → γ q = 0 ∧ |q| < 1 := fun q hq => by
    have h1 : -1 < q ∧ q < 1 := by rcases hq with rfl | rfl <;> constructor <;> linarith
    exact ⟨(hγ q ⟨h1.1.le, h1.2.le⟩).2.2 hq, abs_lt.2 h1⟩
  -- the two turning points
  have hturn : ∀ q, q = a ∨ q = b → ∃ t,
      t ∉ planePoint F ⁻¹' (interior (e '' Knot.unitSquare))ᶜ ∧
        ∀ σ : ℝ, planePoint F t = e !₂[σ * √(γ q), q] := fun q hq => by
    obtain ⟨h1, h2⟩ := hz q hq
    obtain ⟨t, ht⟩ := h.exists_eq !₂[0, q] ⟨by simp, by simpa using h2.le⟩ (by simp [h1])
    refine ⟨t, not_not.2 ?_, fun σ => by simpa [h1] using ht⟩
    rw [ht, mem_interior_image_unitSquare]
    exact ⟨by simp, by simpa using h2⟩
  obtain ⟨u, hu, hup⟩ := hturn b (Or.inr rfl)
  obtain ⟨t, ht, htp⟩ := hturn a (Or.inl rfl)
  have hS : ∀ i, p i ∈ planePoint F ⁻¹' (interior (e '' Knot.unitSquare))ᶜ := fun i hi => by
    rw [hp, mem_interior_image_unitSquare] at hi
    exact hi.2.ne (abs_corner i)
  have hlow' : ∀ q ∈ Icc (-1) a, 0 ≤ γ q := fun q hq => (h0 q (hlow hq)).2 (Or.inl hq.2)
  have hhigh' : ∀ q ∈ Icc b 1, 0 ≤ γ q := fun q hq => (h0 q (hhigh hq)).2 (Or.inr hq.1)
  refine ⟨_, _, (h.joins_branch (σ := -1) (by norm_num) ha hlow hlow' ?_ (htp _)).trans
      (h.joins_branch (σ := 1) (one_mul 1) ha hlow hlow' ?_ (htp _)) ht (hS 0) (hS 1)
        (hinj.ne (by decide)),
    (h.joins_branch (σ := 1) (one_mul 1) hb hhigh hhigh' (hup _) ?_).symm.trans
      (h.joins_branch (σ := -1) (by norm_num) hb hhigh hhigh' (hup _) ?_).symm hu (hS 2) (hS 3)
        (hinj.ne (by decide)), fun w hw => ?_⟩
  · simpa [corner] using hp 0
  · simpa [corner] using hp 1
  · simpa [corner] using hp 2
  · simpa [corner] using hp 3
  · obtain ⟨q, hq, hq0, h1⟩ := h.exists_of_notMem hw
    have h2 : ∀ {t}, t ∉ planePoint F ⁻¹' (interior (e '' Knot.unitSquare))ᶜ →
        (∀ σ : ℝ, planePoint F t = e !₂[σ * √(γ q), q]) → w = t := fun {t} ht htp =>
      (h.eq_of_eq t w (interior_subset (not_not.1 ht))
        (h1.elim (fun h1 => (htp 1).trans h1.symm) fun h1 => (htp (-1)).trans h1.symm)).symm
    rcases (h0 q (Ioo_subset_Icc_self hq)).1 hq0 with h3 | h3
    · left
      rcases h3.eq_or_lt with rfl | h3
      · exact Or.inl (h2 ht htp)
      · exact Or.inr (h1.symm.imp (fun h1 => ⟨q, ⟨hq.1, h3⟩, h1⟩) fun h1 => ⟨q, ⟨hq.1, h3⟩, h1⟩)
    · right
      rcases h3.eq_or_lt with rfl | h3
      · exact Or.inl (h2 hu hup)
      · exact Or.inr (h1.imp (fun h1 => ⟨q, ⟨h3, hq.2⟩, h1⟩) fun h1 => ⟨q, ⟨h3, hq.2⟩, h1⟩)

end IsCurveOver

end FurtherTheorems.TangleCobordism
