/-
The crossing of two diameters of the disc in the proofs, and the official one.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.MulticurveLink
import Canon.Lemmas.Links2.Proofs.MarkedSurface.Reparam
import Canon.Other.Proofs.Lemmas.Skein.MarkedDisc.Links
import Canon.Published2.FourPointDisc

/-!
# The crossing in the disc with four marked points

In the proofs the crossing of the two diameters of the disc is the link `crossLink a b`, with the
height `a` on the horizontal and `b` on the vertical diameter.  The official crossing is a property
of a link in a disc with four marked points.  A link has this property exactly when it has the
points and the crossing data of `crossLink a b`: then it is this link with other parameters.

## Main definitions and results

* `Published2.Links.FourPointDisc.discCoord`: the disc of the proofs as an official disc with four
  marked points.
* `Published2.Links.FourPointDisc.isCrossing_crossLink_iff`: which of the two official crossings
  the link `crossLink a b` is.
* `Published2.Links.FourPointDisc.isCrossing_iff`: the official crossings are the links with the
  points and the crossing data of `crossLink a b`.
-/

noncomputable section

open Set Skein Skein.HomotopicMulticurves
open Canon (SmoothDisc discSurface planePoint)
open Canon.SmoothDisc (clamp val_clamp clamp_val continuous_clamp continuous_val point)
open Canon.discSurface
open Published2.Links.MarkedSurface
open scoped Manifold ContDiff

namespace Published2.Links.FourPointDisc

/-- The marked points of the disc of the proofs with four marked points. -/
abbrev cardinals : Set (discSurface cardinalPoints).carrier := (discSurface cardinalPoints).marked

/-- The complex coordinate `x + i y` of the point `(x, y)` of the disc. -/
def toComplex (z : SmoothDisc) : ℂ := ⟨z.val 0, z.val 1⟩

theorem norm_toComplex (z : SmoothDisc) : ‖toComplex z‖ = ‖z.val‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Canon.norm_sq_plane, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [toComplex]
  ring

/-- The point of the disc with a given complex coordinate. -/
def ofComplex (w : Metric.closedBall (0 : ℂ) 1) : SmoothDisc := clamp (planePoint w.1.re w.1.im)

theorem toComplex_ofComplex (w : Metric.closedBall (0 : ℂ) 1) : toComplex (ofComplex w) = w := by
  have hw : ‖planePoint w.1.re w.1.im‖ ≤ 1 := by
    have := mem_closedBall_zero_iff.1 w.2
    rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply] at this
    rw [← sq_le_one_iff₀ (norm_nonneg _), Canon.norm_sq_plane]
    simpa [sq] using this
  rw [toComplex, ofComplex, val_clamp hw]
  rfl

theorem toComplex_injective : Function.Injective toComplex := fun _ _ h =>
  Canon.SmoothDisc.val_injective
    (Canon.plane_ext (congrArg Complex.re h) (congrArg Complex.im h))

theorem continuous_toComplex : Continuous toComplex :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (((PiLp.continuous_apply 2 _ 0).comp continuous_val).prodMk
      ((PiLp.continuous_apply 2 _ 1).comp continuous_val))

theorem toComplex_point {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) : toComplex (point a b) = ⟨a, b⟩ := by
  rw [toComplex, Canon.SmoothDisc.val_point h]
  rfl

theorem mem_cardinalPoints_iff (z : SmoothDisc) :
    z ∈ cardinalPoints ↔ toComplex z ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ) := by
  classical
  have h (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≤ 1) : z = point a b ↔ toComplex z = ⟨a, b⟩ := by
    rw [← toComplex_point hab, toComplex_injective.eq_iff]
  simp only [cardinalPoints, Finset.mem_insert, Finset.mem_singleton, mem_insert_iff,
    mem_singleton_iff]
  rw [h 1 0 (by norm_num), h (-1) 0 (by norm_num), h 0 1 (by norm_num), h 0 (-1) (by norm_num)]
  simp only [Complex.ext_iff, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero]
  tauto

/-- **The disc of the proofs is a disc with four marked points**, with the complex coordinate
`x + i y` of the point `(x, y)`. -/
def discCoord : FourPointDisc cardinals where
  coord :=
    { toFun := fun z => ⟨toComplex z, mem_closedBall_zero_iff.2
        ((norm_toComplex z).trans_le (Canon.SmoothDisc.norm_val_le z))⟩
      invFun := ofComplex
      left_inv := fun _ => toComplex_injective (toComplex_ofComplex _)
      right_inv := fun w => Subtype.ext (toComplex_ofComplex w)
      continuous_toFun := continuous_toComplex.subtype_mk _
      continuous_invFun := continuous_clamp.comp (Canon.continuous_planePoint (by fun_prop)
        (by fun_prop)) }
  mem_marked := mem_cardinalPoints_iff

/-! ### The crossing -/

section Reparam

open Canon.MarkedSurface (Link CurveDiagram paramDomain innerDomain endParam)

/-- A direction of a strand is one of the same strand with another parameter. -/
theorem isStrandDirection_of_paramChange {S : Canon.MarkedSurface} {D D' : CurveDiagram S}
    {k : Fin D.numCurves} {l : Fin D'.numCurves} {r : Bool} {w : ℝ → ℝ}
    (ha : D'.isArc l = D.isArc k) (hw : IsParamChange (D.isArc k) r w)
    (he : ∀ t ∈ paramDomain (D.isArc k), D'.curve l (w t) = D.curve k t) {t : ℝ}
    (ht : t ∈ paramDomain (D.isArc k)) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : D.IsStrandDirection k t u) : D'.IsStrandDirection l (w t) u := by
  obtain ⟨ρ, hρ, hend, rfl⟩ := hu
  have hd := hw.deriv_pos t ht
  rw [hw.curveVelocityWithin_eq (ha ▸ D'.isTransverse.contMDiffOn l) he ht, smul_smul]
  set δ := derivWithin w (paramDomain (D.isArc k)) t
  have h0 : δ ≠ 0 := fun h0 => by simp [h0] at hd
  refine ⟨ρ * δ, mul_ne_zero hρ h0, fun hl => ?_, by rw [ha]⟩
  have hk : D.isArc k = true := ha.symm.trans hl
  have key : ∀ b, w t = endParam b → t = endParam (b ^^ r) := by
    intro b hb
    rcases Canon.MarkedSurface.mem_innerDomain_or_eq_endParam ht with h | ⟨-, b', rfl⟩
    · have h1 := hw.mapsTo_innerDomain h
      rw [hk, hb] at h1
      cases b <;> simp [innerDomain, endParam] at h1
    · rw [hw.apply_endParam hk] at hb
      cases b <;> cases b' <;> cases r <;> simp_all [endParam]
  constructor
  · intro h
    have := key false h
    cases r
    · exact mul_pos ((hend hk).1 this) (by simpa [turnSign] using hd)
    · exact mul_pos_of_neg_of_neg ((hend hk).2 this) (by simpa [turnSign] using hd)
  · intro h
    have := key true h
    cases r
    · exact mul_neg_of_neg_of_pos ((hend hk).2 this) (by simpa [turnSign] using hd)
    · exact mul_neg_of_pos_of_neg ((hend hk).1 this) (by simpa [turnSign] using hd)

variable {L L' : Link (discSurface cardinalPoints)} {top : Bool}

theorem component_crossDiagram (k : Fin 2) (z : SmoothDisc) :
    z ∈ crossDiagram.component k ↔ ![(toComplex z).im, (toComplex z).re] k = 0 := by
  refine (component_diagram crossDiagram_isPlane k z).trans ?_
  revert k
  exact Fin.forall_fin_two.2 ⟨exists_hLine_eq z, exists_vLine_eq z⟩

/-- A curve of a link on the two axes is an arc without double points that runs through the whole
of a diameter. -/
theorem curve_of_axes (h : ∀ z ∈ L.image, (toComplex z).im = 0 ∨ (toComplex z).re = 0)
    (k : Fin L.numCurves) : L.isArc k = true ∧ InjOn (L.curve k) (Icc 0 1) ∧
      ∃ l, ∀ z, z ∈ L.component k ↔ ![(toComplex z).im, (toComplex z).re] l = 0 := by
  obtain ⟨l, r, w, hl, hw, he⟩ := exists_paramChange (D' := crossDiagram)
    (fun z hz => (mem_image_crossDiagram z).2 (h z hz)) k
  have hk : L.isArc k = true := hl.symm
  rw [hk] at hw he
  have hinj : ∀ l : Fin 2, InjOn (crossDiagram.curve l) (Icc 0 1) := fun l s hs t ht e => by
    have e' := crossDiagram_isPlane.eq_of_clamp_eq (i := l) (j := l) hs ht e
    have key : ∀ l : Fin 2, ![hLine, vLine] l s = ![hLine, vLine] l t → s = t :=
      Fin.forall_fin_two.2 ⟨fun h => by simpa [hLine] using congrArg (fun v => v 0) h,
        fun h => by simpa [vLine] using congrArg (fun v => v 1) h⟩
    exact key l e'
  have hsurj : Icc (0 : ℝ) 1 ⊆ w '' Icc 0 1 := by
    have h0 : w 0 = endParam (false ^^ r) := hw.apply_endParam rfl false
    have h1 : w 1 = endParam (true ^^ r) := hw.apply_endParam rfl true
    have := intermediate_value_uIcc (f := w) (a := 0) (b := 1)
      (by rw [uIcc_of_le zero_le_one]; exact hw.contDiffOn.continuousOn)
    rw [uIcc_of_le (zero_le_one (α := ℝ)), h0, h1] at this
    cases r
    · simpa [endParam, uIcc_of_le] using this
    · simpa [endParam, uIcc_of_ge] using this
  refine ⟨hk, fun s hs t ht e => hw.injOn hs ht (hinj l (hw.mapsTo_paramDomain hs)
    (hw.mapsTo_paramDomain ht) ((he s hs).trans (e.trans (he t ht).symm))), l, fun z => ?_⟩
  refine Iff.trans ?_ (component_crossDiagram l z)
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hk] at ht
    exact ⟨w t, hw.mapsTo_paramDomain ht, he t ht⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hsurj ht
    exact ⟨s, by rwa [hk], (he s hs).symm⟩

/-- The curves of the link are the two diameters, the curve `i` on the horizontal and the curve `j`
on the vertical one, and the first is above exactly if `top` is true. -/
structure IsCross (L : Link (discSurface cardinalPoints)) (top : Bool) (i j : Fin L.numCurves) :
    Prop where
  eq_or_eq : ∀ k, k = i ∨ k = j
  im_eq_zero : ∀ z ∈ L.component i, (toComplex z).im = 0
  re_eq_zero : ∀ z ∈ L.component j, (toComplex z).re = 0
  le_iff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, L.curve i s = L.curve j t →
    (L.height j t ≤ L.height i s ↔ top = true)

/-- A link whose curves are on the two axes is on the axes. -/
theorem mem_axes {i j : Fin L.numCurves} (h : ∀ k, k = i ∨ k = j)
    (hi : ∀ z ∈ L.component i, (toComplex z).im = 0)
    (hj : ∀ z ∈ L.component j, (toComplex z).re = 0) :
    ∀ z ∈ L.image, (toComplex z).im = 0 ∨ (toComplex z).re = 0 := by
  intro z hz
  obtain ⟨k, hk⟩ := mem_iUnion.1 hz
  rcases h k with rfl | rfl
  exacts [.inl (hi z hk), .inr (hj z hk)]

namespace IsCross

variable {i j : Fin L.numCurves} (h : IsCross L top i j)
include h

theorem curve (k : Fin L.numCurves) : L.isArc k = true ∧ InjOn (L.curve k) (Icc 0 1) ∧
    ∃ l, ∀ z, z ∈ L.component k ↔ ![(toComplex z).im, (toComplex z).re] l = 0 :=
  curve_of_axes (mem_axes h.eq_or_eq h.im_eq_zero h.re_eq_zero) k

/-- The first curve is the whole horizontal diameter. -/
theorem mem_left_iff (z : SmoothDisc) : z ∈ L.component i ↔ (toComplex z).im = 0 := by
  obtain ⟨-, -, l, hl⟩ := h.curve i
  revert l
  refine Fin.forall_fin_two.2 ⟨fun hl => hl z, fun hl => ?_⟩
  have := h.im_eq_zero (point 0 1) ((hl _).2 (by simp [toComplex_point]))
  simp [toComplex_point] at this

/-- The second curve is the whole vertical diameter. -/
theorem mem_right_iff (z : SmoothDisc) : z ∈ L.component j ↔ (toComplex z).re = 0 := by
  obtain ⟨-, -, l, hl⟩ := h.curve j
  revert l
  refine Fin.forall_fin_two.2 ⟨fun hl => ?_, fun hl => hl z⟩
  have := h.re_eq_zero (point 1 0) ((hl _).2 (by simp [toComplex_point]))
  simp [toComplex_point] at this

/-- The points of the two diameters. -/
theorem mem_image_iff (z : SmoothDisc) :
    z ∈ L.image ↔ (toComplex z).im = 0 ∨ (toComplex z).re = 0 :=
  ⟨mem_axes h.eq_or_eq h.im_eq_zero h.re_eq_zero z, fun hz => hz.elim
    (fun hz => mem_iUnion.2 ⟨i, (h.mem_left_iff z).2 hz⟩)
    fun hz => mem_iUnion.2 ⟨j, (h.mem_right_iff z).2 hz⟩⟩

/-- The first diameter is not on the vertical axis. -/
theorem not_re : ¬∀ z ∈ L.component i, (toComplex z).re = 0 := fun hre => by
  have := hre (point 1 0) ((h.mem_left_iff _).2 (by simp [toComplex_point]))
  simp [toComplex_point] at this

/-- The two diameters are different curves. -/
theorem ne : i ≠ j := fun hij => h.not_re (hij ▸ h.re_eq_zero)

/-- Where the two diameters meet, the first is higher exactly if `top` is true, and the second
exactly if it is false. -/
theorem lt_iff {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (e : L.curve i s = L.curve j t) :
    (L.height j t < L.height i s ↔ top = true) ∧ (L.height i s < L.height j t ↔ top = false) := by
  have hi := (h.curve i).1
  have hj := (h.curve j).1
  have h0 : toComplex (L.curve i s) = 0 := Complex.ext
    (h.re_eq_zero _ (e ▸ ⟨t, by rwa [hj], rfl⟩)) (h.im_eq_zero _ ⟨s, by rwa [hi], rfl⟩)
  have hM : L.curve i s ∉ (discSurface cardinalPoints).marked := fun hm => by
    have := (mem_cardinalPoints_iff _).1 hm
    rw [h0] at this
    simp [eq_comm] at this
  have hin {k : Fin L.numCurves} {u : ℝ} (hu : u ∈ paramDomain (L.isArc k))
      (hne : L.curve k u ∉ (discSurface cardinalPoints).marked) : u ∈ innerDomain (L.isArc k) :=
    (Canon.MarkedSurface.mem_innerDomain_or_eq_endParam hu).resolve_right fun h =>
      hne ((L.isTransverse.mem_marked_iff hu).2 h)
  have hne := L.height_ne i j s (hin (by rwa [hi]) hM) t (hin (by rwa [hj]) (e ▸ hM)) e
    fun ⟨hij, _⟩ => h.ne hij
  have hle := h.le_iff s hs t ht e
  constructor
  · rw [← hle]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne.symm⟩
  · rw [← not_le, hle, Bool.not_eq_true]

end IsCross

/-- Two crossings with the same points and the same diameter above have the same crossing data. -/
theorem IsCross.isOver {i j : Fin L.numCurves} {i' j' : Fin L'.numCurves} (h : IsCross L top i j)
    (h' : IsCross L' top i' j') {p : (discSurface cardinalPoints).carrier}
    {u v : EuclideanSpace ℝ (Fin 2)} (hov : L.IsOver p u v) : L'.IsOver p u v := by
  obtain ⟨e, r, w, he⟩ := exists_paramChange_of_image_eq
    (ext fun z => (h.mem_image_iff z).trans (h'.mem_image_iff z).symm : L.image = L'.image)
  have hsub (k : Fin L.numCurves) : L.component k ⊆ L'.component (e k) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨w k t, by rw [(he k).1]; exact (he k).2.1.mapsTo_paramDomain ht, (he k).2.2 t ht⟩
  have hi : e i = i' := (h'.eq_or_eq _).resolve_right fun hj =>
    h.not_re fun z hz => h'.re_eq_zero z (hj ▸ hsub i hz)
  have hj : e j = j' := (h'.eq_or_eq _).resolve_left fun hj =>
    h.ne (e.injective (hi.trans hj.symm))
  obtain ⟨k, s, hs, l, t, ht, hks, hlt, hht, hu, hv⟩ := hov
  have hmem (k : Fin L.numCurves) {t : ℝ} (ht : t ∈ paramDomain (L.isArc k)) :
      w k t ∈ paramDomain (L.isArc k) := (he k).2.1.mapsTo_paramDomain ht
  refine ⟨e k, w k s, by rw [(he k).1]; exact hmem k hs, e l, w l t,
    by rw [(he l).1]; exact hmem l ht, ((he k).2.2 s hs).trans hks, ((he l).2.2 t ht).trans hlt, ?_,
    isStrandDirection_of_paramChange (he k).1 (he k).2.1 (he k).2.2 hs hu,
    isStrandDirection_of_paramChange (he l).1 (he l).2.1 (he l).2.2 ht hv⟩
  have e1 : L'.curve (e k) (w k s) = L'.curve (e l) (w l t) := by
    rw [(he k).2.2 s hs, (he l).2.2 t ht, hks, hlt]
  have hs' := hmem k hs
  have ht' := hmem l ht
  rw [(h.curve _).1] at hs ht hs' ht'
  rcases h.eq_or_eq k with rfl | rfl <;> rcases h.eq_or_eq l with rfl | rfl
  · exact absurd hht ((h.curve _).2.1 hs ht (hks.trans hlt.symm) ▸ lt_irrefl _)
  · rw [hi, hj] at e1 ⊢
    exact (h'.lt_iff hs' ht' e1).1.2 ((h.lt_iff hs ht (hks.trans hlt.symm)).1.1 hht)
  · rw [hi, hj] at e1 ⊢
    exact (h'.lt_iff ht' hs' e1.symm).2.2 ((h.lt_iff ht hs (hlt.trans hks.symm)).2.1 hht)
  · exact absurd hht ((h.curve _).2.1 hs ht (hks.trans hlt.symm) ▸ lt_irrefl _)

/-- Two crossings with the same diameter above have the same points and the same crossing data. -/
theorem IsCross.image_eq_and_isOver_eq {i j : Fin L.numCurves} {i' j' : Fin L'.numCurves}
    (h : IsCross L top i j) (h' : IsCross L' top i' j') :
    L.image = L'.image ∧ L.IsOver = L'.IsOver :=
  ⟨ext fun z => (h.mem_image_iff z).trans (h'.mem_image_iff z).symm,
    funext fun _ => funext fun _ => funext fun _ => propext ⟨h.isOver h', h'.isOver h⟩⟩

/-- The link `crossLink a b` consists of the two diameters. -/
theorem isCross_crossLink {a b : ℝ} (hab : a ≠ b) (h : top = true ↔ b < a) :
    IsCross (crossLink a b hab) top (0 : Fin 2) (1 : Fin 2) := by
  refine ⟨Fin.forall_fin_two.2 ⟨.inl rfl, .inr rfl⟩, fun z hz => ?_, fun z hz => ?_,
    fun s _ t _ _ => ?_⟩
  · obtain ⟨t, -, ht⟩ := (component_diagram crossDiagram_isPlane (0 : Fin 2) z).1 hz
    exact (congrArg (fun v => v 1) ht).symm
  · obtain ⟨t, -, ht⟩ := (component_diagram crossDiagram_isPlane (1 : Fin 2) z).1 hz
    exact (congrArg (fun v => v 0) ht).symm
  · exact ⟨fun hle => h.2 (lt_of_le_of_ne hle hab.symm), fun ht => (h.1 ht).le⟩

/-- The crossing data change when the heights of the diameters are exchanged. -/
theorem isOver_crossLink_ne {a b : ℝ} (hab : a ≠ b) :
    (crossLink a b hab).IsOver ≠ (crossLink b a hab.symm).IsOver := by
  intro h
  have hrev {p : (discSurface cardinalPoints).carrier} {u v : EuclideanSpace ℝ (Fin 2)}
      (ho : (crossLink b a hab.symm).IsOver p u v) : (crossLink a b hab).IsOver p v u := by
    obtain ⟨i, s, hs, j, t, ht, e, e', hlt, hu, hv⟩ := ho
    refine ⟨j, t, ht, i, s, hs, e', e, ?_, hv, hu⟩
    have key : ∀ i j : Fin 2, (![b, a] : Fin 2 → ℝ) j < (![b, a] : Fin 2 → ℝ) i →
        (![a, b] : Fin 2 → ℝ) i < (![a, b] : Fin 2 → ℝ) j := by
      simp [Fin.forall_fin_two]
    exact key i j hlt
  have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp : clamp (vLine (1 / 2)) = clamp (hLine (1 / 2)) := by
    congr 1
    refine Canon.plane_ext ?_ ?_ <;> norm_num [vLine, hLine]
  have hdir (k : Fin 2) : (crossLink a b hab).IsStrandDirection k (1 / 2)
      (Canon.MarkedSurface.curveVelocityWithin _ _ ((crossLink a b hab).curve k) (1 / 2)) :=
    ⟨1, one_ne_zero, fun _ => ⟨by norm_num, by norm_num⟩, (one_smul _ _).symm⟩
  rcases hab.lt_or_gt with hlt | hlt
  · have ho : (crossLink a b hab).IsOver (clamp (hLine (1 / 2))) _ _ :=
      ⟨(1 : Fin 2), _, h2, (0 : Fin 2), _, h2, hp, rfl, hlt, hdir 1, hdir 0⟩
    exact ho.asymm (hrev (h ▸ ho))
  · have ho : (crossLink a b hab).IsOver (clamp (hLine (1 / 2))) _ _ :=
      ⟨(0 : Fin 2), _, h2, (1 : Fin 2), _, h2, rfl, hp, hlt, hdir 0, hdir 1⟩
    exact ho.asymm (hrev (h ▸ ho))

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- The official crossing in terms of the curves and heights of a link of the proofs. -/
theorem isCrossing_iff_exists :
    discCoord.IsCrossing top (toMulticurveLink L) ↔ ∃ i j, IsCross L top i j := by
  classical
  have hr (i : Fin L.numCurves) : range (memberEquiv (toMarkedCurve L.toCurveDiagram) i).1.toFun =
      L.component i := by rw [memberEquiv_fst, range_toMarkedCurve]
  have hv {i : Fin L.numCurves} (hi : L.isArc i = true) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      (memberEquiv (toMarkedCurve L.toCurveDiagram) i).1.toFun t = L.curve i t := by
    rw [memberEquiv_fst]
    exact eqOn_officialCurve (L.isArc i) (L.curve i) (hi ▸ ht)
  have ho {i j : Fin L.numCurves} (hi : L.isArc i = true) (hj : L.isArc j = true) {s t : ℝ}
      (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (e : L.curve i s = L.curve j t) :
      (toMulticurveLink L).Over (memberEquiv (toMarkedCurve L.toCurveDiagram) i, s)
        (memberEquiv (toMarkedCurve L.toCurveDiagram) j, t) ↔ L.height j t ≤ L.height i s := by
    rw [over_toMulticurveLink_iff, hi, hj]
    exact ⟨fun h => h.2.2.2, fun h => ⟨hs, ht, e, h⟩⟩
  constructor
  · rintro ⟨x, y, hxy, hx, hy, h⟩
    obtain ⟨i, rfl⟩ := (memberEquiv (toMarkedCurve L.toCurveDiagram)).surjective x
    obtain ⟨j, rfl⟩ := (memberEquiv (toMarkedCurve L.toCurveDiagram)).surjective y
    have hi : ∀ z ∈ L.component i, (toComplex z).im = 0 := by
      rw [← hr]
      rintro _ ⟨t, rfl⟩
      exact hx t
    have hj : ∀ z ∈ L.component j, (toComplex z).re = 0 := by
      rw [← hr]
      rintro _ ⟨t, rfl⟩
      exact hy t
    have hij (k : Fin L.numCurves) : k = i ∨ k = j := (hxy (memberEquiv _ k)).imp
      (fun h => (memberEquiv _).injective h) fun h => (memberEquiv _).injective h
    have hA (k : Fin L.numCurves) : L.isArc k = true := (curve_of_axes (mem_axes hij hi hj) k).1
    refine ⟨i, j, hij, hi, hj, fun s hs t ht e => ?_⟩
    rw [← h s hs t ht (by rw [hv (hA i) hs, hv (hA j) ht, e])]
    exact (ho (hA i) (hA j) hs ht e).symm
  · rintro ⟨i, j, h⟩
    have hi := (h.curve i).1
    have hj := (h.curve j).1
    refine ⟨memberEquiv _ i, memberEquiv _ j, fun c => ?_, fun t => ?_, fun t => ?_,
      fun s hs t ht e => ?_⟩
    · obtain ⟨k, rfl⟩ := (memberEquiv (toMarkedCurve L.toCurveDiagram)).surjective c
      exact (h.eq_or_eq k).imp (congrArg _) (congrArg _)
    · exact h.im_eq_zero _ (hr i ▸ ⟨t, rfl⟩)
    · exact h.re_eq_zero _ (hr j ▸ ⟨t, rfl⟩)
    · have e' : L.curve i s = L.curve j t := (hv hi hs).symm.trans (e.trans (hv hj ht))
      exact (ho hi hj hs ht e').trans (h.le_iff s hs t ht e')

/-- **The official crossings are the links with the points and the crossing data of
`crossLink a b`.** -/
theorem isCrossing_iff {a b : ℝ} (hab : a ≠ b) (htop : top = true ↔ b < a) :
    discCoord.IsCrossing top (toMulticurveLink L) ↔
      L.image = (crossLink a b hab).image ∧ L.IsOver = (crossLink a b hab).IsOver := by
  rw [isCrossing_iff_exists]
  have hC := isCross_crossLink hab htop
  refine ⟨fun ⟨i, j, h⟩ => h.image_eq_and_isOver_eq hC, fun ⟨him, ho⟩ => ?_⟩
  obtain ⟨e, r, w, he⟩ := exists_paramChange_of_image_eq him
  have hsub (k : Fin L.numCurves) : L.component k ⊆ (crossLink a b hab).component (e k) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨w k t, by rw [(he k).1]; exact (he k).2.1.mapsTo_paramDomain ht, (he k).2.2 t ht⟩
  obtain ⟨i, hi⟩ := e.surjective (0 : Fin 2)
  obtain ⟨j, hj⟩ := e.surjective (1 : Fin 2)
  have hi0 : ∀ z ∈ L.component i, (toComplex z).im = 0 := fun z hz =>
    hC.im_eq_zero z (hi ▸ hsub i hz)
  have hj0 : ∀ z ∈ L.component j, (toComplex z).re = 0 := fun z hz =>
    hC.re_eq_zero z (hj ▸ hsub j hz)
  have hcross (top' : Bool) (hle : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      L.curve i s = L.curve j t → (L.height j t ≤ L.height i s ↔ top' = true)) :
      IsCross L top' i j :=
    ⟨fun k => (hC.eq_or_eq (e k)).imp (fun h => e.injective (h.trans hi.symm))
      fun h => e.injective (h.trans hj.symm), hi0, hj0, hle⟩
  have hA := curve_of_axes fun z hz => (hC.mem_image_iff z).1 (him ▸ hz)
  have h0 {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (est : L.curve i s = L.curve j t) : toComplex (L.curve i s) = 0 :=
    Complex.ext (hj0 _ ⟨t, by rwa [(hA j).1], est.symm⟩) (hi0 _ ⟨s, by rwa [(hA i).1], rfl⟩)
  refine ⟨i, j, hcross top fun s hs t ht est => ?_⟩
  by_contra hn
  have h' : IsCross L (!top) i j := hcross _ fun s' hs' t' ht' est' => by
    have e1 : L.curve i s' = L.curve i s :=
      toComplex_injective ((h0 hs' ht' est').trans (h0 hs ht est).symm)
    obtain rfl := (hA i).2.1 hs' hs e1
    obtain rfl := (hA j).2.1 ht' ht (est'.symm.trans est)
    cases top <;> simpa using hn
  have hC' := isCross_crossLink (top := !top) hab.symm (by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, htop, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h hab, le_of_lt⟩)
  exact isOver_crossLink_ne hab (ho.symm.trans (h'.image_eq_and_isOver_eq hC').2)

/-- **The link `crossLink a b` is the official crossing**, with the horizontal diameter above if
and only if its height `a` is the greater one. -/
theorem isCrossing_crossLink_iff {a b : ℝ} (hab : a ≠ b) :
    discCoord.IsCrossing top (toMulticurveLink (crossLink a b hab)) ↔ (top = true ↔ b < a) := by
  refine ⟨fun h => ?_, fun h => (isCrossing_iff hab h).2 ⟨rfl, rfl⟩⟩
  by_contra hn
  refine isOver_crossLink_ne hab ((isCrossing_iff hab.symm ?_).1 h).2
  rcases hab.lt_or_gt with hlt | hlt <;> cases top <;> simp_all [hlt.not_gt]

end Reparam

end Published2.Links.FourPointDisc
