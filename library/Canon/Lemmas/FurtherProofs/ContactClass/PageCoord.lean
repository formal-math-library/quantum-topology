/-
Coordinates over the explicit page of an open book.
-/
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherProofs.ContactClass.BookPage

/-!
# Coordinates over the explicit page

Off the binding a point of an open book with an explicit page is the turn of a point of the page.
The coordinates of that point are smooth off one page, keep the orientation of the pages, and near
the binding they do not depend on the angle.

## Main results

* `ContactClass.IsBookPage.exists_turn_eq`: a point is the turn of a point of the page with its
  coordinates.
* `ContactClass.IsBookPage.contMDiffAt_pageCoord`: the coordinates are smooth off the binding and
  the seam.
* `ContactClass.IsBookPage.extDeriv_pageCoord_pos`: they keep the orientation of the pages.
* `ContactClass.IsBookPage.pageCoord_tube`: in the tubes they do not depend on the angle.
* `ContactClass.IsBookPage.apply_pageCoord_pos`: the Liouville form is positive along the tubes.
-/

open Set Function Filter Module Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace ContactClass

/-- The angle measured from a seam. -/
theorem neg_exp_seamAngle {c z : ℂ} (hc : ‖c‖ = 1) (hz : ‖z‖ = 1) :
    -Complex.exp (seamAngle c z * Complex.I) = z := by
  have h : ∀ {u : ℂ}, ‖u‖ = 1 → Complex.exp (Complex.arg u * Complex.I) = u := fun {u} hu => by
    simpa [hu] using Complex.norm_mul_exp_arg_mul_I u
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  rw [seamAngle, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
    h (by rw [norm_mul, hc, hz, one_mul]), h (by rw [norm_neg, hc])]
  field_simp

/-- The angle measured from a seam is smooth off the seam. -/
theorem contDiffAt_seamAngle {c z : ℂ} (h : c * z ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (seamAngle c) z := by
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => c * w) z := contDiffAt_const.mul contDiffAt_id
  have h2 : ContDiffAt ℝ ∞ Complex.log (c * z) := (Complex.contDiffAt_log h).restrict_scalars ℝ
  have h3 := (Complex.imCLM.contDiff.contDiffAt.comp (c * z) h2).comp z h1
  exact (h3.sub (contDiffAt_const (c := Complex.arg (-c)))).congr_of_eventuallyEq
    (Eventually.of_forall fun w => by simp [seamAngle, Complex.log_im])

/-- On the unit circle the differential of the angle measured from a seam is the turning form. -/
theorem fderiv_seamAngle {c z : ℂ} (hz : ‖z‖ = 1) (h : c * z ∈ Complex.slitPlane) (u : ℂ) :
    fderiv ℝ (seamAngle c) z u = (conj z * u).im := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at h
  have h1 : HasDerivAt (fun w : ℂ => Complex.log (c * w)) (c * 1 / (c * z)) z :=
    ((hasDerivAt_id z).const_mul c).clog h
  have h2 := Complex.imCLM.hasFDerivAt.comp z (h1.hasFDerivAt.restrictScalars ℝ)
  have h3 : HasFDerivAt (seamAngle c) (Complex.imCLM.comp
      ((ContinuousLinearMap.toSpanSingleton ℂ (c * 1 / (c * z))).restrictScalars ℝ)) z :=
    (h2.sub_const (Complex.arg (-c))).congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [seamAngle, Complex.log_im])
  rw [h3.fderiv]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (hz ▸ one_ne_zero)
  have h4 : conj z = z⁻¹ := by rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
  have h5 : u * (c * 1 / (c * z)) = conj z * u := by
    rw [h4]
    field_simp
  simpa using congrArg Complex.im h5

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M} {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}

namespace IsBookPage

/-- A turn and the turn back. -/
theorem turn_neg (h : IsBookPage o π T H j B lam φ) (t : ℝ) (x : M) : H t (H (-t) x) = x := by
  rw [← h.turn_add, add_neg_cancel, h.turn_zero]

/-- The turn keeps the complement of the binding. -/
theorem turn_notMem (h : IsBookPage o π T H j B lam φ) (t : ℝ) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) : H t x ∉ ⋃ i, range (L i) := fun hm => hx <| by
  have h1 := h.turn_binding (-t) _ hm
  rw [← h.turn_add, neg_add_cancel, h.turn_zero] at h1
  exact h1 ▸ hm

/-- A point is turned to the page of angle `π`. -/
theorem exists_apply_eq (h : IsBookPage o π T H j B lam φ) {c : ℂ} (hc : ‖c‖ = 1) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) : ∃ p, j p = H (-seamAngle c (π x)) x := by
  refine (h.range_page ▸ Or.inr ?_ : H (-seamAngle c (π x)) x ∈ range j)
  have h1 := neg_exp_seamAngle hc (h.isOpenBook.1 x hx).2.1
  rw [mem_ofPred_eq, h.angle_turn _ x hx]
  nth_rw 2 [← h1]
  rw [mul_neg, ← Complex.exp_add]
  simp

/-- Near a point off the binding and the seam, the turn to the page is smooth. -/
theorem contMDiffAt_turn (h : IsBookPage o π T H j B lam φ) {c : ℂ} {x : M}
    (hx : x ∉ ⋃ i, range (L i)) (hs : c * π x ∈ Complex.slitPlane) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y => H (-seamAngle c (π y)) y) x := by
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => -seamAngle c (π y)) x :=
    ((contDiffAt_seamAngle hs).neg.contMDiffAt).comp x (h.isOpenBook.1 x hx).1
  exact (h.contMDiff_turn _).comp x (h1.prodMk contMDiffAt_id)

/-- The turns keep the orientation. -/
theorem preserves_turn (h : IsBookPage o π T H j B lam φ) (t : ℝ) : o.Preserves o (H t) := by
  have hs : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (H t) := fun t =>
    h.contMDiff_turn.comp (contMDiff_const.prodMk contMDiff_id)
  exact o.preserves_of_diffeomorph_family (fun t => ⟨⟨H t, H (-t),
    fun x => by simpa using h.turn_neg (-t) x, h.turn_neg t⟩, hs t, hs (-t)⟩) h.contMDiff_turn
    (Diffeomorph.ext h.turn_zero) t

/-- On vectors tangent to the pages the turn to the page of angle `π` is one of the turns. -/
theorem mfderiv_turn_apply (h : IsBookPage o π T H j B lam φ) {c : ℂ} {x : M}
    (hx : x ∉ ⋃ i, range (L i)) (hs : c * π x ∈ Complex.slitPlane) {v : TangentSpace (𝓡 3) x}
    (hv : (conj (π x) * dC π x v).im = 0) :
    mfderiv (𝓡 3) (𝓡 3) (fun y => H (-seamAngle c (π y)) y) x v =
      mfderiv (𝓡 3) (𝓡 3) (H (-seamAngle c (π x))) x v := by
  have hπ := h.isOpenBook.1 x hx
  have ha := (contDiffAt_seamAngle hs).neg
  have hF := fun p => h.contMDiff_turn.mdifferentiableAt (x := p) (by simp)
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -seamAngle c (π y)) x :=
    (ha.contMDiffAt.comp x hπ.1).mdifferentiableAt (by simp)
  have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -seamAngle c (π y)) x v = (0 : ℝ) := by
    refine (mfderiv_comp_apply x (ha.differentiableAt (by simp)).mdifferentiableAt
      (hπ.1.mdifferentiableAt (by simp)) v).trans ?_
    rw [mfderiv_eq_fderiv, fderiv_fun_neg]
    exact (congrArg Neg.neg ((fderiv_seamAngle hπ.2.1 hs _).trans hv)).trans neg_zero
  have h3 := mfderiv_comp_apply x (hF _) (h1.prodMk mdifferentiableAt_id) v
  have h4 := mfderiv_comp_apply x (hF _)
    ((mdifferentiableAt_const (c := -seamAngle c (π x))).prodMk mdifferentiableAt_id) v
  rw [mfderiv_prodMk h1 mdifferentiableAt_id] at h3
  rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id, mfderiv_const] at h4
  refine h3.trans (Eq.trans ?_ h4.symm)
  exact congrArg (fun r : ℝ => mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun p : ℝ × M => H p.1 p.2)
    (-seamAngle c (π x), x) (r, mfderiv (𝓡 3) (𝓡 3) id x v)) h2

section

variable [T2Space M]

/-- The turns turn the angle. -/
theorem dC_turn (h : IsBookPage o π T H j B lam φ) (t : ℝ) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) (v : TangentSpace (𝓡 3) x) :
    dC π (H t x) (mfderiv (𝓡 3) (𝓡 3) (H t) x v) = Complex.exp (t * Complex.I) * dC π x v := by
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (H t) :=
    h.contMDiff_turn.comp (contMDiff_const.prodMk contMDiff_id)
  have he : π ∘ H t =ᶠ[𝓝 x] fun y => Complex.exp (t * Complex.I) * π y := by
    filter_upwards [L.isClosed_carrier.isOpen_compl.mem_nhds hx] with y hy
    exact h.angle_turn t y hy
  have h1 := mfderiv_comp_apply x
    ((h.isOpenBook.1 _ (h.turn_notMem t hx)).1.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp)) v
  rw [he.mfderiv_eq] at h1
  have h2 := mfderiv_comp_apply x (I'' := 𝓘(ℝ, ℂ))
    (g := fun z : ℂ => Complex.exp (t * Complex.I) * z)
    (differentiableAt_id.const_mul _).mdifferentiableAt
    ((h.isOpenBook.1 x hx).1.mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv, fderiv_const_mul differentiableAt_id] at h2
  exact h1.symm.trans (h2.trans (by rw [fderiv_fun_id]; rfl))

/-- The points off the binding and the seam make an open set. -/
theorem eventually_notMem (h : IsBookPage o π T H j B lam φ) {c : ℂ} {x : M}
    (hx : x ∉ ⋃ i, range (L i)) (hs : c * π x ∈ Complex.slitPlane) :
    ∀ᶠ y in 𝓝 x, y ∉ (⋃ i, range (L i)) ∧ c * π y ∈ Complex.slitPlane := by
  filter_upwards [L.isClosed_carrier.isOpen_compl.mem_nhds hx,
    (continuousAt_const.mul (h.isOpenBook.1 x hx).1.continuousAt).eventually
      (Complex.isOpen_slitPlane.mem_nhds hs)] with y h1 h2 using ⟨h1, h2⟩

end

variable [Nonempty P]

/-- The coordinates of a point are those of the point of the page to which it is turned. -/
theorem pageCoord_eq (h : IsBookPage o π T H j B lam φ) {c : ℂ} {x : M} {p : P}
    (hp : j p = H (-seamAngle c (π x)) x) : pageCoord π H j φ c x = φ p := by
  rw [pageCoord, ← hp, leftInverse_invFun h.injective_page]

/-- A point is the turn of a point of the page with its coordinates. -/
theorem exists_turn_eq (h : IsBookPage o π T H j B lam φ) {c : ℂ} (hc : ‖c‖ = 1) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) : ∃ p, φ p = pageCoord π H j φ c x ∧
      H (seamAngle c (π x)) (j p) = x ∧ 0 < B.height (φ p) := by
  obtain ⟨p, hp⟩ := h.exists_apply_eq hc hx
  refine ⟨p, (h.pageCoord_eq hp).symm, by rw [hp, h.turn_neg], lt_of_le_of_ne ?_ fun h0 => ?_⟩
  · exact h.range_coord.subset (mem_range_self p)
  · exact h.turn_notMem _ hx (hp ▸ (h.height_eq_zero_iff p).1 h0.symm)

/-- In the tubes the coordinates do not depend on the angle. -/
theorem pageCoord_tube (h : IsBookPage o π T H j B lam φ) {c : ℂ} (hc : ‖c‖ = 1) (i : Fin n)
    (t : ℝ) {w : ℂ} (hw : w ≠ 0) (hw1 : ‖w‖ ≤ 1) : ∃ p, j p = T i (t, -(‖w‖ : ℂ)) ∧
      pageCoord π H j φ c (T i (t, w)) = φ p := by
  have hx : T i (t, w) ∉ ⋃ i, range (L i) :=
    FarFloer.Contact.notMem_iUnion_range_of_ne_zero T i t hw
  obtain ⟨p, hp⟩ := h.exists_apply_eq hc hx
  refine ⟨p, ?_, h.pageCoord_eq hp⟩
  have h1 := neg_exp_seamAngle hc (h.isOpenBook.1 _ hx).2.1
  have hn : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
  rw [hp, h.turn_tube i _ hw1]
  refine congrArg (fun z => T i (t, z)) ?_
  have h2 : w = -Complex.exp (seamAngle c (π (T i (t, w))) * Complex.I) * ‖w‖ := by
    rw [h1, h.angle_tube i t w hw, div_mul_cancel₀ _ hn]
  nth_rw 2 [h2]
  rw [← mul_assoc, mul_neg, ← Complex.exp_add]
  simp

variable [T2Space M]

/-- Near a point off the binding and the seam, the point of the page is smooth. -/
theorem contMDiffAt_invFun (h : IsBookPage o π T H j B lam φ) {c : ℂ} (hc : ‖c‖ = 1) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) (hs : c * π x ∈ Complex.slitPlane) :
    ContMDiffAt (𝓡 3) (𝓡∂ 2) ∞ (fun y => invFun j (H (-seamAngle c (π y)) y)) x := by
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (h.eventually_notMem hx hs)
  refine ContMDiffOn.contMDiffAt (h.lift_page (s := U) fun y hy => ?_) (hUo.mem_nhds hxU)
  refine ((h.contMDiffAt_turn (hU y hy).1 (hU y hy).2).contMDiffWithinAt).congr (fun z hz => ?_) ?_
  · exact invFun_eq (h.exists_apply_eq hc (hU z hz).1)
  · exact invFun_eq (h.exists_apply_eq hc (hU y hy).1)

/-- The coordinates are smooth off the binding and the seam. -/
theorem contMDiffAt_pageCoord (h : IsBookPage o π T H j B lam φ) {c : ℂ} (hc : ‖c‖ = 1) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) (hs : c * π x ∈ Complex.slitPlane) :
    ContMDiffAt (𝓡 3) (𝓡 2) ∞ (pageCoord π H j φ c) x :=
  (h.contMDiff_coord _).comp x (h.contMDiffAt_invFun hc hx hs)

/-- The coordinates keep the orientation of the pages. -/
theorem extDeriv_pageCoord_pos (h : IsBookPage o π T H j B lam φ) {c : ℂ} (hc : ‖c‖ = 1) {x : M}
    (hx : x ∉ ⋃ i, range (L i)) (hs : c * π x ∈ Complex.slitPlane)
    (b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x)) (hb : b.orientation = o.toFun x)
    (h0 : (conj (π x) * dC π x (frame b 0)).im = 0) (h1 : (conj (π x) * dC π x (frame b 1)).im = 0)
    (h2 : 0 < (conj (π x) * dC π x (frame b 2)).im) :
    0 < Manifold.extDeriv (𝓡 2) lam (pageCoord π H j φ c x)
      ![mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ c) x (frame b 0),
        mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ c) x (frame b 1)] := by
  have key : ∀ {p : P} {y : M} (_ : j p = y) (_ : y ∉ ⋃ i, range (L i))
      (a a' : TangentSpace (𝓡∂ 2) p)
      (c : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) y)), c.orientation = o.toFun y →
      frame c 0 = (show Space3 from mfderiv (𝓡∂ 2) (𝓡 3) j p a) →
      frame c 1 = (show Space3 from mfderiv (𝓡∂ 2) (𝓡 3) j p a') →
      0 < (conj (π y) * dC π y (frame c 2)).im → 0 < Manifold.extDeriv (𝓡 2) lam (φ p)
        ![mfderiv (𝓡∂ 2) (𝓡 2) φ p a, mfderiv (𝓡∂ 2) (𝓡 2) φ p a'] := by
    rintro p _ rfl hp a a' c hc h0 h1 h2
    exact h.extDeriv_pos p hp a a' c hc h0 h1 h2
  set g : M → P := fun y => invFun j (H (-seamAngle c (π y)) y) with hg
  have hgs := (h.contMDiffAt_invFun hc hx hs).mdifferentiableAt (by simp)
  have hgx : j (g x) = H (-seamAngle c (π x)) x := invFun_eq (h.exists_apply_eq hc hx)
  have hd : ∀ v, mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ c) x v =
      mfderiv (𝓡∂ 2) (𝓡 2) φ (g x) (mfderiv (𝓡 3) (𝓡∂ 2) g x v) := fun v =>
    mfderiv_comp_apply x (h.contMDiff_coord.mdifferentiableAt (by simp)) hgs v
  have hj : ∀ v : TangentSpace (𝓡 3) x, (conj (π x) * dC π x v).im = 0 →
      (show Space3 from mfderiv (𝓡∂ 2) (𝓡 3) j (g x) (mfderiv (𝓡 3) (𝓡∂ 2) g x v)) =
        mfderiv (𝓡 3) (𝓡 3) (H (-seamAngle c (π x))) x v := fun v hv => by
    refine (mfderiv_comp_apply x (h.contMDiff_page.mdifferentiableAt (by simp)) hgs v).symm.trans ?_
    have he : j ∘ g =ᶠ[𝓝 x] fun y => H (-seamAngle c (π y)) y := by
      filter_upwards [h.eventually_notMem hx hs] with y hy
      exact invFun_eq (h.exists_apply_eq hc hy.1)
    rw [he.mfderiv_eq]
    exact h.mfderiv_turn_apply hx hs hv
  obtain ⟨A, hA, hAo⟩ := h.preserves_turn (-seamAngle c (π x)) x
  have hb' : (b.map A).orientation = o.toFun (H (-seamAngle c (π x)) x) := by
    rw [Basis.orientation_map, hb]
    refine Eq.trans ?_ hAo
    generalize Orientation.map (Fin (finrank ℝ Space3)) A (o.toFun x) = w
    induction w using Module.Ray.ind with | _ u hu => ?_
    rfl
  have hf : ∀ k, frame (b.map A) k = mfderiv (𝓡 3) (𝓡 3) (H (-seamAngle c (π x))) x (frame b k) :=
    fun k => hA _
  have hpos := key hgx (h.turn_notMem _ hx) (mfderiv (𝓡 3) (𝓡∂ 2) g x (frame b 0))
    (mfderiv (𝓡 3) (𝓡∂ 2) g x (frame b 1)) (b.map A) hb' ((hf 0).trans (hj _ h0).symm)
    ((hf 1).trans (hj _ h1).symm) ?_
  · rw [hd, hd]
    exact hpos
  · rw [hf, h.dC_turn _ hx, h.angle_turn _ x hx, map_mul, mul_mul_mul_comm, ← Complex.exp_conj,
      ← Complex.exp_add]
    simpa using h2

/-- The Liouville form is positive along the tubes. -/
theorem apply_pageCoord_pos (h : IsBookPage o π T H j B lam φ) {c : ℂ} (hc : ‖c‖ = 1) (i : Fin n)
    (t : ℝ) {w : ℂ} (hw : w ≠ 0) (hw1 : ‖w‖ ≤ 1) (hs : c * w ∈ Complex.slitPlane) :
    0 < lam (pageCoord π H j φ c (T i (t, w)))
      ![mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ c) (T i (t, w))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) ((1 : ℝ), (0 : ℂ)))] := by
  have key : ∀ {p : P} {y : Y} (_ : y = φ p) (_ : j p = T i (t, -(‖w‖ : ℂ)))
      (a : TangentSpace (𝓡∂ 2) p) (v : TangentSpace (𝓡 2) y),
      (show Space3 from mfderiv (𝓡∂ 2) (𝓡 3) j p a) =
        (show Space3 from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, -(‖w‖ : ℂ)) ((1 : ℝ), (0 : ℂ))) →
      v = (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) (𝓡 2) φ p a) → 0 < lam y ![v] := by
    rintro p _ rfl hp a _ ha rfl
    exact h.apply_pos i t ‖w‖ (norm_nonneg w) hw1 p hp a ha
  have hT : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) := by
    have h1 := T.contMDiff i
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
  have hl : ∀ z : ℂ, HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : ℂ)) t := fun z =>
    (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  have hTl : ∀ z : ℂ, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => T i (s, z)) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, z) ((1 : ℝ), (0 : ℂ)) := fun z => by
    refine (mfderiv_comp_apply t (hT.mdifferentiableAt (by simp))
      (hl z).differentiableAt.mdifferentiableAt (1 : ℝ)).trans ?_
    rw [mfderiv_eq_fderiv]
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, z)) (hl z).deriv
  have hTs : ∀ z : ℂ, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s => T i (s, z) := fun z =>
    hT.comp (contDiff_id.prodMk contDiff_const).contMDiff
  choose g hg hg' using fun s => h.pageCoord_tube hc i s hw hw1
  have hgs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g := contMDiffOn_univ.1 <|
    h.lift_page ((hTs (-(‖w‖ : ℂ))).contMDiffOn.congr fun s _ => hg s)
  have hx := FarFloer.Contact.notMem_iUnion_range_of_ne_zero T i t hw
  have hs' : c * π (T i (t, w)) ∈ Complex.slitPlane := by
    have hr : 0 < ‖w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hw)
    rw [h.angle_tube i t w hw, ← mul_div_assoc, div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv,
      Complex.mem_slitPlane_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact (Complex.mem_slitPlane_iff.1 hs).imp (mul_pos hr) (mul_ne_zero hr.ne')
  refine key (hg' t) (hg t) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) g t (1 : ℝ)) _ ?_ ?_
  · rw [← hTl, ← funext hg]
    exact (mfderiv_comp_apply t (h.contMDiff_page.mdifferentiableAt (by simp))
      (hgs.mdifferentiableAt (by simp)) (1 : ℝ)).symm
  · rw [← hTl]
    refine (mfderiv_comp_apply t ((h.contMDiffAt_pageCoord hc hx hs').mdifferentiableAt (by simp))
      ((hTs w).mdifferentiableAt (by simp)) (1 : ℝ)).symm.trans ?_
    rw [show pageCoord π H j φ c ∘ (fun s => T i (s, w)) = φ ∘ g from funext hg']
    exact mfderiv_comp_apply t (h.contMDiff_coord.mdifferentiableAt (by simp))
      (hgs.mdifferentiableAt (by simp)) (1 : ℝ)

end IsBookPage

end ContactClass
