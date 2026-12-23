/-
Inverse charts of thickened pieces of a ribbon graph, the sides of a box and the places of ports.
-/
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.FieldTheoryResults.SurgeryHQFT.RibbonGraph

/-!
# Charts of boxes

A box embedding has on a neighbourhood of the box an open image and a smooth inverse, so a linear
form of the box coordinates reads as a smooth function near the thickened piece.  The six sides of
the box are such forms.  The ports on a base of a coupon are disjoint intervals inside `(0, 1)`.

## Main results

* `HQFTExterior.exists_boxChart`: the inverse chart.
* `HQFTExterior.mfderiv_side_comp`: the differential of a side in the chart.
* `HQFTExterior.portPlace_inj`: ports do not meet.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace HQFTExterior

open FieldTheoryResults.SurgeryHQFT

variable {W : HQFT.Cobordism.{0} 2} {e : ℝ × ℝ × ℝ → W.W}

/-- A smooth inverse of a box embedding on the open image of a neighbourhood of the box. -/
structure BoxChart (e : ℝ × ℝ × ℝ → W.W) where
  /-- The neighbourhood of the box. -/
  dom : Set (ℝ × ℝ × ℝ)
  /-- The inverse. -/
  inv : W.W → ℝ × ℝ × ℝ
  isOpen_dom : IsOpen dom
  box_subset : box ⊆ dom
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ e dom
  isOpen_image : IsOpen (e '' dom)
  inv_apply : ∀ y ∈ dom, inv (e y) = y
  contMDiffOn_inv : ContMDiffOn (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ inv (e '' dom)
  mapsTo_interior : MapsTo e dom ((𝓡∂ (2 + 1)).interior W.W)

/-- A box embedding has an inverse chart. -/
theorem exists_boxChart (he : IsBoxEmbedding W e) : Nonempty (BoxChart e) := by
  classical
  obtain ⟨U, hU, hbox, hs, hinj, hmaps, hor⟩ := he
  have hloc : ∀ y ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ e y := fun y hy =>
    (hor y hy).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hU.mem_nhds hy) fun z hz => hs.contMDiffAt (hU.mem_nhds hz))
  let g : W.W → ℝ × ℝ × ℝ := fun q => if h : q ∈ e '' U then h.choose else 0
  have hg : ∀ y ∈ U, g (e y) = y := fun y hy => by
    have h : e y ∈ e '' U := mem_image_of_mem e hy
    simp only [g, dif_pos h]
    exact hinj h.choose_spec.1 hy h.choose_spec.2
  have key : ∀ y ∈ U, e '' U ∈ 𝓝 (e y) ∧
      ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ g (e y) := by
    intro y hy
    obtain ⟨Φ, hyΦ, hΦ⟩ := hloc y hy
    have hey : e y = Φ y := hΦ hyΦ
    have ht : e y ∈ Φ.target := hey ▸ Φ.toPartialEquiv.map_source hyΦ
    have hinvy : Φ.symm (e y) = y := hey ▸ Φ.toPartialEquiv.left_inv hyΦ
    have hcont : ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Φ.symm (e y) :=
      Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds ht)
    have hev : ∀ᶠ q in 𝓝 (e y), q ∈ Φ.target ∧ Φ.symm q ∈ U :=
      (Φ.open_target.eventually_mem ht).and
        (hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds (by rw [hinvy]; exact hy)))
    have hmem : ∀ᶠ q in 𝓝 (e y), Φ.symm q ∈ U ∧ e (Φ.symm q) = q := hev.mono fun q hq =>
      ⟨hq.2, (hΦ (Φ.toPartialEquiv.map_target hq.1)).trans (Φ.toPartialEquiv.right_inv hq.1)⟩
    refine ⟨hmem.mono fun q hq => ⟨_, hq.1, hq.2⟩, hcont.congr_of_eventuallyEq ?_⟩
    filter_upwards [hmem] with q hq
    conv_lhs => rw [← hq.2, hg _ hq.1]
  exact ⟨⟨U, g, hU, hbox, hs,
    isOpen_iff_mem_nhds.2 fun q ⟨y, hy, hq⟩ => hq ▸ (key y hy).1, hg,
    fun q ⟨y, hy, hq⟩ => hq ▸ (key y hy).2.contMDiffWithinAt, hmaps⟩⟩

namespace BoxChart

variable (C : BoxChart e)

/-- The inverse chart lands in the neighbourhood and is a right inverse on the image. -/
theorem apply_inv {q : W.W} (hq : q ∈ e '' C.dom) : C.inv q ∈ C.dom ∧ e (C.inv q) = q := by
  obtain ⟨y, hy, rfl⟩ := hq
  rw [C.inv_apply y hy]
  exact ⟨hy, rfl⟩

/-- The box embedding is injective on the neighbourhood. -/
theorem injOn : InjOn e C.dom := fun y hy z hz h => by
  rw [← C.inv_apply y hy, h, C.inv_apply z hz]

/-- An open subset of the neighbourhood has open image. -/
theorem isOpen_image_of_subset {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V) (hVU : V ⊆ C.dom) :
    IsOpen (e '' V) := by
  have : e '' V = e '' C.dom ∩ C.inv ⁻¹' V := by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mem_image_of_mem e (hVU hy), by rw [mem_preimage, C.inv_apply y (hVU hy)]; exact hy⟩
    · rintro ⟨hq, hq'⟩
      exact ⟨_, hq', (C.apply_inv hq).2⟩
  rw [this]
  exact C.contMDiffOn_inv.continuousOn.isOpen_inter_preimage C.isOpen_image hV

include C in
/-- The thickened piece is closed. -/
theorem isClosed_image {s : Set (ℝ × ℝ × ℝ)} (hs : IsClosed s) (hsb : s ⊆ box) :
    IsClosed (e '' s) :=
  (((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hs hsb
    ).image_of_continuousOn (C.contMDiffOn.continuousOn.mono (hsb.trans C.box_subset))).isClosed

/-- The box coordinates of a tangent vector. -/
def vel (q : W.W) (v : TangentSpace (𝓡∂ (2 + 1)) q) : ℝ × ℝ × ℝ :=
  mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) C.inv q v

/-- The inverse chart undoes the differential of the box embedding. -/
theorem vel_apply {y : ℝ × ℝ × ℝ} (hy : y ∈ C.dom) (w : ℝ × ℝ × ℝ) :
    C.vel (e y) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) e y w) = w := by
  have hg := (C.contMDiffOn_inv.contMDiffAt (C.isOpen_image.mem_nhds
    (mem_image_of_mem e hy))).mdifferentiableAt (by simp)
  have he := (C.contMDiffOn.contMDiffAt (C.isOpen_dom.mem_nhds hy)).mdifferentiableAt (by simp)
  have h : (C.inv ∘ e) =ᶠ[𝓝 y] id :=
    eventually_of_mem (C.isOpen_dom.mem_nhds hy) fun z hz => C.inv_apply z hz
  have h' := congrArg (fun L => L w) ((mfderiv_comp y hg he).symm.trans
    (h.mfderiv_eq.trans mfderiv_id))
  exact h'

/-- The differential of the box embedding undoes that of the inverse chart. -/
theorem mfderiv_apply_inv {y : ℝ × ℝ × ℝ} (hy : y ∈ C.dom)
    (v : TangentSpace (𝓡∂ (2 + 1)) (e y)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) e y (C.vel (e y) v) = v := by
  have hg := (C.contMDiffOn_inv.contMDiffAt (C.isOpen_image.mem_nhds
    (mem_image_of_mem e hy))).mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) e (C.inv (e y)) := by
    rw [C.inv_apply y hy]
    exact (C.contMDiffOn.contMDiffAt (C.isOpen_dom.mem_nhds hy)).mdifferentiableAt (by simp)
  have h : (e ∘ C.inv) =ᶠ[𝓝 (e y)] id :=
    eventually_of_mem (C.isOpen_image.mem_nhds (mem_image_of_mem e hy)) fun q hq =>
      (C.apply_inv hq).2
  have h' := congrArg (fun L => L v) ((mfderiv_comp (e y) he hg).symm.trans
    (h.mfderiv_eq.trans mfderiv_id))
  rw [C.inv_apply y hy] at h'
  exact h'

end BoxChart

/-- The sides of the box, as functions that are not positive on it. -/
def side : Fin 6 → ℝ × ℝ × ℝ → ℝ :=
  ![fun y => -y.1, fun y => y.1 - 1, fun y => -y.2.1, fun y => y.2.1 - 1, fun y => -y.2.2 - 1,
    fun y => y.2.2 - 1]

/-- The linear parts of the sides. -/
def sideLin : Fin 6 → ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  let π₀ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let π₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let π₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  ![-π₀, π₀, -π₁, π₁, -π₂, π₂]

/-- The linear part is the derivative of the side. -/
theorem hasFDerivAt_side (i : Fin 6) (y : ℝ × ℝ × ℝ) : HasFDerivAt (side i) (sideLin i) y := by
  have h : side i = fun z => sideLin i z + side i 0 := by
    funext z
    fin_cases i <;> simp [side, sideLin] <;> ring
  rw [h]
  exact (sideLin i).hasFDerivAt.add_const _

/-- The sides are smooth. -/
theorem contDiff_side (i : Fin 6) : ContDiff ℝ ∞ (side i) := by
  have h : side i = fun z => sideLin i z + side i 0 := by
    funext z
    fin_cases i <;> simp [side, sideLin] <;> ring
  rw [h]
  exact (sideLin i).contDiff.add contDiff_const

/-- The box is where no side is positive. -/
theorem mem_box_iff {y : ℝ × ℝ × ℝ} : y ∈ box ↔ ∀ i, side i y ≤ 0 := by
  simp only [box, mem_prod, mem_Icc, Fin.forall_fin_succ, side, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- A side read in an inverse chart has the linear part as differential. -/
theorem mfderiv_side_comp (C : BoxChart e) {y : ℝ × ℝ × ℝ} (hy : y ∈ C.dom) (i : Fin 6)
    (v : TangentSpace (𝓡∂ (2 + 1)) (e y)) :
    (show ℝ from mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ) (side i ∘ C.inv) (e y) v) =
      sideLin i (C.vel (e y) v) := by
  have hg := (C.contMDiffOn_inv.contMDiffAt (C.isOpen_image.mem_nhds
    (mem_image_of_mem e hy))).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) (side i) (C.inv (e y)) :=
    (hasFDerivAt_side i _).differentiableAt.mdifferentiableAt
  rw [mfderiv_comp (e y) hs hg, mfderiv_eq_fderiv, (hasFDerivAt_side i _).fderiv]
  rfl

/-- Ports lie inside the unit interval. -/
theorem portPlace_mem_Ioo {n : ℕ} (i : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    portPlace n i s ∈ Ioo (0 : ℝ) 1 := by
  have h : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  exact ⟨div_pos (by linarith [hs.1]) (by linarith),
    (div_lt_one (by linarith)).2 (by linarith [hs.2])⟩

/-- A point of a base is in at most one port, at one place. -/
theorem portPlace_inj {n : ℕ} {i j : Fin n} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : portPlace n i s = portPlace n j t) : i = j ∧ s = t := by
  have hn : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have he : (4 * ((i : ℕ) : ℝ) + 1 + s) = 4 * ((j : ℕ) : ℝ) + 1 + t := by
    unfold portPlace at h
    exact (div_left_inj' (by linarith)).1 h
  have hij : (i : ℕ) = j := by
    rcases lt_trichotomy (i : ℕ) j with hlt | heq | hgt
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
      linarith [hs.2, ht.1]
    · exact heq
    · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hgt
      linarith [hs.1, ht.2]
  refine ⟨Fin.ext hij, ?_⟩
  rw [hij] at he
  linarith

end HQFTExterior
