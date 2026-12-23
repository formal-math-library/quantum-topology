/-
Frames in the tube of a 1-handle under isotopies.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.DisjointSupports
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.Tube
import Canon.Lemmas.FurtherNotions.KirbySlide.MovedPiece
import Canon.Lemmas.FurtherNotions.KirbyValue.Cut
import Canon.Lemmas.FurtherNotions.KirbyValue.FrameMap

/-!
# Isotopies in the tube of a handle

A family of diffeomorphisms with compact support in the collar of a foot is an isotopy of the front
boundary.  The frames of a family of bands, read in the coordinates of the two feet of the handle,
are carried along, and the frames outside the support stay as they are.

## Main definitions

* `FurtherNotions.RelativeHandlebody.toFirst`: the coordinates of the tube of a handle at its first
  foot.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.isFrame_comp_iff_of_notMem`: frames outside the support of
  an isotopy.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_isIsotopyEnd_tube`: isotopies in the tube of a
  handle.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.isFrame_comp_tube_iff`: frames in the tube.
-/

open Set Function Filter Metric Topology TopologicalSpace FurtherNotions.KirbyIsotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

namespace Region

variable {R : Region} {f : R.Front → R.Front} {F a : Space → Space} {n : ℕ}
  {g : Fin n → ℝ × ℝ → R.Front} {v τ ν : Space}

/-- A map of the front boundary that is given near a point by a map of space carries the frames
there along. -/
theorem IsFrame.map (h : R.IsFrame a g v τ ν) (hF : ContDiffAt ℝ ∞ F v)
    (hf : ∀ᶠ w in 𝓝 v, ∀ x, a w ∈ R.trace {x} → a (F w) ∈ R.trace {f x}) :
    R.IsFrame a (fun i => f ∘ g i) (F v) (fderiv ℝ F v τ) (fderiv ℝ F v ν) := by
  obtain ⟨i, s, k, hk, hev, rfl, rfl, rfl⟩ := h
  have hd : fderiv ℝ (F ∘ k) (s, 0) = (fderiv ℝ F (k (s, 0))).comp (fderiv ℝ k (s, 0)) :=
    fderiv_comp _ (hF.differentiableAt (by simp)) (hk.differentiableAt (by simp))
  refine ⟨i, s, F ∘ k, hF.comp _ hk, ?_, rfl, by rw [hd]; rfl, by rw [hd]; rfl⟩
  filter_upwards [hev, hk.continuousAt.eventually hf] with q h1 h2
  exact h2 _ h1

/-- An isotopy does not change the frames outside its support. -/
theorem isFrame_comp_iff_of_notMem {U : Set R.Front} (hf : IsIsotopyEnd (𝓡 3) U f)
    (ha : ContinuousAt a v) (hv : a v ∉ R.trace U) :
    R.IsFrame a (fun i => f ∘ g i) v τ ν ↔ R.IsFrame a g v τ ν := by
  have key : ∀ {f : R.Front → R.Front} {g : Fin n → ℝ × ℝ → R.Front}, IsIsotopyEnd (𝓡 3) U f →
      R.IsFrame a g v τ ν → R.IsFrame a (fun i => f ∘ g i) v τ ν := by
    intro f g hf h
    obtain ⟨K, hKU, hK, hfK⟩ := hf.exists_isCompact
    have h1 : a v ∈ R.outside := by
      obtain ⟨i, s, k, -, hev, rfl, -⟩ := h
      exact hev.self_of_nhds.1
    obtain ⟨x₀⟩ : Nonempty R.Front := ⟨R.toFront ⟨_, h1⟩⟩
    have h2 : ∀ᶠ w in 𝓝 v, a w ∈ R.trace Kᶜ := ha.eventually <| by
      filter_upwards [R.outside.isOpen.mem_nhds h1,
        (contMDiffAt_point (x₀ := x₀) h1).continuousAt.eventually
          (hK.isClosed.isOpen_compl.mem_nhds fun h =>
            hv ((mem_trace_iff_point (x₀ := x₀) h1).2 (hKU h)))] with p hp hp'
      exact (mem_trace_iff_point hp).2 hp'
    have h3 := h.map (f := f) (F := id) contDiffAt_id <| by
      filter_upwards [h2] with w hw x hx
      have h4 : R.toFront ⟨a w, hw.1⟩ = x := hx.2
      rwa [hfK x (h4 ▸ hw.2)]
    rwa [fderiv_id] at h3
  refine ⟨fun h => ?_, key hf⟩
  obtain ⟨f', hf', hl, -⟩ := hf.exists_inverse
  have h1 := key hf' h
  simp only [← comp_assoc, hl.comp_eq_id, id_comp] at h1
  exact h1

end Region

/-! ### The tube of a handle, seen from its feet -/

/-- The coordinates at the foot `false` of a point in the tube of a handle, as a function of its
coordinates at the foot `e`. -/
def toFirst (e : Bool) (v : Space) : Space :=
  if e then invert v else v

/-- The change of the coordinates between the two feet of a handle is its own inverse. -/
theorem toFirst_toFirst (e : Bool) (v : Space) : toFirst e (toFirst e v) = v := by
  cases e
  exacts [rfl, invert_invert v]

/-- The change of the coordinates between the two feet of a handle keeps the shell. -/
theorem toFirst_mem_shell {v : Space} (e : Bool) (hv : v ∈ shell) : toFirst e v ∈ shell := by
  cases e
  exacts [hv, invert_mem_shell hv]

/-- The change of the coordinates between the two feet of a handle is smooth off the origin. -/
theorem contDiffAt_toFirst {v : Space} (e : Bool) (hv : v ≠ 0) : ContDiffAt ℝ ∞ (toFirst e) v := by
  cases e
  exacts [contDiffAt_id, contDiffAt_invert hv]

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {φ : AttachingMap} {x₀ : V.region.Front}
  {v τ ν : Space} {n : ℕ} {g : Fin n → ℝ × ℝ → V.region.Front}

/-- The points of the collars of a handle between the floor and the ceiling are outside the feet. -/
theorem apply_mem_outside_of_mem_handles (hφ : φ ∈ V.handles) (e : Bool) (hv : v ∈ shell) :
    φ e v ∈ V.region.outside :=
  apply_mem_outside (Or.inl (Or.inr hφ)) hv (V.mem_slab φ hφ e v (mem_closedBall_of_mem_shell hv))

/-- The points of the tube of a handle, seen from its feet. -/
theorem mem_trace_singleton_iff_tube (hφ : φ ∈ V.handles) (e : Bool) (hv : v ∈ shell)
    {x : V.region.Front} :
    φ e v ∈ V.region.trace {x} ↔ V.region.tube x₀ φ (toFirst e v) = x := by
  have h1 := apply_mem_outside_of_mem_handles hφ e hv
  rw [Region.mem_trace_iff_point (x₀ := x₀) h1, mem_singleton_iff]
  have h2 : V.region.point x₀ (φ e v) = V.region.tube x₀ φ (toFirst e v) := by
    cases e
    · rfl
    · exact (Region.point_eq_point_iff h1 (apply_mem_outside_of_mem_handles hφ false
        (invert_mem_shell hv))).2 (Or.inr ⟨φ, Or.inl (Or.inr hφ), true, v, hv, rfl, rfl⟩)
  rw [h2]

/-- Diffeomorphisms of the tube of a handle are isotopies of the front boundary. -/
theorem exists_isIsotopyEnd_tube (hφ : φ ∈ V.handles) (x₀ : V.region.Front) {O : Set Space}
    (hO : IsOpen O) (hOs : O ⊆ shell) {Θ : ℝ → Space → Space}
    (hΘ : Manifold.IsSupportedFamily O Θ) :
    ∃ f, IsIsotopyEnd (𝓡 3) (V.region.tube x₀ φ '' O) f ∧
      ∀ v ∈ shell, f (V.region.tube x₀ φ v) = V.region.tube x₀ φ (Θ 1 v) := by
  have hφ' : φ ∈ V.region.feet := Or.inl (Or.inr hφ)
  have hcol : ∀ v ∈ shell, v ∈ V.region.collar φ := fun v hv =>
    ⟨hv, apply_mem_outside_of_mem_handles hφ false hv⟩
  have hi := Region.injOn_tube (x₀ := x₀) hφ'
  obtain ⟨f, hf, hfΘ⟩ := exists_isIsotopyEnd_of_isSupportedFamily hO
    (fun z hz => Region.isLocalDiffeomorphAt_tube hφ' (hcol z (hOs hz)))
    (hi.mono fun z hz => hcol z (hOs hz)) hΘ
  refine ⟨f, hf, fun v hv => ?_⟩
  by_cases h : v ∈ O
  · exact hfΘ v h
  · rw [hΘ.eq_of_notMem 1 h, hf.eq_of_notMem]
    rintro ⟨w, hw, h'⟩
    exact h (hi (hcol w (hOs hw)) (hcol v hv) h' ▸ hw)

/-- Frames in the tube of a handle are carried along by diffeomorphisms of the tube. -/
theorem isFrame_comp_tube_iff (hφ : φ ∈ V.handles) {O : Set Space} (hOs : O ⊆ shell)
    {Θ : ℝ → Space → Space} (hΘ : Manifold.IsSupportedFamily O Θ) {U : Set V.region.Front}
    {f : V.region.Front → V.region.Front} (hf : IsIsotopyEnd (𝓡 3) U f)
    (hfΘ : ∀ v ∈ shell, f (V.region.tube x₀ φ v) = V.region.tube x₀ φ (Θ 1 v)) (e : Bool)
    (hv : v ∈ shell) : V.region.IsFrame (φ e) (fun i => f ∘ g i) v τ ν ↔
      ∃ w ∈ shell, ∃ τ' ν', V.region.IsFrame (φ e) g w τ' ν' ∧
        v = toFirst e (Θ 1 (toFirst e w)) ∧
        τ = fderiv ℝ (fun z => toFirst e (Θ 1 (toFirst e z))) w τ' ∧
        ν = fderiv ℝ (fun z => toFirst e (Θ 1 (toFirst e z))) w ν' := by
  let F (θ : Space → Space) (z : Space) : Space := toFirst e (θ (toFirst e z))
  have hs : ∀ {Θ : ℝ → Space → Space}, Manifold.IsSupportedFamily O Θ → ∀ w ∈ shell,
      Θ 1 (toFirst e w) ∈ shell := fun hΘ w hw => by
    by_cases h : toFirst e w ∈ O
    · exact hOs (hΘ.mapsTo 1 h)
    · rw [hΘ.eq_of_notMem 1 h]
      exact toFirst_mem_shell e hw
  have hF : ∀ {Θ : ℝ → Space → Space}, Manifold.IsSupportedFamily O Θ → ∀ w ∈ shell,
      ContDiffAt ℝ ∞ (F (Θ 1)) w := fun {Θ} hΘ w hw =>
    ContDiffAt.comp w (f := Θ 1 ∘ toFirst e) (g := toFirst e)
      (contDiffAt_toFirst e (ne_zero_of_mem_shell (hs hΘ w hw)))
      ((hΘ.contDiff 1).contDiffAt.comp w (contDiffAt_toFirst e (ne_zero_of_mem_shell hw)))
  have key : ∀ {Θ : ℝ → Space → Space} {f : V.region.Front → V.region.Front}
      {g : Fin n → ℝ × ℝ → V.region.Front} {w τ ν : Space}, Manifold.IsSupportedFamily O Θ →
      (∀ v ∈ shell, f (V.region.tube x₀ φ v) = V.region.tube x₀ φ (Θ 1 v)) → w ∈ shell →
      V.region.IsFrame (φ e) g w τ ν → V.region.IsFrame (φ e) (fun i => f ∘ g i) (F (Θ 1) w)
        (fderiv ℝ (F (Θ 1)) w τ) (fderiv ℝ (F (Θ 1)) w ν) := by
    intro Θ f g w τ ν hΘ hfΘ hw h
    refine h.map (hF hΘ w hw) ?_
    filter_upwards [isOpen_shell.mem_nhds hw] with z hz x hx
    rw [mem_trace_singleton_iff_tube (x₀ := x₀) hφ e hz] at hx
    rw [mem_trace_singleton_iff_tube (x₀ := x₀) hφ e (toFirst_mem_shell e (hs hΘ z hz)),
      toFirst_toFirst, ← hfΘ _ (toFirst_mem_shell e hz), hx]
  constructor
  · intro h
    obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
    obtain ⟨f', -, hl, -⟩ := hf.exists_inverse
    have hs' : ∀ w ∈ shell, Θ' 1 w ∈ shell := fun w hw => by
      have h1 := hs hΘ' _ (toFirst_mem_shell e hw)
      rwa [toFirst_toFirst] at h1
    have h1 := key hΘ' (f := f') (fun w hw => by
      rw [← (hinv 1 w).2, ← hfΘ _ (hs' w hw), hl, (hinv 1 w).2]) hv h
    simp only [← comp_assoc, hl.comp_eq_id, id_comp] at h1
    have h2 : F (Θ 1) ∘ F (Θ' 1) = id := funext fun z => by
      simp only [F, comp_apply, toFirst_toFirst, (hinv 1 _).2, id]
    have h3 : F (Θ' 1) v ∈ shell := toFirst_mem_shell e (hs hΘ' v hv)
    have h4 : (fderiv ℝ (F (Θ 1)) (F (Θ' 1) v)).comp (fderiv ℝ (F (Θ' 1)) v) =
        ContinuousLinearMap.id ℝ Space := by
      rw [← fderiv_comp _ ((hF hΘ _ h3).differentiableAt (by simp))
        ((hF hΘ' v hv).differentiableAt (by simp)), h2, fderiv_id]
    exact ⟨_, h3, _, _, h1, (congrFun h2 v).symm, (DFunLike.congr_fun h4 τ).symm,
      (DFunLike.congr_fun h4 ν).symm⟩
  · rintro ⟨w, hw, τ', ν', h, rfl, rfl, rfl⟩
    exact key hΘ hfΘ hw h

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
