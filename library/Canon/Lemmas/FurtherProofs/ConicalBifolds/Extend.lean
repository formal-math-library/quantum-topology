/-
Bifolds are extended over free points.
-/
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LocalIso

/-!
# The extension of a bifold

Let `ι : N → M` be an injective local diffeomorphism, such that all points of `M` which do not come
from `N` are free and have common coordinates `f`.  A bifold structure on `N` extends to one on `M`.

## Main result

* `FoamBifolds.exists_extend`
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace FoamBifolds

variable {n : ℕ} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {M : Type*} {N : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {S : Set M} {ι : N → M} {f : Coord n → M}

/-- Changes between charts which are local diffeomorphisms. -/
theorem exists_lift_of_isLocalDiffeomorphAt {c c' : Coord n → M} {D D' : Set (Coord n)}
    {x y : Coord n} (hD : IsOpen D) (hD' : IsOpen D') (hx : x ∈ D) (hy : y ∈ D')
    (hc : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) I ∞ c x)
    (hc' : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) I ∞ c' y) (e : c x = c' y) :
    ∃ (U : Set (Coord n)) (ψ : Coord n → Coord n), IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧ ψ x = y ∧
      MapsTo ψ U D' ∧ ContDiffOn ℝ ∞ ψ U ∧ ∀ r ∈ U, c' (ψ r) = c r := by
  have h1 := hc'.localInverse_isLocalDiffeomorphAt
  have h2 := hc'.localInverse_eventuallyEq_right
  rw [← e] at h1 h2
  have h3 := hc.comp (g := hc'.localInverse) _ _ h1
  have h4 : (hc'.localInverse ∘ c) x = y := by
    rw [Function.comp_apply, e]
    exact hc'.localInverse_left_inv hc'.localInverse_mem_target
  have h5 : Tendsto (hc'.localInverse ∘ c) (𝓝 x) (𝓝 y) := by
    simpa only [ContinuousAt, h4] using h3.contMDiffAt.continuousAt
  obtain ⟨Φ, hΦ, hΦe⟩ := h3
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 (inter_mem (hD.mem_nhds hx)
    (inter_mem (h5 (hD'.mem_nhds hy)) (inter_mem (Φ.open_source.mem_nhds hΦ)
      (hc.contMDiffAt.continuousAt.eventually h2))))
  exact ⟨U, hc'.localInverse ∘ c, hUo, hxU, fun r hr => (hU hr).1, h4, fun r hr => (hU hr).2.1,
    ((Φ.contMDiffOn_toFun.congr hΦe).mono fun r hr => (hU hr).2.2.1).contDiffOn,
    fun r hr => (hU hr).2.2.2⟩

/-- There are no sign changes of no axes. -/
theorem eq_one_of_mem_signGroup_empty {s : Fin n → ℤˣ} (hs : s ∈ signGroup (∅ : Finset (Fin n))) :
    s = 1 :=
  funext fun k => hs.1 k (Finset.notMem_empty k)

section Extend

variable (hι : IsLocalDiffeomorph I' I ∞ ι) (hi : Function.Injective ι)
  (hf : IsLocalDiffeomorph 𝓘(ℝ, Coord n) I ∞ f) (hfi : Function.Injective f)
  (hS : IsClosed S) (h : ∀ p, p ∈ range ι ∨ p ∈ range f ∧ p ∉ S)
  (B : BifoldAtlas n I' N (ι ⁻¹' S)) [CompleteSpace E'] [IsManifold I' ∞ N]
  [BoundarylessManifold I' N]

include hf hS in
omit [CompleteSpace E'] [IsManifold I' ∞ N] [BoundarylessManifold I' N] in
private theorem isOpen_elim (i : Option B.Index) : IsOpen (i.elim (f ⁻¹' Sᶜ) B.domain) := by
  cases i
  exacts [hS.isOpen_compl.preimage hf.contMDiff.continuous, B.isOpen_domain _]

/-- The extension of a bifold by one more free chart. -/
private def extend : BifoldAtlas n I M S where
  Index := Option B.Index
  axes i := i.elim ∅ B.axes
  card_axes i := by
    cases i
    exacts [zero_le, B.card_axes _]
  domain i := i.elim (f ⁻¹' Sᶜ) B.domain
  isOpen_domain := isOpen_elim hf hS B
  stable_domain i s hs x hx := by
    cases i
    · rwa [eq_one_of_mem_signGroup_empty hs, FlatModel.signAct_one]
    · exact B.stable_domain _ s hs hx
  chart i := i.elim f fun i => ι ∘ B.chart i
  continuousOn_chart i := by
    cases i
    exacts [hf.contMDiff.continuous.continuousOn,
      hι.contMDiff.continuous.comp_continuousOn (B.continuousOn_chart _)]
  isOpen_image i U hU hUD := by
    cases i
    · exact hf.isOpenMap U hU
    · rw [Option.elim_some, image_comp]
      exact hι.isOpenMap _ (B.isOpen_image _ U hU hUD)
  chart_eq_iff i x hx y hy := by
    cases i
    · refine hfi.eq_iff.trans ⟨fun e => ⟨1, ⟨fun _ _ => rfl, by simp⟩, ?_⟩, ?_⟩
      · rw [FlatModel.signAct_one, e]
      · rintro ⟨s, hs, rfl⟩
        rw [eq_one_of_mem_signGroup_empty hs, FlatModel.signAct_one]
    · exact hi.eq_iff.trans (B.chart_eq_iff _ x hx y hy)
  chart_mem_iff i x hx := by
    cases i
    · exact iff_of_false hx (not_not.2 fun s hs _ => eq_one_of_mem_signGroup_empty hs)
    · exact B.chart_mem_iff _ x hx
  exists_chart p := by
    obtain ⟨x, rfl⟩ | ⟨⟨x, rfl⟩, hx⟩ := h p
    · obtain ⟨i, y, hy, rfl⟩ := B.exists_chart x
      exact ⟨some i, y, hy, rfl⟩
    · exact ⟨none, x, hx, rfl⟩
  contMDiffAt_chart i x hx hfx := by
    cases i
    · exact hf.contMDiff x
    · exact (hι.contMDiff _).comp x (B.contMDiffAt_chart _ x hx hfx)
  bijective_mfderiv i x hx hfx := by
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) I ∞ (i.elim f fun i => ι ∘ B.chart i) x := by
      cases i
      · exact hf x
      · exact (B.isLocalDiffeomorphAt_chart ⟨hx, hfx⟩).comp (g := ι) _ _ (hι _)
    rw [← h1.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (h1.mfderivToContinuousLinearEquiv (by simp)).bijective
  exists_lift i j x hx y hy e := by
    have h1 {p : M} (hp : p ∉ S) (i : Option B.Index) (x : Coord n)
        (hx : x ∈ i.elim (f ⁻¹' Sᶜ) B.domain) (hxp : i.elim f (fun i => ι ∘ B.chart i) x = p) :
        IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) I ∞ (i.elim f fun i => ι ∘ B.chart i) x := by
      cases i with
      | none => exact hf x
      | some i =>
        refine (B.isLocalDiffeomorphAt_chart ⟨hx, ?_⟩).comp (g := ι) _ _ (hι _)
        exact not_not.1 fun h2 => hp (hxp ▸ (B.chart_mem_iff i x hx).2 h2)
    by_cases hp : (i.elim f fun i => ι ∘ B.chart i) x ∈ S
    · cases i with
      | none => exact (hx hp).elim
      | some i =>
        cases j with
        | none => exact (hy (mem_of_eq_of_mem (show f y = ι (B.chart i x) from e.symm) hp)).elim
        | some j =>
          obtain ⟨U, ψ, hU, hxU, hUd, hψx, hm, hψ, hc⟩ := B.exists_lift i j x hx y hy (hi e)
          exact ⟨U, ψ, hU, hxU, hUd, hψx, hm, hψ, fun r hr => congrArg ι (hc r hr)⟩
    · exact exists_lift_of_isLocalDiffeomorphAt (isOpen_elim hf hS B i) (isOpen_elim hf hS B j) hx
        hy (h1 hp i x hx rfl) (h1 hp j y hy e.symm) e

include hι hi hf hfi hS h in
/-- **Bifolds extend over free points.**  The open part of `M` which comes from `N` contains the
singular set, and one more chart covers what is left. -/
theorem exists_extend : ∃ A : BifoldAtlas n I M S,
    ∀ x, B.IsIsoAt A ι x ∧ (B.IsConicalAt x → A.IsConicalAt (ι x)) := by
  refine ⟨extend hι hi hf hfi hS h B, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨i, y, hy, rfl⟩ := B.exists_chart x
    exact ⟨i, some i, id, y, hy, rfl, hy, (Diffeomorph.refl _ _ _).isLocalDiffeomorph y,
      .of_forall fun _ => rfl⟩
  · rintro ⟨i, φ, ψ, q, h0, rfl, hφ, hψ, hq, hc⟩
    exact ⟨some i, φ, ι ∘ ψ, q, h0, rfl, hφ, hψ.comp (g := ι) _ _ (hι _), hq,
      hc.mono fun v hv => congrArg ι hv⟩

end Extend

end FoamBifolds
