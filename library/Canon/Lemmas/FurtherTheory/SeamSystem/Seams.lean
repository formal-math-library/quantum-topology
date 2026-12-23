/-
Disjoint curves that cut a punctured surface into pairs of pants have seam curves.
-/
import Canon.Lemmas.FurtherTheory.SeamSystem.Annuli
import Canon.Lemmas.FurtherTheory.SeamSystem.Pieces
import Canon.Surface.Punctured

/-!
# Seam curves

Let disjoint simple closed curves cut a punctured surface into pairs of pants.  There are seam
curves, which cross each of the given curves at its parameters `1` and `-1` and cut every pair of
pants into two hexagons: in a chart of the pair of pants by the plane without two points they are
the real axis.

The surface is cut along the curves.  The ends of a piece are half-open annuli, halves of collars
and discs round punctures, and the piece has a chart in which the real axis lies in each annulus
as the rays over `1` and `-1`.  So the real axes of all pieces fit together across the curves.

## Main results

* `FurtherTheory.SeamSystem.exists_seams`
-/

open Set Topology Function

noncomputable section

namespace FurtherTheory.SeamSystem

/-- Open embeddings of two factors, in the other order. -/
theorem isOpenEmbedding_swap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {f : ℝ → A}
    {h : ℝ → B} (hf : IsOpenEmbedding f) (hh : IsOpenEmbedding h) :
    IsOpenEmbedding fun p : ℝ × ℝ => (f p.2, h p.1) :=
  (hf.prodMap hh).comp (Homeomorph.prodComm ℝ ℝ).isOpenEmbedding

/-- The product of an arc of the circle at a real point and an interval: a plane in the cylinder,
whose horizontal axis lies over the real point and whose vertical axis is the arc. -/
theorem exists_planeChart {w : Circle} (hw : (w : ℂ).im = 0) :
    ∃ m : ℝ × ℝ → Circle × ℝ, IsOpenEmbedding m ∧ m (0, 0) = (w, 0) ∧
      ∀ p, |(m p).2| < 1 / 2 ∧ ((m p).2 = 0 ↔ p.1 = 0) ∧ (((m p).1 : ℂ).im = 0 ↔ p.2 = 0) := by
  have hat : IsOpenEmbedding Real.arctan := by
    rw [← Real.coe_tanPartialHomeomorph_symm]
    exact Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl
  have hpi := Real.pi_pos
  have h1 : IsOpenEmbedding fun t => w * Circle.exp (Real.arctan t) := by
    refine (Homeomorph.mulLeft w).isOpenEmbedding.comp
      ((isLocalHomeomorph_circleExp.comp hat.isLocalHomeomorph).isOpenEmbedding_of_injective ?_)
    intro s t h
    have harg : ∀ s, Complex.arg (Circle.exp (Real.arctan s)) = Real.arctan s := fun s =>
      Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan s])
        (by linarith [Real.arctan_lt_pi_div_two s])
    exact Real.arctan_injective
      ((harg s).symm.trans ((congrArg (fun u : Circle => Complex.arg u) h).trans (harg t)))
  have h2 : IsOpenEmbedding fun s => Real.arctan s / 4 := by
    simp only [div_eq_mul_inv]
    exact (Homeomorph.mulRight₀ (4 : ℝ)⁻¹ (by norm_num)).isOpenEmbedding.comp hat
  refine ⟨_, isOpenEmbedding_swap h1 h2, by simp, fun p => ⟨?_, ?_, ?_⟩⟩
  · have h3 := Real.neg_pi_div_two_lt_arctan p.1
    have h4 := Real.arctan_lt_pi_div_two p.1
    have h5 := Real.pi_lt_four
    rw [abs_lt]
    constructor <;> linarith
  · simp
  · have hre : (w : ℂ).re ≠ 0 := fun h => Circle.coe_ne_zero w (Complex.ext h hw)
    have h3 := Real.neg_pi_div_two_lt_arctan p.2
    have h4 := Real.arctan_lt_pi_div_two p.2
    rw [Circle.coe_mul, Complex.mul_im, hw, zero_mul, add_zero, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im, mul_eq_zero, or_iff_right hre,
      Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith), Real.arctan_eq_zero_iff]

/-- **Seam curves.** -/
theorem exists_seams {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) {κ : Type*} [Finite κ]
    {c : κ → C(Circle, S)} (hc : ∀ i, IsEmbedding (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hP : ∀ y ∈ (⋃ i, range (c i))ᶜ,
      Surface.IsOfType (connectedComponentIn (⋃ i, range (c i))ᶜ y) 0 0 3) :
    ∃ A : Set S, (IsClosed A ∧
      (∀ i, ∀ x ∈ A ∩ range (c i), ∃ φ : ℝ × ℝ → S, IsOpenEmbedding φ ∧ φ (0, 0) = x ∧
        φ ⁻¹' A = {p | p.2 = 0} ∧ φ ⁻¹' range (c i) = {p | p.1 = 0}) ∧
      ∀ y ∈ (⋃ i, range (c i))ᶜ, ∃ e : ({0, 1}ᶜ : Set ℂ) ≃ₜ
        connectedComponentIn (⋃ i, range (c i))ᶜ y, ∀ z, (e z : S) ∈ A ↔ (z : ℂ).im = 0) ∧
      ∀ i, c i 1 ∈ A := by
  classical
  obtain ⟨hX, hι, hfin, -⟩ := hS
  obtain ⟨Ψ⟩ := nonempty_homeomorph_curve hX
  have : T2Space Sbar := Ψ.symm.t2Space
  have : T2Space S := hι.isEmbedding.t2Space
  have : LocallyConnectedSpace (FloerAnalysis.Diag.Hyperelliptic.Curve g) :=
    ChartedSpace.locallyConnectedSpace ℂ _
  have : LocallyConnectedSpace S := (Ψ.isOpenEmbedding.comp hι).locallyConnectedSpace
  have : Finite ↥((range ι)ᶜ) := hfin
  obtain ⟨a, k, ha, had, ha0, hka, hk, hki, hkV, hkd, hleave, hcore⟩ :=
    exists_ends hX hι hfin hc hd
  set V : Set S := (⋃ i, range (c i))ᶜ
  have hV : IsOpen V :=
    (isClosed_iUnion_of_finite fun i => (isCompact_range (c i).continuous).isClosed).isOpen_compl
  -- one chart for each piece
  have hex : ∀ W : {W : Set S // ∃ y ∈ V, W = connectedComponentIn V y},
      ∃ e : ({0, 1}ᶜ : Set ℂ) ≃ₜ W.1, ∀ j (z : Circle), ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
        ∀ h : k j (z, t) ∈ W.1, (e.symm ⟨_, h⟩ : ℂ).im = 0 ↔ (z : ℂ).im = 0 := by
    rintro ⟨_, y, hy, rfl⟩
    exact exists_pieceChart hV hy (hP y hy) hk hki hkV hkd hleave hcore
  choose e he using hex
  let P (x : S) : Prop := (∃ W, ∃ h : x ∈ W.1, ((e W).symm ⟨x, h⟩ : ℂ).im = 0) ∨
    ∃ i, ∃ z : Circle, (z : ℂ).im = 0 ∧ c i z = x
  have hcV : ∀ i z, c i z ∉ V := fun i z h => h (mem_iUnion.2 ⟨i, mem_range_self z⟩)
  have hWV : ∀ W : {W : Set S // ∃ y ∈ V, W = connectedComponentIn V y}, W.1 ⊆ V := by
    rintro ⟨_, y, -, rfl⟩
    exact connectedComponentIn_subset _ _
  have hWo : ∀ W : {W : Set S // ∃ y ∈ V, W = connectedComponentIn V y}, IsOpen W.1 := by
    rintro ⟨_, y, -, rfl⟩
    exact hV.connectedComponentIn
  have hWW : ∀ (W W' : {W : Set S // ∃ y ∈ V, W = connectedComponentIn V y}) {x}, x ∈ W.1 →
      x ∈ W'.1 → W = W' := by
    rintro ⟨_, y, hy, rfl⟩ ⟨_, y', hy', rfl⟩ x h h'
    exact Subtype.ext ((connectedComponentIn_eq h).trans (connectedComponentIn_eq h').symm)
  -- the system in a piece and near a curve
  have hPW : ∀ W x (h : x ∈ W.1), P x ↔ ((e W).symm ⟨x, h⟩ : ℂ).im = 0 := fun W x h => by
    refine ⟨?_, fun h' => Or.inl ⟨W, h, h'⟩⟩
    rintro (⟨W', h', hx⟩ | ⟨i, z, -, rfl⟩)
    · obtain rfl := hWW W W' h h'
      exact hx
    · exact (hcV i z (hWV W h)).elim
  have hPa : ∀ i (q : Circle × ℝ), |q.2| < 1 / 2 → (P (a i q) ↔ (q.1 : ℂ).im = 0) := by
    rintro i ⟨z, t⟩ ht
    have haeq : ∀ {j p}, a j p = a i (z, t) → p = (z, t) := fun {j p} h => by
      obtain rfl : j = i := by_contra fun hij =>
        disjoint_left.1 (had hij) (mem_range_self p) ⟨_, h.symm⟩
      exact (ha j).injective h
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨?_, fun h => Or.inr ⟨i, z, h, (ha0 i z).symm⟩⟩
      rintro (⟨W, h, -⟩ | ⟨j, w, hw, h⟩)
      · exact (hcV i z (ha0 i z ▸ hWV W h)).elim
      · rw [← ha0] at h
        rwa [← congrArg Prod.fst (haeq h)]
    · obtain ⟨ε, hεt⟩ : ∃ ε : ℤˣ, ((ε : ℤ) : ℝ) * |t| = t := by
        rcases (Ne.lt_or_gt ht0) with h | h
        · exact ⟨-1, by simp [abs_of_neg h]⟩
        · exact ⟨1, by simp [abs_of_pos h]⟩
      have hkt : k (Sum.inl (i, ε)) (z, |t|) = a i (z, t) := by rw [hka, hεt]
      have hmem : a i (z, t) ∈ V := hkt ▸ hkV (Sum.inl (i, ε))
        ⟨mem_univ _, abs_pos.2 ht0, by linarith [show |t| < 1 / 2 from ht]⟩
      let W : {W : Set S // ∃ y ∈ V, W = connectedComponentIn V y} := ⟨_, _, hmem, rfl⟩
      have hW : a i (z, t) ∈ W.1 := mem_connectedComponentIn hmem
      rw [hPW W _ hW, ← he W (Sum.inl (i, ε)) z |t| ⟨abs_pos.2 ht0, ht⟩ (hkt ▸ hW)]
      simp only [hkt]
  refine ⟨{x | P x}, ⟨?_, ?_, fun y hy => ?_⟩, fun i => Or.inr ⟨i, 1, by simp, rfl⟩⟩
  · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
    by_cases hxV : x ∈ V
    · let W : {W : Set S // ∃ y ∈ V, W = connectedComponentIn V y} := ⟨_, x, hxV, rfl⟩
      have hW : x ∈ W.1 := mem_connectedComponentIn hxV
      have hO : IsOpen {w : W.1 | ((e W).symm w : ℂ).im ≠ 0} := isOpen_ne_fun
        (Complex.continuous_im.comp (continuous_subtype_val.comp (e W).symm.continuous))
        continuous_const
      refine Filter.mem_of_superset (((hWo W).isOpenMap_subtype_val _ hO).mem_nhds
        ⟨⟨x, hW⟩, fun h => hx ((hPW W x hW).2 h), rfl⟩) ?_
      rintro _ ⟨w, hw, rfl⟩ h
      exact hw ((hPW W w w.2).1 h)
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 (not_not.1 hxV)
      have hO : IsOpen ({z : Circle | (z : ℂ).im ≠ 0} ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) :=
        (isOpen_ne_fun (Complex.continuous_im.comp continuous_subtype_val)
          continuous_const).prod isOpen_Ioo
      refine Filter.mem_of_superset (((ha i).isOpenMap _ hO).mem_nhds
        ⟨(z, 0), ⟨fun h => hx (Or.inr ⟨i, z, h, rfl⟩), by norm_num, by norm_num⟩, ha0 i z⟩) ?_
      rintro _ ⟨q, hq, rfl⟩ h
      exact hq.1 ((hPa i q (abs_lt.2 hq.2)).1 h)
  · rintro i _ ⟨hx, z, rfl⟩
    rw [mem_ofPred_eq, ← ha0, hPa i _ (by norm_num)] at hx
    obtain ⟨m, hm, hm0, hmp⟩ := exists_planeChart hx
    refine ⟨a i ∘ m, (ha i).comp hm, by rw [comp_apply, hm0, ha0], ?_, ?_⟩
    · ext p
      exact (hPa i _ (hmp p).1).trans (hmp p).2.2
    · ext p
      refine Iff.trans ⟨?_, fun h => ⟨(m p).1, ?_⟩⟩ (hmp p).2.1
      · rintro ⟨w, hw⟩
        rw [← ha0] at hw
        exact (congrArg Prod.snd ((ha i).injective hw)).symm
      · rw [← ha0, ← h]
        rfl
  · exact ⟨e ⟨_, y, hy, rfl⟩, fun z => (hPW ⟨_, y, hy, rfl⟩ _ (e _ z).2).trans (by simp)⟩

end FurtherTheory.SeamSystem
