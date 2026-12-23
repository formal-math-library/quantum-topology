/-
Quantum traces of the bad arcs of a triangulated surface.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.Factor
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.FanChain
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.Reverse

/-!
# Quantum traces kill the bad arcs

## Main results

* `FurtherTheorems.SLnInjective.trace_mk_eq_zero_of_isBadArc`: the quantum trace of a bad arc is zero.
* `FurtherTheorems.SLnInjective.exists_reduced_trace`: the quantum trace of the reduced algebra.
-/

open scoped Manifold ContDiff
open Set Function Surface

universe u v t

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein SLnTriangle RiseArcs QuantumTraceNaturality SLnQuantumTrace

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {n : ℕ}

/-- Two end points of a web on one wall with the same height are equal. -/
theorem eq_of_height_eq (W : FramedWeb (𝓡∂ 2) S n) {p q : S × ℝ} (hp : p ∈ W.carrier)
    (hq : q ∈ W.carrier) (hpb : p.1 ∈ (𝓡∂ 2).boundary S) (hqb : q.1 ∈ (𝓡∂ 2).boundary S)
    (hc : connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) q.1) (h : p.2 = q.2) : p = q := by
  obtain ⟨nC, nE, c, e, s, hpar, hf, -, -⟩ := W.exists_param
  obtain ⟨x, rfl⟩ := FramedWeb.exists_endFrame_eq hpar hf hp hpb
  obtain ⟨y, rfl⟩ := FramedWeb.exists_endFrame_eq hpar hf hq hqb
  rw [hpar.2.2.2.2.2.2.1 x y hpb hqb hc h]

/-- **A simple arc is an upward arc.** -/
theorem exists_eq_riseWeb {W : FramedWeb (𝓡∂ 2) S n} {X Y : Set S} {s t : Fin n}
    (hW : W.IsSimpleArc X Y s t) (hX : X ⊆ (𝓡∂ 2).boundary S) (hY : Y ⊆ (𝓡∂ 2).boundary S) :
    ∃ (c : ℝ → S) (η : ℝ → ℝ) (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
      (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η) fun _ _ => False),
      W = riseWeb hc hs (fun _ b => bif b then t else s) ∧ c 0 ∈ X ∧ c 1 ∈ Y := by
  obtain ⟨c, η, hc, hη, hfr, hv, hcar, h0, h1, hst⟩ := exists_isArcs_of_isSimpleArc hW hX hY
  have hs := isSeparated_single hη fun h2 h3 => zero_ne_one <| hc.injOn 0 (by simp) (by simp) <|
    congrArg Prod.fst <|
      eq_of_height_eq W (hcar 0 (by simp)) (hcar 1 (by simp)) (hX h0) (hY h1) h2 h3
  have hb : ∀ b : Bool, c (endTime b) ∈ (𝓡∂ 2).boundary S := fun b => by
    cases b
    exacts [hX h0, hY h1]
  have hfr' : (riseWeb hc hs fun _ b => bif b then t else s).frames =
      framedPoints (verticalCurve (𝓡∂ 2) c η) (Icc 0 1) := by
    show webFrames _ _ = _
    rw [webFrames, iUnion_of_empty, empty_union, iUnion_const]
  have hv' : (riseWeb hc hs fun _ b => bif b then t else s).vertices = ∅ := by
    refine eq_empty_of_forall_notMem fun p ⟨hp, z, hz⟩ => ?_
    rw [← hz, ← (𝓡∂ 2).compl_boundary] at hp
    exact hp (hb z.2)
  refine ⟨c, η, hc, hs, eq_of_frames_eq (hfr.trans hfr'.symm) (hv.trans hv'.symm)
    fun p hp hpb => ?_, h0, h1⟩
  obtain ⟨b, rfl⟩ : ∃ b : Bool, (c (endTime b), η (endTime b)) = p := by
    rw [FramedWeb.carrier, hfr] at hp
    obtain ⟨_, ⟨r, hr, _, _, _, _, _, _, rfl⟩, rfl⟩ := hp
    rcases (hc.mem_boundary_iff 0 r hr).1 hpb with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  exact ⟨_, hst b, hb b, (0, b), rfl, rfl⟩

/-- The edge of the strip on which a boundary point of the half-plane lies. -/
theorem ofPunctured_fst_eq {z : puncturedHalfPlane} {e : ℝ} (he : e = 1 ∨ e = -1)
    (hz : z.1.1 0 = 0) (h : 0 < e * z.1.1 1) : ((Bigon.ofPunctured z).1 : ℝ) = (1 - e) / 2 := by
  rcases he with rfl | rfl
  · rw [(ofPunctured_fst_eq_iff z).1.2 ⟨hz, by linarith⟩]
    norm_num
  · rw [(ofPunctured_fst_eq_iff z).2.2 ⟨hz, by linarith⟩]
    norm_num

/-- **A corner arc is an upward arc over any arc around the puncture** between the same two edges,
with one of the two orders of the heights. -/
theorem exists_isotopic_riseWeb {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedCorner o ψ)
    {W : FramedWeb (𝓡∂ 2) S n} (hcar : Prod.fst '' W.carrier = ψ '' cornerCurve) {e : ℝ}
    (he : e = 1 ∨ e = -1) {s t : Fin n}
    (hW : W.IsSimpleArc (ψ '' {x ∈ cornerCurve | x.1 1 = e}) (ψ '' {x ∈ cornerCurve | x.1 1 = -e})
      s t) {c : ℝ → S} {b : ℝ → puncturedHalfPlane} (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
    (hb : ContinuousOn b (Icc 0 1)) (hbc : ∀ t ∈ Icc (0 : ℝ) 1, ψ (shrink (b t)) = c t)
    (h0 : 0 < e * (b 0).1.1 1) (h1 : 0 < -e * (b 1).1.1 1) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ∃ hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ t => ε * t)
      fun _ _ => False, W.Isotopic (riseWeb hc hs fun _ b => bif b then t else s) := by
  have he' : -e = 1 ∨ -e = -1 := by
    rcases he with rfl | rfl <;> simp
  have hne : ∀ x ∈ cornerCurve, x ≠ 0 ∧ ‖x.1‖ < 3 := fun x hx => by
    have hx' : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
    refine ⟨fun h => ?_, ?_⟩
    · rw [h] at hx'
      change 4 * (0 : ℝ) = 1 - (0 : ℝ) ^ 2 at hx'
      norm_num at hx'
    · have h2 : 0 ≤ x.1 0 := x.2
      have h3 : ‖x.1‖ ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
          sq_abs]
      nlinarith [norm_nonneg x.1]
  have hbd : ∀ e : ℝ, e = 1 ∨ e = -1 →
      ψ '' {x ∈ cornerCurve | x.1 1 = e} ⊆ (𝓡∂ 2).boundary S := by
    rintro e he _ ⟨x, ⟨hx, hxe⟩, rfl⟩
    have hx' : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
    refine (hψ.2.2.2.1 x (hne x hx).1).2 ?_
    rw [hxe] at hx'
    rcases he with rfl | rfl <;> linarith
  obtain ⟨c₀, η₀, hc₀, hs₀, rfl, h0', h1'⟩ := exists_eq_riseWeb hW (hbd e he) (hbd _ he')
  have hex : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z : puncturedHalfPlane, ψ (shrink z) = c₀ t := fun t ht => by
    obtain ⟨x, hx, hxt⟩ := hcar.subset ⟨_, (FramedWeb.mem_carrier_iff_of_frames_eq rfl).2
      (Or.inr ⟨0, t, ht, rfl⟩), rfl⟩
    obtain ⟨z, rfl⟩ := exists_shrink_eq (hne x hx).1 (hne x hx).2
    exact ⟨z, hxt⟩
  have : Nonempty puncturedHalfPlane := ⟨b 0⟩
  choose! b₀ hb₀ using hex
  have hemb := isOpenEmbedding_comp_shrink hψ
  have hb₀c : ContinuousOn b₀ (Icc 0 1) := hemb.isInducing.continuousOn_iff.2
    ((hc₀.contMDiffOn 0).continuousOn.congr hb₀)
  -- the edges on which the ends lie
  have hsign : ∀ t ∈ Icc (0 : ℝ) 1, ∀ e : ℝ, e = 1 ∨ e = -1 →
      c₀ t ∈ ψ '' {x ∈ cornerCurve | x.1 1 = e} → 0 < e * (b₀ t).1.1 1 := by
    rintro t ht e he ⟨x, ⟨hx, hxe⟩, hxt⟩
    obtain ⟨z, rfl⟩ := exists_shrink_eq (hne x hx).1 (hne x hx).2
    obtain rfl : z = b₀ t := hemb.injective (hxt.trans (hb₀ t ht).symm)
    obtain ⟨r, hr, hrz⟩ := exists_shrink_apply (b₀ t)
    rw [hrz] at hxe
    refine (mul_pos_iff_of_pos_left hr).1 ?_
    rw [mul_left_comm, hxe]
    rcases he with rfl | rfl <;> norm_num
  have hzero : ∀ {c : ℝ → S} {b : ℝ → puncturedHalfPlane} (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
      (hbc : ∀ t ∈ Icc (0 : ℝ) 1, ψ (shrink (b t)) = c t) (x : Bool),
      (b (endTime x)).1.1 0 = 0 := fun {c b} hc hbc x => by
    rw [← PuncturedHalfPlane.mem_boundary_iff, ← mem_boundary_comp_shrink_iff hψ,
      hbc _ (endTime_mem_Icc x)]
    exact (hc.mem_boundary_iff 0 _ (endTime_mem_Icc x)).2 (by cases x <;> simp [endTime])
  have e0 := ofPunctured_fst_eq he (hzero hc hbc false) h0
  have e1 := ofPunctured_fst_eq he' (hzero hc hbc true) h1
  have e0' := ofPunctured_fst_eq he (hzero hc₀ hb₀ false) (hsign 0 (by simp) e he h0')
  have e1' := ofPunctured_fst_eq he' (hzero hc₀ hb₀ true) (hsign 1 (by simp) _ he' h1')
  obtain ⟨ε, hε, hη⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ (η₀ 0 < η₀ 1 ↔ ε * 0 < ε * 1) := by
    by_cases h : η₀ 0 < η₀ 1
    exacts [⟨1, one_ne_zero, iff_of_true h (by simp)⟩, ⟨-1, by simp, iff_of_false h (by simp)⟩]
  refine ⟨ε, hε, isSeparated_single (by fun_prop) fun _ => by simpa using hε.symm, ?_⟩
  refine isotopic_riseWeb_of_isStrip isStrip_puncturedHalfPlane (isLocalDiffeomorph_comp_shrink hψ)
    hemb.injective (mem_boundary_comp_shrink_iff hψ) hb₀c hb hc₀ hc hb₀ hbc (e0'.trans e0.symm)
    (e1'.trans e1.symm) (fun h => ?_) hs₀ _ hη _
  have h2 := e0'.symm.trans (h.trans e1')
  rcases he with rfl | rfl <;> norm_num at h2

section Trace

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o → (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n)}
  {F : Type v} {E : Type t} [Fintype F] {lam : IdealTriangulation S F E}

/-- **Every quantum trace kills the bad arcs.** -/
theorem trace_mk_eq_zero_of_isBadArc (hn : 2 ≤ n) (hTr : IsSLnQuantumTrace n w Tr)
    (hlam : lam.IsSmooth (𝓡∂ 2) o) {W : FramedWeb (𝓡∂ 2) S n} (hW : IsBadArc o W) :
    Tr S o F E lam hlam (StatedSLnSkein.mk o R (w ^ n) W) = 0 := by
  obtain ⟨i, j, hij, ψ, hψ, hcar, hW⟩ := hW
  obtain ⟨m, c, a, k, x, b, h, hb, hbc, h0, h1⟩ := exists_isFaceChain hlam hψ
  rcases hW with hW | hW
  · obtain ⟨ε, hε, hs, hi⟩ := exists_isotopic_riseWeb hψ hcar (.inr rfl) (by rwa [neg_neg]) h.isArcs
      hb hbc (by linarith) (by linarith)
    rw [StatedSLnSkein.mk_eq_of_isotopic hi]
    exact h.trace_mk_riseWeb_eq_zero hn hTr hlam hε hs _ (.inl ⟨fun _ => rfl, hij⟩)
  · have hmem : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨ε, hε, hs, hi⟩ := exists_isotopic_riseWeb hψ hcar (.inl rfl) hW h.reverse.isArcs
      (b := fun t => b (1 - t)) (hb.comp (by fun_prop) hmem) (fun t ht => hbc _ (hmem t ht))
      (by simpa using h1) (by simpa using h0)
    rw [StatedSLnSkein.mk_eq_of_isotopic hi]
    exact h.reverse.trace_mk_riseWeb_eq_zero hn hTr hlam hε hs _ (.inr ⟨fun _ => rfl, hij⟩)

/-- **Every quantum trace factors through the reduced skein algebra.** -/
theorem exists_reduced_trace (hn : 2 ≤ n) (hTr : IsSLnQuantumTrace n w Tr)
    (hlam : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ φ : ReducedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n,
      ∀ x, φ (ReducedSLnSkein.ofStated n o R (w ^ n) x) = Tr S o F E lam hlam x :=
  exists_reduced_lift _ fun _ hW => trace_mk_eq_zero_of_isBadArc hn hTr hlam hW

end Trace

end FurtherTheorems.SLnInjective
