/-
The class of a taut loop that winds along a simple loop is a bracelet.
-/
import Canon.Export.Skein.ClassicalPowerLoop.Proofs
import Canon.Lemmas.FurtherNotions.Bracelet.Turns
import Canon.MarkedSurface.Lamination
import Canon.Skein.Bracelet.Chain

/-!
# Bracelets are taut loops

The `k`-th bracelet of a simple loop with the holonomy `γ` is the taut loop with the holonomy
`γ ^ k`: the loop with the fewest crossings in the homotopy class of the simple loop run through `k`
times.  Its class in the skein algebra is the bracelet of the simple loop with the weight `k`.

* `FurtherNotions.Bracelet.mk_eq_bracelet_of_isTaut`: the class of a taut loop.
-/

open Set Function Path.Homotopic.Quotient FundamentalGroup
open scoped Manifold ContDiff

namespace FurtherNotions.Bracelet

/-- **Bracelets are taut loops.** On a compact oriented surface with finitely many marked points let
`L` be a simple loop and `D` a taut loop that is freely homotopic, off the marked points, to `L` run
through `k` times.  Then the class of `D` in the skein algebra is the bracelet of `L` with the
weight `k`. -/
theorem mk_eq_bracelet_of_isTaut {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {P : Finset S}
    {D L : CurveDiagram (𝓡∂ 2) S P} (hD : D.IsLoop) (hT : D.IsTaut) (hL : L.IsSimple) {k : ℕ}
    (hk : 0 < k) {j : Fin D.nL} (h : L.IsPowerPath k fun s => D.path (.inr j) s) :
    MarkedSurface.SkeinAlgebra.mk (P : Set S) D.support =
      MarkedSurface.bracelet (P : Set S) (Finsupp.single L.support k) := by
  obtain ⟨hL1, i, F, hF, hF0, hF1, hFp, hFP⟩ := h
  obtain ⟨hc, -⟩ := isLoopCurve_path hD j
  obtain ⟨hd, hd0⟩ := isLoopCurve_path hL1 i
  rw [support_eq_range hD j, support_eq_range hL1 i]
  set c := D.path (.inr j)
  set d := L.path (.inr i)
  have h0 : range d ∩ (P : Set S) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨r, rfl⟩, h⟩
    exact (hd.mem r).2 h
  rw [MarkedSurface.bracelet, Finsupp.prod, Finsupp.support_single _ hk.ne', Finset.prod_singleton,
    Finsupp.single_eq_same, if_pos h0]
  -- the two loops in the interior off the marks
  let f : C(ℝ, ((𝓡∂ 2).interior S \ (P : Set S) : Set S)) :=
    ⟨fun r => ⟨c r, hc.mem r⟩, hc.contMDiff.continuous.subtype_mk _⟩
  let g : C(ℝ, ((𝓡∂ 2).interior S \ (P : Set S) : Set S)) :=
    ⟨fun r => ⟨d r, hd.mem r⟩, hd.contMDiff.continuous.subtype_mk _⟩
  have hf : Periodic f 1 := fun r => Subtype.ext (hc.periodic r)
  have hg : Periodic g 1 := fun r => Subtype.ext (hd.periodic r)
  have hinj : ∀ {b : ℝ → S}, IsLoopCurve (𝓡∂ 2) P b → ∀ r,
      Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) b r) := fun {b} hb r => by
    set v : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) b r
    refine (injective_iff_map_eq_zero v).2 fun x hx => ?_
    by_contra hx0
    rw [← mul_one x, ← smul_eq_mul, map_smul] at hx
    exact hb.velocity_ne_zero r ((smul_eq_zero.1 hx).resolve_left hx0)
  have hfr : ∀ {s t : ℝ}, Int.fract s = Int.fract t → ∃ m : ℤ, t = s + m := fun {s t} h1 => by
    obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 h1.symm
    exact ⟨m, by linarith⟩
  have hf1 : f 1 = f 0 := by simpa using hf 0
  have hg1 : g 1 = g 0 := by simpa using hg 0
  have hgk : g k = g 0 := by rw [← hg.nat_mul_eq k, mul_one]
  obtain ⟨q, hq⟩ := exists_trans_track_turns (U := (𝓡∂ 2).interior S \ (P : Set S)) rfl hf hg hF hF0
    hF1 hFp hFP rfl hf1 rfl hgk
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  let γ : Path (0 : ℝ) 1 := ⟨⟨fun u : unitInterval => u, by fun_prop⟩, rfl, rfl⟩
  refine Export.mk_eq_chebyshev_of_conj_zpow_of_periodic o (P : Set S) P.finite_toSet _ rfl f g
    hc.contMDiff hf (hinj hc) (fun s t hst hm => hc.transverse s t (fun h => hm (hfr h))
      (congrArg Subtype.val hst)) (fun r s t hrs hst => ?_) (fun s t hst hts b hb hn => ?_)
    hd.contMDiff hg (hinj hd) (fun s t hst => ?_) (γ.push f rfl hf1) (fun _ => rfl)
    (γ.push g rfl hg1) (fun _ => rfl) (fun hn => ?_) (f 0) (Path.refl _) q k
    (by exact_mod_cast hk.ne') ?_
  · rcases hc.simple r s t (congrArg Subtype.val hrs) (congrArg Subtype.val (hrs.trans hst)) with
      h1 | h1 | h1
    · exact Or.inl (hfr h1)
    · exact Or.inr (Or.inr (hfr h1))
    · exact Or.inr (Or.inl (hfr h1))
  · have ht : f t = f s := by
      have h1 := hb 1
      rwa [b.target, Icc.coe_one, one_mul, add_sub_cancel, eq_comm] at h1
    exact track_ne_refl_of_isTaut hT hD rfl (f := f) (fun _ => rfl) hst hts rfl ht
      ((track_eq_mk f rfl ht ⟨⟨fun u : unitInterval => s + u * (t - s), by fun_prop⟩, by simp,
        by simp⟩ b hb).trans (Path.Homotopic.Quotient.eq.2 hn))
  · by_contra h1
    exact (hL.1 ▸ hd0 ▸ (⟨s, t, fun h => h1 (hfr h), rfl, congrArg Subtype.val hst.symm⟩ :
      d s ∈ doublePoints d) : d s ∈ (∅ : Set S))
  · exact hL.2 (.inr i) (isTrivialComponent_of_track (s := 0) (fun p hp h => h.2 hp) (f := g)
      (fun _ => rfl) rfl (hg 0) ((track_eq_mk g rfl (hg 0) (γ.cast rfl (zero_add 1)) _
        fun _ => rfl).trans (Path.Homotopic.Quotient.eq.2 hn)))
  · -- the two classes are equal
    set B := track g 0 1 rfl hg1
    have e1 : fromPath ⟦(q.trans (γ.push g rfl hg1)).trans q.symm⟧ =
        (fundamentalGroupMulEquivOfPath q).symm (fromPath B) := by
      change (Path.Homotopic.Quotient.mk ((q.trans (γ.push g rfl hg1)).trans q.symm)) =
        (Path.Homotopic.Quotient.mk q).trans (B.trans (Path.Homotopic.Quotient.mk q).symm)
      rw [mk_trans, mk_trans, mk_push, mk_symm, trans_assoc]
    have e2 : ⟦((Path.refl (f 0)).trans (γ.push f rfl hf1)).trans (Path.refl (f 0)).symm⟧ =
        track f 0 1 rfl hf1 := by
      change Path.Homotopic.Quotient.mk _ = _
      rw [Path.refl_symm, mk_trans, mk_trans, mk_push, mk_refl, refl_trans, trans_refl]
    have e3 : track f 0 1 rfl hf1 = (Path.Homotopic.Quotient.mk q).trans
        ((track g 0 k rfl hgk).trans (Path.Homotopic.Quotient.mk q).symm) := by
      rw [← trans_assoc, ← hq, trans_assoc, trans_symm, trans_refl]
    rw [zpow_natCast, e1, e2, ← map_pow, fromPath_track_pow hg rfl hg1 k hgk, e3]
    exact IsConj.refl _

end FurtherNotions.Bracelet
