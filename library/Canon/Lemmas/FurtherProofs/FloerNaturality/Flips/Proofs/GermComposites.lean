/-
Composites of steps between the sides of two functions with one germ.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.AnchorExists
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Composites
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.RisingOrbits

/-!
# Composites for functions with one germ

Two ordered functions which agree about the part below a cut through the basepoint have a frame:
above the basepoint one maximum is born in both of them, and a high core leads to it. So their
sides are joined by steps off the part below the cut.

## Main results

* `FurtherProofs.FloerNaturality.exists_isCompositeOff_of_germ`: the composite of steps.
-/

noncomputable section

open CategoryTheory Set Filter Function Canon HandleCalculus FloerAnalysis
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {f a : M → ℝ} {Z Y : M → E3} {w : M}

/-- **A pseudo-gradient is changed near a point of its cut** at which the cut touches a level of the
function. -/
theorem exists_isSplitting_eq_near (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (ha : IsSplitting f Z a)
    (haw : a w = 0) (hfw : f w = 0) (hle : ∀ x, x ≠ w → a x ≤ 0 → f x < 0)
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M))
    (hYw : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f w (Y w)) :
    ∃ Z', IsSplitting f Z' a ∧ Z' =ᶠ[𝓝 w] Y := by
  have hac := ha.cut.contMDiff
  have hneg : ∀ {u : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∀ x v,
      differential (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -u y) x (-v) = differential (𝓡 3) 𝓘(ℝ, ℝ) u x v :=
    fun {u} hu x v => by
      rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -u y) x = -differential (𝓡 3) 𝓘(ℝ, ℝ) u x from
        (hu.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.neg.mfderiv, map_neg]
      exact neg_neg _
  set O : Set M := {x | 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (Y x)} ∩
    {x | 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) a x (Y x)}
  have hO : IsOpen O := (isOpen_lt continuous_const (continuous_differential_apply hY hf)).inter
    (isOpen_lt continuous_const (continuous_differential_apply hY hac))
  have hwO : w ∈ O := ⟨hYw, by
    rw [mem_ofPred_eq, ← hneg hac]
    refine differential_pos_of_neg (f := fun y => -f y) (hf.neg.mdifferentiableAt (by simp))
      (hac.neg.mdifferentiableAt (by simp)) (by simp [hfw]) (by simp [haw])
      (.of_forall fun y hy => ?_) (u := -Z w) (by rw [hneg hac]; exact (ha.cut.pos w haw).ne') ?_
    · by_contra! h
      have hyw : y ≠ w := fun e => by simp [e, hfw] at hy
      linarith [hle y hyw (by linarith)]
    · rwa [hneg hf]⟩
  obtain ⟨ρ, hρ0, hρ1, hρI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3)
    (n := (⊤ : ℕ∞)) hO.isClosed_compl (isClosed_singleton (x := w))
    (disjoint_left.2 fun x hx hxw => hx (mem_singleton_iff.1 hxw ▸ hwO))
  have hout : ∀ x, ρ x ≠ 0 → x ∈ O := fun x hx => by_contra fun hxO =>
    hx (eventually_nhdsSet_iff_forall.1 hρ0 x hxO).self_of_nhds
  have hmix : ∀ {u : M → ℝ} {x : M}, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) u x (Z x) →
      (x ∈ O → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) u x (Y x)) →
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) u x ((1 - ρ x) • Z x + ρ x • Y x) := fun {u x} h1 h2 => by
    rw [map_add, map_smul, map_smul]
    by_cases h : ρ x = 0
    · simpa [h] using h1
    · exact convex_Ioi (0 : ℝ) h1 (h2 (hout x h)) (sub_nonneg.2 (hρI x).2) (hρI x).1 (by ring)
  have hp := ha.pseudoGradient
  refine ⟨fun x => (1 - ρ x) • Z x + ρ x • Y x, ⟨⟨((contMDiff_const.sub ρ.contMDiff).smul_section
    hp.contMDiff_field).add_section (ρ.contMDiff.smul_section hY), fun p hc => ?_, fun x hx =>
      hmix (hp.pos x hx) fun h => h.1⟩, ⟨hac, fun x hx => hmix (ha.cut.pos x hx) fun h => h.2⟩,
      ha.neg_iff⟩, (eventually_nhdsSet_iff_forall.1 hρ1 w rfl).mono fun y hy => by simp [hy]⟩
  have h0 : ρ p = 0 := by_contra fun h =>
    (show 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f p (Y p) from (hout p h).1).ne'
      (DFunLike.congr_fun hc.2 (Y p))
  simp [h0, hp.eq_zero p hc]

end

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {U W : BasedSide X}

/-- **Sides of functions with one germ about a low core** have a composite of steps off the core. -/
theorem exists_isCompositeOff_of_germ (S : SideFunctor X C) {f g a : X.carrier → ℝ}
    {Z Z' : X.carrier → E3} (hf : IsOrdered f Z) (hg : IsOrdered g Z') (ha : IsSplitting f Z a)
    (haw : a X.basepoint = 0) (hfw : f X.basepoint = 0)
    (hle : ∀ x, x ≠ X.basepoint → a x ≤ 0 → f x < 0) (hfg : ∀ x, a x ≤ 0 → g =ᶠ[𝓝 x] f)
    (hU : U.carrier = {x | f x < 0}) (hW : W.carrier = {x | g x < 0}) :
    ∃ φ : S.obj U ≅ S.obj W, S.IsCompositeOff (fun _ => True) {x | a x ≤ 0} φ := by
  set w := X.basepoint
  -- a chart in which both functions are the first coordinate
  have hZw := hf.splitting.cut.pos w hfw
  set N : Set X.carrier := {x | ∀ᶠ y in 𝓝 x, g y = f y} ∩
    {x | 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (Z x)}
  have hN : IsOpen N := isOpen_setOfPred_eventually_nhds.inter (isOpen_lt continuous_const
    (continuous_differential_apply hf.splitting.pseudoGradient.contMDiff_field hf.morse.1))
  obtain ⟨χ, hχ, hwχ, hχ0, hχf⟩ := exists_centred_chart hf.morse.1 (w := w) fun h0 => by
    rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) f w = 0 from h0] at hZw
    exact hZw.false
  have hs : (χ.restr N).source = χ.source ∩ N := χ.restr_source' _ hN
  obtain ⟨f', Y, φ, m, K, hf', hlin, hφ, hsign, hK, hKχ, hwK, hout, hm, hlim, hmχ, horb⟩ :=
    exists_rising_orbit hf (restr_mem_maximalAtlas _ hχ hN) (hs ▸ ⟨hwχ, hfg w haw.le, hZw⟩) hχ0
      fun x hx => by
        rw [hs] at hx
        exact ((hχf x hx.1).trans (by rw [hfw, sub_zero])).symm
  have hnear : f' =ᶠ[𝓝 w] f := eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds hwK) hout
  have hfw' : f' w = 0 := hnear.eq_of_nhds.trans hfw
  obtain ⟨S', B, hB, hBχ⟩ := exists_isHighCore_of_sink hf' hφ hfw' hm hlim
    ((χ.restr N).open_source.mem_nhds hmχ) horb
  have hB0 : ∀ x ∈ B, x ≠ w → 0 < f' x := fun x hx hxw => hfw' ▸ hB.lt x hx hxw
  have hA : IsClosed {x | a x ≤ 0} := isClosed_le ha.cut.contMDiff.continuous continuous_const
  -- the birth in the other function
  have hgf : ∀ x ∈ (χ.restr N).source, g =ᶠ[𝓝 x] f := fun x hx => (hs ▸ hx).2.1
  obtain ⟨g', Y', hg', -, hgB, hsign'⟩ := hg.exists_transplant hf' hlin (χ.restr N).open_source hK
    hKχ (fun x hx hxK => (hout x hxK).trans (hgf x hx).eq_of_nhds.symm)
    (fun x hx hc => (show 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (Z x) from (hs ▸ hx).2.2).ne'
      (DFunLike.congr_fun ((isCriticalPoint_iff_of_eventuallyEq (hgf x hx)).1 hc).2 (Z x)))
    (fun x hx => by rw [hsign, (hgf x hx).eq_of_nhds]) hB.isClosed hBχ
  -- the frame
  obtain ⟨Z₂, hZ₂, hZ₂w⟩ := exists_isSplitting_eq_near hf.morse.1 ha haw hfw hle
    hf'.splitting.pseudoGradient.contMDiff_field (by
      rw [← differential_congr hnear]
      exact hf'.splitting.cut.pos w hfw')
  have hlow := isLowCore_of_cut hf.morse hZ₂.pseudoGradient hZ₂.cut haw
    (fun x hx hxw => hfw ▸ hle x hxw hx) fun p hp hap => (hZ₂.neg_iff p hp).1 hap
  obtain ⟨k, V, -, hV, hkA, hkB⟩ := exists_common_germ hA hB.isClosed hf.morse.1 hf'.morse.1
    hZ₂.pseudoGradient.contMDiff_field hf'.splitting.pseudoGradient.contMDiff_field
    fun x (hxA : a x ≤ 0) hxB => by
      obtain rfl : x = w := by_contra fun hxw =>
        ((hsign x).2 (hle x hxw hxA)).asymm (hB0 x hxB hxw)
      exact ⟨hnear.symm, hZ₂w⟩
  have hframe := (hlow.congr (fun x hx => (hkA x hx).1) fun x hx => (hkA x hx.le).2).isFrame
    (hB.congr (fun x hx => (hkB x hx).1) fun x hx => (hkB x (hB.seam_subset hx)).2) hV
  -- both sides are in it
  have key : ∀ {h h' : X.carrier → ℝ} {H H' : X.carrier → E3} {D : BasedSide X}, IsOrdered h H →
      IsOrdered h' H' → (∀ x, h' x < 0 ↔ h x < 0) → (∀ x, a x ≤ 0 → h =ᶠ[𝓝 x] f) →
      (∀ x ∈ B, h' =ᶠ[𝓝 x] f') → D.carrier = {x | h x < 0} →
        IsSideOfGerm k {x | a x ≤ 0} B w D.carrier := fun {h h' H H' D} hh hh' hhh hhA hhB hD => by
    have hw' : h =ᶠ[𝓝 w] h' := (hhA w haw.le).trans (hnear.symm.trans (hhB w hB.mem).symm)
    have hBh : ∀ x ∈ B, x ≠ w → 0 < h' x := fun x hx hxw => by
      rw [(hhB x hx).eq_of_nhds]; exact hB0 x hx hxw
    have hAh : ∀ x, a x ≤ 0 → x ≠ w → h x < 0 := fun x hx hxw => by
      rw [(hhA x hx).eq_of_nhds]; exact hle x hxw hx
    obtain ⟨l, hl, hlA, hlB, hls⟩ := hh.exists_inside_outside hh' (fun x => (hhh x).symm) hw' hA
      hB.isClosed hAh hBh
    refine ⟨l, hl, fun x hx => hx.elim (fun hx => ?_) fun hx => ?_, hD ▸ hls, fun x hx hxw => ?_,
      fun x hx hxw => ?_, ?_⟩
    · exact (hlA x hx).trans ((hhA x hx).trans (hkA x hx).1.symm)
    · exact (hlB x hx).trans ((hhB x hx).trans (hkB x hx).1.symm)
    · rw [hD]
      exact hAh x hx hxw
    · rw [hD]
      intro hc
      have := closure_minimal (fun y hy => ((hhh y).2 hy).le : {x | h x < 0} ⊆ {x | h' x ≤ 0})
        (isClosed_le hh'.morse.1.continuous continuous_const) hc
      exact (hBh x hx hxw).not_ge this
    · have h0 : h w = 0 := (hhA w haw.le).eq_of_nhds.trans hfw
      filter_upwards [hlA w haw.le] with x hx
      rw [hD, hx, (hlA w haw.le).eq_of_nhds, h0]
      rfl
  obtain ⟨θ, hθ⟩ := hframe.exists_isCompositeOff S
    (key hf hf' hsign (fun _ _ => .rfl) (fun _ _ => .rfl) hU)
    (key hg hg' hsign' hfg (fun x hx => (hgB x hx).1) hW)
  exact ⟨θ, hθ.mono (fun _ _ => trivial) subset_union_left⟩

end FurtherProofs.FloerNaturality

end
