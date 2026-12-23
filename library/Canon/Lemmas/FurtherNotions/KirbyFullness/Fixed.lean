/-
Relative 2-handlebodies whose normal form is fixed by the identity diagrams.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.StrandLabels
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Realises
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnArcs

/-!
# Standard forms whose normal form is fixed by the identity diagrams

When no component of the framed link of a relative 2-handlebody in standard form runs over two
handles of `M_{s,t}`, the arcs of its Kirby tangle join the two ends of each handle of `M_{s,t}`.
So the identity diagrams fix the class of this tangle.

## Main results

* `FurtherNotions.RelativeHandlebody.closure_toHom_eq_of_realises`
-/

open Set Function Metric TangleB Skein CategoryTheory Kirby
open FurtherNotions.KirbyFullness FurtherNotions.KirbyHandles FurtherTheory.KirbyArcs
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t m a c : ℕ} {k : ℕ → ℕ} {ε : ℝ} {S : FramedTangleB a c}

/-- The colours of the ends of a framed tangle are labels on the ends of its undotted tangle. -/
theorem hasLabels_toKirby {A B : Undotted} {T : A ⟶ B} (hT : Undotted.Draws T S) {x y : List ℕ}
    (h : S.toTangleB.Admits x y) : HasLabels (Undotted.toKirby.map T) x y := by
  obtain ⟨v, w, F, ⟨f, rfl, hf⟩, hS⟩ := hT
  exact ⟨_, rfl, hf.admits_iff.1 (FramedHom.IsClassOf.admits_iff hS |>.2 h)⟩

/-- A handlebody in standard form is given by its framed link. -/
theorem Handlebody.IsBuiltFrom.exists_eq {W : Handlebody s t} (hW : W.IsBuiltFrom m k S)
    (hh : 2 < S.height + 2) :
    ∃ L : FramedLink (𝓡 3) (standingBase s m t hh).region.Front,
      W = ⟨standingBase s m t hh, L⟩ := by
  obtain ⟨⟨h, h1, H, h2, h3⟩, L⟩ := W
  obtain rfl : h = S.height + 2 := hW.height_eq
  obtain rfl : H = _ := hW.handles_eq
  exact ⟨L, rfl⟩

variable {hh : 2 < S.height + 2} {x₀ : (standingBase s m t hh).region.Front}
  {κ : (standingBase s m t hh).region.Front → ℕ}

/-- The labels on the lower face of the box: in pairs for the handles of `M_{s,t}` on the floor, and
on the feet of the standing handles a list and its reverse. -/
theorem flatMap_lowerStands : (lowerStands s m t).flatMap (legLabels k hh x₀ κ) =
    pairs ((List.finRange s).map fun i => strandLabel (k := k) hh x₀ κ (.inl i) 0) ++
      footLabels ((List.finRange m).map fun i : Fin m => (List.range (k i)).map
        (strandLabel (k := k) hh x₀ κ (.inr (.inl i)))).reverse := by
  rw [lowerStands, List.flatMap_append, List.flatMap_map, List.flatMap_map, pairs, footLabels,
    List.reverse_reverse, List.flatMap_map, List.flatMap_map]
  rfl

/-- The labels on the upper face of the box: in pairs for the handles of `M_{s,t}` on the ceiling.
-/
theorem flatMap_upperStands : (upperStands s m t).flatMap (legLabels k hh x₀ κ) =
    pairs ((List.finRange t).map fun i => strandLabel (k := k) hh x₀ κ (.inr (.inr i)) 0) := by
  rw [upperStands, List.flatMap_map, pairs, List.flatMap_map]
  rfl

/-- The front boundary is not empty. -/
theorem nonempty_front (hh : 2 < S.height + 2) : Nonempty (standingBase s m t hh).region.Front := by
  refine ⟨(standingBase s m t hh).region.toFront ⟨!₂[0, 5, 1], ⟨?_, ?_⟩, ?_⟩⟩
  · show (0 : ℝ) < (!₂[0, 5, 1] : Space) 2
    simp
  · show (!₂[0, 5, 1] : Space) 2 < S.height + 2
    simp only [Matrix.cons_val]
    linarith
  · simp only [mem_iUnion, not_exists]
    rintro φ hφ b ⟨v, hv, e⟩
    obtain ⟨i, rfl⟩ := mem_feet_iff.1 hφ
    have h1 := abs_le.1 ((PiLp.norm_apply_le v 1).trans (mem_closedBall_zero_iff.1 hv))
    have h2 := congrArg (fun p : Space => p 1) e
    cases b <;> simp [standardFoot] at h2 <;> linarith

/-- The attaching maps of the handles of `M_{s,t}`, in a front face of height `h`. -/
def faceFoot (h : ℝ) : Fin s ⊕ Fin t → AttachingMap :=
  Sum.elim (fun i => standardFoot i 0) fun i => standardFoot i h

/-- The identity diagrams fix the class of the Kirby tangle when a locally constant function on the
framed link takes different values at the handles of `M_{s,t}`. -/
theorem Handlebody.IsBuiltFrom.closure_toHom_eq {W : Handlebody s t} (hW : W.IsBuiltFrom m k S)
    {x : NormalForm (2 * s) (2 * t)} (hx : x.states = ((List.range m).map k).reverse)
    (hS : Undotted.Draws x.hom S) {κ : W.region.Front → ℕ} (hκ : ContinuousOn κ W.link)
    {l : Fin s ⊕ Fin t → ℕ} (hl : Function.Injective l)
    (hlκ : ∀ e, ∃ b, ∃ v ∈ closedBall (0 : Space) 2,
      faceFoot W.height e b v ∈ W.region.trace (W.link ∩ κ ⁻¹' {l e})) :
    idClass s ≫ x.toHom ≫ idClass t = x.toHom := by
  have hh : 2 < S.height + 2 := by linarith [S.height_pos]
  obtain ⟨L, rfl⟩ := hW.exists_eq hh
  obtain ⟨ε, hε, htr⟩ := hW.exists_width
  obtain ⟨x₀⟩ := nonempty_front (s := s) (m := m) (t := t) hh
  have hA : ((standingBase s m t hh).region.outside : Set Space) ∩
      (lowerLegs s m k ε ∪ upperLegs t (S.height + 2) ε) ⊆
        (standingBase s m t hh).region.trace L :=
    fun p hp => htr.ge ⟨hp.1, hp.2.elim (fun h => Or.inl (Or.inl h)) Or.inr⟩
  have hlab (e : Fin s ⊕ Fin t) : strandLabel (k := k) hh x₀ κ (faceStand m e) 0 = l e := by
    obtain ⟨b, v, hv, hp⟩ := hlκ e
    have hfoot : faceFoot (S.height + 2) e = standardFoot (faceStand m e).number
        ((faceStand m e).level (S.height + 2)) := by cases e <;> rfl
    have ho := Region.trace_subset _ hp
    have h1 := (Region.mem_trace_iff_point (x₀ := x₀) ho).1 hp
    have h2 := htr.le ((Region.mem_trace_iff_point (x₀ := x₀) ho).2 h1.1)
    change faceFoot (S.height + 2) e b v ∈ _ at h2
    rw [hfoot] at h2
    obtain ⟨y, u, hy, hu, hu', e'⟩ := exists_faceStand_eq hε hh e b hv h2
    have hcount : (faceStand m e).count k = 1 := by cases e <;> rfl
    have h0 : offset ((faceStand m e).count k) 0 = 0 := by
      rw [hcount]
      norm_num [offset]
    have h3 := eq_of_continuousOn_leg hh x₀ hA hκ (faceStand m e) ⟨0, by omega⟩ b hy hu hu'
    have h4 := eq_of_continuousOn_strand hh x₀ hε.pos.le hA hκ (faceStand m e) ⟨0, by omega⟩
    have h5 : κ ((standingBase s m t hh).region.point x₀
        (standCable (S.height + 2) (faceStand m e) b ((0, y), u))) = l e := by
      rw [e', ← hfoot]
      exact h1.2
    rw [strandLabel]
    simp only [h0] at h3 h4 ⊢
    cases b
    · exact h3.symm.trans h5
    · exact h4.trans (h3.symm.trans h5)
  have key := hasLabels_toKirby hS
    (admits_of_continuousOn hh (x₀ := x₀) hW.isPlaced hε htr.ge hκ)
  rw [flatMap_lowerStands, flatMap_upperStands] at key
  refine closure_toHom_eq_of_hasLabels ?_ (by simp) ?_ key
  · have h1 := fun i => hlab (.inl i)
    have h2 := fun i => hlab (.inr i)
    simp only [faceStand, Sum.elim_inl, Sum.elim_inr] at h1 h2
    simp only [h1, h2]
    refine List.Nodup.append ((List.nodup_finRange s).map (hl.comp Sum.inl_injective))
      ((List.nodup_finRange t).map (hl.comp Sum.inr_injective)) fun z hz hz' => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
    obtain ⟨j, -, e⟩ := List.mem_map.1 hz'
    exact Sum.inr_ne_inl (hl e)
  · rw [hx, List.map_reverse, List.map_map, ← List.map_coe_finRange_eq_range, List.map_map]
    simp

/-- The number of the band is a locally constant function on a framed link. -/
theorem exists_continuousOn_band {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    ∃ κ : M → ℕ, ContinuousOn κ (bandSet b) ∧ ∀ i, ∀ p ∈ band b i, κ p = i := by
  classical
  let κ (p : M) : ℕ := if h : ∃ i, p ∈ band b i then h.choose else 0
  have hκ (i : Fin n) (p : M) (hp : p ∈ band b i) : κ p = i := by
    have h : ∃ i, p ∈ band b i := ⟨i, hp⟩
    have e : h.choose = i := by
      by_contra hne
      exact disjoint_left.1 (hb.pairwise_disjoint_band hne) h.choose_spec hp
    rw [show κ p = h.choose from dif_pos h, e]
  refine ⟨κ, ?_, hκ⟩
  rw [bandSet_eq_iUnion]
  exact (locallyFinite_of_finite _).continuousOn_iUnion (fun i => (hb.isCompact_band i).isClosed)
    fun i => continuousOn_const.congr (hκ i)

/-- **A relative 2-handlebody in standard form whose components run over at most one handle of
`M_{s,t}`** realises a normal form that is fixed by the identity diagrams. -/
theorem closure_toHom_eq_of_realises {W : Handlebody s t} {x : NormalForm (2 * s) (2 * t)}
    (h : x.Realises W) {n : ℕ} {b : Fin n → ℝ × ℝ → W.region.Front} (hb : IsBandFamily (𝓡 3) b)
    (hW : (W.link : Set W.region.Front) = bandSet b) {i : Fin s ⊕ Fin t → Fin n}
    (hi : Function.Injective i) (hfoot : ∀ e, ∃ r, ∃ v ∈ closedBall (0 : Space) 2,
      faceFoot W.height e r v ∈ W.region.trace (band b (i e))) :
    idClass s ≫ x.toHom ≫ idClass t = x.toHom := by
  obtain ⟨c, d, S, hS, hWS⟩ := h
  obtain ⟨κ, hκ, hκb⟩ := exists_continuousOn_band hb
  have hx : x.states = ((List.range x.states.length).map x.legNumber).reverse := by
    rw [← List.reverse_eq_iff]
    refine List.ext_getElem (by simp) fun j hj hj' => ?_
    rw [List.getElem_map, List.getElem_range, NormalForm.legNumber, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some]
  refine hWS.closure_toHom_eq hx hS (hW ▸ hκ) (Fin.val_injective.comp hi) fun e => ?_
  obtain ⟨r, v, hv, hp⟩ := hfoot e
  have hsub : band b (i e) ⊆ W.link ∩ κ ⁻¹' {↑(i e)} := fun p hp => ⟨by
    rw [hW, bandSet_eq_iUnion]
    exact mem_iUnion_of_mem _ hp, hκb _ p hp⟩
  exact ⟨r, v, hv, Region.trace_subset_trace_iff.2 hsub hp⟩

end FurtherNotions.RelativeHandlebody

end
