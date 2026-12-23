/-
Locality of the entries where all vertices of the webs are inside the disc.
-/
import Canon.Lemmas.FloerLinks.Locality.Ratio

/-!
# Contexts with all vertices inside

Where every vertex of the four webs is inside the disc, no binding runs off it, and the two
contexts have the same points to start and to end arcs at the two levels.  With the same references
the circles are equally many, so the entries differ by one factor although the webs have vertices
in the disc.

## Main results

* `FloerLinks.Locality.crossings_eq_of_inner`: the same points at the levels.
* `FloerLinks.Locality.IsContext.openCircleCount_eq_of_inside`: equally many circles.
* `FloerLinks.Locality.IsContext.exists_ratio_of_inside`: **one factor.**
-/

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat FloerLinks.OneLine Set

noncomputable section

namespace FloerLinks.Locality

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' Δ Δ' : PlaneWeb} {U : Set (ℝ × ℝ)}
  {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
  {δ : Fin Δ.numEdges → Finset (Fin N)} {δ' : Fin Δ'.numEdges → Finset (Fin N)} {i j : Fin N}

/-- Crossings of arcs with the level at vertices inside are those of the other coloured web. -/
theorem crossings_subset_of_inner (hΓ : IsArcEnd U Γ)
    (hv : ∀ p, Γ.IsVertex p → p ∈ interior U) (hin : innerSegments U Γ = innerSegments U Δ)
    (hc : SameInnerColours U γ δ) (i j : Fin N) :
    Γ.upCrossings γ i j ⊆ Δ.upCrossings δ i j ∧ Γ.downCrossings γ i j ⊆ Δ.downCrossings δ i j := by
  have key : ∀ p, Γ.IsVertex p → ∀ e, Γ.tail e = p ∨ Γ.head e = p →
      ∃ e', Δ.tail e' = Γ.tail e ∧ Δ.head e' = Γ.head e ∧ γ e = δ e' := by
    intro p hp e he
    have hnot : ¬ (Γ.tail e ∉ U ∨ Γ.head e ∉ U) := fun hl => by
      refine hΓ.notMem_interior hl (p := p) ?_ (hv p hp)
      rcases he with h | h <;> rw [← h]
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    rw [not_or, not_not, not_not] at hnot
    obtain ⟨e', -, -, q⟩ := hin.subset (⟨e, hnot.1, hnot.2, rfl⟩ :
      (Γ.tail e, Γ.head e, Γ.thickness e) ∈ innerSegments U Γ)
    simp only [Prod.mk.injEq] at q
    exact ⟨e', q.1.symm, q.2.1.symm, hc e e' hnot.1 hnot.2 q.1.symm q.2.1.symm⟩
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · have hvert := isVertex_of_crossings (fun _ => Or.inl ⟨rfl, rfl⟩) hp
    obtain ⟨x, y, w, hx, hy, hw, hi, hj, hturn⟩ := hp
    obtain ⟨x', a₁, b₁, -⟩ := key p hvert x (Or.inr hx)
    obtain ⟨y', a₂, b₂, c₂⟩ := key p hvert y (Or.inl hy)
    obtain ⟨w', a₃, b₃, c₃⟩ := key p hvert w (Or.inl hw)
    exact ⟨x', y', w', b₁.trans hx, a₂.trans hy, a₃.trans hw, c₂ ▸ hi, c₃ ▸ hj,
      by simpa [a₁, b₁, b₂, b₃] using hturn⟩
  · have hvert := isVertex_of_crossings (fun _ => Or.inr ⟨rfl, rfl⟩) hp
    obtain ⟨x, y, w, hx, hy, hw, hi, hj, hturn⟩ := hp
    obtain ⟨x', a₁, b₁, -⟩ := key p hvert x (Or.inl hx)
    obtain ⟨y', a₂, b₂, c₂⟩ := key p hvert y (Or.inr hy)
    obtain ⟨w', a₃, b₃, c₃⟩ := key p hvert w (Or.inr hw)
    exact ⟨x', y', w', a₁.trans hx, b₂.trans hy, b₃.trans hw, c₂ ▸ hi, c₃ ▸ hj,
      by simpa [b₁, a₂, a₃] using hturn⟩

/-- **The same points at the levels:** webs whose vertices are inside, with one coloured inside,
have the same crossings. -/
theorem crossings_eq_of_inner (hΓ : IsArcEnd U Γ) (hΔ : IsArcEnd U Δ)
    (hv : ∀ p, Γ.IsVertex p → p ∈ interior U) (hv' : ∀ p, Δ.IsVertex p → p ∈ interior U)
    (hin : innerSegments U Γ = innerSegments U Δ) (hc : SameInnerColours U γ δ) (i j : Fin N) :
    Γ.upCrossings γ i j = Δ.upCrossings δ i j ∧ Γ.downCrossings γ i j = Δ.downCrossings δ i j := by
  have h := crossings_subset_of_inner hΓ hv hin hc i j
  have h' := crossings_subset_of_inner hΔ hv' hin.symm
    (fun e e' h₁ h₂ q₁ q₂ => (hc e' e (q₁ ▸ h₁) (q₂ ▸ h₂) q₁.symm q₂.symm).symm) i j
  exact ⟨h.1.antisymm h'.1, h.2.antisymm h'.2⟩

/-- Where all vertices are inside no binding runs off the disc. -/
theorem head_mem_of_inside {W : FoamBetween Γ Γ'} (hW : HasWalls U W) (hU : StrictConvex ℝ U)
    (hΓ : IsArcEnd U Γ) (hv : ∀ p, Γ.IsVertex p → p ∈ interior U)
    (hv' : ∀ p, Γ'.IsVertex p → p ∈ interior U) (y : Colouring N W.toFoam)
    (hb : IsFillable (W.bottomPigments y)) (ht : IsFillable (W.topPigments y))
    (x : y.PositiveSides i j) : (head W.vertex x.1).1 ∈ U := by
  by_contra hx
  obtain ⟨p, z₀, z₁, hp, hz, hst, -⟩ := exists_path hW hU hΓ y
    (SlabFoam.isOpenArcs_of_fillable (W := W.toSlab) hb ht) ⟨x, hx⟩
  obtain ⟨s₀, -⟩ : y.startsAt i j 0 = Γ.upCrossings (W.bottomPigments y) i j ∧
      y.endsAt i j 0 = Γ.downCrossings (W.bottomPigments y) i j :=
    W.toSlab.startsAt_endsAt_bottom y
  obtain ⟨-, s₁⟩ : y.endsAt i j 1 = Γ'.upCrossings (W.topPigments y) i j ∧
      y.startsAt i j 1 = Γ'.downCrossings (W.topPigments y) i j :=
    W.toSlab.endsAt_startsAt_top y
  rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [s₀] at hst
    exact hp (interior_subset (hv p (isVertex_of_crossings (fun _ => Or.inl ⟨rfl, rfl⟩) hst)))
  · rw [s₁] at hst
    exact hp (interior_subset (hv' p (isVertex_of_crossings (fun _ => Or.inr ⟨rfl, rfl⟩) hst)))

/-- **Equally many circles:** where all vertices are inside, twin colourings have as many circles
with the same references. -/
theorem IsContext.openCircleCount_eq_of_inside (C : IsContext U γ γ' δ δ')
    (hv : ∀ A ∈ [Γ, Γ', Δ, Δ'], ∀ p, A.IsVertex p → p ∈ interior U) {T : LocalTerm N}
    {W : FoamBetween Γ Γ'} {V : FoamBetween Δ Δ'} (hW : T.IsRealizedBy U W)
    (hV : T.IsRealizedBy U V) {y : Colouring N W.toFoam} {y' : Colouring N V.toFoam}
    (hb : W.bottomPigments y = γ) (ht : W.topPigments y = γ') (hb' : V.bottomPigments y' = δ)
    (ht' : V.topPigments y' = δ') (htw : IsTwinColouring U y y')
    (R₀ R₁ : Finset ((ℝ × ℝ) × (ℝ × ℝ))) :
    y'.openCircleCount i j R₀ R₁ = y.openCircleCount i j R₀ R₁ := by
  have fW : IsFillable (W.bottomPigments y) ∧ IsFillable (W.topPigments y) := by
    rw [hb, ht]; exact ⟨C.fillable, C.fillableTop⟩
  have fV : IsFillable (V.bottomPigments y') ∧ IsFillable (V.topPigments y') := by
    rw [hb', ht']; exact ⟨C.fillable', C.fillableTop'⟩
  have inW : ∀ x : y.PositiveSides i j, (head W.vertex x.1).1 ∈ U :=
    head_mem_of_inside (RootValue.hasWalls_of_isRealizedBy C.strict C.closed hW) C.strict C.arcs
      (hv Γ (by simp)) (hv Γ' (by simp)) y fW.1 fW.2
  have inV : ∀ x : y'.PositiveSides i j, (head V.vertex x.1).1 ∈ U :=
    head_mem_of_inside (RootValue.hasWalls_of_isRealizedBy C.strict C.closed hV) C.strict C.arcs'
      (hv Δ (by simp)) (hv Δ' (by simp)) y' fV.1 fV.2
  choose f hf using fun x => C.exists_innerArc (i := i) (j := j) hW hV hb hb' htw ⟨x, inW x⟩
  have hi : Function.Injective fun x : y.PositiveSides i j => head W.vertex x.1 :=
    (SlabFoam.isOpenArcs_of_fillable (W := W.toSlab) (y := y) fW.1 fW.2).start_injective
  have hi' : Function.Injective fun x : y'.PositiveSides i j => head V.vertex x.1 :=
    (SlabFoam.isOpenArcs_of_fillable (W := V.toSlab) (y := y') fV.1 fV.2).start_injective
  have hbij : Function.Bijective fun x => (f x).1 :=
    ⟨fun a b e => hi ((hf a).1.symm.trans ((congrArg (fun x : y'.PositiveSides i j =>
      head V.vertex x.1) e).trans (hf b).1)), fun b => by
      obtain ⟨a, ha, -⟩ := C.symm.exists_innerArc (i := i) (j := j) hV hW hb' hb htw.symm
        ⟨b, inV b⟩
      exact ⟨a.1, hi' ((hf a.1).1.trans ha)⟩⟩
  refine arcCircleCount_congr ((Equiv.ofBijective _ hbij).sumCongr (Equiv.refl _))
    (f := id) Function.injective_id (fun e => ?_) fun e => ?_ <;> rcases e with e | e
  · exact (hf e).1
  · rfl
  · exact (hf e).2
  · rfl

/-- **One factor:** where all vertices are inside the disc, the entries of all pieces in two
contexts differ by one factor. -/
theorem IsContext.exists_ratio_of_inside (C : IsContext U γ γ' δ δ')
    (hv : ∀ A ∈ [Γ, Γ', Δ, Δ'], ∀ p, A.IsVertex p → p ∈ interior U) :
    ∃ κ : FractionRing (MvPolynomial (Fin N) ℤ), ∀ (T : LocalTerm N) (W : FoamBetween Γ Γ')
      (V : FoamBetween Δ Δ'), T.IsRealizedBy U W → T.IsRealizedBy U V →
        colourMatrix N V δ δ' = κ * colourMatrix N W γ γ' := by
  obtain ⟨L₀, h₀⟩ := exists_fits C.fillable
  obtain ⟨L₁, h₁⟩ := exists_fits C.fillableTop
  obtain ⟨M₀, k₀⟩ := exists_fits C.fillable'
  obtain ⟨M₁, k₁⟩ := exists_fits C.fillableTop'
  have same := crossings_eq_of_inner C.arcs C.arcs' (hv Γ (by simp)) (hv Δ (by simp)) C.inner
    C.colours
  have same' := crossings_eq_of_inner C.arcsTop C.arcsTop' (hv Γ' (by simp)) (hv Δ' (by simp))
    C.innerTop C.coloursTop
  refine (C.exists_ratio_of_circleShift h₀ h₁ (M₀ := ⟨L₀.refs, M₀.mono, M₀.bi⟩)
    (M₁ := ⟨L₁.refs, M₁.mono, M₁.bi⟩) ⟨fun i j hij => ?_, ⟨k₀.parity.mono, k₀.parity.bi⟩⟩
    ⟨fun i j hij => ?_, ⟨k₁.parity.mono, k₁.parity.bi⟩⟩ fun p =>
      ⟨0, fun T W V hW hV y y' hb ht hb' ht' htw => ?_⟩).imp fun _ => And.right
  · rw [← (same i j).1, ← (same i j).2]
    exact h₀.refs i j hij
  · rw [← (same' i j).1, ← (same' i j).2]
    exact h₁.refs i j hij
  · rw [C.openCircleCount_eq_of_inside hv hW hV hb ht hb' ht' htw, add_zero]
    exact ⟨_, rfl⟩

end FloerLinks.Locality
