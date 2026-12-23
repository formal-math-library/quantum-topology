/-
Subdivisions and small moves join drawings.
-/
import Canon.Lemmas.FloerLinks.SameLink.Joined
import Canon.Lemmas.FloerLinks.SameLink.Refinement
import Canon.Lemmas.FloerLinks.SameLink.Reposition
import Canon.Lemmas.FloerLinks.SmallMove.SmallMove
import Canon.Lemmas.FloerLinks.SmallMove.SubdivisionBack

/-!
# Joining by subdivisions and small moves

A diagram and its subdivision with one placement give joined drawings, and so do a diagram and
one with its corners moved a little, for a placement that carries every segment of the moved
diagram onto that of the diagram, keeping the direction.

## Main definitions

* `FloerLinks.SameLink.IsFollowedBy`: segments are carried onto those of the same number.

## Main results

* `FloerLinks.SameLink.isJoined_of_subdivision`: subdivisions.
* `FloerLinks.SameLink.exists_isJoined_of_near`: small moves.
-/

open Set AffineMap GlFoam FoamCat Knot
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.SameLink

open SmallMove

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {N : ℕ}

/-- A diagram and its subdivision on one placement give joined drawings. -/
theorem isJoined_of_subdivision {D D' : DrawnDiagram} {p : Fin D'.numEdges → Fin D.numEdges}
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} (hs : IsSegmentSubdivision D D' p σ)
    {k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {hu : D.IsUncoloured} {ha : CrossingsApart D}
    {hd : Draws D L k} {hu' : D'.IsUncoloured} {ha' : CrossingsApart D'} {hd' : Draws D' L k} :
    Drawing.IsJoined N ⟨D, k, hu, ha, hd⟩ (⟨D', k, hu', ha', hd'⟩ : Drawing L) := by
  obtain ⟨F, hF⟩ := exists_isTracingMap_subdivision hu hu' hs N
  obtain ⟨G, hG⟩ := exists_isTracingMap_subdivision_back hu hu' hs N
  exact ⟨.single ⟨_, _, F, fun _ => k, hF, k.continuous.comp continuous_snd,
      fun _ _ => hd, fun _ _ => rfl, fun _ _ => rfl⟩,
    .single ⟨_, _, G, fun _ => k, hG, k.continuous.comp continuous_snd,
      fun _ _ => hd', fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- The kink back undoes a kink. -/
theorem kinkMap_kinkMap {κ l : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) (hl : l ∈ Ioo (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : kinkMap κ l (kinkMap l κ s) = s := by
  obtain ⟨b, u, hu, rfl⟩ := exists_half hl hs
  rw [kinkMap_half hl hu b, kinkMap_half hκ hu b]

/-- For points `T` and `T'` of the starts of the segments of `D`, the placement `k'` carries every
segment through `T'` onto the image under `k` of that through `T`, keeping ends and direction. -/
def IsFollowedBy (D : DrawnDiagram) (T T' : Fin D.numEdges → ℝ × ℝ)
    (k k' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop :=
  ∀ e, ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ StrictMonoOn φ (Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
    ∀ s ∈ Icc (0 : ℝ) 1, k' (lineMap (T' e) (T' (D.succEdge e)) s) =
      k (lineMap (T e) (T (D.succEdge e)) (φ s))

/-- A monotone change of parameter that keeps the ends keeps the interval. -/
theorem mapsTo_of_ends {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Icc (0 : ℝ) 1)) (h₀ : φ 0 = 0)
    (h₁ : φ 1 = 1) : MapsTo φ (Icc (0 : ℝ) 1) (Icc 0 1) := fun _ hs =>
  ⟨h₀ ▸ hφ.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1,
    h₁ ▸ hφ.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2⟩

/-- Following twice is following. -/
theorem IsFollowedBy.trans {D : DrawnDiagram} {T T' T'' : Fin D.numEdges → ℝ × ℝ}
    {k k' k'' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (h : IsFollowedBy D T T' k k')
    (h' : IsFollowedBy D T' T'' k' k'') : IsFollowedBy D T T'' k k'' := by
  intro e
  obtain ⟨φ, hc, hm, h₀, h₁, he⟩ := h e
  obtain ⟨φ', hc', hm', h₀', h₁', he'⟩ := h' e
  exact ⟨φ ∘ φ', hc.comp hc' (mapsTo_of_ends hm' h₀' h₁'),
    hm.comp hm' (mapsTo_of_ends hm' h₀' h₁'), by simp [h₀, h₀'], by simp [h₁, h₁'],
    fun s hs => (he' s hs).trans (he _ (mapsTo_of_ends hm' h₀' h₁' hs))⟩

/-- A diagram is followed by itself. -/
theorem IsFollowedBy.refl (D : DrawnDiagram) (T : Fin D.numEdges → ℝ × ℝ)
    (k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : IsFollowedBy D T T k k := fun _ =>
  ⟨id, continuousOn_id, strictMonoOn_id, rfl, rfl, fun _ _ => rfl⟩

/-- The diagram that follows a drawing is drawn on the link. -/
theorem IsFollowedBy.draws {D : DrawnDiagram} {T T' : Fin D.numEdges → ℝ × ℝ}
    {hT : IsPosition D T} {hT' : IsPosition D T'} {k k' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (h : IsFollowedBy D T T' k k') (hψ : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = k' x)
    (hd : Draws (reposition D T hT) L k) : Draws (reposition D T' hT') L k' := by
  choose φ hc hm h₀ h₁ he using h
  refine IsCarriedInto.draws (D := reposition D T hT) (E := reposition D T' hT') (p := id) (φ := φ) (σ := Equiv.refl _) ⟨hc, hm,
    fun e => mapsTo_of_ends (hm e) (h₀ e) (h₁ e), he, fun e e' hf => .inr ⟨?_, h₁ e, h₀ e'⟩,
    fun a s hs => ?_, fun c => rfl, fun c => rfl⟩ hψ hd
  · exact congrArg T (hT'.injective hf)
  · obtain ⟨r, hr, hrs⟩ := intermediate_value_Icc zero_le_one (hc a)
      ⟨(h₀ a).trans_le hs.1, hs.2.trans (h₁ a).ge⟩
    exact ⟨a, r, hr, rfl, hrs⟩

/-- **Small moves.**  Near any diagram in position, moving the corners joins drawings. -/
theorem exists_isJoined_of_near {D : DrawnDiagram} (hD : D.IsUncoloured)
    (hA : CrossingsApart D) {T₀ : Fin D.numEdges → ℝ × ℝ} (hT₀ : IsPosition D T₀) :
    ∃ η > 0, ∀ (T T' : Fin D.numEdges → ℝ × ℝ) (hT : IsPosition D T) (hT' : IsPosition D T'),
      (∀ e, ‖T e - T₀ e‖ < η) → (∀ e, ‖T' e - T₀ e‖ < η) →
      ∀ (k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hd : Draws (reposition D T hT) L k),
        ∃ (k' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hd' : Draws (reposition D T' hT') L k'),
          IsFollowedBy D T T' k k' ∧ Drawing.IsJoined N
            ⟨_, k, isUncoloured_reposition hD, crossingsApart_reposition hA, hd⟩
            (⟨_, k', isUncoloured_reposition hD, crossingsApart_reposition hA, hd'⟩ :
              Drawing L) := by
  obtain ⟨η₁, hη₁, hplain⟩ :=
    exists_isTracingMap_smallMove_plain (D := reposition D T₀ hT₀) hD N
  obtain ⟨η₂, hη₂, hsegs⟩ := exists_isotopy_segments (reposition D T₀ hT₀)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun T T' hT hT' hn hn' k hd => ?_⟩
  set D₁ := reposition D T hT with hD₁
  set D₂ := reposition D T' hT' with hD₂
  have near : ∀ {η : ℝ}, min η₁ η₂ ≤ η → (∀ e, ‖T e - T₀ e‖ < η ∧
      ‖T (D.succEdge e) - T₀ (D.succEdge e)‖ < η) ∧
      ∀ e, ‖T' e - T₀ e‖ < η ∧ ‖T' (D.succEdge e) - T₀ (D.succEdge e)‖ < η := fun h =>
    ⟨fun e => ⟨(hn e).trans_le h, (hn _).trans_le h⟩,
      fun e => ⟨(hn' e).trans_le h, (hn' _).trans_le h⟩⟩
  obtain ⟨h₁, h₁'⟩ := near (min_le_left η₁ η₂)
  obtain ⟨h₂, h₂'⟩ := near (min_le_right η₁ η₂)
  obtain ⟨ψ, F, hF, hends, hline⟩ := hplain D₁ D₂ hD hD (Equiv.refl _) (Equiv.refl _)
    (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) h₁ (fun _ => rfl) (fun _ => rfl)
    h₁'
  obtain ⟨ψ', G, hG, hends', hline'⟩ := hplain D₂ D₁ hD hD (Equiv.refl _) (Equiv.refl _)
    (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) h₁' (fun _ => rfl) (fun _ => rfl)
    h₁
  obtain ⟨θ, hθ⟩ := hsegs D₁ D₂ (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (fun _ => rfl) (fun _ => rfl) h₂ (fun _ => rfl) (fun _ => rfl) h₂'
  have hκ := (splitParam_spec (D := reposition D T₀ hT₀) (D' := D₁) (Equiv.refl _)
    (Equiv.refl _) (fun _ => rfl) fun _ => rfl).1
  have hl := (splitParam_spec (D := reposition D T₀ hT₀) (D' := D₂) (Equiv.refl _)
    (Equiv.refl _) (fun _ => rfl) fun _ => rfl).1
  have hfol : IsFollowedBy D T T' k ((θ.toFun 1).symm.trans k) := by
    intro e
    refine ⟨_, (continuous_kinkMap _ _).continuousOn,
      (strictMono_kinkMap (hl e) (hκ e)).strictMonoOn _, kinkMap_zero (hl e),
      kinkMap_one (hl e), fun s hs => ?_⟩
    have h := hθ e _ (mapsTo_of_ends ((strictMono_kinkMap (hl e) (hκ e)).strictMonoOn _)
      (kinkMap_zero (hl e)) (kinkMap_one (hl e)) hs)
    rw [kinkMap_kinkMap (hκ e) (hl e) hs] at h
    exact congrArg k ((θ.toFun 1).symm_apply_eq.2 h.symm)
  have hd' : Draws D₂ L ((θ.toFun 1).symm.trans k) :=
    hfol.draws (exists_isotopy_trans_symm hd.1 θ) hd
  have hψθ : EqOn (ψ.toFun 1) (θ.toFun 1) (markedSupport D₁) := by
    rintro x (⟨e, rfl⟩ | hx)
    · have h := hθ e 0 (left_mem_Icc.2 zero_le_one)
      rw [kinkMap_zero (hκ e), lineMap_apply_zero, lineMap_apply_zero] at h
      exact (hends e).1.trans h.symm
    · obtain ⟨e, he, hx⟩ := mem_iUnion₂.1 hx
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      have h := hθ e s hs
      have he' : (reposition D T₀ hT₀).IsPlain e := he
      rw [splitParam_of_isPlain he', splitParam_of_isPlain he', kinkMap_self (by norm_num)] at h
      exact (hline e he s hs).trans h.symm
  have hψ' : EqOn (ψ'.toFun 1) (θ.toFun 1).symm (markedSupport D₂) := by
    rintro x (⟨e, rfl⟩ | hx)
    · have h := hθ e 0 (left_mem_Icc.2 zero_le_one)
      rw [kinkMap_zero (hκ e), lineMap_apply_zero, lineMap_apply_zero] at h
      exact (hends' e).1.trans ((θ.toFun 1).symm_apply_eq.2 h.symm).symm
    · obtain ⟨e, he, hx⟩ := mem_iUnion₂.1 hx
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      have h := hθ e s hs
      have he' : (reposition D T₀ hT₀).IsPlain e := he
      rw [splitParam_of_isPlain he', splitParam_of_isPlain he', kinkMap_self (by norm_num)] at h
      exact (hline' e he s hs).trans ((θ.toFun 1).symm_apply_eq.2 h.symm).symm
  refine ⟨_, hd', hfol,
    .single ⟨ψ, _, F, fun _ => k, hF, k.continuous.comp continuous_snd,
      fun _ _ => hd, fun _ _ => rfl, fun x hx => ?_⟩,
    .single ⟨ψ', _, G, fun _ => (θ.toFun 1).symm.trans k, hG,
      ((θ.toFun 1).symm.trans k).continuous.comp continuous_snd, fun _ _ => hd',
      fun _ _ => rfl, fun x hx => congrArg k (hψ' hx).symm⟩⟩
  show k x = k ((θ.toFun 1).symm (ψ.toFun 1 x))
  rw [hψθ hx, Homeomorph.symm_apply_apply]

end FloerLinks.SameLink
