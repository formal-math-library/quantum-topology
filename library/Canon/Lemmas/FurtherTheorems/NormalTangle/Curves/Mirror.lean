/-
Mirror images of framed tangles of dimension one.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Units

/-!
# Mirror images of stacks and of tangles side by side

## Main statements

* `FurtherTheorems.FramedCurves.IsMirror.symm`: being mirror images is symmetric.
* `FurtherTheorems.FramedCurves.IsStack.mirror`, `FurtherTheorems.FramedCurves.IsBeside.mirror`: the
  mirror image of a stack is the stack of the mirror images, in the other order, and the mirror
  image of two tangles side by side consists of their mirror images.
-/

open Set

namespace FurtherTheorems.FramedCurves

variable {k : ℕ}

/-- The mirror image of the mirror image of a point is the point. -/
theorem mirror_mirror (x : EuclideanSpace ℝ (Fin (k + 2))) :
    mapCoord height (1 - ·) (mapCoord height (1 - ·) x) = x := by
  rw [mapCoord_mapCoord]
  ext j
  rcases eq_or_ne j height with rfl | hj
  · rw [mapCoord_self]
    simp
  · rw [mapCoord_of_ne hj]

section

variable {a b c d a' b' c' d' : List Bool} {M : FramedCurves k a b} {N : FramedCurves k c d}
  {M' : FramedCurves k a' b'} {N' : FramedCurves k c' d'}

/-- Being mirror images is symmetric. -/
theorem IsMirror.symm (h : M.IsMirror N) : N.IsMirror M := by
  obtain ⟨e, h⟩ := h
  have e' : N.carrier = mapCoord height (1 - ·) ⁻¹' M.carrier := by
    rw [e, ← preimage_comp]
    simp [Function.comp_def, mirror_mirror]
  refine ⟨e', fun x j => ?_⟩
  rw [h, coordReflection_coordReflection]
  congr 2
  exact Subtype.ext (mirror_mirror x.1).symm

theorem IsMirror.mem_iff (h : M.IsMirror N) {x : EuclideanSpace ℝ (Fin (k + 2))} :
    x ∈ M.carrier ↔ mapCoord height (1 - ·) x ∈ N.carrier := Set.ext_iff.1 h.1 x

theorem IsMirror.frame_eq (h : M.IsMirror N) {x : EuclideanSpace ℝ (Fin (k + 2))}
    (hM : x ∈ M.carrier) (hN : mapCoord height (1 - ·) x ∈ N.carrier) (j : Fin (k + 1)) :
    M.framing.frame ⟨x, hM⟩ j = coordReflection height (N.framing.frame ⟨_, hN⟩ j) :=
  h.2 ⟨x, hM⟩ j

/-- Where a tangle is vertical, so is its mirror image. -/
theorem IsMirror.isUpright (h : M.IsMirror N) {s : Set ℝ} (hN : N.framing.IsUpright s) :
    M.framing.IsUpright ((1 - ·) ⁻¹' s) := by
  intro x hx t ht
  have hx' := h.mem_iff.1 x.2
  have e1 : mapCoord height (fun _ => 1 - t) (mapCoord height (1 - ·) x.1) =
      mapCoord height (1 - ·) (mapCoord height (fun _ => t) x.1) := by
    rw [mapCoord_mapCoord, mapCoord_mapCoord]
    rfl
  obtain ⟨h1, h2⟩ := hN ⟨_, hx'⟩ (by simpa using hx) (1 - t) ht
  refine ⟨h.mem_iff.2 (e1 ▸ h1), funext fun j => ?_⟩
  rw [h.frame_eq _ (e1 ▸ h1), h.frame_eq x.2 hx', ← h2]
  congr 3
  exact e1.symm

/-- The mirror images of tangles that agree at some places agree at the mirrored places. -/
theorem IsMirror.eqOn (h : M.IsMirror N) (h' : M'.IsMirror N')
    {s : Set (EuclideanSpace ℝ (Fin (k + 2)))} (hN : N.framing.EqOn N'.framing s) :
    M.framing.EqOn M'.framing (mapCoord height (1 - ·) ⁻¹' s) := fun x hx => by
  obtain ⟨h1, h2⟩ := hN _ hx
  refine ⟨h.mem_iff.trans (h1.trans h'.mem_iff.symm), fun h3 h4 => funext fun j => ?_⟩
  rw [h.frame_eq h3 (h.mem_iff.1 h3), h'.frame_eq h4 (h'.mem_iff.1 h4), h2]

end

variable {a₁ b₁ a₂ b₂ a₃ b₃ c₁ d₁ c₂ d₂ c₃ d₃ : List Bool} {L : FramedCurves k a₁ b₁}
  {M : FramedCurves k a₂ b₂} {N : FramedCurves k a₃ b₃} {L' : FramedCurves k c₁ d₁}
  {M' : FramedCurves k c₂ d₂} {N' : FramedCurves k c₃ d₃}

/-- **The mirror image of a stack is the stack of the mirror images, in the other order.** -/
theorem IsStack.mirror (h : L.IsStack M N) (hL : L'.IsMirror L) (hM : M'.IsMirror M)
    (hN : N'.IsMirror N) : L'.IsStack N' M' := by
  obtain ⟨t, ht, h1, h2, h3, h4⟩ := h
  refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_, ?_, ?_, ?_⟩
  · convert hN.isUpright h2 using 1
    ext s
    simp only [mem_Ici, mem_preimage, mem_Iic]
    constructor <;> intro h <;> linarith
  · convert hM.isUpright h1 using 1
    ext s
    simp only [mem_Ici, mem_preimage, mem_Iic]
    constructor <;> intro h <;> linarith
  · convert hL.eqOn hN h4 using 1
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mapCoord_self]
    constructor <;> intro h <;> linarith
  · convert hL.eqOn hM h3 using 1
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mapCoord_self]
    constructor <;> intro h <;> linarith

/-- **The mirror image of two tangles side by side consists of their mirror images.** -/
theorem IsBeside.mirror (h : L.IsBeside M N) (hL : L'.IsMirror L) (hM : M'.IsMirror M)
    (hN : N'.IsMirror N) : L'.IsBeside M' N' := by
  obtain ⟨r, h1, h2, h3, h4⟩ := h
  have hr : ∀ x : EuclideanSpace ℝ (Fin (k + 2)), mapCoord height (1 - ·) x row = x row :=
    fun x => mapCoord_of_ne (Fin.castSucc_lt_last _).ne x
  refine ⟨r, fun x hx => hr x ▸ h1 _ (hM.mem_iff.1 hx), fun x hx => hr x ▸ h2 _ (hN.mem_iff.1 hx),
    ?_, ?_⟩
  · simpa only [preimage_ofPred_eq, hr] using hL.eqOn hM h3
  · simpa only [preimage_ofPred_eq, hr] using hL.eqOn hN h4

end FurtherTheorems.FramedCurves
