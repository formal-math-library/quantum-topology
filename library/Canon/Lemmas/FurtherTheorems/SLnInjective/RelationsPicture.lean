/-
Pictures inside framed tangles that are plugged into webs.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.Plugged
import Canon.Lemmas.Skein.SLnSkein.StackRelators
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Pictures inside plugged framed tangles

Framed tangles in one box agree outside a ball inside the box, and are given pictures inside it.
Then so are the webs into which they are plugged, and the webs are related by a move in a ball.

## Main definitions

* `FurtherTheorems.SLnInjective.Picture`: sets of oriented framed points.
* `FurtherTheorems.SLnInjective.ShowsPictures`: the framed tangles agree outside a ball in their boxes
  and show given pictures inside it.

## Main results

* `FurtherTheorems.SLnInjective.ShowsPictures.push`: the pictures move with the framed tangles.
* `FurtherTheorems.SLnInjective.ShowsPictures.hasPicture_comp`, `isBallMove`: webs with these framed
  tangles plugged in.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The pictures of webs in the coordinate space: sets of oriented framed points. -/
abbrev Picture : Type :=
  Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))

variable {ι : Type*} {N M N' M' : ι → ℕ}

/-- The ball `ψ` of the coordinate space lies in the boxes of the framed tangles `T i`, which are
inside it the pictures `A i` and agree outside it. -/
structure ShowsPictures (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (T : ∀ i, FramedTangleB (N i) (M i)) (A : ι → Picture) : Prop where
  contDiff : ContDiff ℝ ∞ ψ
  preserves : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) ψ
  injOn : InjOn ψ standardBall
  mem_box : ∀ i, ∀ p ∈ standardBall,
    boxCoord.symm (ψ p) ∈ TangleB.openBox (T i).width (T i).height
  inside : ∀ i, tanglePicture (T i) ∩ pairsOver (ψ '' standardBall) =
    tangentPairMap ψ '' (A i ∩ pairsOver standardBall)
  carrier_iff : ∀ i j q, boxCoord q.1 ∉ ψ '' standardBall →
    (q ∈ (T i).orientedCarrier ↔ q ∈ (T j).orientedCarrier)
  framing_iff : ∀ i j q, boxCoord q.1 ∉ ψ '' standardBall →
    (q ∈ (T i).framing ↔ q ∈ (T j).framing)

/-- A map of the space of a tangle, in the coordinate space of the pictures. -/
def boxMap (X : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  boxCoord (X (boxCoord.symm p))

/-- A map of the space of a tangle with its differential. -/
def pushed (X : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (X q.1, fderiv ℝ X q.1 q.2)

variable {X : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

theorem boxMap_boxCoord (z : ℝ × ℝ × ℝ) : boxMap X (boxCoord z) = boxCoord (X z) := by
  rw [boxMap, ContinuousLinearEquiv.symm_apply_apply]

theorem contDiff_boxMap (hX : ContDiff ℝ ∞ X) : ContDiff ℝ ∞ (boxMap X) :=
  boxCoord.contDiff.comp (hX.comp boxCoord.symm.contDiff)

theorem injective_boxMap (hX : Function.Injective X) : Function.Injective (boxMap X) :=
  boxCoord.injective.comp (hX.comp boxCoord.symm.injective)

/-- The differential of a map in the coordinate space. -/
theorem mfderiv_boxMap (hX : Differentiable ℝ X) (z v : ℝ × ℝ × ℝ) :
    mfderiv (𝓡 3) (𝓡 3) (boxMap X) (boxCoord z) (boxCoord v) = boxCoord (fderiv ℝ X z v) := by
  have h : HasFDerivAt (boxMap X) ((boxCoord : (ℝ × ℝ × ℝ) →L[ℝ] _).comp
      ((fderiv ℝ X z).comp (boxCoord.symm : _ →L[ℝ] ℝ × ℝ × ℝ))) (boxCoord z) := by
    refine boxCoord.hasFDerivAt.comp _ (HasFDerivAt.comp _ ?_ boxCoord.symm.hasFDerivAt)
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (hX z).hasFDerivAt
  rw [mfderiv_eq_fderiv, h.fderiv]
  exact congrArg (fun w => boxCoord (fderiv ℝ X z w)) (boxCoord.symm_apply_apply v)

/-- The pictures move with the framed tangles, and they are not disturbed by other pieces that do
not meet the boxes. -/
theorem ShowsPictures.push {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {T : ∀ i, FramedTangleB (N i) (M i)} {P : ι → Picture} (h : ShowsPictures ψ T P)
    (hX : ContDiff ℝ ∞ X) (hi : Function.Injective X)
    (ho : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (boxMap X)) {T' : ∀ i, FramedTangleB (N' i) (M' i)} {A B : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}
    (hA : ∀ i, (T' i).orientedCarrier = A ∪ pushed X '' (T i).orientedCarrier)
    (hB : ∀ i, (T' i).framing = B ∪ pushed X '' (T i).framing)
    (hb : ∀ i, ∀ z ∈ TangleB.openBox (T i).width (T i).height,
      X z ∈ TangleB.openBox (T' i).width (T' i).height ∧ X z ∉ Prod.fst '' A ∧
        X z ∉ Prod.fst '' B) : ShowsPictures (boxMap X ∘ ψ) T' P where
  contDiff := (contDiff_boxMap hX).comp h.contDiff
  preserves p := (ho (ψ p)).comp (h.preserves p)
    ((contDiff_boxMap hX).contMDiff.mdifferentiable (by simp) _)
    (h.contDiff.contMDiff.mdifferentiable (by simp) _)
  injOn := (injective_boxMap hi).comp_injOn h.injOn
  mem_box i p hp := by
    have := (hb i _ (h.mem_box i p hp)).1
    rwa [Function.comp_apply, boxMap, ContinuousLinearEquiv.symm_apply_apply]
  inside i := by
    have hd : Differentiable ℝ X := hX.differentiable (by simp)
    have hm (z v f : ℝ × ℝ × ℝ) (b r : ℝ) : tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (boxMap X)
        ⟨boxCoord z, boxCoord v, b • boxCoord f + r • boxCoord v⟩ = ⟨boxCoord (X z),
          boxCoord (fderiv ℝ X z v),
          b • boxCoord (fderiv ℝ X z f) + r • boxCoord (fderiv ℝ X z v)⟩ := by
      refine tangentPair_ext (boxMap_boxCoord z) (mfderiv_boxMap hd z v) ?_
      have e (g h : ℝ × ℝ × ℝ) : b • boxCoord g + r • boxCoord h = boxCoord (b • g + r • h) := by
        rw [map_add, map_smul, map_smul]
      refine (congrArg (mfderiv (𝓡 3) (𝓡 3) (boxMap X) (boxCoord z)) (e f v)).trans
        ((mfderiv_boxMap hd z _).trans ?_)
      rw [map_add, map_smul, map_smul, e]
    have key : tanglePicture (T' i) ∩ pairsOver ((boxMap X ∘ ψ) '' standardBall) =
        tangentPairMap (boxMap X) '' (tanglePicture (T i) ∩ pairsOver (ψ '' standardBall)) := by
      ext x
      constructor
      · rintro ⟨⟨p, v, f, hv, hf, b, r, hb', rfl⟩, s, hs, e⟩
        obtain ⟨z, hz⟩ : ∃ z, z = boxCoord.symm (ψ s) := ⟨_, rfl⟩
        have hsz : ψ s = boxCoord z := by rw [hz, ContinuousLinearEquiv.apply_symm_apply]
        have hzb := hb i z (hz ▸ h.mem_box i s hs)
        obtain rfl : X z = p := by
          refine boxCoord.injective (Eq.trans ?_ e)
          rw [Function.comp_apply, hsz, boxMap_boxCoord]
        rw [hA] at hv
        rw [hB] at hf
        obtain ⟨⟨z₁, v'⟩, hv', e₁⟩ := hv.resolve_left fun h' => hzb.2.1 (mem_image_of_mem _ h')
        obtain ⟨⟨z₂, f'⟩, hf', e₂⟩ := hf.resolve_left fun h' => hzb.2.2 (mem_image_of_mem _ h')
        obtain rfl : z₁ = z := hi (congrArg Prod.fst e₁)
        obtain rfl : z₂ = z₁ := hi (congrArg Prod.fst e₂)
        obtain rfl : fderiv ℝ X z₂ v' = v := congrArg Prod.snd e₁
        obtain rfl : fderiv ℝ X z₂ f' = f := congrArg Prod.snd e₂
        exact ⟨_, ⟨⟨z₂, v', f', hv', hf', b, r, hb', rfl⟩, s, hs, hsz⟩, hm _ _ _ _ _⟩
      · rintro ⟨_, ⟨⟨z, v, f, hv, hf, b, r, hb', rfl⟩, s, hs, e⟩, rfl⟩
        refine ⟨⟨X z, fderiv ℝ X z v, fderiv ℝ X z f, ?_, ?_, b, r, hb', hm _ _ _ _ _⟩, s, hs,
          congrArg (boxMap X) e⟩
        · rw [hA]
          exact Or.inr ⟨(z, v), hv, rfl⟩
        · rw [hB]
          exact Or.inr ⟨(z, f), hf, rfl⟩
    rw [key, h.inside, ← image_comp, ← tangentPairMap_comp
      (h.contDiff.contMDiff.mdifferentiable (by simp))
      ((contDiff_boxMap hX).contMDiff.mdifferentiable (by simp))]
  carrier_iff i j q hq := by
    have key (i j : ι) (hq' : q ∈ (T' i).orientedCarrier) : q ∈ (T' j).orientedCarrier := by
      rw [hA] at hq' ⊢
      obtain hq' | ⟨z, hz, rfl⟩ := hq'
      · exact Or.inl hq'
      · refine Or.inr ⟨z, (h.carrier_iff i j z ?_).1 hz, rfl⟩
        rintro ⟨s, hs, e⟩
        exact hq ⟨s, hs, (congrArg (boxMap X) e).trans (boxMap_boxCoord z.1)⟩
    exact ⟨key i j, key j i⟩
  framing_iff i j q hq := by
    have key (i j : ι) (hq' : q ∈ (T' i).framing) : q ∈ (T' j).framing := by
      rw [hB] at hq' ⊢
      obtain hq' | ⟨z, hz, rfl⟩ := hq'
      · exact Or.inl hq'
      · refine Or.inr ⟨z, (h.framing_iff i j z ?_).1 hz, rfl⟩
        rintro ⟨s, hs, e⟩
        exact hq ⟨s, hs, (congrArg (boxMap X) e).trans (boxMap_boxCoord z.1)⟩
    exact ⟨key i j, key j i⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ}

/-- Webs into which framed tangles with given pictures are plugged, and which agree outside the
box, have these pictures in a coordinate ball and agree outside it. -/
theorem ShowsPictures.hasPicture_comp [Nonempty ι]
    {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {T : ∀ i, FramedTangleB (N i) (M i)}
    {P : ι → Picture} (h : ShowsPictures ψ T P)
    {o : Manifold.Orientation I S} {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hφ : ContMDiff (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) ∞ φ)
    (ho : (Manifold.Orientation.euclidean 3).Preserves (thickenedOrientation o) φ)
    {B : Set (EuclideanSpace ℝ (Fin 3))} (hB : ∀ i, tangleBox (T i).width (T i).height = B)
    (hi : InjOn φ B) {W : ι → FramedWeb I S n} (hW : ∀ i, IsPlugged φ (T i) (W i))
    (ha : ∀ i j, FramedWeb.AgreeOutside (φ '' B) (W i) (W j)) :
    IsOrientedBall (thickenedOrientation o) (φ ∘ ψ) ∧
      (∀ i, (W i).HasPicture (φ ∘ ψ) standardBall (P i) ∅ fun _ => ∅) ∧
      ∀ i j, FramedWeb.AgreeOutside ((φ ∘ ψ) '' standardBall) (W i) (W j) := by
  have hsub (i : ι) : ψ '' standardBall ⊆ B := by
    rintro _ ⟨p, hp, rfl⟩
    rw [← hB i]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.mem_box i p hp
    exact ⟨_, ⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩, h5.le, h6.le⟩, boxCoord.apply_symm_apply _⟩
  have hcomp : (φ ∘ ψ) '' standardBall = φ '' (ψ '' standardBall) := image_comp _ _ _
  have hle (i : ι) : (φ ∘ ψ) '' standardBall ⊆ φ '' B := hcomp ▸ image_mono (hsub i)
  have hmem {p : EuclideanSpace ℝ (Fin 3)} (i : ι) (hp : p ∈ B) :
      φ p ∈ (φ ∘ ψ) '' standardBall ↔ p ∈ ψ '' standardBall := by
    rw [hcomp]
    refine ⟨?_, mem_image_of_mem φ⟩
    rintro ⟨q, hq, e⟩
    rwa [← hi (hsub i hq) hp e]
  have hW' (i : ι) : (W i).frames ∩ pairsOver (φ '' B) =
      tangentPairMap φ '' (tanglePicture (T i) ∩ pairsOver B) := hB i ▸ (hW i).1
  have hv (i : ι) : (W i).vertices ∩ φ '' B = ∅ := by
    have := (hW i).2.1
    rwa [hB, empty_inter, image_empty] at this
  have hs (i : ι) (k : Fin n) : (W i).states k ∩ φ '' B = ∅ := by
    have := (hW i).2.2 k
    rwa [hB, empty_inter, image_empty] at this
  refine ⟨⟨hφ.comp h.contDiff.contMDiff, fun p => ?_, ?_⟩, fun i => ⟨?_, ?_, fun k => ?_⟩,
    fun i j => ⟨?_, ?_, fun k => ?_⟩⟩
  · exact (ho (ψ p)).comp (h.preserves p) (hφ.mdifferentiable (by simp) _)
      (h.contDiff.contMDiff.mdifferentiable (by simp) _)
  · exact hi.comp h.injOn (mapsTo_iff_image_subset.2 (hsub (Classical.arbitrary ι)))
  · rw [tangentPairMap_comp (h.contDiff.contMDiff.mdifferentiable (by simp))
      (hφ.mdifferentiable (by simp)), image_comp (tangentPairMap φ), ← h.inside]
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨y, ⟨hy, hyB⟩, rfl⟩ := (hW' i).subset ⟨hx, hle i hx'⟩
      exact ⟨y, ⟨hy, (hmem i hyB).1 hx'⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      exact ⟨((hW' i).superset ⟨y, ⟨hy, hsub i hy'⟩, rfl⟩).1, (hmem i (hsub i hy')).2 hy'⟩
  · rw [empty_inter, image_empty, ← subset_empty_iff, ← hv i]
    exact inter_subset_inter_right _ (hle i)
  · rw [empty_inter, image_empty, ← subset_empty_iff, ← hs i k]
    exact inter_subset_inter_right _ (hle i)
  · have key (i j : ι) {x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hx : x ∈ (W i).frames)
        (hx' : x.1 ∉ (φ ∘ ψ) '' standardBall) : x ∈ (W j).frames := by
      by_cases hxB : x.1 ∈ φ '' B
      · obtain ⟨_, ⟨⟨p, v, f, hp, hf, b, r, hb, rfl⟩, hyB⟩, rfl⟩ := (hW' i).subset ⟨hx, hxB⟩
        have hp' : boxCoord p ∉ ψ '' standardBall := fun h' => hx' ((hmem i hyB).2 h')
        exact ((hW' j).superset ⟨_, ⟨⟨p, v, f, (h.carrier_iff i j (p, v) hp').1 hp,
          (h.framing_iff i j (p, f) hp').1 hf, b, r, hb, rfl⟩, hyB⟩, rfl⟩).1
      · exact ((ha i j).1.subset ⟨hx, hxB⟩).1
    exact Subset.antisymm (fun x hx => ⟨key i j hx.1 hx.2, hx.2⟩)
      fun x hx => ⟨key j i hx.1 hx.2, hx.2⟩
  · have key (i j : ι) {x : S × ℝ} (hx : x ∈ (W i).vertices) : x ∈ (W j).vertices :=
      ((ha i j).2.1.subset ⟨hx, fun h' => (hv i).subset ⟨hx, h'⟩⟩).1
    exact Subset.antisymm (fun x hx => ⟨key i j hx.1, hx.2⟩) fun x hx => ⟨key j i hx.1, hx.2⟩
  · have key (i j : ι) {x : S × ℝ} (hx : x ∈ (W i).states k) : x ∈ (W j).states k :=
      ((ha i j).2.2 k).subset ⟨hx, fun h' => (hs i k).subset ⟨hx, h'⟩⟩ |>.1
    exact Subset.antisymm (fun x hx => ⟨key i j hx.1, hx.2⟩) fun x hx => ⟨key j i hx.1, hx.2⟩

/-- Webs into which framed tangles with given pictures are plugged, and which agree outside the
box, are related by a move in a ball with these pictures. -/
theorem ShowsPictures.isBallMove [Nonempty ι]
    {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {T : ∀ i, FramedTangleB (N i) (M i)}
    {P : ι → Picture} (h : ShowsPictures ψ T P)
    {o : Manifold.Orientation I S} {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hφ : ContMDiff (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) ∞ φ)
    (ho : (Manifold.Orientation.euclidean 3).Preserves (thickenedOrientation o) φ)
    {B : Set (EuclideanSpace ℝ (Fin 3))} (hB : ∀ i, tangleBox (T i).width (T i).height = B)
    (hi : InjOn φ B) {W : ι → FramedWeb I S n} (hW : ∀ i, IsPlugged φ (T i) (W i))
    (ha : ∀ i j, FramedWeb.AgreeOutside (φ '' B) (W i) (W j)) :
    FramedWeb.IsBallMove o W P fun _ => ∅ :=
  ⟨φ ∘ ψ, h.hasPicture_comp hφ ho hB hi hW ha⟩

end FurtherTheorems.SLnInjective
