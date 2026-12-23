/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.EdgePoints
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceThick
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceValue
import Canon.Lemmas.FurtherTheorems.SLnInjective.PictureLift

/-!
# The lifts of webs with given tangles over the faces

A web in standard position with given tangles over the faces lifts to every face as the web of the
triangle in standard position with the tangle over this face.

## Main results

* `FurtherTheorems.SLnInjective.IsFilled.lift`: the lift to a face.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein Surface SLnTriangle

universe u

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ} {F E : Type*} {S D : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D}
  {τ : IdealTriangulation D Unit (Fin 3)} {lam : IdealTriangulation S F E} {χ : F → D → S}
  {κ : F → EuclideanSpace ℝ (Fin 2) → S} {κ' : F → EuclideanSpace ℝ (Fin 2) → D}

namespace IsFaceCharts

/-- The points of a port are on the side. -/
theorem apply_mem_edgeSet (hk : IsFaceCharts o lam κ) (f : F) (k : Fin 3) {s : ℝ}
    (hs : s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    κ f !₂[0, portPlace k + s] ∈ lam.edgeSet (lam.side f k) := by
  obtain ⟨τ, -, hτ⟩ := hk.exists_side f k
  exact IdealTriangulation.mem_edgeSet_iff_isSidePoint.2 ⟨f, k, _, rfl, hτ s hs⟩

/-- A point on the line, read from a port. -/
theorem eq_of_apply_zero {k : Fin 3} {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 = 0) :
    p = !₂[0, portPlace k + (p 1 - portPlace k)] := by
  ext i
  fin_cases i
  · exact hp
  · simp

/-- The points of a port are on the side. -/
theorem apply_mem_edgeSet_of_eq_zero (hk : IsFaceCharts o lam κ) (f : F) {k : Fin 3}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 = 0) (hp' : |p 1 - portPlace k| < 1 / 2) :
    κ f p ∈ lam.edgeSet (lam.side f k) := by
  rw [eq_of_apply_zero hp]
  exact hk.apply_mem_edgeSet f k (abs_lt.1 hp')

/-- The open faces do not meet the edges. -/
theorem apply_notMem_edgeSet (hk : IsFaceCharts o lam κ) (f : F) (e : E)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 0) : κ f p ∉ lam.edgeSet e := by
  intro he
  obtain ⟨x, hx, hxp⟩ := (hk.image_eq f).subset (mem_image_of_mem _ hp)
  obtain ⟨k, hk'⟩ := lam.exists_faceMap_mem_edgeSet_iff.1 ⟨e, hxp ▸ he⟩
  exact (hx _).ne' hk'

/-- The charts are injective at the ports. -/
theorem injOn_port (hk : IsFaceCharts o lam κ) (f : F) (k : Fin 3) :
    InjOn (κ f) {p | 0 ≤ p 0 ∧ |p 1 - portPlace k| < 1 / 2} := by
  have key : ∀ p q : EuclideanSpace ℝ (Fin 2), 0 < p 0 → q 0 = 0 → |q 1 - portPlace k| < 1 / 2 →
      κ f p ≠ κ f q := fun p q hp hq hq' h =>
    hk.apply_notMem_edgeSet f (lam.side f k) hp (h ▸ hk.apply_mem_edgeSet_of_eq_zero f hq hq')
  intro p hp q hq h
  rcases hp.1.eq_or_lt with hp0 | hp0 <;> rcases hq.1.eq_or_lt with hq0 | hq0
  · obtain ⟨τ, hτ, hτ'⟩ := hk.exists_side f k
    have h1 := hτ' _ (abs_lt.1 hp.2)
    have h2 := hτ' _ (abs_lt.1 hq.2)
    rw [← eq_of_apply_zero hp0.symm] at h1
    rw [← eq_of_apply_zero hq0.symm] at h2
    have h3 := hτ.injOn (abs_lt.1 hp.2) (abs_lt.1 hq.2) (h1.param_eq (h ▸ h2))
    rw [eq_of_apply_zero (k := k) hp0.symm, eq_of_apply_zero (k := k) hq0.symm, h3]
  · exact (key q p hq0 hp0.symm hp.2 h.symm).elim
  · exact (key p q hp0 hq0.symm hq.2 h).elim
  · exact hk.injOn f hp0 hq0 h

/-- The charts are injective across the ports of interior edges. -/
theorem injOn_window (hk : IsFaceCharts o lam κ) {f : F} {k : Fin 3}
    (hb : ¬ lam.IsBoundaryEdge (lam.side f k)) :
    InjOn (κ f) {p | |p 0| < 1 / 2 ∧ |p 1 - portPlace k| < 1 / 2} := by
  obtain ⟨⟨g, l⟩, hgl, hne⟩ : ∃ p : F × Fin 3, lam.side p.1 p.2 = lam.side f k ∧ p ≠ (f, k) := by
    by_contra! h
    exact hb ⟨(f, k), rfl, h⟩
  have hflip : ∀ p : EuclideanSpace ℝ (Fin 2), |p 0| < 1 / 2 ∧ |p 1 - portPlace k| < 1 / 2 →
      κ f p = κ g !₂[-p 0, portPlace l - (p 1 - portPlace k)] := fun p hp => by
    rw [← hk.glued f k g l hne.symm hgl.symm _ (abs_lt.1 hp.1) _ (abs_lt.1 hp.2)]
    congr 1
    ext i
    fin_cases i <;> simp
  have key : ∀ p q : EuclideanSpace ℝ (Fin 2), |p 1 - portPlace k| < 1 / 2 →
      |q 0| < 1 / 2 ∧ |q 1 - portPlace k| < 1 / 2 → 0 ≤ p 0 → q 0 < 0 → κ f p ≠ κ f q :=
      fun p q hp hq hp0 hq0 h => by
    rw [hflip q hq] at h
    have hq' : 0 < (!₂[-q 0, portPlace l - (q 1 - portPlace k)] : EuclideanSpace ℝ (Fin 2)) 0 :=
      neg_pos.2 hq0
    have hp0 := hp0.lt_of_ne' fun h0 => hk.apply_notMem_edgeSet g (lam.side f k) hq'
      (h ▸ hk.apply_mem_edgeSet_of_eq_zero f h0 hp)
    obtain rfl := hk.eq_of_apply_eq hp0 hq' h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (hk.injOn f hp0 hq' h)
    have h2 : |portPlace k - portPlace l| < 1 := by
      have h3 := abs_lt.1 hp
      have h4 := abs_lt.1 hq.2
      have h5 : p 1 = portPlace l - (q 1 - portPlace k) := by simpa using h1
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    refine hne (Prod.ext rfl ?_)
    fin_cases k <;> fin_cases l <;> first | rfl | (norm_num [portPlace, abs_lt] at h2)
  intro p hp q hq h
  rcases le_or_gt 0 (p 0) with hp0 | hp0 <;> rcases le_or_gt 0 (q 0) with hq0 | hq0
  · exact hk.injOn_port f k ⟨hp0, hp.2⟩ ⟨hq0, hq.2⟩ h
  · exact (key p q hp.2 hq hp0 hq0 h).elim
  · exact (key q p hq.2 hp hq0 hp0 h.symm).elim
  · rw [hflip p hp, hflip q hq] at h
    have h1 := hk.injOn_port g l ⟨by simpa using hp0.le, by simpa [abs_sub_comm] using hp.2⟩
      ⟨by simpa using hq0.le, by simpa [abs_sub_comm] using hq.2⟩ h
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
    ext i
    fin_cases i
    · simpa using e0
    · simpa using e1

end IsFaceCharts

/-- **The picture at a port**, on the side of the face. -/
theorem IsPlaced.inter_pairsOver (hk : IsFaceCharts o lam κ) {ε : F → Fin 3 → ℝ}
    {w : F → Fin 3 → List Bool} {v : F → List Bool} {W : FramedWeb (𝓡∂ 2) S n}
    (hW : IsPlaced lam κ ε w v W) (f : F) (k : Fin 3) :
    W.frames ∩ pairsOver (halfThickChart (κ f) (ε f) '' {p | p.1.1 ∈ portWindow k (3 / 16)}) =
      tangentPairMap (halfThickChart (κ f) (ε f)) ''
        (halfPortPicture k (w f k) ∩ pairsOver {p | p.1.1 ∈ portWindow k (3 / 16)}) := by
  by_cases hb : lam.IsBoundaryEdge (lam.side f k)
  · exact hW.boundary.picture f k hb
  have hsub : ∀ {p : EuclideanSpace ℝ (Fin 2)}, p ∈ portWindow k (3 / 16) →
      |p 0| < 1 / 2 ∧ |p 1 - portPlace k| < 1 / 2 := fun hp =>
    ⟨hp.1.trans (by norm_num), hp.2.trans (by norm_num)⟩
  have hp : ∀ p : EuclideanHalfSpace 2 × ℝ, !₂[toSpace p 0, toSpace p 1] = p.1.1 := fun p => by
    ext i
    fin_cases i <;> rfl
  have h1 : halfThickChart (κ f) (ε f) = thickChart (κ f) (ε f) ∘ toSpace := funext fun p =>
    Prod.ext (congrArg (κ f) (hp p).symm) rfl
  rw [h1]
  refine inter_pairsOver_comp (fun p h => ?_) (fun p h => ?_)
    (fun p _ => (hasMFDerivAt_toSpace p).mdifferentiableAt)
    ((injOn_thickChart (hk.injOn_window hb) (ε f)).mono fun p h => hsub h)
    (image_halfPortPicture k (w f k) _) (hW.interior.picture f k hb).1
  · show !₂[toSpace p 0, toSpace p 1] ∈ portWindow k (3 / 16)
    rwa [hp]
  · refine (contMDiffAt_thickChart ?_).mdifferentiableAt (by simp)
    rw [hp]
    rcases (p.1.2 : 0 ≤ p.1.1 0).eq_or_lt with h0 | h0
    · rw [IsFaceCharts.eq_of_apply_zero (k := k) h0.symm]
      exact (hk.interior_port f k hb _ (abs_lt.1 (hsub h).2)).1
    · exact hk.contMDiffAt f _ h0

/-- The points of a web in standard position on a side of a face are at the port. -/
theorem IsPlaced.exists_eq_port (hk : IsFaceCharts o lam κ) {ε : F → Fin 3 → ℝ}
    {w : F → Fin 3 → List Bool} {v : F → List Bool} {W : FramedWeb (𝓡∂ 2) S n}
    (hW : IsPlaced lam κ ε w v W) {f : F} {k : Fin 3} {p : S × ℝ} (hp : p ∈ W.carrier)
    (hpk : p.1 ∈ lam.edgeSet (lam.side f k)) :
    ∃ s ∈ Ioo (-(3 / 8) : ℝ) (3 / 8), p.1 = κ f !₂[0, portPlace k + s] := by
  have hle : ∀ {s : ℝ}, s ∈ Ioo (-(3 / 8) : ℝ) (3 / 8) → s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
    fun hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hside : ∀ {g l s}, s ∈ Ioo (-(3 / 8) : ℝ) (3 / 8) → p.1 = κ g !₂[0, portPlace l + s] →
      lam.side g l = lam.side f k := fun {g l s} hs he => by_contra fun hne =>
    Set.disjoint_left.1 (lam.edgeSet_disjoint hne) (he ▸ hk.apply_mem_edgeSet g l (hle hs)) hpk
  by_cases hb : lam.IsBoundaryEdge (lam.side f k)
  · obtain ⟨g, l, -, s, hs, he⟩ := hW.boundary.ends p hp (by
      rw [lam.boundary_eq_iUnion_edgeSet]
      exact mem_iUnion₂.2 ⟨_, hb, hpk⟩)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hb.unique (y₁ := (g, l)) (y₂ := (f, k)) (hside hs he) rfl)
    exact ⟨s, hs, he⟩
  · obtain ⟨g, l, -, s, hs, he⟩ := hW.interior.crossings p hp (mem_iUnion.2 ⟨⟨_, hb⟩, hpk⟩)
    by_cases hne : (g, l) = (f, k)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
      exact ⟨s, hs, he⟩
    · refine ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, he.trans ?_⟩
      have h1 := hk.glued g l f k hne (hside hs he) 0 (by norm_num) s (hle hs)
      rwa [neg_zero, sub_eq_add_neg] at h1

section FaceMaps

/-- The thickened maps of the faces are differentiable. -/
theorem mdifferentiableAt_thickFace (hτ : τ.IsSmooth (𝓡∂ 2) o') (hlam : lam.IsSmooth (𝓡∂ 2) o)
    (hχ : lam.IsFaceMapFamily τ χ) (f : F) (m : D × ℝ) :
    MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map (χ f) (id : ℝ → ℝ)) m :=
  MDifferentiableAt.prodMap' ((hχ.contMDiff hτ hlam f).mdifferentiableAt (by simp))
    mdifferentiableAt_id

/-- The thickened maps of the faces are immersions. -/
theorem injective_mfderiv_thickFace (hτ : τ.IsSmooth (𝓡∂ 2) o') (hlam : lam.IsSmooth (𝓡∂ 2) o)
    (hχ : lam.IsFaceMapFamily τ χ) (f : F) (m : D × ℝ) :
    Injective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map (χ f) (id : ℝ → ℝ)) m) := fun u v h => by
  rw [mfderiv_prodMap ((hχ.contMDiff hτ hlam f).mdifferentiableAt (by simp)) mdifferentiableAt_id,
    mfderiv_id] at h
  exact Prod.ext (injective_mfderiv_of_preservesAt (hχ.preserves hτ hlam f m.1)
    (congrArg Prod.fst h :)) (congrArg Prod.snd h :)

/-- A picture of a web over an open face is one of the lift to this face. -/
theorem hasPicture_of_mem_faceLifts (hτ : τ.IsSmooth (𝓡∂ 2) o') (hlam : lam.IsSmooth (𝓡∂ 2) o)
    (hχ : lam.IsFaceMapFamily τ χ) {W : FramedWeb (𝓡∂ 2) S n} {L : F → FramedWeb (𝓡∂ 2) D n}
    (hL : L ∈ W.faceLifts χ) {f : F} {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    {φ' : EuclideanSpace ℝ (Fin 3) → D × ℝ} {B V : Set (EuclideanSpace ℝ (Fin 3))}
    {A : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    (hφ' : ∀ b ∈ B, MDifferentiableAt (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ' b)
    (hcomp : ∀ b ∈ B, φ =ᶠ[𝓝 b] Prod.map (χ f) id ∘ φ') (hinj : InjOn φ B)
    (hbd : ∀ b ∈ B, (φ' b).1 ∉ (𝓡∂ 2).boundary D)
    (hW : W.HasPicture φ B A V fun _ => ∅) : (L f).HasPicture φ' B A V fun _ => ∅ := by
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [(hL.1 f).1]
    exact preimage_inter_pairsOver (mdifferentiableAt_thickFace hτ hlam hχ f)
      (injective_mfderiv_thickFace hτ hlam hχ f) hφ' hcomp hinj hW.1
  · have hb : ∀ b ∈ B, φ b = Prod.map (χ f) id (φ' b) := fun b h => (hcomp b h).eq_of_nhds
    rw [(hL.1 f).2.1]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨h, b, hbB, rfl⟩
      obtain ⟨c, hc, h'⟩ := hW.2.1.subset ⟨h, b, hbB, hb b hbB⟩
      obtain rfl := hinj hc.2 hbB (h'.trans (hb b hbB).symm)
      exact ⟨c, hc, rfl⟩
    · rintro _ ⟨b, h, rfl⟩
      refine ⟨?_, b, h.2, rfl⟩
      rw [mem_preimage, ← hb b h.2]
      exact (hW.2.1.superset ⟨b, h, rfl⟩).1
  · rw [empty_inter, image_empty, eq_empty_iff_forall_notMem]
    rintro _ ⟨h, b, hbB, rfl⟩
    exact hbd b hbB ((L f).states_subset h).2

end FaceMaps

/-- The coordinates at a port of a boundary edge are differentiable. -/
theorem IsFaceCharts.mdifferentiableAt_halfThickChart (hk : IsFaceCharts o lam κ) {f : F}
    {k : Fin 3} (hb : lam.IsBoundaryEdge (lam.side f k)) (ε : Fin 3 → ℝ)
    {p : EuclideanHalfSpace 2 × ℝ} (hp : |p.1.1 1 - portPlace k| < 1 / 2) :
    MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (halfThickChart (κ f) ε) p := by
  have hc : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ fun x : EuclideanHalfSpace 2 => x.1 :=
    ModelWithCorners.contMDiff (𝓡∂ 2)
  have h1 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun x : EuclideanHalfSpace 2 => κ f x.1) p.1 := by
    rcases (p.1.2 : 0 ≤ p.1.1 0).eq_or_lt with h0 | h0
    · exact (hk.boundary_port f k hb p.1 h0.symm (abs_lt.1 hp)).1
    · exact (hk.contMDiffAt f _ h0).comp p.1 hc.contMDiffAt
  have h2 : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : EuclideanHalfSpace 2 × ℝ => p.2 + heightTilt ε (p.1.1 1) :=
    contMDiff_snd.add ((contDiff_heightTilt ε).contMDiff.comp
      (((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contMDiff.comp
        hc).comp contMDiff_fst))
  exact ((h1.comp p contMDiffAt_fst).prodMk h2.contMDiffAt).mdifferentiableAt (by simp)

/-- **The lift to a face** of a web with given tangles over the faces is the web of the triangle
with the tangle over this face. -/
theorem IsFilled.lift (hτ : τ.IsSmooth (𝓡∂ 2) o') (hlam : lam.IsSmooth (𝓡∂ 2) o)
    (hχ : lam.IsFaceMapFamily τ χ) (hκ : IsFaceCharts o lam κ)
    (hκ' : ∀ f, IsFaceCharts o' τ fun _ => κ' f)
    (h : ∀ f p, (0 < p 0 ∨ p 0 = 0 ∧ ∃ k, |p 1 - portPlace k| < 1 / 2) → χ f (κ' f p) = κ f p)
    {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {x : ∀ f, FaceTangle n (portWord (w f))}
    {W : FramedWeb (𝓡∂ 2) S n} (hW : IsFilled lam κ ε w x W) {L : F → FramedWeb (𝓡∂ 2) D n}
    (hL : L ∈ W.faceLifts χ) (hh : ∀ f, HasHighestStates (L f)) (f : F) :
    IsFilled τ (fun _ => κ' f) (fun _ => ε f) (fun _ => w f) (fun _ => x f) (L f) := by
  have hb : ∀ e, τ.IsBoundaryEdge e := IdealTriangulation.isBoundaryEdge_unit τ
  have hD : ∀ p, 0 < p 0 → κ' f p ∉ (𝓡∂ 2).boundary D := fun p hp hd => by
    obtain ⟨k, hk, -⟩ := existsUnique_mem_edgeSet (τ := τ) hd
    exact (hκ' f).apply_notMem_edgeSet () _ hp hk
  have hΦ : ∀ p, 0 < p 0 → Prod.map (χ f) id (thickChart (κ' f) (ε f) p) =
      thickChart (κ f) (ε f) p := fun p hp => Prod.ext (h f _ (Or.inl hp)) rfl
  have hΦ' : ∀ p, 0 < p 0 →
      thickChart (κ f) (ε f) =ᶠ[𝓝 p] Prod.map (χ f) id ∘ thickChart (κ' f) (ε f) := fun p hp => by
    filter_upwards [(isOpen_lt continuous_const (by fun_prop :
      Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0)).mem_nhds hp] with q hq
    exact (hΦ q hq).symm
  have hdiff : ∀ p, 0 < p 0 → MDifferentiableAt (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (thickChart (κ' f) (ε f)) p := fun p hp =>
    (contMDiffAt_thickChart ((hκ' f).contMDiffAt () _ hp)).mdifferentiableAt (by simp)
  refine ⟨⟨⟨fun _ k _ => ?_, fun p hp hpD => ?_⟩, ⟨fun _ _ he => (he (hb _)).elim,
    fun p _ hp => ?_⟩, fun _ => ?_, fun _ p hp => ?_, fun _ p hp hpL => ?_⟩, hh f, fun _ => ?_⟩
  · have hsub : ∀ {p : EuclideanSpace ℝ (Fin 2)}, p ∈ portWindow k (3 / 16) →
        |p 1 - portPlace k| < 1 / 2 := fun hp => hp.2.trans (by norm_num)
    rw [(hL.1 f).1]
    refine preimage_inter_pairsOver (mdifferentiableAt_thickFace hτ hlam hχ f)
      (injective_mfderiv_thickFace hτ hlam hχ f)
      (fun p hp => (hκ' f).mdifferentiableAt_halfThickChart (f := ()) (hb _) (ε f) (hsub hp))
      (fun p hp => ?_) (fun p hp q hq hpq => ?_) (hW.placed.inter_pairsOver hκ f k)
    · filter_upwards [(isOpen_lt (by fun_prop : Continuous fun p : EuclideanHalfSpace 2 × ℝ =>
        |p.1.1 1 - portPlace k|) continuous_const).mem_nhds (hsub hp)] with q hq
      refine Prod.ext (h f q.1.1 ?_).symm rfl
      exact (q.1.2 : 0 ≤ q.1.1 0).lt_or_eq.imp id fun h0 => ⟨h0.symm, k, hq⟩
    · have h1 : p.1 = q.1 := Subtype.ext (hκ.injOn_port f k ⟨p.1.2, hsub hp⟩ ⟨q.1.2, hsub hq⟩
        (congrArg Prod.fst hpq))
      have h2 : p.2 + heightTilt (ε f) (p.1.1 1) = q.2 + heightTilt (ε f) (q.1.1 1) :=
        congrArg Prod.snd hpq
      rw [h1] at h2
      exact Prod.ext h1 (add_right_cancel h2)
  · obtain ⟨k, hk, -⟩ := existsUnique_mem_edgeSet (τ := τ) hpD
    have hkS : χ f p.1 ∈ lam.edgeSet (lam.side f k) :=
      hχ.image_edgeSet f k ▸ mem_image_of_mem _ hk
    have hpW := (mem_carrier_iff_of_mem_faceLifts hτ hlam hχ hL).1 hp
    obtain ⟨s, hs, he⟩ := hW.placed.exists_eq_port hκ hpW hkS
    have hs' : s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨(), k, hb _, s, hs, injOn_edgeSet hχ f k hk ((hκ' f).apply_mem_edgeSet () k hs') ?_⟩
    exact he.trans (h f _ (Or.inr ⟨rfl, k, by simpa using abs_lt.2 hs'⟩)).symm
  · obtain ⟨⟨e, he⟩, -⟩ := mem_iUnion.1 hp
    exact (he (hb e)).elim
  · exact hasPicture_of_mem_faceLifts hτ hlam hχ hL (fun p hp => hdiff p hp.1)
      (fun p hp => hΦ' p hp.1) ((hκ.injOn_thickChart f (ε f)).mono fun p hp => hp.1)
      (fun p hp => hD _ hp.1) (hW.placed.bottom f)
  · rw [(hL.1 f).2.1, mem_preimage, hΦ p (by linarith)]
    exact hW.placed.vertices f p hp
  · refine hW.placed.region f p hp ?_
    rw [← hΦ p hp]
    exact (mem_carrier_iff_of_mem_faceLifts hτ hlam hχ hL).1 hpL
  · obtain ⟨a, c, T, hT, hT', hT'', hT'''⟩ := hW.tangle f
    have hbox : ∀ q, Prod.map (χ f) id (boxChart (κ' f) (ε f) q) = boxChart (κ f) (ε f) q :=
      fun q => hΦ _ (boxDistance_pos (q 0))
    refine ⟨a, c, T, hT, hT', hasPicture_of_mem_faceLifts hτ hlam hχ hL
      (fun p _ => ((hκ' f).isOrientedBall_boxChart () (ε f)).1.mdifferentiableAt (by simp))
      (fun p _ => .of_forall fun q => (hbox q).symm) (hκ.injective_boxChart f (ε f)).injOn
      (fun p _ => hD _ (boxDistance_pos (p 0))) hT'', fun q hq hqL => hT''' q hq ?_⟩
    rw [← hbox q]
    exact (mem_carrier_iff_of_mem_faceLifts hτ hlam hχ hL).1 hqL

end FurtherTheorems.SLnInjective
