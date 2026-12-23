/-
Another collar of the boundary of a 3-manifold with a tangle.
-/
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Manifold.CollarUniqueCorners
import Canon.Lemmas.Manifold.Orientation.CollarCompare
import Canon.Lemmas.Manifold.ShrunkCollar
import Canon.Lemmas.WRT.PointStateSpace.Vectors

/-!
# Changing the collar of a 3-manifold with a tangle

The vector of a 3-manifold with boundary a surface and a tangle does not change when the collar of
the boundary is replaced by another one which agrees with it on the boundary, and over the ends of
the tangle near the boundary.

## Main definitions

* `BordismB.withOutCollar`: a bordism with another collar of its outgoing end.

## Main results

* `Manifold.exists_diffeomorph_comp_collar_eq_rel`: relative uniqueness of collars.
* `WRT.BandedPoints.IsTangle.of_collar`: the tangles for the two collars are the same.
* `WRT.HasUniqueValues.mk_eq_mk_withOutCollar`: so are their vectors.
-/

open BordismB Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [CompactSpace N]
  [T2Space N] {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold I ∞ X]
  {c c' : EuclideanHalfSpace 1 × N → X}

/-- **Relative uniqueness of collars.**  If two collars of one end agree on the end, and over the
set `B` near the end, then a diffeomorphism which carries the one to the other near the end fixes
every point which does not lie below the height `δ` off `B`. -/
theorem exists_diffeomorph_comp_collar_eq_rel
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hcinj : Injective c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c') (hc'inj : Injective c')
    (h0 : ∀ x, c (halfLineMk 0, x) = c' (halfLineMk 0, x)) {B : Set N} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hB : ∀ p : EuclideanHalfSpace 1 × N, p.2 ∈ B → halfLineCoord p.1 < ε₀ → c p = c' p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Φ : X ≃ₘ^∞⟮I, I⟯ X,
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < ε → Φ (c p) = c' p) ∧
      (∀ w, (∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < δ → c p = w → p.2 ∈ B) →
        Φ w = w) ∧
      ∀ (oX : Orientation I X) (oP : Orientation ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × N)),
        oP.Preserves oX c → oX.Preserves oX Φ := by
  have hs := isLocalDiffeomorph_shrunkCollar hc hδ
  have hsinj := injective_shrunkCollar hcinj hδ
  have hsc : ∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < δ / 4 → shrunkCollar c δ p = c p :=
    fun p hp => shrunkCollar_of_lt hδ hp
  have h00 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨Γ, ε, R, hε, hnear, hfar, hfix⟩ := exists_collar_transition hc' hc'inj hs hsinj
    (fun x => by rw [hsc _ (by rw [h00]; positivity), h0]) (B := B)
    (lt_min hε₀ (by positivity : 0 < δ / 4)) fun p hp hpε => by
      rw [hsc p (hpε.trans_le (min_le_right _ _)), hB p hp (hpε.trans_le (min_le_left _ _))]
  refine ⟨collarMapDiffeomorph hs hsinj Γ hfar, ⟨min ε (δ / 4), lt_min hε (by positivity),
    fun p hp => ?_⟩, fun w hw => ?_, fun oX oP ho =>
      Orientation.preserves_collarMapDiffeomorph hs hsinj
        (Orientation.Preserves.shrunkCollar hc ho hδ) Γ hfar⟩
  · show collarMap _ Γ (c p) = c' p
    rw [← hsc p (hp.trans_le (min_le_right _ _)), collarMap_apply hsinj,
      hnear p (hp.trans_le (min_le_left _ _))]
  · show collarMap _ Γ w = w
    by_cases hr : w ∈ range (shrunkCollar c δ)
    · obtain ⟨q, rfl⟩ := hr
      rw [collarMap_apply hsinj, hfix q
        (hw (halfLineMap (SmoothReparam.shrink δ) q.1, q.2)
          (halfLineCoord_halfLineMap_shrink_lt hδ q.1) rfl)]
    · exact collarMap_of_notMem_range hr _

section Sign

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
  [IsManifold (𝓡 m) ∞ Y] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]

/-- Collars which agree on the boundary carry the same orientations. -/
theorem Orientation.Preserves.of_collar {c c' : EuclideanHalfSpace 1 × Y → W}
    {oP : Orientation ((𝓡∂ 1).prod (𝓡 m)) (EuclideanHalfSpace 1 × Y)}
    {o : Orientation (𝓡∂ (m + 1)) W} (h : oP.Preserves o c)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c')
    (h0 : ∀ y, c' (halfLineMk 0, y) = c (halfLineMk 0, y))
    (hb : ∀ y, (𝓡∂ (m + 1)).IsBoundaryPoint (c (halfLineMk 0, y))) : oP.Preserves o c' := by
  intro p
  have hU : IsPreconnected ((fun t : EuclideanHalfSpace 1 => (t, p.2)) ''
      {t : EuclideanHalfSpace 1 | -1 < halfLineCoord t}) :=
    (isPreconnected_setOf_lt_halfLineCoord (-1)).image _
      (Continuous.prodMk_left p.2).continuousOn
  have hmem : ∀ t : EuclideanHalfSpace 1, ((t, p.2) : EuclideanHalfSpace 1 × Y) ∈
      (fun t : EuclideanHalfSpace 1 => (t, p.2)) ''
        {t : EuclideanHalfSpace 1 | -1 < halfLineCoord t} := fun t =>
    ⟨t, lt_of_lt_of_le (by norm_num) (halfLineCoord_nonneg t), rfl⟩
  exact ((h _).of_eventuallyEq_bottom (hc' _) (hc _) (Eventually.of_forall h0)
    (by rw [h0]; exact hb _)).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU
      (fun q _ => hc' q) (hmem _) (hmem p.1)

end Sign

end Manifold

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- A bordism from the empty manifold with another collar of its outgoing end, which agrees with
the given one on the end. -/
def withOutCollar [IsEmpty M.carrier] (W : BordismB M N)
    (c : EuclideanHalfSpace 1 × N.carrier → W.carrier)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hi : Injective c)
    (h0 : ∀ y, c (Manifold.halfLineMk 0, y) = W.outCollar (Manifold.halfLineMk 0, y)) :
    BordismB M N :=
  { W with
    outCollar := c
    isLocalDiffeomorph_outCollar := hc
    injective_outCollar := hi
    reverses_outCollar := W.reverses_outCollar.of_collar W.isLocalDiffeomorph_outCollar hc h0
      fun y => W.boundary_eq.superset (Or.inr ⟨(Manifold.halfLineMk 0, y),
        Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)
    disjoint_range := by simp [range_eq_empty]
    boundary_eq := by
      rw [W.boundary_eq]
      congr 1
      refine image_congr fun p hp => ?_
      have hp' : p = (Manifold.halfLineMk 0, p.2) := Prod.ext (Manifold.halfLine_ext (by
        rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
        exact hp)) rfl
      rw [hp', h0] }

end BordismB

namespace WRT

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S}

/-- A tangle for one collar is a tangle for another one which agrees with it on the boundary, and
over the cables near the boundary. -/
theorem BandedPoints.IsTangle.of_collar {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
    {c c' : EuclideanHalfSpace 1 × S.surface.carrier → X} {L : Set X} (hL : P.IsTangle c L)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hc' : Continuous c')
    (hi : Injective c')
    (h0 : ∀ y, c (Manifold.halfLineMk 0, y) = c' (Manifold.halfLineMk 0, y)) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hB : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, q.2 ∈ P.cableSet →
      Manifold.halfLineCoord q.1 < ε₀ → c q = c' q) : P.IsTangle c' L := by
  obtain ⟨h1, ε, hε, h2⟩ := hL
  have h00 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hopen : IsOpen (c '' {q | Manifold.halfLineCoord q.1 < min ε ε₀}) :=
    hc.isOpenMap _ (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const)
  obtain ⟨δ, hδ, hδc⟩ := Manifold.exists_forall_halfLineCoord_lt_mem (hopen.preimage hc') fun y =>
    ⟨(Manifold.halfLineMk 0, y), by
      show Manifold.halfLineCoord (Manifold.halfLineMk 0) < min ε ε₀
      rw [h00]
      exact lt_min hε hε₀, h0 y⟩
  refine ⟨by simpa only [← h0] using h1, min δ (min ε ε₀), lt_min hδ (lt_min hε hε₀),
    fun q hq => ⟨fun hqL => ?_, fun hq2 => ?_⟩⟩
  · obtain ⟨q', hq', he⟩ := hδc q (hq.trans_le (min_le_left _ _))
    have hq'2 : q'.2 ∈ P.cableSet := (h2 q' (lt_of_lt_of_le hq' (min_le_left _ _))).1 (he ▸ hqL)
    rwa [← hi ((hB q' hq'2 (lt_of_lt_of_le hq' (min_le_right _ _))).symm.trans he)]
  · have hq' := hq.trans_le (min_le_right _ _)
    rw [← hB q hq2 (hq'.trans_le (min_le_right _ _))]
    exact (h2 q (hq'.trans_le (min_le_left _ _))).2 hq2

/-- **The vector of a 3-manifold with a tangle does not depend on the collar.** -/
theorem HasUniqueValues.mk_eq_mk_withOutCollar (hu : HasUniqueValues p A)
    {E : {E : ExtendedSurface // IsEmpty E.surface.carrier}} [IsEmpty E.1.surface.carrier]
    {H : ExtendedBordismB E.1 S}
    {c : EuclideanHalfSpace 1 × S.surface.carrier → H.toBordismB.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hi : Injective c)
    (h0 : ∀ y, c (Manifold.halfLineMk 0, y) = H.toBordismB.outCollar (Manifold.halfLineMk 0, y))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hB : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, q.2 ∈ P.cableSet →
      Manifold.halfLineCoord q.1 < ε₀ → H.toBordismB.outCollar q = c q)
    {L : Set H.toBordismB.carrier} (hL : P.IsTangle H.toBordismB.outCollar L)
    (hL' : P.IsTangle c L) :
    PointStateSpace.mk p A (⟨E, H, L, hL⟩ : PointFilling P) = PointStateSpace.mk p A
      (⟨E, ⟨H.toBordismB.withOutCollar c hc hi h0, H.weight⟩, L, hL'⟩ : PointFilling P) := by
  obtain ⟨δ, hδ, hδL⟩ := hL.2
  obtain ⟨Φ, hΦ, hfix, hor⟩ := Manifold.exists_diffeomorph_comp_collar_eq_rel
    H.toBordismB.isLocalDiffeomorph_outCollar H.toBordismB.injective_outCollar hc hi
    (fun y => (h0 y).symm) hε₀ hB hδ
  refine hu.mk_eq_mk_of_diffeomorph (⟨E, H, L, hL⟩ : PointFilling P)
    (X := ⟨H.toBordismB.withOutCollar c hc hi h0, H.weight⟩) Φ
    (hor _ _ (Manifold.Orientation.neg_preserves_iff.2 H.toBordismB.reverses_outCollar)) hΦ rfl
    (EqOn.image_eq_self fun w hw => hfix w fun q hq hqw => (hδL q hq).1 (hqw ▸ hw)).symm

end WRT
