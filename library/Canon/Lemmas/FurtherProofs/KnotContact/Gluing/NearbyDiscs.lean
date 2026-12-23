/-
Discs near a marked disc are pairs of a small section and of a small motion.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SameTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CylinderMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MotionFamilies
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MotionParts
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Pairs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.SmallMotionsOfDiscs

/-!
# Discs near a marked disc

A disc that is near a marked disc on compact sets of the open half plane, with the same ends, is
near it at all points after a small motion.  So it is given by a small section and by this motion.

## Main results

* `KnotContact.Gluing.MarkedDisc.eventually_exists_isNearby`: discs that converge to a marked disc.
* `KnotContact.Gluing.MarkedDisc.eventually_isNearby`: the discs near a marked disc, as maps.
-/

open Set Filter Topology UpperHalfPlane

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsEndDisc TendstoTarget cylinderMaps)
open ScaledHalfPlane (IsMarking)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {ι : Type*} {R : ℝ} {V : Cylinders ι}
  {k n : ℕ} {D : MarkedDisc k n}

/-- The real marks of a disc are its punctures. -/
theorem MarkedDisc.ofReal_mem_marks {a : ℝ} : (a : ℂ) ∈ D.marks ↔ ∃ i, D.point i = a := by
  have h : (a : ℂ) ≠ -Complex.I := fun h => by simpa using congrArg Complex.im h
  simp [marks, h]

/-- The marks of a disc are marks of the half plane. -/
theorem MarkedDisc.isMarking : IsMarking D.marks :=
  ⟨Finset.insert_nonempty _ _, fun a ha => by
    obtain rfl | ha := Finset.mem_insert.1 ha
    · simp
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      simp⟩

/-- The motions of a disc whose punctures are apart. -/
theorem MarkedDisc.IsSpread.isMotion (hD : D.IsSpread) :
    D.closedPiece.motion.IsMotion (Finset.univ.image D.point) :=
  isMotion_discMotion hD.radius_pos hD.apart (inv_pos.2 hD.radius_pos) hD.abs_lt

/-- **Discs near a disc are pairs.** -/
theorem MarkedDisc.eventually_exists_isNearby (h : IsSetting 𝒯 L R V) (hN : IsRetraction L N)
    {δ δ₀ : ℝ} (hδ₀ : δ < δ₀) (hV : HasRate 𝒯 L R V δ₀) (hT : D.target ∈ 𝒯)
    (hD : D.IsSpread) (hmono : StrictMono D.point) {c : ι} {e : Fin k → ι}
    (hdisc : IsEndDisc D.target L R V D.point c e D.map) {T : ℕ → Target} (hTn : ∀ m, T m ∈ 𝒯)
    (hlim : TendstoTarget T D.target) {a : ℕ → Fin k → ℝ} (ha : ∀ m, StrictMono (a m))
    {w : ℕ → ℂ → Phase} (hw : ∀ m, IsEndDisc (T m) L R V (a m) c e (w m))
    (hconv : TendstoLocallyUniformlyOn w D.map atTop {z | 0 < z.im}) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ m in atTop, ∃ v q,
      IsNearby N (T m).acs D.marks (endWeight D.marks δ δ) D.map D.closedPiece.motion ρ v q ∧
        (∀ i, D.closedPiece.motion.map q (D.point i) = a m i) ∧
          ∀ z ∈ upperHalf \ D.marks,
            nearby N (T m).acs (D.map z) (v z) = w m (D.closedPiece.motion.map q z) := by
  obtain ⟨C, hC⟩ := hdisc.exists_isBoundedMap h hT
  obtain ⟨η, hη, key⟩ := exists_isNearby h.isFamily h.isLagrangianCone hN C hρ
  obtain ⟨B, hB0, hB⟩ := hD.isMotion.exists_norm_part_le
  filter_upwards [exists_motion h hV hT hD hmono hdisc hTn hlim ha hw
    hconv (η := min η (η / (B + 1))) (by positivity)] with m hm
  obtain ⟨q, hq, hqa, hnear, hends, htop⟩ := hm
  have h1 (z : ℂ) : ‖D.closedPiece.motion.part z q‖ ≤ η := by
    refine ((D.closedPiece.motion.part z).le_of_opNorm_le (hB z) q).trans ?_
    calc B * ‖q‖ ≤ B * (η / (B + 1)) := by gcongr; exact hq.trans (min_le_right _ _)
      _ ≤ η := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
  have h2 : IsOpen {z | ∀ a : ℝ, (a : ℂ) ∈ D.marks → z ≠ D.closedPiece.motion.map q a} := by
    rw [setOf_forall_ne_eq]
    exact (Finset.finite_toSet _).isClosed.isOpen_compl
  obtain ⟨v, hv, hv'⟩ := key (T m) (hTn m) D.marks (Finset.univ.image D.point) δ D.map (w m)
    D.closedPiece.motion q isMarking hC hD.isMotion h1
    ((hw m).isBoundedCurve.toIsCurve.mono h2 fun z hz i hi => hz _ (ofReal_mem_marks.2 ⟨i, rfl⟩)
      (hi.trans (hqa i).symm)) (fun z hz => (hnear z hz).trans (min_le_left _ _))
    (fun a ha => by
      obtain ⟨i, rfl⟩ := ofReal_mem_marks.1 ha
      exact ⟨δ₀, hδ₀, hends i⟩) ⟨δ₀, hδ₀, htop⟩
  exact ⟨v, q, hv, hqa, hv'⟩

/-- Pairs of smaller size are pairs. -/
theorem IsNearby.mono {U : Type*} {J : Phase → Phase →L[ℝ] Phase} {X : Finset ℂ} {w : ℂ → ℝ}
    {u : ℂ → Phase} {m : Motion U} {ρ ρ' : ℝ} {v : ℂ → Vec} {q : U → ℝ}
    (h : IsNearby N J X w u m ρ v q) (hρ : ρ ≤ ρ') : IsNearby N J X w u m ρ' v q :=
  { h with
    norm_le := fun z hz => (h.norm_le z hz).trans hρ
    norm_part_le := fun z => (h.norm_part_le z).trans hρ }

/-- Small motions preserve the open half plane. -/
theorem Motion.IsMotion.im_map_pos {U : Type*} {m : Motion U} {X : Finset ℝ} (h : m.IsMotion X)
    {q : U → ℝ} (hq : m.IsSmall q) {z : ℂ} (hz : 0 < z.im) : 0 < (m.map q z).im := by
  obtain ⟨ψ, hψ⟩ := h.exists_inverse
  obtain ⟨-, -, h1, -, h2⟩ := hψ q hq
  refine ((h.bijOn q hq).mapsTo hz.le).lt_of_ne' fun h0 => hz.ne' ?_
  have h3 : (((m.map q z).re : ℝ) : ℂ) = m.map q z := Complex.ext rfl h0.symm
  rw [← h1 z hz.le, ← h3, h2]

/-- **The discs near a disc with the same ends are pairs.** -/
theorem MarkedDisc.eventually_isNearby (h : IsSetting 𝒯 L R V) (hN : IsRetraction L N) {δ δ₀ : ℝ}
    (hδ₀ : δ < δ₀) (hV : HasRate 𝒯 L R V δ₀) (hT : D.target ∈ 𝒯) (hD : D.IsSpread)
    (hmono : StrictMono D.point) {c : ι} {e : Fin k → ι}
    (hdisc : IsEndDisc D.target L R V D.point c e D.map) {u : HalfMap} (hu : ∀ z : ℍ, u z = D.map z)
    {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ v in 𝓝[cylinderMaps D.target L R V c e] u, ∃ w q,
      IsNearby N D.target.acs D.marks (endWeight D.marks δ δ) D.map D.closedPiece.motion ρ w q ∧
        ∀ z : ℂ, 0 < z.im → nearby N D.target.acs (D.map z) (w z) =
          v.toComplex (D.closedPiece.motion.map q z) := by
  by_contra hcon
  obtain ⟨v, hv, hv'⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hcon).and_eventually self_mem_nhdsWithin)
  choose a w ha hw hvw using fun m => (hv' m).2
  have hpos (z : ℂ) (hz : 0 < z.im) : ((ofComplex z : ℍ) : ℂ) = z := by
    rw [ofComplex_apply_of_im_pos hz]
  have h1 : TendstoLocallyUniformlyOn w D.map atTop {z | 0 < z.im} := by
    have h2 := (tendstoLocallyUniformlyOn_univ.2
      (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 (tendsto_nhdsWithin_iff.1 hv).1)).comp
        (t := {z : ℂ | 0 < z.im}) ofComplex (mapsTo_univ _ _)
          (ofComplex.continuousOn.mono fun z hz => ⟨⟨z, hz⟩, mem_univ _, rfl⟩)
    refine (h2.congr fun m z hz => ?_).congr_right fun z hz => ?_
    · rw [Function.comp_apply, hvw, hpos z hz]
    · rw [Function.comp_apply, hu, hpos z hz]
  obtain ⟨m, y, q, hy, -, hyw⟩ := (eventually_exists_isNearby h hN hδ₀ hV hT hD hmono hdisc
    (fun _ => hT) (Compactness.Target.tendstoTarget_of_isSame fun _ => .refl _) ha hw h1
      (ρ := min ρ (1 / 4)) (by positivity)).exists
  refine (hv' m).1 ⟨y, q, hy.mono (min_le_left _ _), fun z hz => ?_⟩
  rw [hyw z ⟨hz.le, fun hzD => (isMarking.2 z hzD).not_gt hz⟩, HalfMap.toComplex, hvw, hpos]
  exact hD.isMotion.im_map_pos (fun z => (hy.norm_part_le z).trans (min_le_right _ _)) hz

end KnotContact.Gluing
