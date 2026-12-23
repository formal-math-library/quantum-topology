/-
Closures of the link carried through a surgery along a crossing circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.BandClosure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.ChangeTube
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.MappedTube
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Squeeze
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.SumGluing
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.TurnsLink
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BoxSphere

/-!
# Closures and the smoothing of a crossing

Surgery along the parallel of the circle around a crossing carries the link of the crossing into a
manifold, which shows itself as the sum of the 3-sphere with itself at two balls about points of
the smoothing.  So the circle closures of the image of the link close up the smoothing.

## Main results

* `FurtherProofs.InstantonKnot.exists_smoothingClosure`: closures of the image of the link.
-/

open Set Filter Function Knot Kirby.CrossingCircle SeibergWitten.TorsionSide
open SeibergWitten.TorsionSide.BallCut
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

/-- A circle closure of a link closes up every equivalent link. -/
theorem Marked.Closes.of_equivalent {A : Marked} {n : ℕ} {L L' : Link (𝓡 3) S3 n}
    (h : A.Closes L) (hL : L.Equivalent L') : A.Closes L' := by
  obtain ⟨T', hT', -⟩ := Tube.exists_preservesOrientation_sphereLinkingNumber_eq L' fun _ => 0
  obtain ⟨incl, act, h'⟩ := h.exists_isCircleClosure hL T' hT'
  exact ⟨T', incl, act, hT', h'⟩

/-- **Closures of the image of a link under the surgery along a crossing circle** close up the
smoothing. -/
theorem exists_smoothingClosure {m m₀ : ℕ} {L : Link (𝓡 3) R3 m} {a b : Fin m} {Φ : ℝ × ℂ → R3}
    (hbox : IsBox L a b Φ) {L₀ : Link (𝓡 3) R3 m₀} (h₀ : IsSmoothing L Φ L₀)
    {LS : Link (𝓡 3) S3 (m + 1)} (TS : Tube LS) (hTS : TS.PreservesOrientation o3)
    {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {G : S3 → Y}
    {K : Link (𝓡 3) Y 1} (τ : Tube K) (s₁ s₂ : ℤˣ)
    (hLS : ∀ j t, LS j.castSucc t = L.toSphere j t)
    (hc : ∀ t : ℝ, LS (Fin.last m) t = stereoInv (Φ (0, 3 * Complex.exp (t * Complex.I))))
    (hinj : InjOn G (range (LS (Fin.last m)))ᶜ)
    (hloc : ∀ x ∉ range (LS (Fin.last m)), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x)
    (hor : ∀ x ∉ range (LS (Fin.last m)), o3.PreservesAt oY G x)
    (hGC : G '' (range (LS (Fin.last m)))ᶜ = (K.complement : Set Y))
    (hformula : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → G (stereoInv (Φ (tubeCoord (t, w)))) =
      τ 0 (((s₁ : ℤ) : ℝ) * Complex.arg w,
        ‖w‖ • Complex.exp ((((s₂ : ℤ) : ℝ) * t : ℝ) * Complex.I))) :
    ∃ (T₀ : Tube L.toSphere) (Ln : Link (𝓡 3) Y m) (T₁ : Tube Ln),
      T₀.PreservesOrientation o3 ∧ (∀ j, range (T₀ j) ⊆ range (TS j.castSucc)) ∧
      (∀ j p, T₁ j p = G (T₀ j p)) ∧
      ∀ (C : Marked) (incl : Y → C.Y) (act : Circle → C.Y → C.Y),
        IsCircleClosure oY T₁ C incl act → C.Closes L₀.toSphere := by
  classical
  obtain ⟨k, k', hk, -, hkr, hkdet, hkid, -, hks, -, hk', hl, hr⟩ := BallCut.exists_squeeze
  have hkw : ∀ p, k p ∈ window := fun p => hkr.le ⟨p, rfl⟩
  obtain ⟨e, he, he5, hdecall⟩ := exists_deriv_turnHeightSq_neg
  obtain ⟨L₁, comp, base, hiso, hturn, hout, hapart, haxis, hkeptL, hdirL⟩ :=
    exists_turnsLink hbox h₀ he he5 hk hkw hkid hks hk'.continuousOn hl hr
  -- the box in the 3-sphere
  set Φs : ℝ × ℂ → S3 := stereoInv ∘ Φ with hΦs
  have hboxS := hbox.toSphere
  have S : SqueezedBox Φs k k' :=
    ⟨hboxS.contMDiffOn, hboxS.injOn, hboxS.bijective, hk, hkdet, hkw, hl, hr, hkid⟩
  have hwin : ∀ x, stereoInv x ∈ Φs '' window ↔ x ∈ Φ '' window := fun x => by
    rw [hΦs, image_comp, stereoInv_injective.mem_set_image]
  have hline : ∀ p, Φs (k p) ∈ L.toSphere.carrier ↔ p.2 = 1 ∨ p.2 = -1 := fun p => by
    rw [Link.carrier_toSphere, hΦs, comp_apply, stereoInv_injective.mem_set_image]
    constructor
    · intro h
      obtain ⟨l, t, ht⟩ := mem_iUnion.1 h
      rcases hbox.inter l t (k p) (hkw p) ht with ⟨-, h'⟩ | ⟨-, h'⟩
      · exact Or.inl ((hks p 1 (Or.inl rfl)).1 h')
      · exact Or.inr ((hks p (-1) (Or.inr rfl)).1 h')
    · rintro (h | h)
      · obtain ⟨s, r, -, hseg⟩ := hbox.segment_one
        rw [show k p = ((k p).1, (1 : ℂ)) from Prod.ext rfl ((hks p 1 (Or.inl rfl)).2 h),
          hseg _ (hkw p).1]
        exact mem_iUnion.2 ⟨b, _, rfl⟩
      · obtain ⟨s, r, -, hseg⟩ := hbox.segment_neg_one
        rw [show k p = ((k p).1, (-1 : ℂ)) from Prod.ext rfl ((hks p (-1) (Or.inr rfl)).2 h),
          hseg _ (hkw p).1]
        exact mem_iUnion.2 ⟨a, _, rfl⟩
  have hturnS : ∀ p, Φs (k p) ∈ L₁.toSphere.carrier ↔ p ∈ modelTurns e := fun p => by
    rw [Link.carrier_toSphere, hΦs, comp_apply, stereoInv_injective.mem_set_image, hturn]
  have houtS : L₁.toSphere.carrier \ Φs '' window = L.toSphere.carrier \ Φs '' window := by
    rw [Link.carrier_toSphere, Link.carrier_toSphere, hΦs, image_comp,
      ← image_sdiff stereoInv_injective, ← image_sdiff stereoInv_injective, hout]
  have hcirc : range (LS (Fin.last m)) = Φs '' crossingCircle := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(0, 3 * Complex.exp (t * Complex.I)),
        ⟨rfl, by simp [Complex.norm_exp_ofReal_mul_I]⟩, (hc t).symm⟩
    · rintro ⟨⟨u, z⟩, ⟨hu, hz⟩, rfl⟩
      obtain rfl : u = 0 := hu
      refine ⟨Complex.arg z, ?_⟩
      rw [hc, show (3 : ℂ) * Complex.exp (Complex.arg z * Complex.I) = z by
        conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
        rw [show ‖z‖ = 3 from hz]
        norm_num]
      rfl
  have hclosed : IsClosed (range (LS (Fin.last m))) :=
    ((LS.periodic _).compact_of_continuous Real.two_pi_pos.ne'
      (LS.contMDiff _).continuous).isClosed
  -- the image of the link with a tube
  have hoff : ∀ (i : Fin m) p, TS i.castSucc p ∉ range (LS (Fin.last m)) := by
    rintro i p ⟨t, h⟩
    rw [← TS.core] at h
    exact (Fin.castSucc_lt_last i).ne' (TS.injective h).1
  obtain ⟨Ln, Tn, hLn, hTnS, hTn⟩ := exists_mappedTube TS Fin.castSuccEmb
    (hinj.mono (iUnion_subset fun i => range_subset_iff.2 (hoff i))) fun i p => hloc _ (hoff i p)
  replace hTn := hTn hTS fun i p => hor _ (hoff i p)
  replace hLn : ∀ i t, Ln i t = G (L.toSphere i t) := fun i t =>
    (hLn i t).trans (congrArg G (hLS i t))
  have hLnc : Ln.carrier = G '' L.toSphere.carrier := by
    simp only [Link.carrier, image_iUnion, ← range_comp]
    exact iUnion_congr fun i => congrArg range (funext (hLn i))
  -- the sum
  obtain ⟨Tg, hTg, -⟩ :=
    Tube.exists_preservesOrientation_sphereLinkingNumber_eq L₁.toSphere fun _ => 0
  rw [hcirc] at hinj hloc hor hGC
  obtain ⟨T, Sum, hT, hSum, Kc, hKc, hKcw, hKcout⟩ := S.exists_ballSum (L := L.toSphere)
    (oY := oY) Tg hTg hline he he5 (hdecall e he le_rfl) hturnS houtS comp base hapart
    (fun j s hs => (haxis j s hs).mono fun x hx => congrArg stereoInv hx) τ hinj hloc hor hGC
    hformula hLnc
  rw [← hcirc] at hinj hloc hor hGC
  have hfar : ∀ x, x ∉ Φ '' window →
      stereoInv x ∈ Sum.outside ∧ Sum.toFun (stereoInv x) = G (stereoInv x) := fun x hx =>
    hKcout _ fun h => hx ((hwin x).1 (hKcw h))
  -- the other components
  choose l hl' using fun i : {i // ∀ j, Sum.comp j ≠ i} =>
    hkeptL i.1 fun j => by rw [← hSum]; exact i.2 j
  have hlinj : Injective l := fun i i' e => Subtype.ext
    (L₁.injective (((hl' i 0).1.trans (by rw [e])).trans (hl' i' 0).1.symm)).1
  let kept : {i // ∀ j, Sum.comp j ≠ i} ↪ Fin m := ⟨l, hlinj⟩
  have hkept : ∀ i t, Sum.toFun (L₁.toSphere i.1 t) = Ln (kept i) t := fun i t => by
    rw [Link.toSphere_apply, (hfar _ (hl' i t).2).2, hLn, Link.toSphere_apply, (hl' i t).1]
    rfl
  obtain ⟨T₁, hT₁, hT₁n, hclose⟩ := exists_isCircleClosure_of_ballSum Sum hT Tn hTn kept hkept
    fun j => by
      obtain ⟨t₀, l₀, θ, r, hr₀, hθ, hnot, hev⟩ := hdirL j
      rw [← hSum] at hnot hev
      refine ⟨t₀, l₀, θ, r, hr₀, hθ, (hfar _ hnot).1, ?_⟩
      have hopen : ∀ᶠ t in 𝓝 t₀, L₁.toSphere (Sum.comp j) t ∉ Kc :=
        (L₁.toSphere.contMDiff _).continuous.continuousAt.eventually
          (hKc.isClosed.isOpen_compl.mem_nhds fun h => hnot ((hwin _).1 (hKcw h)))
      filter_upwards [hopen, hev] with t h1 h2
      rw [(hKcout _ h1).2, Link.toSphere_apply, h2, hLn, Link.toSphere_apply]
  -- the tube of the link pulled back
  have hT₁S : ∀ i p, ∃ q, G (TS i.castSucc q) = T₁ i p := fun i p => by
    obtain ⟨q, hq⟩ := hT₁n i ⟨p, rfl⟩
    exact ⟨q, (hTnS i q).symm.trans hq⟩
  obtain ⟨T₀, hT₀, hT₀o⟩ := exists_pulledTube (L := L.toSphere) T₁ hclosed.isOpen_compl hinj hloc
    (fun i t => ⟨fun h => hoff i (t, 0) (by rwa [TS.core, hLS]), (hLn i t).symm⟩) fun i => by
      rintro _ ⟨p, rfl⟩
      obtain ⟨q, hq⟩ := hT₁S i p
      exact ⟨_, hoff i q, hq⟩
  refine ⟨T₀, Ln, T₁, hT₀o hT₁ hor, ?_, fun j p => (hT₀ j p).2.symm, fun C incl act h => ?_⟩
  · rintro j _ ⟨p, rfl⟩
    obtain ⟨q, hq⟩ := hT₁S j p
    exact ⟨q, hinj (hoff j q) (hT₀ j p).1 (hq.trans (hT₀ j p).2.symm)⟩
  · obtain ⟨T', incl', act', hT', h'⟩ := hclose C incl act h
    exact Marked.Closes.of_equivalent ⟨T', incl', act', hT', h'⟩
      (Link.isotopic_toSphere_iff.2 hiso).symm.equivalent

end FurtherProofs.InstantonKnot

end
