/-
The part below the surface of the diagram is a handlebody with its discs.
-/
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.DiagramExistence.AlphaSlabs

/-!
# The body below the surface is a handlebody

Straightening carries the straightened part onto the part below the surface.  It fixes the
ascending circles and keeps the directions of the radial segments, so the discs at those circles
are carried to discs with the same rims and the columns over a core to a disc whose rim is the
top and the bottom of the columns over that core.

These are lemmas of `Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.AlphaBody`, over fewer
files.

## Main results

* `BorderedFloer.IsMiddleFlow.exists_alphaBody`: **the body below the surface**.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Topology
open FurtherProofs.ImmersedCurves BorderedFloer BorderedFloer.IsMiddleFlow

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace BorderedFloer

open _root_.Canon PointedMatchedCircle

variable {k : ℕ} {Z : PointedMatchedCircle k} {M N : BordismB.ClosedOrientedManifold 2}
  {W : BordismB M N} {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q}
  {δ low high c : ℝ} {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier}
  {ψ : Z.Surface ≃ₜ M.carrier}

namespace IsMiddleFlow

variable [IsEmpty N.carrier] (F : IsMiddleFlow W f v δ low high top c v' Θ)
  (hψ : IsLanded W f v δ low high c Θ ψ)

include F hψ

/-- Straightening keeps the columns over each core over that core, and of those the face keeps
the top and the bottom. -/
theorem image_coreColumns_inter (Q : straightPart W f δ high c Θ ψ ≃ₜ lowerPart W f δ c Θ ψ)
    (hQfix : ∀ x : straightPart W f δ high c Θ ψ,
      (x : W.carrier) ∉ polygonColumn W f δ c Θ ψ '' (Icc 0 c ×ˢ closedBall 0 (3 / 4)) →
        (Q x : W.carrier) = x)
    (hQ : ∀ a : ℝ × ℂ, a.1 ∈ Icc 0 c → ‖a.2‖ ∈ Icc (1 / 2 : ℝ) (3 / 4) →
      ∀ hx, (Q ⟨polygonColumn W f δ c Θ ψ a, hx⟩ : W.carrier) =
        polygonColumn W f δ c Θ ψ (slidePoint c a))
    (i : Fin (2 * k)) :
    (fun x => (Q x : W.carrier)) '' (Subtype.val ⁻¹' coreColumns W f δ c Θ ψ i) ∩
        lowerFace W f δ c Θ ψ =
      (fun x => column W f δ c Θ (fingerTop c ψ x) x) '' (ψ '' Surface.handleCore Z i) ∪
        column W f δ c Θ 0 '' (ψ '' Surface.handleCore Z i) := by
  have hc := F.middle_pos
  have hd : ∀ {x : Z.Surface} {h : ℝ}, x ∈ Surface.handleCore Z i → h ∈ Icc 0 c →
      (h, ψ x) ∈ columnDomain W f δ low high Θ := fun hx hh =>
    F.middle_mem_domain (hψ.handleCore_notMem hx) hh
  have htop : ∀ x : Z.Surface, fingerTop c ψ (ψ x) ∈ Icc 0 c := fun x => fingerTop_mem hc ψ _
  -- the slide keeps the cores
  have hslide : ∀ a : ℝ × ℂ, a.1 ∈ Icc 0 c → ‖a.2‖ ∈ Icc (1 / 2 : ℝ) (3 / 4) →
      ‖(slidePoint c a).2‖ ∈ Icc (1 / 2 : ℝ) (3 / 4) ∧
        (Z.planePoint (slidePoint c a).2 ∈ Surface.handleCore Z i ↔
          Z.planePoint a.2 ∈ Surface.handleCore Z i) := fun a ha hz => by
    have hm := slideRadius_mem hc ha hz
    have hn := norm_slidePoint hc ha hz
    have hn' : ‖(slidePoint c a).2‖ ∈ Icc (1 / 2 : ℝ) (3 / 4) :=
      hn ▸ ⟨(riseRadius_spec hc ha).1.1.trans hm.1, hm.2⟩
    refine ⟨hn', ?_⟩
    rw [Z.planePoint_mem_handleCore_iff ⟨hn'.1, hn'.2.trans_lt (by norm_num)⟩,
      Z.planePoint_mem_handleCore_iff ⟨hz.1, hz.2.trans_lt (by norm_num)⟩, hn]
    have hr : slideRadius c a.1 ‖a.2‖ ≠ 0 := by linarith [hn'.1, hn]
    have hs : ‖a.2‖ ≠ 0 := by linarith [hz.1]
    refine exists_congr fun q => and_congr_right fun _ => ?_
    have he : (slidePoint c a).2 =
        (slideRadius c a.1 ‖a.2‖ : ℂ) * (a.2 / (‖a.2‖ : ℂ)) := by
      simp only [slidePoint, Complex.real_smul]
      push_cast
      ring
    rw [he, mul_right_inj' (Complex.ofReal_ne_zero.2 hr),
      div_eq_iff (Complex.ofReal_ne_zero.2 hs), mul_comm]
  ext q
  constructor
  · rintro ⟨⟨⟨p, hpS⟩, ⟨x, hx, h, hh, hp⟩, rfl⟩, hface⟩
    simp only at hface ⊢
    obtain ⟨y, hy, h', hh', he⟩ : (Q ⟨p, hpS⟩ : W.carrier) ∈ coreColumns W f δ c Θ ψ i := by
      by_cases htube : p ∈ polygonColumn W f δ c Θ ψ '' (Icc 0 c ×ˢ closedBall 0 (3 / 4))
      swap; · rw [hQfix ⟨p, hpS⟩ htube]; exact ⟨x, hx, h, hh, hp⟩
      obtain ⟨⟨b, w⟩, ⟨hb, hw⟩, rfl⟩ := htube
      rw [mem_closedBall_zero_iff] at hw
      have h1 := F.injOn_column (hd hx hh) (polygonColumn_mem_domain hψ (a := (b, w))
        ⟨hb.1, hb.2.trans_lt F.mem.2⟩ hw) hp
      have hxw : x = Z.planePoint w := ψ.injective (congrArg Prod.snd h1 :)
      have hwhalf : 1 / 2 ≤ ‖w‖ := not_lt.1 fun hlt =>
        Z.handleCore_notMem_ball hx ⟨w, mem_ball_zero_iff.2 hlt, hxw.symm⟩
      rw [hQ (b, w) hb ⟨hwhalf, hw⟩]
      exact ⟨_, (hslide (b, w) hb ⟨hwhalf, hw⟩).2.2 (hxw ▸ hx), b, hb, rfl⟩
    rw [← he] at hface ⊢
    rcases hface with hfs | ⟨z, hz, hze⟩
    · refine .inl ⟨ψ y, mem_image_of_mem ψ hy, ?_⟩
      rcases hfs with ⟨hfc, hn⟩ | ⟨z, hz, hze⟩
      · have hh'c : h' = c := (F.f_column (hd hy hh')).symm.trans hfc
        show column W f δ c Θ (fingerTop c ψ (ψ y)) (ψ y) = column W f δ c Θ h' (ψ y)
        rw [hh'c] at hn ⊢
        obtain ⟨w, hw, hwy⟩ := exists_planePoint_eq (Z := Z) y
        rw [← hwy] at hn ⊢
        rw [fingerTop_planePoint c ψ hw, floorHeight_of_le hc.le
          (not_lt.1 fun hlt => hn ⟨_, ⟨w, mem_ball_zero_iff.2 hlt, rfl⟩, rfl⟩)]
      · obtain ⟨w, ⟨hw, -⟩, rfl⟩ := hz
        have hm := fingerTop_mem hc ψ (ψ (Z.planePoint w))
        have h1 := F.injOn_column (hψ.fingerSet_mem_domain
          ⟨w, closedBall_subset_closedBall (by norm_num) hw, rfl⟩
            ⟨hm.1, hm.2.trans_lt F.mem.2⟩) (hd hy hh') hze
        simp only [Prod.mk.injEq] at h1
        rw [← h1.2, ← h1.1]
    · refine .inr ⟨ψ y, mem_image_of_mem ψ hy, ?_⟩
      have h1 := F.injOn_column (show ((0 : ℝ), z) ∈ columnDomain W f δ low high Θ from
        .inl ⟨le_rfl, F.height.pos.trans F.height.lt_low⟩) (hd hy hh') hze
      simp only [Prod.mk.injEq] at h1
      rw [← h1.1]
  · intro hq
    obtain ⟨y, hy, h, hh, hle, rfl⟩ : ∃ y ∈ Surface.handleCore Z i, ∃ h ∈ Icc 0 c,
        (h = 0 ∨ h = fingerTop c ψ (ψ y)) ∧ column W f δ c Θ h (ψ y) = q := by
      rcases hq with ⟨_, ⟨y, hy, rfl⟩, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      · exact ⟨y, hy, _, htop y, .inr rfl, rfl⟩
      · exact ⟨y, hy, 0, ⟨le_rfl, hc.le⟩, .inl rfl, rfl⟩
    have hface : column W f δ c Θ h (ψ y) ∈ lowerFace W f δ c Θ ψ := by
      obtain ⟨w, hw, rfl⟩ := exists_planePoint_eq (Z := Z) y
      have hhalf : 1 / 2 ≤ ‖w‖ := not_lt.1 fun hlt =>
        Z.handleCore_notMem_ball hy ⟨w, mem_ball_zero_iff.2 hlt, rfl⟩
      rcases hle with rfl | rfl
      · refine .inr ⟨_, fun ⟨z, hz, hze⟩ => ?_, rfl⟩
        exact Z.handleCore_notMem_ball hy ⟨z, hz, ψ.injective hze⟩
      rcases le_or_gt ‖w‖ (5 / 8) with hle | hgt
      · exact .inl (.inr ⟨_, ⟨w, ⟨mem_closedBall_zero_iff.2 hle,
          fun hb => hhalf.not_gt (mem_ball_zero_iff.1 hb)⟩, rfl⟩, rfl⟩)
      · have htc : fingerTop c ψ (ψ (Z.planePoint w)) = c := by
          rw [fingerTop_planePoint c ψ hw, floorHeight_of_le hc.le hgt.le]
        refine .inl (.inl ⟨?_, ?_⟩)
        · rw [F.f_column (hd hy hh)]
          exact htc
        rintro ⟨_, ⟨z, hz, rfl⟩, hze⟩
        rw [mem_ball_zero_iff] at hz
        have h1 := F.injOn_column (hψ.fingerSet_mem_domain
          ⟨z, mem_closedBall_zero_iff.2 (hz.le.trans (by norm_num)), rfl⟩
            ⟨hc.le, F.mem.2⟩) (hd hy hh) hze
        have h2 := Z.eq_of_planePoint_eq (hz.trans (by norm_num)) hw
          (ψ.injective (congrArg Prod.snd h1 :))
        rw [h2] at hz
        linarith
    have hlow : column W f δ c Θ h (ψ y) ∈ lowerPart W f δ c Θ ψ := by
      rw [← (F.isManifold_lowerPart hψ).2] at hface
      obtain ⟨x, -, hx⟩ := hface
      exact hx ▸ x.2
    obtain ⟨⟨p, hpS⟩, hpq⟩ := Q.surjective ⟨_, hlow⟩
    have hval : (Q ⟨p, hpS⟩ : W.carrier) = column W f δ c Θ h (ψ y) := congrArg Subtype.val hpq
    refine ⟨⟨⟨p, hpS⟩, ?_, hval⟩, hface⟩
    show p ∈ coreColumns W f δ c Θ ψ i
    by_cases htube : p ∈ polygonColumn W f δ c Θ ψ '' (Icc 0 c ×ˢ closedBall 0 (3 / 4))
    swap; · exact ⟨y, hy, h, hh, ((hQfix ⟨p, hpS⟩ htube).symm.trans hval).symm⟩
    obtain ⟨⟨b, w⟩, ⟨hb, hw⟩, rfl⟩ := htube
    rw [mem_closedBall_zero_iff] at hw
    have hwhalf : 1 / 2 ≤ ‖w‖ := not_lt.1 fun hlt => hpS.2
      ⟨(b, w), ⟨⟨hb.1, hb.2.trans_lt F.mem.2⟩, mem_ball_zero_iff.2 hlt⟩, rfl⟩
    rw [hQ (b, w) hb ⟨hwhalf, hw⟩] at hval
    obtain ⟨hn, hiff⟩ := hslide (b, w) hb ⟨hwhalf, hw⟩
    have h1 := F.injOn_column (polygonColumn_mem_domain hψ (a := slidePoint c (b, w))
      ⟨hb.1, hb.2.trans_lt F.mem.2⟩ hn.2) (hd hy hh) hval
    have hwy : Z.planePoint (slidePoint c (b, w)).2 = y := ψ.injective (congrArg Prod.snd h1 :)
    exact ⟨_, hiff.1 (hwy ▸ hy), b, hb, rfl⟩

variable {n : ℕ} {e : Fin n → Sutured.SlabPoint → W.carrier} {b : Fin n → Circle → W.carrier}

/-- **The body below the surface.**  It is a handlebody whose frontier is the surface with the
boundary outside the marked disc; in it bound discs the ascending circles and, for each handle,
the top and bottom of the columns over the core. -/
theorem exists_alphaBody (hs : IsUpperSlabs W f high c Θ e b) :
    ∃ (m : ℕ) (a : Fin m → Circle → W.carrier), n = m + k ∧
      (∀ i, ContMDiff (𝓡 1) (𝓡∂ 3) ∞ (a i) ∧ Injective (a i) ∧
        ∀ s, Injective (mfderiv (𝓡 1) (𝓡∂ 3) (a i) s)) ∧
      (Pairwise fun i j => Disjoint (range (a i)) (range (a j))) ∧
      (⋃ i, range (a i)) = {q | f q = c ∧ ∃ p, Canon.IsCriticalPoint (𝓡∂ 3) f p ∧ f p = low ∧
        Tendsto (fun t => Θ t q) atBot (𝓝 p)} ∧
      (∃ Φ : lowerPart W f δ c Θ ψ ≃ₜ Manifold3.handlebody (m + 2 * k),
        ∀ x : lowerPart W f δ c Θ ψ, (x : W.carrier) ∈ fingerSurface W f δ c Θ ψ ∪
            column W f δ c Θ 0 '' (fingerSet ψ (ball 0 (1 / 2)))ᶜ ↔
          (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody (m + 2 * k))) ∧
      (∀ i, ∃ D : closedBall (0 : ℂ) 1 → W.carrier, IsEmbedding D ∧
        range D ⊆ lowerPart W f δ c Θ ψ ∧
        (∀ z, D z ∈ fingerSurface W f δ c Θ ψ ∪
          column W f δ c Θ 0 '' (fingerSet ψ (ball 0 (1 / 2)))ᶜ ↔ ‖(z : ℂ)‖ = 1) ∧
        D '' {z | ‖(z : ℂ)‖ = 1} = range (a i)) ∧
      ∀ i : Fin (2 * k), ∃ D : closedBall (0 : ℂ) 1 → W.carrier, IsEmbedding D ∧
        range D ⊆ lowerPart W f δ c Θ ψ ∧
        (∀ z, D z ∈ fingerSurface W f δ c Θ ψ ∪
          column W f δ c Θ 0 '' (fingerSet ψ (ball 0 (1 / 2)))ᶜ ↔ ‖(z : ℂ)‖ = 1) ∧
        D '' {z | ‖(z : ℂ)‖ = 1} =
          (fun x => column W f δ c Θ (fingerTop c ψ x) x) ''
              (ψ '' PointedMatchedCircle.Surface.handleCore Z i) ∪
            column W f δ c Θ 0 '' (ψ '' PointedMatchedCircle.Surface.handleCore Z i) := by
  obtain ⟨m, a, hn, ha, had, hau, hoff, ⟨Φ, hΦ⟩, hlow, hcore⟩ := F.exists_straightBody hs hψ
  obtain ⟨Q, hQface, hQfix, hQ⟩ := F.exists_homeomorph_straightPart hψ
  have htransfer : ∀ {D : closedBall (0 : ℂ) 1 → W.carrier}, IsEmbedding D →
      ∀ (hD : range D ⊆ straightPart W f δ high c Θ ψ),
      (∀ z, D z ∈ straightFace W f δ c Θ ψ ↔ ‖(z : ℂ)‖ = 1) →
      let D' : closedBall (0 : ℂ) 1 → W.carrier := fun z => Q ⟨D z, hD (mem_range_self z)⟩
      IsEmbedding D' ∧ range D' ⊆ lowerPart W f δ c Θ ψ ∧
        ∀ z, D' z ∈ lowerFace W f δ c Θ ψ ↔ ‖(z : ℂ)‖ = 1 := fun {D} hDe hD hDF =>
    ⟨IsEmbedding.subtypeVal.comp (Q.isEmbedding.comp (hDe.codRestrict _ _)),
      range_subset_iff.2 fun z => (Q _).2, fun z => (hQface _).symm.trans (hDF z)⟩
  refine ⟨m, a, hn, ha, fun i j hij => had hij, hau,
    ⟨Q.symm.trans Φ, fun x => ?_⟩, fun i => ?_, fun i => ?_⟩
  · have h1 := hQface (Q.symm x)
    rw [Q.apply_symm_apply] at h1
    exact h1.symm.trans (hΦ _)
  · obtain ⟨D, hDe, hD, hDF, hDrim⟩ := hlow i
    obtain ⟨h1, h2, h3⟩ := htransfer hDe hD hDF
    refine ⟨_, h1, h2, h3, ?_⟩
    rw [← hDrim]
    refine image_congr fun z hz => hQfix _ ?_
    exact disjoint_left.1 (hoff i) (hDrim.le (mem_image_of_mem D hz))
  · obtain ⟨D, hDe, hD, hDF, hDrange⟩ := hcore i
    obtain ⟨h1, h2, h3⟩ := htransfer hDe hD hDF
    refine ⟨_, h1, h2, h3, ?_⟩
    rw [← F.image_coreColumns_inter hψ Q hQfix hQ i]
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨_, hDrange.le (mem_range_self z), rfl⟩, (h3 z).2 hz⟩
    · rintro ⟨⟨⟨p, hp⟩, hpc, rfl⟩, hface⟩
      obtain ⟨z, rfl⟩ := hDrange.ge hpc
      exact ⟨z, (h3 z).1 hface, rfl⟩

end IsMiddleFlow

end BorderedFloer

end FurtherProofs.ImmersedCurves
