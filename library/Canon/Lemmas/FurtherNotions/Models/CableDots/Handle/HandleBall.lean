/-
The ball of the handle in the shell of a cylinder with a handle.
-/
import Canon.Lemmas.FurtherNotions.Models.CableDots.Handle.Dot
import Canon.Lemmas.Lasagna.Twist.Handle.BallOfInverse
import Canon.Lemmas.Lasagna.Twist.Handle.Torus
import Canon.Lemmas.Lasagna.Twist.Shells.Motion
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# The ball of the handle

The standard handle agrees with the flat disc near the unit sphere and is unchanged by the
reflections in the second and the last coordinate.  So a cylinder with a handle, put in a shell,
has a ball which meets it in the handle and the cylinder over the cable in the flat disc, and
outside which the two agree.

## Main results

* `FoamCat.KirbyColour.flatHandle_inter_sphere`, `FoamCat.KirbyColour.flipCoord_mem_flatHandle`:
  the handle near the sphere and its symmetries.
* `FoamCat.KirbyColour.exists_handleBall`: the ball.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace FoamCat.KirbyColour

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Space times time. -/
private abbrev E31 : Type := EuclideanSpace ℝ (Fin 3) × ℝ

theorem flatHandle_eq_carrier : flatHandle = Lasagna.StandardHandle.carrier :=
  Lasagna.StandardHandle.carrier_eq_image.symm

theorem mem_flatHandle_iff_of_half_le {x : E4} (hx : 1 / 2 ≤ ‖x‖) :
    x ∈ flatHandle ↔ x ∈ Lasagna.flatDisc := by
  rw [flatHandle_eq_carrier, Lasagna.StandardHandle.mem_carrier_iff_of_half_le hx]
  rfl

/-- On the unit sphere the handle is the flat disc. -/
theorem flatHandle_inter_sphere :
    flatHandle ∩ sphere (0 : E4) 1 = Lasagna.flatDisc ∩ sphere (0 : E4) 1 := by
  ext x
  refine and_congr_left fun hx => mem_flatHandle_iff_of_half_le ?_
  rw [mem_sphere_zero_iff_norm.1 hx]
  norm_num

/-- The handle contains an annulus of the flat disc next to its rim. -/
theorem exists_annulus_subset_flatHandle :
    ∃ r < (1 : ℝ), ∀ x ∈ Lasagna.flatDisc, r ≤ ‖x‖ → x ∈ flatHandle :=
  ⟨1 / 2, by norm_num, fun _ hx h => (mem_flatHandle_iff_of_half_le h).2 hx⟩

/-- The reflections in the second and the last coordinate keep the handle. -/
theorem flipCoord_mem_flatHandle {i : Fin 4} (hi : i = 1 ∨ i = 3) (x : E4) :
    Lasagna.flipCoord i x ∈ flatHandle ↔ x ∈ flatHandle := by
  suffices h : ∀ y, y ∈ flatHandle → Lasagna.flipCoord i y ∈ flatHandle from
    ⟨fun hx => Lasagna.flipCoord_flipCoord i x ▸ h _ hx, h x⟩
  intro y hy
  rw [flatHandle_eq_carrier, Lasagna.StandardHandle.mem_carrier_iff] at hy ⊢
  obtain ⟨h0, h1, h3, h2⟩ := hy
  have hu : Lasagna.StandardHandle.uninvert (Lasagna.flipCoord i y) =
      Lasagna.flipCoord i (Lasagna.StandardHandle.uninvert y) := by
    have hs : Lasagna.flipCoord i Lasagna.StandardHandle.spot = Lasagna.StandardHandle.spot := by
      ext j
      rw [Lasagna.flipCoord_apply]
      rcases hi with rfl | rfl <;> fin_cases j <;> simp [Lasagna.StandardHandle.spot]
    simp only [Lasagna.StandardHandle.uninvert, map_add, map_smul, hs, Lasagna.norm_flipCoord]
  refine ⟨fun e => h0 (norm_eq_zero.1 (by rw [← Lasagna.norm_flipCoord i y, e, norm_zero])),
    (Lasagna.norm_flipCoord i y).trans_le h1, ?_, ?_⟩
  · rw [hu, Lasagna.flipCoord_apply, h3]
    simp
  · rw [hu, ← h2]
    rcases hi with rfl | rfl <;>
      simp [Lasagna.StandardHandle.torusEq, Lasagna.StandardHandle.radial, Lasagna.flipCoord_apply]

/-- The reflection in the last coordinate keeps the flat disc. -/
private theorem flipCoord_mem_flatDisc (x : E4) :
    Lasagna.flipCoord 3 x ∈ Lasagna.flatDisc ↔ x ∈ Lasagna.flatDisc := by
  simp [Lasagna.flatDisc, Lasagna.norm_flipCoord, Lasagna.flipCoord_apply]

/-- Space times time as the space `ℝ⁴`. -/
private def coords : E4 ≃L[ℝ] E31 :=
  (LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (!₂[x 0, x 1, x 2], x 3)
      invFun := fun q => !₂[q.1 0, q.1 1, q.1 2, q.2]
      map_add' := fun x y => Prod.ext (by ext i; fin_cases i <;> simp) (by simp)
      map_smul' := fun c x => Prod.ext (by ext i; fin_cases i <;> simp) (by simp)
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun q => Prod.ext (by ext i; fin_cases i <;> simp) (by simp) })

private theorem coords_apply (x : E4) : coords x = (!₂[x 0, x 1, x 2], x 3) := rfl

private theorem coords_image_flatHandle : coords '' flatHandle = standardHandle := by
  rw [flatHandle, image_image]
  exact Eq.trans (image_congr fun q _ => coords.apply_symm_apply q) (image_id' _)

private theorem norm_coords_fst (x : E4) : ‖(coords x).1‖ ^ 2 + (coords x).2 ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, coords_apply]
  simp [Fin.sum_univ_four, Fin.sum_univ_three]

private theorem coords_mem_cyl {x : E4} (hx : x ∈ closedBall (0 : E4) 1) :
    coords x ∈ {p : E31 | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1} := by
  have h := norm_coords_fst x
  have h1 := mem_closedBall_zero_iff.1 hx
  refine ⟨(sq_le_one_iff₀ (norm_nonneg _)).1 ?_, (sq_le_one_iff_abs_le_one _).1 ?_⟩ <;>
    nlinarith [norm_nonneg x, sq_nonneg ‖(coords x).1‖, sq_nonneg (coords x).2]

private theorem coords_image_flatDisc :
    coords '' Lasagna.flatDisc = {p : E31 | ‖p.1‖ ≤ 1 ∧ p.1 2 = 0 ∧ p.2 = 0} := by
  have h : ∀ x, coords x ∈ {p : E31 | ‖p.1‖ ≤ 1 ∧ p.1 2 = 0 ∧ p.2 = 0} ↔
      x ∈ Lasagna.flatDisc := fun x => by
    have hn := norm_coords_fst x
    show ‖(coords x).1‖ ≤ 1 ∧ x 2 = 0 ∧ x 3 = 0 ↔ ‖x‖ ≤ 1 ∧ x 2 = 0 ∧ x 3 = 0
    refine and_congr_left fun h => ?_
    rw [show (coords x).2 = 0 from h.2] at hn
    rw [← sq_le_one_iff₀ (norm_nonneg _), ← sq_le_one_iff₀ (norm_nonneg x)]
    constructor <;> intro <;> linarith
  exact Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact (h x).2 hx) fun p hp =>
    ⟨coords.symm p, (h _).1 (by rwa [coords.apply_symm_apply]), coords.apply_symm_apply p⟩

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {m : Fin n → ℕ}

/-- The cone over the cable is the cylinder over it in the shell. -/
private theorem cone_eq_radialPoint_image :
    (framedCable T m).cone (1 / 2) = Lasagna.radialPoint ''
      {q : E31 | q.1 ∈ (alternatingCable T m).carrier ∧ 0 ≤ q.2 ∧ q.2 ≤ 1} := by
  have hK : ∀ p, p ∈ (framedCable T m).carrier ↔
      ∃ y ∈ (alternatingCable T m).carrier, Knot.stereoInv y = p := fun p => by
    constructor
    · rintro ⟨v, ⟨i, t, c, -, rfl⟩, rfl⟩
      exact ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩
  ext z
  constructor
  · rintro ⟨p, hp, t, ht, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (hK p).1 hp
    refine ⟨(y, 2 * t - 1), ⟨hy, by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [Lasagna.radialPoint, show (1 + (2 * t - 1)) / 2 = t by ring]
  · rintro ⟨⟨y, t⟩, ⟨hy, ht0, ht1⟩, rfl⟩
    exact ⟨_, (hK _).2 ⟨y, hy, rfl⟩, (1 + t) / 2,
      ⟨by simp only at ht0; linarith, by simp only at ht1; linarith⟩, rfl⟩

/-- **The ball of the handle.** -/
theorem exists_handleBall {a : Parallel m}
    {S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T m)}
    {E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m)}
    (hS : IsHandledCylinder T m a S) (hE : E.IsShellOver S) :
    ∃ b : Lasagna.Ball (Manifold.Orientation.euclidean 4),
      b.image ⊆ Metric.ball 0 1 ∧ Disjoint (E.ball ()).image b.image ∧
      E.surface.carrier ∩ b.image = b.toFun '' flatHandle ∧
      (framedCable T m).cone (1 / 2) ∩ b.image = b.toFun '' Lasagna.flatDisc ∧
      (framedCable T m).cone (1 / 2) \ b.toFun '' Metric.ball 0 1 =
        E.surface.carrier \ b.toFun '' Metric.ball 0 1 ∧
      b.toFun 0 ∈ curveSheet T 1 a.1 (straightCurve 1 a) := by
  obtain ⟨φ, hφt, hflat, hpar, hout, hin⟩ := hS
  set cyl : Set E31 := {p | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1}
  set flat : Set E31 := {q | q.1 ∈ (alternatingCable T m).carrier}
  -- the shell in the coordinates of the space
  let W : Set E4 := {x | -1 < (coords x).2}
  let ρ : E4 → E4 := fun x => Lasagna.radialPoint (coords x)
  have hW : IsOpen W := isOpen_lt continuous_const coords.continuous.snd
  have hρ : ContDiff ℝ ∞ ρ := Lasagna.contDiff_radialPoint.comp coords.contDiff
  have hρinj : InjOn ρ W := fun x hx y hy h =>
    coords.injective (Lasagna.injOn_radialPoint hx hy h)
  obtain ⟨hV, hG⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hW hρ.contDiffOn hρinj
    fun x hx => by
    have hd : fderiv ℝ ρ x = (fderiv ℝ Lasagna.radialPoint (coords x)).comp
        (coords : E4 →L[ℝ] E31) := by
      rw [show ρ = Lasagna.radialPoint ∘ coords from rfl,
        fderiv_comp x (Lasagna.contDiff_radialPoint.differentiable (by simp) _)
          coords.differentiableAt, coords.fderiv]
    have hi : Injective (fderiv ℝ ρ x) := by
      rw [hd]
      exact (Lasagna.injective_fderiv_radialPoint hx).comp coords.injective
    exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ ρ x).toLinearMap) hi⟩
  -- the map and its inverse
  have hφinj : Injective φ := φ.injective
  have hφ : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 φ.contMDiff
  have hφ' : ContDiff ℝ ∞ φ.symm := contMDiff_iff_contDiff.1 φ.symm.contMDiff
  let ψ : E4 → E4 := fun x => Lasagna.radialPoint (φ (coords x))
  let g : E4 → E4 := fun z => coords.symm (φ.symm (coords (invFunOn ρ W z)))
  let U : Set E4 := {x | -1 < (φ (coords x)).2}
  have hψρ : ∀ x, ψ x = ρ (coords.symm (φ (coords x))) := fun x => by
    simp [ψ, ρ]
  have hUW : ∀ x ∈ U, coords.symm (φ (coords x)) ∈ W := fun x hx => by
    simpa [W, U] using hx
  have htime : ∀ x ∈ closedBall (0 : E4) 1, 0 < (φ (coords x)).2 ∧ (φ (coords x)).2 < 1 :=
    fun x hx => hφt _ (coords_mem_cyl hx)
  obtain ⟨F, b, hF, hb⟩ := Lasagna.exists_ball_of_leftInverse 3 (φ := ψ) (g := g) (U := U)
    (isOpen_lt continuous_const (hφ.continuous.comp coords.continuous).snd)
    (fun x hx => show -1 < (φ (coords x)).2 by linarith [(htime x hx).1])
    (Lasagna.contDiff_radialPoint.comp (hφ.comp coords.contDiff)).contDiffOn hV
    (fun x hx => ⟨_, hUW x hx, (hψρ x).symm⟩)
    (coords.symm.contDiff.comp_contDiffOn
      (hφ'.comp_contDiffOn (coords.contDiff.comp_contDiffOn hG)))
    fun x hx => by
      show coords.symm (φ.symm (coords (invFunOn ρ W (ψ x)))) = x
      rw [hψρ, hρinj.leftInvOn_invFunOn (hUW x hx)]
      simp
  have hFn : ∀ x, ‖F x‖ = ‖x‖ := by
    rcases hF with rfl | rfl
    · exact fun _ => rfl
    · exact Lasagna.norm_flipCoord 3
  have hFF : ∀ x, F (F x) = x := by
    rcases hF with rfl | rfl
    · exact fun _ => rfl
    · exact Lasagna.flipCoord_flipCoord 3
  -- sets kept by `F` go to their images under `φ`
  have himg : ∀ {s : Set E4}, (∀ x ∈ s, F x ∈ s) →
      b.toFun '' s = Lasagna.radialPoint '' (φ '' (coords '' s)) := fun {s} hs => by
    rw [image_image, image_image]
    refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨x, hx, rfl⟩
    · exact ⟨F x, hs x hx, (hb x).symm⟩
    · exact ⟨F x, hs x hx, by rw [hb, hFF]⟩
  have hFball : ∀ x ∈ closedBall (0 : E4) 1, F x ∈ closedBall (0 : E4) 1 := fun x hx => by
    simpa [hFn] using hx
  have hFopen : ∀ x ∈ Metric.ball (0 : E4) 1, F x ∈ Metric.ball (0 : E4) 1 := fun x hx => by
    simpa [hFn] using hx
  have hFh : ∀ x ∈ flatHandle, F x ∈ flatHandle := by
    rcases hF with rfl | rfl
    · exact fun _ h => h
    · exact fun x h => (flipCoord_mem_flatHandle (Or.inr rfl) x).2 h
  have hFd : ∀ x ∈ Lasagna.flatDisc, F x ∈ Lasagna.flatDisc := by
    rcases hF with rfl | rfl
    · exact fun _ h => h
    · exact fun x h => (flipCoord_mem_flatDisc x).2 h
  set B := φ '' (coords '' closedBall (0 : E4) 1) with hBdef
  have hBimg : b.image = Lasagna.radialPoint '' B := himg hFball
  have hBcyl : B ⊆ φ '' cyl :=
    image_mono (image_subset_iff.2 fun x hx => coords_mem_cyl hx)
  have hBtime : ∀ q ∈ B, 0 < q.2 ∧ q.2 < 1 := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact htime x hx
  -- the two surfaces in the slab
  let Sl : Set E31 := flat ∩ {q | 0 ≤ q.2 ∧ q.2 ≤ 1}
  have hcone : (framedCable T m).cone (1 / 2) = Lasagna.radialPoint '' Sl :=
    cone_eq_radialPoint_image
  have hdom : ∀ q : E31, q ∈ S.surface ∪ Sl ∪ B → q ∈ {q : E31 | -1 < q.2} := fun q hq => by
    show -1 < q.2
    rcases hq with (hq | hq) | hq
    · linarith [hq.2.1]
    · linarith [hq.2.1]
    · linarith [(hBtime q hq).1]
  have hrpinj : InjOn Lasagna.radialPoint (S.surface ∪ Sl ∪ B) :=
    Lasagna.injOn_radialPoint.mono hdom
  have hSB : S.surface ∩ B = φ '' (coords '' flatHandle) := by
    rw [coords_image_flatHandle]
    refine Subset.antisymm (fun q hq => hin.subset ⟨hq.1.1, hBcyl hq.2⟩) fun q hq => ?_
    have hqB : q ∈ B := by
      rw [← coords_image_flatHandle] at hq
      exact image_mono (image_mono flatHandle_subset) hq
    exact ⟨⟨(hin.symm.subset hq).1, (hBtime q hqB).1.le, (hBtime q hqB).2.le⟩, hqB⟩
  have hdisc : Lasagna.flatDisc ⊆ closedBall (0 : E4) 1 := fun x hx =>
    mem_closedBall_zero_iff.2 hx.1
  have hCB : Sl ∩ B = φ '' (coords '' Lasagna.flatDisc) := by
    rw [coords_image_flatDisc]
    refine Subset.antisymm (fun q hq => hflat.subset ⟨hBcyl hq.2, hq.1.1⟩) fun q hq => ?_
    have hqB : q ∈ B := by
      rw [← coords_image_flatDisc] at hq
      exact image_mono (image_mono hdisc) hq
    exact ⟨⟨(hflat.symm.subset hq).2, (hBtime q hqB).1.le, (hBtime q hqB).2.le⟩, hqB⟩
  set B₀ := φ '' (coords '' Metric.ball (0 : E4) 1) with hB₀def
  have hB₀B : B₀ ⊆ B := image_mono (image_mono ball_subset_closedBall)
  have hSC : S.surface \ B₀ = Sl \ B₀ := by
    ext q
    simp only [mem_sdiff]
    refine and_congr_left fun hq => and_congr_left fun _ => ?_
    by_cases hqc : q ∈ φ '' cyl
    · obtain ⟨p, hp, rfl⟩ := hqc
      obtain ⟨x, rfl⟩ := coords.surjective p
      have h1 : φ (coords x) ∈ S.carrier ↔ x ∈ flatHandle := by
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := hin.subset ⟨h, mem_image_of_mem _ hp⟩
          rwa [hφinj.mem_set_image, ← coords_image_flatHandle,
            coords.injective.mem_set_image] at this
        · exact (hin.symm.subset (mem_image_of_mem _
            (coords_image_flatHandle.subset (mem_image_of_mem _ h)))).1
      have h2 : φ (coords x) ∈ flat ↔ x ∈ Lasagna.flatDisc := by
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := hflat.subset ⟨mem_image_of_mem _ hp, h⟩
          rwa [hφinj.mem_set_image, ← coords_image_flatDisc,
            coords.injective.mem_set_image] at this
        · exact (hflat.symm.subset (mem_image_of_mem _
            (coords_image_flatDisc.subset (mem_image_of_mem _ h)))).2
      have hx : x ∉ Metric.ball (0 : E4) 1 := fun h =>
        hq (mem_image_of_mem _ (mem_image_of_mem _ h))
      have hn : 1 ≤ ‖x‖ := not_lt.1 fun h => hx (mem_ball_zero_iff.2 h)
      rw [h1, h2]
      exact mem_flatHandle_iff_of_half_le (by linarith)
    · exact ⟨fun h => (hout.subset ⟨h, hqc⟩).1, fun h => (hout.symm.subset ⟨h, hqc⟩).1⟩
  have hdiff : ∀ {s : Set E31}, s ⊆ S.surface ∪ Sl ∪ B →
      Lasagna.radialPoint '' s \ Lasagna.radialPoint '' B₀ =
        Lasagna.radialPoint '' (s \ B₀) := fun {s} hs => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨q, hq, rfl⟩, hn⟩
      exact mem_image_of_mem _ ⟨hq, fun h => hn (mem_image_of_mem _ h)⟩
    · rintro _ ⟨q, ⟨hq, hn⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hq, fun ⟨q', hq', e⟩ =>
        hn (hrpinj (Or.inr (hB₀B hq')) (hs hq) e ▸ hq')⟩
  refine ⟨b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hBimg]
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_ball_zero_iff, Lasagna.norm_radialPoint (by linarith [(hBtime q hq).1])]
    linarith [(hBtime q hq).2]
  · rw [hBimg]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    have := congrArg norm he
    rw [hE.1 p hp, Lasagna.norm_radialPoint (by linarith [(hBtime q hq).1]), norm_smul,
      Real.norm_of_nonneg (by norm_num)] at this
    nlinarith [(hBtime q hq).1, mem_closedBall_zero_iff.1 hp]
  · rw [hE.2, hBimg, himg hFh, ← hSB, hrpinj.image_inter (fun q h => Or.inl (Or.inl h))
      (fun q h => Or.inr h)]
  · rw [hcone, hBimg, himg hFd, ← hCB, hrpinj.image_inter (fun q h => Or.inl (Or.inr h))
      (fun q h => Or.inr h)]
  · rw [hE.2, hcone, himg hFopen, hdiff (fun q h => Or.inl (Or.inr h)),
      hdiff (fun q h => Or.inl (Or.inl h)), hSC]
  · have h0 : (coords 0 : E31) ∈ {p : E31 | ‖p.1‖ ≤ 1 ∧ p.1 2 = 0 ∧ p.2 = 0} := by
      simp
    obtain ⟨θ, hθ⟩ := hpar _ h0
    obtain ⟨t0, t1⟩ := htime 0 (mem_closedBall_self zero_le_one)
    rw [hb, map_zero]
    set t := (φ (coords 0)).2
    have hmono := levelRadius_strictMono (1 : ℝ)
    obtain ⟨y, hy, hye⟩ : ∃ y ∈ Ioo (0 : ℝ) 1, levelRadius 1 y = (1 + t) / 2 :=
      intermediate_value_Ioo zero_le_one (continuous_iff_continuousAt.2
        fun z => (hasDerivAt_levelRadius 1 z).continuousAt).continuousOn
        (by rw [levelRadius_one_zero, levelRadius_self]; exact ⟨by linarith, by linarith⟩)
    refine ⟨(orient a.2 y, parallelSign a.2 * θ), ⟨orient_mem_Ioo _ hy, mem_univ _⟩, ?_⟩
    show sweptPoint T 1 a.1 (straightCurve 1 a) (orient a.2 y, parallelSign a.2 * θ) =
      Lasagna.radialPoint (φ (coords 0))
    simp only [sweptPoint, straightCurve, orient_orient, one_mul, Lasagna.shellMap, hye,
      Lasagna.radialPoint, ← hθ]
    rfl

end FoamCat.KirbyColour

end
