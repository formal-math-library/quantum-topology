/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.EdgeLegs
import Canon.Lemmas.FurtherTheorems.SLnInjective.EdgeLift
import Canon.Lemmas.FurtherTheorems.SLnInjective.LegCurve
import Canon.Lemmas.FurtherTheorems.SLnInjective.RowMoves

/-!
# Webs with level legs at a wall have windows

If the edges of a web run, near some of its ends on a wall, along level legs in a half-box, and meet
it there only, then the web has windows in which other tangles can be plugged in.

## Main results

* `FurtherTheorems.SLnInjective.HasEnds.exists_isBase`: the windows.
-/

open Set Real Skein Skein.KRel Skein.WallTangle Skein.WebPicture
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

section Oriented

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A pair whose direction is reversed if `b` is in the set with the direction `!b`. -/
theorem mk_mem_oriented {A : Set (TangentPair J M)} {b : Bool} {p : M} {v w : TangentSpace J p}
    (h : (⟨p, v, w⟩ : TangentPair J M) ∈ A) :
    (⟨p, (bif b then (-1 : ℝ) else 1) • v, w⟩ : TangentPair J M) ∈ oriented (!b) A := by
  cases b
  · show (⟨p, (1 : ℝ) • v, w⟩ : TangentPair J M) ∈ A
    rwa [one_smul]
  · show (⟨p, -((-1 : ℝ) • v), w⟩ : TangentPair J M) ∈ A
    rwa [neg_smul, one_smul, neg_neg]

end Oriented

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n m : ℕ} {κ : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The points of a level leg. -/
theorem proj_legCurve (y h u : ℝ) : (legCurve ψ f y h u).proj =
    Prod.map ψ f (halfPoint (4 * u) y, h * smoothTransition (5 / 2 - 4 * u)) := by
  have h1 : stagePoint (fun _ => y) (fun _ => h) y (4 * u) =
      (!₂[4 * u, y], h * smoothTransition (5 / 2 - 4 * u)) := by
    simp [stagePoint, stageY, stageH]
  exact congrArg (fun q => Prod.map ψ f (modelPoint q)) h1

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The end of a level leg. -/
theorem proj_legCurve_zero (y h : ℝ) :
    (legCurve ψ f y h 0).proj = Prod.map ψ f (halfPoint 0 y, h) := by
  rw [proj_legCurve, mul_zero, sub_zero, smoothTransition.one_of_one_le (by norm_num), mul_one]

/-- **Windows at level legs.**  Near some of its ends on a wall the web runs along level legs in the
coordinates of a half-box, and it meets the half-box there only. -/
theorem HasEnds.exists_isBase [T2Space S] {W : FramedWeb (𝓡∂ 2) S n} {p : Fin m ⊕ κ → S × ℝ}
    {d : Fin m ⊕ κ → Bool} (h : HasEnds W p d) (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f)
    {line g : Fin m → ℝ} (hl : ∀ i, |line i| ≤ 3) (hg : ∀ i, |g i| ≤ 3) {T : ℝ} (hT : 1 < T)
    (hleg : ∀ i, p (.inl i) = Prod.map ψ f (halfPoint 0 (line i), g i))
    (hsub : ∀ i, oriented (d (.inl i))
      (framedPoints (legCurve ψ f (line i) (g i)) (Icc 0 T)) ⊆ W.frames)
    (hver : ∀ i, ∀ u ∈ Ioc 0 T, (legCurve ψ f (line i) (g i) u).proj ∉ W.vertices)
    (hinj : ∀ i i', ∀ u ∈ Icc 0 T, ∀ u' ∈ Icc 0 T, (legCurve ψ f (line i) (g i) u).proj =
      (legCurve ψ f (line i') (g i') u').proj → i = i')
    (hbox : ∀ y ∈ box, Prod.map ψ f (modelPoint y) ∈ W.carrier → ∃ i,
      (legCurve ψ f (line i) (g i) (y.1 0 / 4)).proj = Prod.map ψ f (modelPoint y))
    (hout : ∀ j, connectedComponentIn ((𝓡∂ 2).boundary S) (p (.inr j)).1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) → (p (.inr j)).2 ∉ f '' Icc (-3) 3) :
    ∃ (nC nE : ℕ) (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Fin nE → Bool → Fin n)
      (loc : Fin m → Fin nE × Bool) (δ : Fin m → ℝ) (x : κ → Fin nE × Bool),
      IsBase o ψ f n c e loc δ line ∧ W.frames = webFrames c e ∧ W.vertices = webVertices e ∧
      W.states = webStates e s ∧ Function.Injective (Sum.elim loc x) ∧
      range (Sum.elim loc x) = {y | (endFrame e y).proj.1 ∈ (𝓡∂ 2).boundary S} ∧
      (∀ i, (endFrame e (Sum.elim loc x i)).proj = p i ∧ d i = !(Sum.elim loc x i).2) ∧
      ∀ (st : Fin m → Fin n) (j : Fin nE), EqOn (windowEdge ψ f e loc δ
        (levelTangle (fun i => (loc i).2) line line g st) j) (e j) (Icc 0 1) := by
  obtain ⟨nC, nE, c, e, s, x, hp, hWf, hWv, hWs, hx, hr, hxe⟩ := id h
  have hT0 : 0 < T := one_pos.trans hT
  set F : Fin m → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
    fun i => legCurve ψ f (line i) (g i) with hF
  have hframed : ∀ i, IsFramedCurve (F i) (Icc 0 T) := fun i =>
    isFramedCurve_legCurve hψ hf _ _ hT0
  have hstart : ∀ i, (F i 0).proj = p (.inl i) := fun i =>
    (proj_legCurve_zero _ _).trans (hleg i).symm
  have hint : ∀ i, ∀ u ∈ Ioc (0 : ℝ) T, (F i u).proj.1 ∈ (𝓡∂ 2).interior S ∧
      (F i u).proj ∉ webVertices e := fun i u hu => by
    refine ⟨((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun h3 => ?_,
      hWv ▸ hver i u hu⟩
    have h2 : (4 * u : ℝ) = 0 := (wallChart_mem_boundary_iff (f := f) hψ
      (x := stagePoint (fun _ => line i) (fun _ => g i) (line i) (4 * u))
      (show 0 ≤ 4 * u by linarith [hu.1])).1 h3
    linarith [hu.1]
  have hmem : ∀ i, ∀ u ∈ Icc (0 : ℝ) T, (⟨(F i u).proj, (bif (x (.inl i)).2 then (-1 : ℝ)
      else 1) • curveVelocity (F i) (Icc 0 T) u, (F i u).2⟩ :
        TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ webFrames c e := fun i u hu => by
    have h1 := hsub i
    rw [(hxe (.inl i)).2, hWf] at h1
    exact h1 (mk_mem_oriented (self_mem_framedPoints (F i) hu))
  have hup : ∀ i, ∃ r : ℝ, @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (F i 0).2 (0, r) := fun i =>
    ⟨_, mfderiv_vertical ((contMDiff_wallChart hψ hf).mdifferentiableAt (by simp))
      (fun _ => rfl) (hf.1.differentiable (by simp) _).hasDerivAt⟩
  have hb : ∀ i, (endFrame e (x i)).proj.1 ∈ (𝓡∂ 2).boundary S := fun i =>
    hr.subset (mem_range_self i)
  choose ρ β γ hρ hρ' hρ0 hρ1 hβ hγ hγ0 hlift using fun i => exists_depth_lift hp hT0 (hframed i)
    ((hstart i).trans (hxe (.inl i)).1.symm) (hb _) (hint i) (hmem i) (hup i)
  have hdisj : ∀ i i', i ≠ i' → (x (.inl i)).1 = (x (.inl i')).1 →
      ρ i T + ρ i' T < 1 := fun i i' hne he => by
    by_contra! h1
    have h2 : (x (.inl i')).2 = !(x (.inl i)).2 := by
      rw [Bool.eq_not]
      exact fun h2 => hne (Sum.inl_injective (hx (Prod.ext he h2.symm)))
    obtain ⟨u, hu, hρu⟩ := intermediate_value_Icc hT0.le (hρ i).continuousOn
      (show 1 - ρ i' T ∈ Icc _ _ from ⟨by rw [hρ0]; linarith [hρ1 i'], by linarith⟩)
    refine hne (hinj i i' u hu T ⟨hT0.le, le_rfl⟩ ?_)
    refine (hlift i u hu).2.1.trans (Eq.trans ?_ (hlift i' T ⟨hT0.le, le_rfl⟩).2.1.symm)
    rw [hρu, he, h2]
    congr 2
    cases (x (.inl i)).2 <;> simp [depth]
  obtain ⟨e', hp', hf₁, hend, hedge⟩ := exists_eq_legs hp (loc := fun i => x (.inl i))
    (hx.comp Sum.inl_injective) (fun i => hb _) hT hρ hρ' hρ0 hρ1 hdisj hβ hγ hlift hγ0
  have hver' : webVertices e' = webVertices e := by simp only [webVertices, hend]
  have hcar : ∀ q ∈ W.carrier, ∀ y ∈ box, q = Prod.map ψ f (modelPoint y) →
      ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, depth (x (.inl i)).2 t ≤ 3 / 16 ∧
        (e' (x (.inl i)).1 t).proj = q := by
    rintro _ hq y hy rfl
    obtain ⟨i, hi⟩ := hbox y hy hq
    have h3 := abs_le.1 (hy.2.1 0)
    have h4 := hy.1
    have hdd : depth (x (.inl i)).2 (depth (x (.inl i)).2 (y.1 0 / 16)) = y.1 0 / 16 := by
      cases (x (.inl i)).2 <;> simp [depth]
    have ht : depth (x (.inl i)).2 (y.1 0 / 16) ∈ Icc (0 : ℝ) 1 := by
      cases (x (.inl i)).2 <;> simp only [depth, cond_true, cond_false] <;> constructor <;> linarith
    refine ⟨i, _, ht, by rw [hdd]; linarith, ?_⟩
    rw [hedge i _ ht (by rw [hdd]; linarith), hdd, show 4 * (y.1 0 / 16) = y.1 0 / 4 by ring]
    exact hi
  have hcar' : W.carrier = Sigma.fst '' webFrames c e' := by rw [FramedWeb.carrier, hWf, hf₁]
  have hcarj : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e' j t).proj ∈ W.carrier := fun j t ht =>
    hcar' ▸ (mem_fst_image_webFrames c e').2 j t ht
  have hcari : ∀ i t, (c i t).proj ∈ W.carrier := fun i t =>
    hcar' ▸ (mem_fst_image_webFrames c e').1 i t
  have hbd : ∀ i t, t = 0 ∨ t = 1 → depth (x (.inl i)).2 t ≤ 3 / 16 →
      (e' (x (.inl i)).1 t).proj.1 ∈ (𝓡∂ 2).boundary S := fun i t ht hd' => by
    have h1 : t = endTime (x (.inl i)).2 := by
      cases hbx : (x (.inl i)).2 <;> rw [hbx] at hd' <;> rcases ht with rfl | rfl <;>
        simp [depth, endTime] at hd' ⊢ <;> norm_num at hd'
    rw [h1]
    show (endFrame e' (x (.inl i))).proj.1 ∈ _
    rw [hend]
    exact hb _
  have hB : IsBase o ψ f n c e' (fun i => x (.inl i)) (fun _ => 1 / 4) line := by
    refine ⟨hp', hψ, hf, hx.comp Sum.inl_injective, fun _ => by norm_num, fun _ => by norm_num,
      fun i t ht h1 h2 => ?_, fun j t ht y hy he => ?_, fun i => ?_, fun i t y hy he => ?_,
      fun z hz hzb hzc => ?_⟩
    · rw [hedge i t ht h2, div_eq_mul_inv, show ((1 : ℝ) / 4)⁻¹ = 4 by norm_num, mul_comm _ (4 : ℝ)]
      exact legCurve_of_le (by linarith)
    · obtain ⟨i, t', ht', hd', he'⟩ := hcar _ (hcarj j t ht) y hy he
      obtain ⟨rfl, rfl⟩ | ⟨h1, -, h2⟩ := hp'.2.2.2.2.1 _ _ t' ht' t ht he'
      · exact ⟨i, _, rfl, by linarith⟩
      · exact (disjoint_left.1 ModelWithCorners.disjoint_interior_boundary h2
          (hbd i t' h1 hd')).elim
    · refine ⟨(!₂[0, line i], g i), ⟨le_rfl, fun k => ?_, hg i⟩,
        (hend _).trans ((hxe _).1.trans (hleg i))⟩
      fin_cases k
      · simp
      · exact hl i
    · obtain ⟨i', t', ht', -, he'⟩ := hcar _ (hcari i t) y hy he
      exact hp'.2.2.2.1 i _ t t' ht' he'.symm
    · rw [hend] at hzb hzc ⊢
      obtain ⟨k | k, rfl⟩ := hr.superset hzb
      · exact absurd rfl (hz k)
      rw [(hxe _).1] at hzc ⊢
      exact hout k hzc
  have hx' : Sum.elim (fun i => x (.inl i)) (fun j => x (.inr j)) = x := Sum.elim_comp_inl_inr x
  refine ⟨nC, nE, c, e', s, fun i => x (.inl i), fun _ => 1 / 4, fun j => x (.inr j), hB,
    hWf.trans hf₁.symm, hWv.trans hver'.symm, hWs.trans (funext fun l => ?_), hx' ▸ hx, ?_, ?_,
    fun st j t ht => ?_⟩
  · simp only [webStates, hend]
  · rw [hx', hr]
    simp only [hend]
  · rw [hx']
    exact fun i => ⟨(hend _).trans (hxe i).1, (hxe i).2⟩
  · by_cases hw : ∃ i, ∃ b, x (.inl i) = (j, b) ∧ depth b t ≤ 1 / 4
    · obtain ⟨i, b, hl, hd'⟩ := hw
      obtain ⟨rfl, rfl⟩ : j = (x (.inl i)).1 ∧ b = (x (.inl i)).2 := by simp [hl]
      refine (hB.windowEdge_of_le hd').trans ?_
      rw [pieceCurve_levelTangle, depth_windowTime (by norm_num), hedge i t ht hd', div_eq_mul_inv,
        show ((1 : ℝ) / 4)⁻¹ = 4 by norm_num, mul_comm _ (4 : ℝ)]
    · exact dif_neg hw

end FurtherTheorems.SLnInjective
