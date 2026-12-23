/-
The faces of a trisection read on the boundary of the model of a piece.
-/
import Canon.Lemmas.HandleCalculus.AdaptedBall.Rays
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Boundary
import Canon.Lemmas.HandleCalculus.Trisection.Basic
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.TunnelFilling.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveInverse

/-!
# The faces of a piece on the boundary of its model

Pulled back by the map of the model onto a piece, each of the two faces of the piece is the image
of the standard handlebody under a local diffeomorphism into the boundary of the model: at the
surface the closing of the corner is linear on each half of the bounding hyperplane.

## Main results

* `HandleCalculus.PieceSplitting.exists_flattening`: the linear inverse of the closing on a face.
* `HandleCalculus.IsTrisection.exists_faceMap`: the handlebody in the boundary.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

open Trisection Trisection.SphereTrisection

namespace PieceSplitting

/-- The inverse of an injective local diffeomorphism is smooth on its range. -/
theorem contMDiffAt_invFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [Nonempty X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace H' Y] {e : X → Y} (he : IsLocalDiffeomorph I J ∞ e)
    (hi : Injective e) (x : X) : ContMDiffAt J I ∞ (invFun e) (e x) := by
  refine (he x).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(he x).localInverse_eventuallyEq_right] with y hy
  exact hi ((invFun_eq (f := e) (b := y) ⟨_, hy⟩).trans hy.symm)

/-- The directions of the two faces of a sector. -/
theorem exists_faceDir {c j : Fin 3} (hj : j ≠ c) : ∃ (u : EuclideanSpace ℝ (Fin 2)) (s : ℝ),
    (s = 1 ∨ s = -1) ∧ u 0 ^ 2 + u 1 ^ 2 = 1 ∧
      (∀ w, w ∈ sector c → w ∈ sector j → ∃ r : ℝ, 0 ≤ r ∧ w = r • u) ∧
      u 0 = Real.cos (2 * π * (c : ℝ) / 3 + (1 - s) * π / 3) ∧
      u 1 = Real.sin (2 * π * (c : ℝ) / 3 + (1 - s) * π / 3) := by
  have hn : ∀ d, rayDir d 0 ^ 2 + rayDir d 1 ^ 2 = 1 := fun d => by
    simp [rayDir, polar, Real.cos_sq_add_sin_sq]
  have hd : ∀ c d : Fin 3, d ≠ c → d = c + 2 ∨ d = c + 1 := by decide
  rcases hd c j hj with rfl | rfl
  · refine ⟨rayDir c, 1, .inl rfl, hn c, fun w h₁ h₂ => mem_ray.1 ⟨h₂, h₁⟩, ?_, ?_⟩ <;>
      simp [rayDir, polar, startAngle]
  · refine ⟨rayDir (c + 1), -1, .inr rfl, hn _, fun w h₁ h₂ => mem_ray.1 ⟨?_, h₂⟩, ?_, ?_⟩
    · rwa [show c + 1 + 2 = c by fin_cases c <;> rfl]
    all_goals
      fin_cases c <;> simp [rayDir, polar, startAngle]
      all_goals first
        | (congr 1; ring1)
        | (rw [show 2 * π * 2 / 3 + (1 + 1) * π / 3 = 2 * π by ring]; simp)

/-- On the face shared with another sector the closing of the straight angle has a linear inverse,
whose values lie in the bounding hyperplane, and is itself linear on these values. -/
theorem exists_flattening {c j : Fin 3} (hj : j ≠ c) :
    ∃ L Q : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      ContDiff ℝ ∞ L ∧ ContDiff ℝ ∞ Q ∧ ∀ v ∈ sectorBlock c, v ∈ sectorBlock j →
        L v 3 = 0 ∧ cornerMap c (L v) = v ∧ Q (L v) = v := by
  obtain ⟨u, s, hs, hu, huw, hu0, hu1⟩ := exists_faceDir hj
  refine ⟨fun v => !₂[v 0, v 1, s * (u 0 * v 2 + u 1 * v 3), 0],
    fun x => !₂[x 0, x 1, s * x 2 * u 0, s * x 2 * u 1], ?_, ?_, fun v hvc hvj => ?_⟩
  · exact contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
  · exact contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
  obtain ⟨r, hr, hw⟩ := huw _ hvc hvj
  have h2 : v 2 = r * u 0 := by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hw
  have h3 : v 3 = r * u 1 := by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hw
  have hval : u 0 * v 2 + u 1 * v 3 = r := by rw [h2, h3]; linear_combination r * hu
  simp only [hval]
  refine ⟨by simp, ?_, ?_⟩
  · have hpol : ‖(⟨s * r, 0⟩ : ℂ)‖ = r ∧ (r ≠ 0 →
        2 * Complex.arg ⟨s * r, 0⟩ / 3 = (1 - s) * π / 3) := by
      rw [show (⟨s * r, 0⟩ : ℂ) = ((s * r : ℝ) : ℂ) from Complex.ext (by simp) (by simp)]
      rcases hs with rfl | rfl
      · rw [one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
          Complex.arg_ofReal_of_nonneg hr]
        exact ⟨rfl, fun _ => by ring⟩
      · rw [neg_one_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hr]
        exact ⟨rfl, fun h => by
          rw [Complex.arg_ofReal_of_neg (by have := lt_of_le_of_ne hr (Ne.symm h); linarith)]
          ring⟩
    rcases eq_or_ne r 0 with h0 | h0
    · ext i
      fin_cases i <;> simp [cornerMap, h2, h3, h0, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
    · ext i
      fin_cases i <;> simp [cornerMap, hpol.1, hpol.2 h0, ← hu0, ← hu1, h2, h3]
  · have hss : s * (s * r) = r := by rcases hs with rfl | rfl <;> ring
    ext i
    fin_cases i <;> simp [hss, h2, h3]

end PieceSplitting

open PieceSplitting Manifold3

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M}

namespace IsTrisection

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- Near each point of a handlebody mapped into a face, the preimage in the model of the piece is
a smooth map, and a smooth map carries it back. -/
theorem exists_local_faceMap {c j : Fin 3} (hj : j ≠ c) {f : EuclideanSpace ℝ (Fin 4) → M}
    (hinj : InjOn f (Trisection.model (k c)))
    (hfl : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f
      (Trisection.model (k c) \ f ⁻¹' ⋂ c', T c'))
    (hcorner : ∀ q ∈ Trisection.model (k c), f q ∈ ⋂ c', T c' →
      ∃ a φ, IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = q ∧
        a ⁻¹' Trisection.model (k c) = {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 3} ∧
        IsTrisectionChart T φ ∧ ∀ x, 0 ≤ x 3 → f (a x) = φ (cornerMap c x))
    {hh : EuclideanSpace ℝ (Fin 3) → M} {U H : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hh' : ContMDiffOn (𝓡 3) (𝓡 4) ∞ hh U) (hHc : ∀ y ∈ H, hh y ∈ T c)
    (hHj : ∀ y ∈ H, hh y ∈ T j)
    {p : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4)} (hpc : ContinuousOn p H)
    (hp : ∀ y ∈ H, p y ∈ Trisection.model (k c) ∧ f (p y) = hh y)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ H) (hxU : x ∈ U) :
    ∃ (O : Set (EuclideanSpace ℝ (Fin 3))) (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
      (B : EuclideanSpace ℝ (Fin 4) → M),
      IsOpen O ∧ x ∈ O ∧ ContMDiffOn (𝓡 3) (𝓡 4) ∞ E O ∧ ContMDiffAt (𝓡 4) (𝓡 4) ∞ B (p x) ∧
        ∀ y ∈ O ∩ H, E y = p y ∧ B (p y) = hh y := by
  by_cases hs : f (p x) ∈ ⋂ c', T c'
  · obtain ⟨a, φ, ha, hal, ha0, hpre, ⟨hφ, hφl, hφT⟩, heq⟩ := hcorner _ (hp x hx).1 hs
    obtain ⟨L, Q, hL, hQ, hLQ⟩ := exists_flattening hj
    have hai : ∀ v, invFun a (a v) = v := leftInverse_invFun ha.injective
    have hφi : ∀ v, invFun φ (φ v) = v := leftInverse_invFun hφ.injective
    have hx0 : hh x = φ 0 := by
      have hc0 : cornerMap c (0 : EuclideanSpace ℝ (Fin 4)) = 0 := by
        ext i; fin_cases i <;> simp [cornerMap, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
      rw [← (hp x hx).2, ← ha0, heq 0 (by simp), hc0]
    refine ⟨U ∩ hh ⁻¹' range φ, fun y => a (L (invFun φ (hh y))),
      fun q => φ (Q (invFun a q)),
      hh'.continuousOn.isOpen_inter_preimage hU hφ.isOpen_range, ⟨hxU, 0, hx0.symm⟩, ?_, ?_,
      fun y ⟨⟨_, v, hv⟩, hy⟩ => ?_⟩
    · rintro y ⟨hyU, v, hv⟩
      have h₁ : ContMDiffAt (𝓡 3) (𝓡 4) ∞ (fun y => invFun φ (hh y)) y :=
        ((hv ▸ contMDiffAt_invFun hφl hφ.injective v : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (invFun φ) (hh y))).comp y
          (hh'.contMDiffAt (hU.mem_nhds hyU))
      exact (hal.contMDiff.contMDiffAt.comp y
        (hL.contMDiff.contMDiffAt.comp y h₁)).contMDiffWithinAt
    · rw [← ha0]
      exact hφl.contMDiff.contMDiffAt.comp _
        (hQ.contMDiff.contMDiffAt.comp _ (contMDiffAt_invFun hal ha.injective 0))
    · have hvc : v ∈ sectorBlock c := by rw [← hφT c, mem_preimage, hv]; exact hHc y hy
      have hvj : v ∈ sectorBlock j := by rw [← hφT j, mem_preimage, hv]; exact hHj y hy
      obtain ⟨h3, hcv, hQv⟩ := hLQ v hvc hvj
      have hmem : a (L v) ∈ Trisection.model (k c) := by
        rw [← mem_preimage, hpre]; exact h3.ge
      have hfa : f (a (L v)) = hh y := by rw [heq _ h3.ge, hcv, hv]
      have he : p y = a (L v) := hinj (hp y hy).1 hmem ((hp y hy).2.trans hfa.symm)
      show a (L (invFun φ (hh y))) = p y ∧ φ (Q (invFun a (p y))) = hh y
      rw [← hv, hφi, he, hai, hQv]
      exact ⟨rfl, rfl⟩
  · obtain ⟨Φ, hxΦ, hΦ⟩ := hfl ⟨p x, (hp x hx).1, hs⟩
    obtain ⟨W, hW, hWp⟩ := continuousOn_iff'.1 hpc Φ.source Φ.open_source
    refine ⟨U ∩ hh ⁻¹' Φ.target ∩ W, fun y => Φ.invFun (hh y), f,
      (hh'.continuousOn.isOpen_inter_preimage hU Φ.open_target).inter hW, ⟨⟨hxU, ?_⟩, ?_⟩, ?_,
      (Φ.contMDiffOn.congr hΦ).contMDiffAt (Φ.open_source.mem_nhds hxΦ),
      fun y ⟨⟨_, hyW⟩, hy⟩ => ⟨?_, (hp y hy).2⟩⟩
    · rw [mem_preimage, ← (hp x hx).2, hΦ hxΦ]; exact Φ.map_source hxΦ
    · exact (hWp.subset ⟨hxΦ, hx⟩).1
    · exact Φ.contMDiffOn_invFun.comp (hh'.mono fun y hy => hy.1.1) fun y hy => hy.1.2
    · have hyΦ : p y ∈ Φ.source := (hWp.superset ⟨hyW, hy⟩).1
      show Φ.invFun (hh y) = p y
      rw [← (hp y hy).2, hΦ hyΦ]
      exact Φ.left_inv hyΦ

/-- The preimage in the model of a handlebody smoothly embedded in a face of the piece is the
image of the standard handlebody under a local diffeomorphism into the boundary of the model. -/
theorem exists_faceMap (h : IsTrisection g k T) {c j : Fin 3} (hj : j ≠ c)
    {f : EuclideanSpace ℝ (Fin 4) → M} (hfs : ContinuousOn f (Trisection.model (k c)))
    (hinj : InjOn f (Trisection.model (k c))) (he : f '' Trisection.model (k c) = T c)
    (hfl : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f
      (Trisection.model (k c) \ f ⁻¹' ⋂ c', T c'))
    (hcorner : ∀ q ∈ Trisection.model (k c), f q ∈ ⋂ c', T c' →
      ∃ a φ, IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = q ∧
        a ⁻¹' Trisection.model (k c) = {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 3} ∧
        IsTrisectionChart T φ ∧ ∀ x, 0 ≤ x 3 → f (a x) = φ (cornerMap c x))
    {hh : EuclideanSpace ℝ (Fin 3) → M} {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hHU : smoothHandlebody g ⊆ U) (hh' : ContMDiffOn (𝓡 3) (𝓡 4) ∞ hh U)
    (himm : ∀ x ∈ smoothHandlebody g, Injective (mfderiv (𝓡 3) (𝓡 4) hh x))
    (hhinj : InjOn hh (smoothHandlebody g))
    (himg : hh '' smoothHandlebody g = T c ∩ T j) :
    ∃ G : EuclideanSpace ℝ (Fin 3) → (boundary (k c)).carrier,
      IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ G (smoothHandlebody g) ∧
        InjOn G (smoothHandlebody g) ∧ ∀ x ∈ smoothHandlebody g, f (incl (G x)) = hh x := by
  classical
  set H := smoothHandlebody g
  have hHc : ∀ y ∈ H, hh y ∈ T c := fun y hy => (himg.subset ⟨y, hy, rfl⟩).1
  have hHj : ∀ y ∈ H, hh y ∈ T j := fun y hy => (himg.subset ⟨y, hy, rfl⟩).2
  set p : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) :=
    fun y => invFunOn f (Trisection.model (k c)) (hh y)
  have hp : ∀ y ∈ H, p y ∈ Trisection.model (k c) ∧ f (p y) = hh y := fun y hy =>
    invFunOn_pos (he.symm ▸ hHc y hy : hh y ∈ f '' Trisection.model (k c))
  have hpc : ContinuousOn p H :=
    (Jordan.continuousOn_invFunOn (Model.isCompact_model _) hfs hinj).comp
      (hh'.continuousOn.mono hHU) fun y hy => he.symm ▸ hHc y hy
  have hpb : ∀ y ∈ H, p y ∈ range (incl (k := k c)) := fun y hy => by
    rw [range_incl, h.mem_frontier_model_iff hfs hinj he hfl hcorner (hp y hy).1, (hp y hy).2]
    have hd : ∀ c d : Fin 3, d ≠ c → d = c + 1 ∨ d = c + 2 := by decide
    rcases hd c j hj with e | e <;> rw [e] at hHj
    exacts [Or.inl (hHj y hy), Or.inr (hHj y hy)]
  choose O E B hO hxO hE hB hEB using fun (x : H) =>
    exists_local_faceMap hj hinj hfl hcorner hU hh' hHc hHj hpc hp x.2 (hHU x.2)
  have hHcl : IsClosed H := isClosed_smoothHandlebody g
  -- one smooth map into four-space
  let t : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 4)) :=
    fun y => if y ∈ H then {p y} else univ
  obtain ⟨F, hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡 3) (n := ⊤) (t := t)
    (fun y => by simp only [t]; split_ifs <;> [exact convex_singleton _; exact convex_univ])
    fun y => by
      by_cases hy : y ∈ H
      · refine ⟨O ⟨y, hy⟩, (hO _).mem_nhds (hxO ⟨y, hy⟩), E ⟨y, hy⟩, hE _, fun z hz => ?_⟩
        simp only [t]
        split_ifs with hzH
        · exact (hEB _ z ⟨hz, hzH⟩).1
        · trivial
      · refine ⟨Hᶜ, hHcl.isOpen_compl.mem_nhds hy, fun _ => 0, contMDiffOn_const, fun z hz => ?_⟩
        simp [t, show z ∉ H from hz]
  have hFp : ∀ y ∈ H, F y = p y := fun y hy => by simpa [t, hy] using hF y
  obtain ⟨col, hcol, hcoli, hcol0, -⟩ := exists_collar (k c)
  set G : EuclideanSpace ℝ (Fin 3) → (boundary (k c)).carrier := fun y => (invFun col (F y)).1
  have hGincl : ∀ y ∈ H, incl (G y) = p y := fun y hy => by
    obtain ⟨b, hb⟩ := hpb y hy
    show incl (invFun col (F y)).1 = p y
    rw [hFp y hy, ← hb, show incl b = col (b, 0) from (hcol0 b).symm, leftInverse_invFun hcoli]
    exact (hcol0 b).symm
  have hGf : ∀ y ∈ H, f (incl (G y)) = hh y := fun y hy => by rw [hGincl y hy, (hp y hy).2]
  refine ⟨G, fun ⟨x, hx⟩ => ?_, fun a ha b hb hab => hhinj ha hb (by
    rw [← hGf a ha, ← hGf b hb, hab]), hGf⟩
  have hrange : ∀ᶠ y in 𝓝 x, F y ∈ range col := by
    refine F.contMDiff.continuous.continuousAt.eventually_mem
      (hcol.isOpen_range.mem_nhds ?_)
    obtain ⟨b, hb⟩ := hpb x hx
    exact ⟨(b, 0), by rw [hcol0, hb, hFp x hx]⟩
  have hG : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) (𝓡 3) ∞ G y := hrange.mono fun y ⟨z, hz⟩ => by
    have hinv : ContMDiffAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) ∞ (invFun col) (F y) := by
      rw [← hz]
      exact contMDiffAt_invFun hcol hcoli z
    exact contMDiffAt_fst.comp y (hinv.comp y F.contMDiff.contMDiffAt)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hG ?_
  -- the differential is injective, since a smooth map carries `incl ∘ G` to `hh`
  let χ := chartAt (EuclideanSpace ℝ (Fin 4)) (hh x)
  set P := (B ⟨x, hx⟩) ∘ incl ∘ G
  have hχ : ContMDiffAt (𝓡 4) (𝓡 4) ∞ χ (hh x) :=
    contMDiffOn_chart.contMDiffAt (χ.open_source.mem_nhds (mem_chart_source _ _))
  have hhx : ContMDiffAt (𝓡 3) (𝓡 4) ∞ hh x := hh'.contMDiffAt (hU.mem_nhds (hHU hx))
  have hPx : P x = hh x := by
    show B _ (incl (G x)) = _
    rw [hGincl x hx]
    exact (hEB ⟨x, hx⟩ x ⟨hxO _, hx⟩).2
  have hBx : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (B ⟨x, hx⟩) (incl (G x)) := by
    rw [hGincl x hx]; exact hB ⟨x, hx⟩
  have hP : ContMDiffAt (𝓡 3) (𝓡 4) ∞ P x :=
    hBx.comp x (contMDiff_incl.contMDiffAt.comp x hG.self_of_nhds)
  have hA := (hχ.comp x hhx).contDiffAt
  have hA' : ContDiffAt ℝ ∞ (χ ∘ P) x := ((hPx ▸ hχ : ContMDiffAt (𝓡 4) (𝓡 4) ∞ χ (P x)).comp x hP
    ).contDiffAt
  have : (𝓝[interior H] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (TunnelFilling.subset_closure_interior_smoothHandlebody g hx)
  have hd : fderiv ℝ (χ ∘ hh) x = fderiv ℝ (χ ∘ P) x := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (((hA.fderiv_right (m := 0) (by simp)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      (((hA'.fderiv_right (m := 0) (by simp)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      (f := fderiv ℝ (χ ∘ hh)) (g := fderiv ℝ (χ ∘ P)) (l := 𝓝[interior H] x) ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hO ⟨x, hx⟩).mem_nhds (hxO ⟨x, hx⟩))] with y hyi hyO
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(isOpen_interior.inter (hO ⟨x, hx⟩)).mem_nhds ⟨hyi, hyO⟩] with z hz
    show χ (hh z) = χ (B _ (incl (G z)))
    rw [hGincl z (interior_subset hz.1), (hEB ⟨x, hx⟩ z ⟨hz.2, interior_subset hz.1⟩).2]
  have hinjd : Injective (mfderiv (𝓡 3) (𝓡 3) G x) := by
    intro v w hvw
    refine himm x hx (((mdifferentiable_chart (hh x)).mfderiv_injective
      (mem_chart_source _ (hh x))) ?_)
    have e₁ := fun v => DFunLike.congr_fun (mfderiv_comp (I := 𝓡 3) x
      (hχ.mdifferentiableAt (by simp)) (hhx.mdifferentiableAt (by simp))) v
    have e₂ := fun v => DFunLike.congr_fun (mfderiv_comp (I := 𝓡 3) x
      (((hPx ▸ hχ : ContMDiffAt (𝓡 4) (𝓡 4) ∞ χ (P x)).comp (incl (G x)) hBx).mdifferentiableAt
        (by simp))
      ((contMDiff_incl.contMDiffAt.comp x hG.self_of_nhds).mdifferentiableAt (by simp))) v
    have e₃ := fun v => DFunLike.congr_fun (mfderiv_comp (I := 𝓡 3) x
      (contMDiff_incl.mdifferentiable (by simp) (G x))
      (hG.self_of_nhds.mdifferentiableAt (by simp))) v
    rw [mfderiv_eq_fderiv] at e₁
    have key : ∀ v, mfderiv (𝓡 4) (𝓡 4) χ (hh x) (mfderiv (𝓡 3) (𝓡 4) hh x v) =
        mfderiv (𝓡 4) (𝓡 4) (χ ∘ B ⟨x, hx⟩) (incl (G x))
          (mfderiv (𝓡 3) (𝓡 4) incl (G x) (mfderiv (𝓡 3) (𝓡 3) G x v)) := fun v => by
      refine (e₁ v).symm.trans ?_
      rw [hd, ← mfderiv_eq_fderiv]
      exact (e₂ v).trans (congrArg _ (e₃ v))
    rw [key v, key w, hvw]
  exact ⟨hinjd, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓡 3) (𝓡 3) G x).toLinearMap) rfl).1 hinjd⟩

end IsTrisection

end HandleCalculus

end
