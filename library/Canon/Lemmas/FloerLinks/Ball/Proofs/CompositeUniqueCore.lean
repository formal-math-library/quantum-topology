/-
Two straightened unions of surfaces across the unit sphere are isotopic.
-/
import Canon.Lemmas.FloerLinks.Ball.CompositeUniqueFlat
import Canon.Lemmas.FloerLinks.Ball.CompositeUniqueFrames
import Canon.Lemmas.FloerLinks.Ball.SphereGerm
import Canon.Lemmas.FoamCategories.Ball.ShellTwist
import Canon.Lemmas.FoamCategories.Ball.Witnesses.StraightFraming

/-!
# Isotopy of two straightened unions

Two surfaces of four-space are unions of the same two pieces, one outside and one inside the unit
sphere, moved by isotopies that fix the sphere.  When both are smooth and transverse to the
sphere, an isotopy carries one to the other with its orientation, and with its framing if the two
pieces have framings that are tangent to the sphere there and fit together in both unions.

## Main results

* `FloerLinks.LinkedBall.norm_lt_one_iff_of_fixed`: a family fixing the sphere keeps the sides.
* `FloerLinks.LinkedBall.exists_family_carrying`: the isotopy between the two unions.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Metric Set Function Filter Manifold Module FoamCat

noncomputable section

namespace FloerLinks.LinkedBall

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The map induced on pairs of tangent vectors. -/
abbrev frameMap {E E' H H' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    (I' : ModelWithCorners ℝ E' H') [TopologicalSpace M'] [ChartedSpace H' M'] (f : M → M') :
    TangentBundle I M × TangentBundle I M → TangentBundle I' M' × TangentBundle I' M' :=
  Prod.map (tangentMap I I' f) (tangentMap I I' f)

section OrientedSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] (S : OrientedSurface I W)

/-- The two vectors of a frame of a surface sit at one point, and it is on the surface. -/
theorem proj_of_mem_frames {q : TangentBundle I W × TangentBundle I W} (hq : q ∈ S.frames) :
    q.2.proj = q.1.proj ∧ q.1.proj ∈ S.carrier := by
  obtain ⟨T, _, _, _, _, _, oT, ι, -, -, -, h1, -, h3⟩ := S.exists_parametrization'
  rw [h3] at hq
  obtain ⟨s, b, -, rfl⟩ := hq
  exact ⟨rfl, h1 ▸ mem_range_self s⟩

/-- Every point of a surface carries a frame. -/
theorem exists_mem_frames {x : W} (hx : x ∈ S.carrier) : ∃ q ∈ S.frames, q.1.proj = x := by
  obtain ⟨T, _, _, _, _, _, oT, ι, -, -, -, h1, -, h3⟩ := S.exists_parametrization'
  rw [h1] at hx
  obtain ⟨s, rfl⟩ := hx
  let e : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [h3]
  exact ⟨_, ⟨s, e.adjustToOrientation _, Basis.orientation_adjustToOrientation _ _, rfl⟩, rfl⟩

end OrientedSurface

variable {O : Set E4} {A : ℝ → E4 → E4}

/-- A family which fixes the unit sphere keeps its two sides. -/
theorem norm_lt_one_iff_of_fixed (hA : IsSupportedFamily O A)
    (hAf : ∀ t, ∀ u ∈ sphere (0 : E4) 1, A t u = u) (t : ℝ) (x : E4) :
    (‖A t x‖ < 1 ↔ ‖x‖ < 1) ∧ (‖A t x‖ ≤ 1 ↔ ‖x‖ ≤ 1) := by
  by_cases h1 : ‖x‖ = 1
  · rw [hAf t x (mem_sphere_zero_iff_norm.2 h1)]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hne : ∀ s, ‖A s x‖ ≠ 1 := fun s hs => h1 (by
    have e : A s (A s x) = A s x := hAf s _ (mem_sphere_zero_iff_norm.2 hs)
    rwa [(hA.bijective s).1 e] at hs)
  have hc : Continuous fun s => ‖A s x‖ :=
    (hA.1.comp (contDiff_id.prodMk contDiff_const)).continuous.norm
  have key : ‖A t x‖ < 1 ↔ ‖x‖ < 1 := by
    rcases lt_trichotomy ‖x‖ 1 with h | h | h
    · refine iff_of_true ?_ h
      by_contra hle
      obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc
        ⟨0, show ‖A 0 x‖ ≤ 1 by rw [hA.2.1]; exact h.le⟩
        ⟨t, show 1 ≤ ‖A t x‖ from not_lt.1 hle⟩
      exact hne s hs
    · exact absurd h h1
    · refine iff_of_false ?_ (not_lt.2 h.le)
      intro hlt
      obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc
        ⟨t, show ‖A t x‖ ≤ 1 from hlt.le⟩ ⟨0, show 1 ≤ ‖A 0 x‖ by rw [hA.2.1]; exact h.le⟩
      exact hne s hs
  exact ⟨key, by rw [le_iff_lt_or_eq, le_iff_lt_or_eq, key, or_iff_left (hne t), or_iff_left h1]⟩

/-- A map which fixes the unit sphere fixes the vectors that are tangent to it. -/
theorem tangentMap_eq_self {f : E4 → E4} (hf : Differentiable ℝ f)
    (hfix : ∀ u ∈ sphere (0 : E4) 1, f u = u) {v : TangentBundle (𝓡 4) E4} (hv : ‖v.proj‖ = 1)
    (hvt : ⟪v.proj, (v.2 : E4)⟫ = 0) : tangentMap (𝓡 4) (𝓡 4) f v = v := by
  refine Bundle.TotalSpace.ext (hfix _ (mem_sphere_zero_iff_norm.2 hv)) (heq_of_eq ?_)
  rw [tangentMap, mfderiv_eq_fderiv]
  exact Lasagna.fderiv_eq_self_of_eventually_fix_sphere (hf _) (.of_forall hfix) hv hvt

/-- A diffeomorphism fixing the sphere sends a vector transverse to it to such a vector. -/
theorem inner_fderiv_ne_zero (hA : IsSupportedFamily O A)
    (hAf : ∀ t, ∀ u ∈ sphere (0 : E4) 1, A t u = u) (t : ℝ) {x v : E4} (hx : ‖x‖ = 1)
    (hv : ⟪x, v⟫ ≠ 0) : ⟪x, fderiv ℝ (A t) x v⟫ ≠ 0 := fun h0 =>
  hv ((hA.bijective_fderiv t x).1 (Lasagna.fderiv_eq_self_of_eventually_fix_sphere
    ((hA.contDiff t).differentiable (by simp) x) (.of_forall (hAf t)) hx h0) ▸ h0)

/-- The vectors of a moved set that sit on the unit sphere are those of the set. -/
theorem mem_image_tangentMap_iff (hA : IsSupportedFamily O A)
    (hAf : ∀ t, ∀ u ∈ sphere (0 : E4) 1, A t u = u) {N : Set (TangentBundle (𝓡 4) E4)}
    (hNt : ∀ v ∈ N, ‖v.proj‖ = 1 → ⟪v.proj, (v.2 : E4)⟫ = 0) {v : TangentBundle (𝓡 4) E4}
    (hv : ‖v.proj‖ = 1) : v ∈ tangentMap (𝓡 4) (𝓡 4) (A 1) '' N ↔ v ∈ N := by
  have hd := (hA.contDiff 1).differentiable (by simp)
  refine ⟨?_, fun h => ⟨v, h, tangentMap_eq_self hd (hAf 1) hv (hNt v h hv)⟩⟩
  rintro ⟨w, hw, rfl⟩
  have e := (hA.bijective 1).1 (hAf 1 _ (mem_sphere_zero_iff_norm.2 hv))
  have h1 : ‖w.proj‖ = 1 := (congrArg norm e).symm.trans hv
  rwa [tangentMap_eq_self hd (hAf 1) h1 (hNt w hw h1)]

variable {n : ℕ} {c : Fin n → ℝ → E4}

/-- A union of moved pieces is straightened near the sphere away from the set `P`, with its framing
if it has one. -/
theorem exists_union_straightening {P Sg Sf : Set E4}
    {Fg Ff : Set (TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4)}
    (hO : IsOpen O) (hBO : closedBall (0 : E4) 1 ⊆ O) (hP : IsCompact P)
    (hP1 : ∀ x ∈ P, ‖x‖ < 1) (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hper : ∀ i, Periodic (c i) (2 * Real.pi)) (hne : ∀ i t, deriv (c i) t ≠ 0)
    (hcinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hL : (Sg ∪ Sf) ∩ sphere 0 1 = ⋃ i, range (c i))
    (htr : ∀ x ∈ ⋃ i, range (c i), ∃ p ∈ Fg, p.1.proj = x ∧ ⟪x, (p.1.2 : E4)⟫ ≠ 0)
    {A B : ℝ → E4 → E4} (hA : IsSupportedFamily O A) (hB : IsSupportedFamily O B)
    (hAf : ∀ t, ∀ u ∈ sphere (0 : E4) 1, A t u = u)
    (hBf : ∀ t, ∀ u ∈ sphere (0 : E4) 1, B t u = u) {S : OrientedSurface (𝓡 4) E4}
    (hS : S.carrier = A 1 '' Sg ∪ B 1 '' Sf)
    (hSF : S.frames = frameMap (𝓡 4) (𝓡 4) (A 1) '' Fg ∪ frameMap (𝓡 4) (𝓡 4) (B 1) '' Ff)
    (hSb : Disjoint S.boundary (sphere 0 1)) {N : Set (TangentBundle (𝓡 4) E4)}
    (hNt : ∀ v ∈ N, ‖v.proj‖ = 1 → ⟪v.proj, (v.2 : E4)⟫ = 0)
    (hNF : N = ∅ ∨ ∃ F : Lasagna.Surface (𝓡 4) E4,
      F.carrier = S.carrier ∧ F.frames = S.frames ∧ F.normal = N) :
    ∃ R : ℝ → E4 → E4, IsSupportedFamily (O \ P) R ∧
      (∀ t, ∀ u ∈ sphere (0 : E4) 1, R t u = u) ∧
      (∀ t x, ‖R t x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧ ∃ a ∈ Ioo (0 : ℝ) 1, (∀ x : E4, |‖x‖ - 1| < a →
        (x ∈ R 1 '' S.carrier ↔ ‖x‖⁻¹ • x ∈ ⋃ i, range (c i))) ∧
        IsStraight (tangentMap (𝓡 4) (𝓡 4) (R 1) '' N) a := by
  obtain ⟨T, _, _, _, _, _, oT, ι, hι, hinj, hd, h1, h2, h3⟩ := S.exists_parametrization'
  have hfix : ∀ (F : ℝ → E4 → E4) (X : Set E4), IsSupportedFamily O F →
      (∀ t, ∀ u ∈ sphere (0 : E4) 1, F t u = u) → F 1 '' X ∩ sphere 0 1 = X ∩ sphere 0 1 :=
    fun F X hF hFf => by
      ext x
      refine ⟨?_, fun h => ⟨⟨x, h.1, hFf 1 x h.2⟩, h.2⟩⟩
      rintro ⟨⟨y, hy, rfl⟩, hs⟩
      have e : F 1 y = y := (hF.bijective 1).1 (hFf 1 (F 1 y) hs)
      exact ⟨e.symm ▸ hy, hs⟩
  have hLS : range ι ∩ sphere 0 1 = ⋃ i, range (c i) := by
    rw [← h1, hS, union_inter_distrib_right, hfix A Sg hA hAf, hfix B Sf hB hBf,
      ← union_inter_distrib_right, hL]
  have hint : ∀ s, ‖ι s‖ = 1 → (𝓡∂ 2).IsInteriorPoint s := fun s hs => by
    refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint s).resolve_right fun hb => ?_
    exact disjoint_left.1 hSb (h2 ▸ mem_image_of_mem ι hb) (mem_sphere_zero_iff_norm.2 hs)
  have htrS : ∀ x ∈ ⋃ i, range (c i), ∃ p ∈ S.frames, p.1.proj = x ∧ ⟪x, (p.1.2 : E4)⟫ ≠ 0 :=
    fun x hx => by
      obtain ⟨⟨⟨y, v⟩, w⟩, hp, rfl, hpv⟩ := htr x hx
      have hs := (hLS.ge hx).2
      refine ⟨_, hSF.ge (Or.inl (mem_image_of_mem _ hp)), hAf 1 _ hs, ?_⟩
      show ⟪y, (mfderiv (𝓡 4) (𝓡 4) (A 1) y v : E4)⟫ ≠ 0
      rw [mfderiv_eq_fderiv]
      exact inner_fderiv_ne_zero hA hAf 1 (mem_sphere_zero_iff_norm.1 hs) hpv
  have htr' : ∀ s, ‖ι s‖ = 1 →
      ∃ v, ⟪ι s, (mfderiv (𝓡∂ 2) (𝓡 4) ι s v : E4)⟫ ≠ 0 := fun s hs => by
    obtain ⟨p, hp, hpx, hpv⟩ := htrS (ι s)
      (hLS.subset ⟨mem_range_self s, mem_sphere_zero_iff_norm.2 hs⟩)
    rw [h3] at hp
    obtain ⟨s', b, -, rfl⟩ := hp
    obtain rfl : s' = s := hinj hpx
    exact ⟨b 0, hpv⟩
  have hsP : sphere (0 : E4) 1 ⊆ O \ P := fun x hx =>
    ⟨hBO (sphere_subset_closedBall hx), fun h =>
      (hP1 x h).ne (mem_sphere_zero_iff_norm.1 hx)⟩
  obtain ⟨R, hR, hRf, hRk, a, ha, hcone⟩ := exists_surface_straightening hι hinj hd hc hper hne
    hcinj hLS hint htr' (hO.sdiff hP.isClosed) hsP
  rw [← h1] at hcone
  obtain rfl | ⟨F, hFc, hFf, rfl⟩ := hNF
  · exact ⟨R, hR, hRf, fun t x => by simpa [mem_closedBall_zero_iff] using hRk t x, a, ha, hcone,
      fun v hv => by simp at hv⟩
  obtain ⟨Θ, hΘ, hΘf, b, hb, hba, hΘs⟩ := exists_straight_framing hFc hFf hc hper hne hcinj
    (h1 ▸ hLS) hSb htrS hNt (hO.sdiff hP.isClosed) hsP hR hRf ha.1 hcone
  have hf : ∀ t, ∀ u ∈ sphere (0 : E4) 1, R t (Θ t u) = u := fun t u hu => by
    rw [hΘf t u (Or.inr hu), hRf t u hu]
  have hs : IsSupportedFamily (O \ P) fun t x => R t (Θ t x) := hR.comp hΘ
  refine ⟨fun t x => R t (Θ t x), hs, hf, fun t x => (norm_lt_one_iff_of_fixed hs hf t x).2, b,
    ⟨hb, hba.trans_lt ha.2⟩, fun x hx => ?_, hΘs⟩
  rw [image_congr fun y hy => congrArg (R 1) (hΘf 1 y (Or.inl hy))]
  exact hcone x (hx.trans_le hba)

open Flatten in
/-- The flat conjugate of the transition between two straightened unions carries the framing of one
to that of the other. -/
theorem tangentMap_flattened_mem {A' B B' R R' A₂ B₂ : ℝ → E4 → E4} (hA : IsSupportedFamily O A)
    (hA' : IsSupportedFamily O A') (hB : IsSupportedFamily O B) (hB' : IsSupportedFamily O B')
    (hR : IsSupportedFamily O R) (hR' : IsSupportedFamily O R') (hA₂ : IsSupportedFamily O A₂)
    (hB₂ : IsSupportedFamily O B₂) (hAf : ∀ t, ∀ u ∈ sphere (0 : E4) 1, A t u = u)
    (hBf : ∀ t, ∀ u ∈ sphere (0 : E4) 1, B t u = u)
    (hRf : ∀ t, ∀ u ∈ sphere (0 : E4) 1, R t u = u)
    (hA₂f : ∀ t, ∀ u ∈ sphere (0 : E4) 1, A₂ t u = u)
    (hB₂f : ∀ t, ∀ u ∈ sphere (0 : E4) 1, B₂ t u = u)
    (hAA : ∀ x, A₂ 1 (R 1 (A 1 x)) = R' 1 (A' 1 x)) (hBB : ∀ x, B₂ 1 (R 1 (B 1 x)) = R' 1 (B' 1 x))
    {Ng Nf N N' : Set (TangentBundle (𝓡 4) E4)} (hNg : ∀ v ∈ Ng, 1 ≤ ‖v.proj‖)
    (hNf : ∀ v ∈ Nf, ‖v.proj‖ ≤ 1)
    (hN : N = tangentMap (𝓡 4) (𝓡 4) (A 1) '' Ng ∪ tangentMap (𝓡 4) (𝓡 4) (B 1) '' Nf)
    (hN' : N' = tangentMap (𝓡 4) (𝓡 4) (A' 1) '' Ng ∪ tangentMap (𝓡 4) (𝓡 4) (B' 1) '' Nf)
    {a δ : ℝ} {θ θ' : ℝ → ℝ} (ha : a ≤ 1) (hθ : IsProfile δ θ θ') (hδa : δ < a)
    (hM : IsStraight (tangentMap (𝓡 4) (𝓡 4) (R 1) '' N) a)
    (hM' : IsStraight (tangentMap (𝓡 4) (𝓡 4) (R' 1) '' N') a) {F : E4 → E4}
    (hF : ∀ x, F x =
      radial θ' (if ‖radial θ x‖ ≤ 1 then B₂ 1 (radial θ x) else A₂ 1 (radial θ x)))
    {v : TangentBundle (𝓡 4) E4} (hv : v ∈ tangentMap (𝓡 4) (𝓡 4) (R 1) '' N) (hv1 : ‖v.proj‖ ≠ 1) :
    tangentMap (𝓡 4) (𝓡 4) F v ∈ tangentMap (𝓡 4) (𝓡 4) (R' 1) '' N' := by
  have hdiff : ∀ {D : ℝ → E4 → E4}, IsSupportedFamily O D → Differentiable ℝ (D 1) :=
    fun hD => (hD.contDiff 1).differentiable (by simp)
  have hmap : ∀ {D D' : ℝ → E4 → E4}, IsSupportedFamily O D → IsSupportedFamily O D' →
      ∀ X, tangentMap (𝓡 4) (𝓡 4) (D 1) '' (tangentMap (𝓡 4) (𝓡 4) (D' 1) '' X) =
        tangentMap (𝓡 4) (𝓡 4) (fun x => D 1 (D' 1 x)) '' X := fun hD hD' X => by
    rw [image_image]
    exact image_congr fun w _ => tangentMap_tangentMap (hdiff hD _) (hdiff hD' _)
  have hNR : tangentMap (𝓡 4) (𝓡 4) (R 1) '' N =
      tangentMap (𝓡 4) (𝓡 4) (fun x => R 1 (A 1 x)) '' Ng ∪
        tangentMap (𝓡 4) (𝓡 4) (fun x => R 1 (B 1 x)) '' Nf := by
    rw [hN, image_union, hmap hR hA, hmap hR hB]
  have hNR' : tangentMap (𝓡 4) (𝓡 4) (R' 1) '' N' =
      tangentMap (𝓡 4) (𝓡 4) (fun x => R' 1 (A' 1 x)) '' Ng ∪
        tangentMap (𝓡 4) (𝓡 4) (fun x => R' 1 (B' 1 x)) '' Nf := by
    rw [hN', image_union, hmap hR' hA', hmap hR' hB']
  rw [show F = _ from funext hF]
  refine hM.tangentMap_conj_mem hM' ha hδa hθ
    (G := fun y => if ‖y‖ ≤ 1 then B₂ 1 y else A₂ 1 y) (fun w hw hw1 => ?_) hv hv1
  rw [hNR] at hw
  obtain ⟨h1, h2⟩ := tangentMap_ite_mem (hdiff hA₂) (hdiff hB₂) ((hdiff hR).comp (hdiff hA))
    ((hdiff hR).comp (hdiff hB)) hAA hBB (fun u hu => not_lt.1 fun h => (hNg u hu).not_gt
      ((norm_lt_one_iff_of_fixed hA hAf 1 _).1.1 ((norm_lt_one_iff_of_fixed hR hRf 1 _).1.1 h)))
    (fun u hu => (norm_lt_one_iff_of_fixed hR hRf 1 _).2.2
      ((norm_lt_one_iff_of_fixed hB hBf 1 _).2.2 (hNf u hu))) hw hw1
  exact ⟨h1, (norm_corner hA₂.1 hB₂.1 hA₂.2.1 hB₂.2.1 (fun t => (hA₂.bijective t).1)
    (fun t => (hB₂.bijective t).1) hA₂f hB₂f 1 _).2.not.2 hw1, hNR'.ge h2⟩

/-- **Straightened unions of the same pieces are isotopic.**  Two smooth surfaces which are the
unions of one piece outside and one inside the sphere, moved by isotopies fixing the sphere and
transverse to it, correspond with their orientations under an isotopy which fixes `P`.  So do their
framings `N` and `N'`, if these are such unions too and tangent to the sphere. -/
theorem exists_family_carrying {P Sg Sf : Set E4}
    {Fg Ff : Set (TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4)}
    (hO : IsOpen O) (hBO : closedBall (0 : E4) 1 ⊆ O) (hP : IsCompact P)
    (hP1 : ∀ x ∈ P, ‖x‖ < 1) (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hper : ∀ i, Periodic (c i) (2 * Real.pi)) (hne : ∀ i t, deriv (c i) t ≠ 0)
    (hcinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hSg : ∀ x ∈ Sg, 1 ≤ ‖x‖) (hSf : ∀ x ∈ Sf, ‖x‖ ≤ 1)
    (hL : (Sg ∪ Sf) ∩ sphere 0 1 = ⋃ i, range (c i))
    (hFg : ∀ p ∈ Fg, p.2.proj = p.1.proj ∧ 1 ≤ ‖p.1.proj‖)
    (hFf : ∀ p ∈ Ff, p.2.proj = p.1.proj ∧ ‖p.1.proj‖ ≤ 1)
    (htr : ∀ x ∈ ⋃ i, range (c i), ∃ p ∈ Fg, p.1.proj = x ∧ ⟪x, (p.1.2 : E4)⟫ ≠ 0)
    {A A' B B' : ℝ → E4 → E4} (hA : IsSupportedFamily O A) (hA' : IsSupportedFamily O A')
    (hB : IsSupportedFamily O B) (hB' : IsSupportedFamily O B')
    (hAf : ∀ t, ∀ u ∈ sphere (0 : E4) 1, A t u = u)
    (hAf' : ∀ t, ∀ u ∈ sphere (0 : E4) 1, A' t u = u)
    (hBf : ∀ t, ∀ u ∈ sphere (0 : E4) 1, B t u = u)
    (hBf' : ∀ t, ∀ u ∈ sphere (0 : E4) 1, B' t u = u)
    (hBP : ∀ t, ∀ x ∈ P, B t x = x) (hBP' : ∀ t, ∀ x ∈ P, B' t x = x)
    {S S' : OrientedSurface (𝓡 4) E4}
    (hS : S.carrier = A 1 '' Sg ∪ B 1 '' Sf)
    (hSF : S.frames = frameMap (𝓡 4) (𝓡 4) (A 1) '' Fg ∪ frameMap (𝓡 4) (𝓡 4) (B 1) '' Ff)
    (hSb : Disjoint S.boundary (sphere 0 1))
    (hS' : S'.carrier = A' 1 '' Sg ∪ B' 1 '' Sf)
    (hSF' : S'.frames = frameMap (𝓡 4) (𝓡 4) (A' 1) '' Fg ∪ frameMap (𝓡 4) (𝓡 4) (B' 1) '' Ff)
    (hSb' : Disjoint S'.boundary (sphere 0 1)) {Ng Nf N N' : Set (TangentBundle (𝓡 4) E4)}
    (hNg : ∀ v ∈ Ng, 1 ≤ ‖v.proj‖) (hNf : ∀ v ∈ Nf, ‖v.proj‖ ≤ 1)
    (hNt : ∀ v ∈ Ng ∪ Nf, ‖v.proj‖ = 1 → ⟪v.proj, (v.2 : E4)⟫ = 0)
    (hN : N = tangentMap (𝓡 4) (𝓡 4) (A 1) '' Ng ∪ tangentMap (𝓡 4) (𝓡 4) (B 1) '' Nf)
    (hN' : N' = tangentMap (𝓡 4) (𝓡 4) (A' 1) '' Ng ∪ tangentMap (𝓡 4) (𝓡 4) (B' 1) '' Nf)
    (hNF : N = ∅ ∨ ∃ F : Lasagna.Surface (𝓡 4) E4,
      F.carrier = S.carrier ∧ F.frames = S.frames ∧ F.normal = N)
    (hNF' : N' = ∅ ∨ ∃ F : Lasagna.Surface (𝓡 4) E4,
      F.carrier = S'.carrier ∧ F.frames = S'.frames ∧ F.normal = N') :
    ∃ Θ : ℝ → E4 → E4, IsSupportedFamily O Θ ∧ (∀ t, ∀ x ∈ P, Θ t x = x) ∧
      Θ 1 '' S.carrier = S'.carrier ∧ frameMap (𝓡 4) (𝓡 4) (Θ 1) '' S.frames = S'.frames ∧
      tangentMap (𝓡 4) (𝓡 4) (Θ 1) '' N = N' := by
  have hNtg := fun v hv => hNt v (Or.inl hv)
  have hNtf := fun v hv => hNt v (Or.inr hv)
  have hNs : ∀ v, ‖v.proj‖ = 1 → (v ∈ N ↔ v ∈ Ng ∪ Nf) := fun v hv => by
    rw [hN, mem_union, mem_image_tangentMap_iff hA hAf hNtg hv,
      mem_image_tangentMap_iff hB hBf hNtf hv, mem_union]
  have hNs' : ∀ v, ‖v.proj‖ = 1 → (v ∈ N' ↔ v ∈ Ng ∪ Nf) := fun v hv => by
    rw [hN', mem_union, mem_image_tangentMap_iff hA' hAf' hNtg hv,
      mem_image_tangentMap_iff hB' hBf' hNtf hv, mem_union]
  obtain ⟨R, hR, hRf, hRk, a₁, ha₁, hcone, hM⟩ := exists_union_straightening hO hBO hP hP1 hc hper
    hne hcinj hL htr hA hB hAf hBf hS hSF hSb (fun v hv h => hNt v ((hNs v h).1 hv) h) hNF
  obtain ⟨R', hR', hRf', hRk', a₂, ha₂, hcone', hM'⟩ := exists_union_straightening hO hBO hP hP1 hc
    hper hne hcinj hL htr hA' hB' hAf' hBf' hS' hSF' hSb' (fun v hv h => hNt v ((hNs' v h).1 hv) h)
    hNF'
  obtain ⟨a, ha0, haa⟩ : ∃ a : ℝ, 0 < a ∧ a = min a₁ a₂ := ⟨_, lt_min ha₁.1 ha₂.1, rfl⟩
  have ha1 : a ≤ a₁ := haa ▸ min_le_left _ _
  have ha2 : a ≤ a₂ := haa ▸ min_le_right _ _
  obtain ⟨Ai, hAi, hAinv⟩ := hA.exists_inverse
  obtain ⟨Bi, hBi, hBinv⟩ := hB.exists_inverse
  obtain ⟨Ri, hRi, hRinv⟩ := hR.exists_inverse
  obtain ⟨Ri', hRi', hRinv'⟩ := hR'.exists_inverse
  have hRO := hR.mono sdiff_subset
  have hRO' := hR'.mono sdiff_subset
  have hRiO := hRi.mono sdiff_subset
  have hifix : ∀ {F Fi : ℝ → E4 → E4} {X : Set E4}, (∀ t x, Fi t (F t x) = x ∧ F t (Fi t x) = x) →
      (∀ t, ∀ u ∈ X, F t u = u) → ∀ t, ∀ u ∈ X, Fi t u = u := fun {F Fi X} hinv hf t u hu => by
    conv_lhs => rw [← hf t u hu]
    exact (hinv t u).1
  set A₂ : ℝ → E4 → E4 := fun t x => R' t (A' t (Ai t (Ri t x))) with hA₂
  set B₂ : ℝ → E4 → E4 := fun t x => R' t (B' t (Bi t (Ri t x))) with hB₂
  have hA₂s : IsSupportedFamily O A₂ := hRO'.comp (hA'.comp (hAi.comp hRiO))
  have hB₂s : IsSupportedFamily O B₂ := hRO'.comp (hB'.comp (hBi.comp hRiO))
  have hA₂f : ∀ t, ∀ u ∈ sphere (0 : E4) 1, A₂ t u = u := fun t u hu => by
    rw [hA₂]
    simp only [hifix hRinv hRf t u hu, hifix hAinv hAf t u hu, hAf' t u hu, hRf' t u hu]
  have hB₂f : ∀ t, ∀ u ∈ sphere (0 : E4) 1, B₂ t u = u := fun t u hu => by
    rw [hB₂]
    simp only [hifix hRinv hRf t u hu, hifix hBinv hBf t u hu, hBf' t u hu, hRf' t u hu]
  have hPR : ∀ t, ∀ x ∈ P, R t x = x ∧ Ri t x = x ∧ R' t x = x ∧ Ri' t x = x := fun t x hx =>
    ⟨hR.eq_of_notMem t fun h => h.2 hx, hRi.eq_of_notMem t fun h => h.2 hx,
      hR'.eq_of_notMem t fun h => h.2 hx, hRi'.eq_of_notMem t fun h => h.2 hx⟩
  have hPG : ∀ t, ∀ x ∈ P, (if ‖x‖ ≤ 1 then B₂ t x else A₂ t x) = x := fun t x hx => by
    rw [if_pos (hP1 x hx).le, hB₂]
    simp only [(hPR t x hx).2.1, hifix hBinv hBP t x hx, hBP' t x hx, (hPR t x hx).2.2.1]
  -- the transition between the two unions
  set G : E4 → E4 := fun y => if ‖y‖ ≤ 1 then B' 1 (Bi 1 y) else A' 1 (Ai 1 y) with hG
  have hGA : ∀ p ∈ Sg, G (A 1 p) = A' 1 p := fun p hp => by
    rcases (hSg p hp).eq_or_lt with h | h
    · have hs : p ∈ sphere (0 : E4) 1 := mem_sphere_zero_iff_norm.2 h.symm
      rw [hG, hAf 1 p hs, hAf' 1 p hs]
      simp only [← h, le_refl, if_true, hifix hBinv hBf 1 p hs, hBf' 1 p hs]
    · rw [hG]
      simp only [(norm_lt_one_iff_of_fixed hA hAf 1 p).2, not_le.2 h, if_false, (hAinv 1 p).1]
  have hGB : ∀ p ∈ Sf, G (B 1 p) = B' 1 p := fun p hp => by
    rw [hG]
    simp only [(norm_lt_one_iff_of_fixed hB hBf 1 p).2, hSf p hp, if_true, (hBinv 1 p).1]
  have hGS : G '' S.carrier = S'.carrier := by
    rw [hS, hS', image_union, image_image, image_image, image_congr hGA, image_congr hGB]
  have hG₂ : ∀ y, (if ‖R 1 y‖ ≤ 1 then B₂ 1 (R 1 y) else A₂ 1 (R 1 y)) = R' 1 (G y) := fun y => by
    simp only [hA₂, hB₂, hG, hRk, (hRinv 1 y).1]
    split_ifs <;> rfl
  obtain ⟨F, hF, hFP, hFC, hFeq, δ, θ, θ', hθ, hδa, hδ1, hFθ⟩ := exists_flattened hO
    (sphere_subset_closedBall.trans hBO) hA₂s hB₂s hA₂f hB₂f hP.isClosed
    (disjoint_left.2 fun x hx hs => (hP1 x hx).ne (mem_sphere_zero_iff_norm.1 hs)) hPG
    (C := R 1 '' S.carrier) (L := ⋃ i, range (c i)) (a := a / 2) (by positivity)
    (fun x hx => hcone x (by linarith [abs_nonneg (‖x‖ - 1)]))
    (fun x hx => by
      rw [image_image]
      simp only [hG₂]
      rw [← image_image, hGS]
      exact hcone' x (by linarith [abs_nonneg (‖x‖ - 1)]))
  set Θ : ℝ → E4 → E4 := fun t x => Ri' t (F t (R t x)) with hΘ
  have hΘs : IsSupportedFamily O Θ := (hRi'.mono sdiff_subset).comp (hF.comp hRO)
  have hΘC : Θ 1 '' S.carrier = S'.carrier := by
    have e : Θ 1 '' S.carrier = Ri' 1 '' (F 1 '' (R 1 '' S.carrier)) := by
      simp only [image_image, hΘ]
    rw [e, hFC, image_image, image_image]
    simp only [hG₂, (hRinv' 1 _).1]
    exact hGS
  refine ⟨Θ, hΘs, fun t x hx => ?_, hΘC, ?_, ?_⟩
  · simp only [hΘ, (hPR t x hx).1, hFP t x hx, (hPR t x hx).2.2.2]
  swap
  · -- the framings
    have hdiff : ∀ {Q : Set E4} {D : ℝ → E4 → E4}, IsSupportedFamily Q D → Differentiable ℝ (D 1) :=
      fun hD => (hD.contDiff 1).differentiable (by simp)
    have hFM : ∀ v ∈ tangentMap (𝓡 4) (𝓡 4) (R 1) '' N,
        tangentMap (𝓡 4) (𝓡 4) (F 1) v ∈ tangentMap (𝓡 4) (𝓡 4) (R' 1) '' N' := fun v hv => by
      by_cases hv1 : ‖v.proj‖ = 1
      · have hvN := (hNs v hv1).1 ((mem_image_tangentMap_iff hRO hRf
          (fun w hw h => hNt w ((hNs w h).1 hw) h) hv1).1 hv)
        have hF1 : ∀ u ∈ sphere (0 : E4) 1, F 1 u = u := fun u hu => by
          have h := mem_sphere_zero_iff_norm.1 hu
          have h0 : θ' 0 = 0 := by
            conv_lhs => rw [← hθ.map_zero]
            exact hθ.left_inv 0
          rw [hFθ, Flatten.radial_eq_self (θ := θ) (by rw [h, sub_self, hθ.map_zero]), if_pos h.le,
            hB₂f 1 u hu, Flatten.radial_eq_self (by rw [h, sub_self, h0])]
        rw [tangentMap_eq_self (hdiff hF) hF1 hv1 (hNt v hvN hv1)]
        exact (mem_image_tangentMap_iff hRO' hRf' (fun w hw h => hNt w ((hNs' w h).1 hw) h) hv1).2
          ((hNs' v hv1).2 hvN)
      · refine tangentMap_flattened_mem hA hA' hB hB' hRO hRO' hA₂s hB₂s hAf hBf hRf hA₂f hB₂f
          (fun x => ?_) (fun x => ?_) hNg hNf hN hN' (ha1.trans ha₁.2.le) hθ
          (hδa.trans (by linarith)) (hM.mono ha1) (hM'.mono ha2) hFθ hv hv1
        · simp only [hA₂, (hRinv 1 _).1, (hAinv 1 _).1]
        · simp only [hB₂, (hRinv 1 _).1, (hBinv 1 _).1]
    have hsub : tangentMap (𝓡 4) (𝓡 4) (Θ 1) '' N ⊆ N' := by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨w, hw, e⟩ := hFM _ (mem_image_of_mem _ hv)
      have h := congrArg (tangentMap (𝓡 4) (𝓡 4) (Ri' 1)) e
      rw [tangentMap_tangentMap (hdiff hRi' _) (hdiff hR' _),
        tangentMap_tangentMap (hdiff hF _) (hdiff hR _),
        tangentMap_tangentMap (f := fun x => F 1 (R 1 x)) (hdiff hRi' _)
          ((hdiff hF).comp (hdiff hR) _), show (fun x => Ri' 1 (R' 1 x)) = id from
          funext fun x => (hRinv' 1 x).1, tangentMap_id] at h
      exact h ▸ hw
    refine hsub.antisymm fun v hv => ?_
    obtain ⟨u, hu⟩ : N.Nonempty := by
      rw [hN'] at hv
      rw [hN]
      obtain ⟨w, hw, -⟩ | ⟨w, hw, -⟩ := hv
      · exact ⟨_, Or.inl (mem_image_of_mem _ hw)⟩
      · exact ⟨_, Or.inr (mem_image_of_mem _ hw)⟩
    obtain rfl | ⟨G₀, hGc, -, rfl⟩ := hNF
    · exact hu.elim
    obtain rfl | ⟨G₁, hG₁c, -, rfl⟩ := hNF'
    · exact hv.elim
    obtain ⟨x, hx, hxv⟩ := hΘC.ge (hG₁c.le (G₁.proj_mem_carrier_of_mem_normal hv))
    obtain ⟨w, hw, rfl⟩ := exists_mem_normal G₀ (hGc.ge hx)
    exact ⟨w, hw, (FurtherTheorems.LinksInSpheres.eq_and_exists_of_mem_normal hv).1 _
      (hsub (mem_image_of_mem _ hw)) hxv⟩
  -- the frames
  have hd1 : ∀ x, Injective (mfderiv (𝓡 4) (𝓡 4) (Θ 1) x) := fun x => by
    rw [mfderiv_eq_fderiv]
    exact (hΘs.bijective_fderiv 1 x).1
  let T := S.mapImmersion (Θ 1) (hΘs.contDiff 1).contMDiff (hΘs.bijective 1).1 hd1
  refine frames_eq_of_common (S := T) (S' := S') hΘC fun x hx => ?_
  -- away from the sphere the two pieces do not mix
  have hmove : ∀ (D D' : ℝ → E4 → E4) (p : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4),
      IsSupportedFamily O D → p.2.proj = p.1.proj → Θ 1 ∘ D 1 =ᶠ[𝓝 p.1.proj] D' 1 →
      frameMap (𝓡 4) (𝓡 4) (Θ 1) (frameMap (𝓡 4) (𝓡 4) (D 1) p) =
        frameMap (𝓡 4) (𝓡 4) (D' 1) p := fun D D' p hD hp hev => by
    have hmd : ∀ {F : ℝ → E4 → E4}, IsSupportedFamily O F → MDifferentiable (𝓡 4) (𝓡 4) (F 1) :=
      fun hF => ((hF.contDiff 1).contMDiff).mdifferentiable (by simp)
    have hT : ∀ v : TangentBundle (𝓡 4) E4, v.proj = p.1.proj →
        tangentMap (𝓡 4) (𝓡 4) (Θ 1) (tangentMap (𝓡 4) (𝓡 4) (D 1) v) =
          tangentMap (𝓡 4) (𝓡 4) (D' 1) v := fun v hv => by
      rw [← hv] at hev
      rw [← tangentMap_comp_at v ((hmd hΘs) _) ((hmd hD) _)]
      refine Bundle.TotalSpace.ext hev.eq_of_nhds (heq_of_eq ?_)
      exact DFunLike.congr_fun
        (hev.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)) v.2
    exact Prod.ext (hT p.1 rfl) (hT p.2 hp)
  have hGfar : ∀ z, a / 2 ≤ |‖R 1 z‖ - 1| → Θ 1 z = G z := fun z hz => by
    simp only [hΘ, hFeq _ hz, hG₂, (hRinv' 1 _).1]
  have hfr : ∀ y ∈ S.carrier, a / 2 < |‖R 1 y‖ - 1| →
      ∃ q ∈ T.frames, q ∈ S'.frames ∧ q.1.proj = Θ 1 y := fun y hy hay => by
    have hy1 : ‖y‖ ≠ 1 := fun h => by
      rw [hRf 1 y (mem_sphere_zero_iff_norm.2 h), h] at hay
      norm_num at hay
      linarith
    obtain ⟨q, hq, rfl⟩ := exists_mem_frames S hy
    refine ⟨_, mem_image_of_mem _ hq, ?_, rfl⟩
    have hcont : ∀ {D : ℝ → E4 → E4}, IsSupportedFamily O D →
        Continuous fun z => |‖R 1 (D 1 z)‖ - 1| := fun hD =>
      ((((hR.contDiff 1).comp (hD.contDiff 1)).continuous.norm).sub continuous_const).abs
    rw [hSF] at hq
    rw [hSF']
    obtain ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ := hq
    · have h1 : ‖p.1.proj‖ ≠ 1 := fun h => hy1 (by
        show ‖A 1 p.1.proj‖ = 1
        rw [hAf 1 _ (mem_sphere_zero_iff_norm.2 h), h])
      refine Or.inl ⟨p, hp, (hmove A A' p hA (hFg p hp).1 ?_).symm⟩
      filter_upwards [(isOpen_lt continuous_const (hcont hA)).mem_nhds hay,
        (isOpen_lt continuous_const continuous_norm).mem_nhds
          (show 1 < ‖p.1.proj‖ from (hFg p hp).2.lt_of_ne' h1)] with z hz hz1
      have hz1' : ¬‖A 1 z‖ ≤ 1 := by
        rw [(norm_lt_one_iff_of_fixed hA hAf 1 z).2]
        exact not_le.2 hz1
      rw [comp_apply, hGfar _ hz.le, hG]
      simp only [hz1', if_false, (hAinv 1 z).1]
    · have h1 : ‖p.1.proj‖ ≠ 1 := fun h => hy1 (by
        show ‖B 1 p.1.proj‖ = 1
        rw [hBf 1 _ (mem_sphere_zero_iff_norm.2 h), h])
      refine Or.inr ⟨p, hp, (hmove B B' p hB (hFf p hp).1 ?_).symm⟩
      filter_upwards [(isOpen_lt continuous_const (hcont hB)).mem_nhds hay,
        (isOpen_lt continuous_norm continuous_const).mem_nhds
          (show ‖p.1.proj‖ < 1 from (hFf p hp).2.lt_of_ne h1)] with z hz hz1
      have hz1' : ‖B 1 z‖ ≤ 1 := (norm_lt_one_iff_of_fixed hB hBf 1 z).2.2 (le_of_lt hz1)
      rw [comp_apply, hGfar _ hz.le, hG]
      simp only [hz1', if_true, (hBinv 1 z).1]
  obtain ⟨y, hy, rfl⟩ := hx
  set z : E4 := R 1 y with hz
  rcases lt_or_ge (a / 2) |‖z‖ - 1| with hfar | hnear
  · obtain ⟨q, hq, hq', hqy⟩ := hfr y hy hfar
    exact ⟨{Θ 1 y}, singleton_subset_iff.2 (mem_image_of_mem _ hy), isPreconnected_singleton, rfl,
      q, hq, hq', hqy⟩
  -- the radial segment through a point of the shell
  set u : E4 := ‖z‖⁻¹ • z with hu
  have hzC : z ∈ R 1 '' S.carrier := mem_image_of_mem _ hy
  have hza : |‖z‖ - 1| < a := by linarith
  have huL : u ∈ ⋃ i, range (c i) := (hcone z (hza.trans_le ha1)).1 hzC
  have hun : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 (hL.ge huL).2
  have hseg : ∀ r ∈ Ioo (1 - a) (1 + a), r • u ∈ R 1 '' S.carrier := fun r hr => by
    have hr0 : 0 < r := by linarith [hr.1, ha1.trans_lt ha₁.2]
    have hn : ‖r • u‖ = r := by rw [norm_smul, hun, mul_one, Real.norm_of_nonneg hr0.le]
    refine (hcone _ ?_).2 ?_
    · rw [hn]
      exact lt_of_lt_of_le (abs_sub_lt_iff.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩) ha1
    · rwa [hn, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
  obtain ⟨y₀, hy₀, hy₀e⟩ := hseg (1 + 3 * a / 4) ⟨by linarith, by linarith⟩
  refine ⟨(fun r : ℝ => Ri' 1 (F 1 (r • u))) '' Ioo (1 - a) (1 + a), ?_,
    isPreconnected_Ioo.image _ (((hRi'.contDiff 1).comp ((hF.contDiff 1).comp
      (contDiff_id.smul contDiff_const))).continuous).continuousOn, ⟨‖z‖, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨w, hw, hwe⟩ := hseg r hr
    exact ⟨w, hw, by simp only [hΘ, hwe]⟩
  · exact ⟨by linarith [(abs_sub_lt_iff.1 hza).2], by linarith [(abs_sub_lt_iff.1 hza).1]⟩
  · have hz0 : ‖z‖ ≠ 0 := fun h => by rw [h] at hza; norm_num at hza; linarith [ha1, ha₁.2]
    simp only [hΘ]
    rw [hu, smul_smul, mul_inv_cancel₀ hz0, one_smul]
  · have hn : ‖R 1 y₀‖ = 1 + 3 * a / 4 := by
      rw [hy₀e, norm_smul, hun, mul_one, Real.norm_of_nonneg (by linarith)]
    obtain ⟨q, hq, hq', hqy⟩ := hfr y₀ hy₀ (by
      rw [hn, abs_of_pos (by linarith)]
      linarith)
    exact ⟨q, hq, hq', 1 + 3 * a / 4, ⟨by linarith, by linarith⟩, by
      simp only [hqy, hΘ, hy₀e]⟩

end FloerLinks.LinkedBall

end
