/-
The orientation of a cobordism in a shell.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.FoamCategories.Lasagna.RadialShells
import Canon.Lemmas.Knot.Cobordism.SurfaceColour
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Lasagna.Twist.Shells.Collar

/-!
# The orientation of a cobordism in a shell

A one-ball diagram that is a cobordism in a shell as a set is also oriented like the cobordism near
its ends.  On closed components the two orientations may differ; turning that of the cobordism
there, we get a cobordism with the same points whose shell the diagram is, with its orientation.

## Main results

* `FoamCat.exists_isOrientedShellOver`: every shell is an oriented shell.
* `FoamCat.orientsShell_cylinder`: the orientation of a product cobordism in the shell.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Filter Knot Lasagna Metric Set

noncomputable section

namespace FoamCat

/-- The space `ℝ³`. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Two vectors at a point of space-time, put in the shell. -/
private def place (q u v : E3 × ℝ) : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4 :=
  (⟨radialPoint q, fderiv ℝ radialPoint q u⟩, ⟨radialPoint q, fderiv ℝ radialPoint q v⟩)

private theorem injective_fderiv_radialPoint {q : E3 × ℝ} (hq : 0 ≤ q.2) :
    Function.Injective (fderiv ℝ radialPoint q) := fun u v h => by
  obtain ⟨x, t⟩ := q
  have e : fderiv ℝ radialPoint (x, t) ((u - v).1, (u - v).2) =
      (0 : ℝ) • (stereoInv x : E4) + (0 : ℝ) •
        fderiv ℝ (fun y => (stereoInv y : E4)) x 0 := by
    rw [Prod.mk.eta, map_sub, h, sub_self, zero_smul, zero_smul, add_zero]
  obtain ⟨h2, h1⟩ := RadialShells.eq_of_fderiv_radialPoint e
  rw [mul_zero] at h2
  rw [zero_smul] at h1
  have : (0 : ℝ) ≤ t := hq
  exact sub_eq_zero.1 (Prod.ext ((smul_eq_zero.1 h1).resolve_left (by positivity)) h2)

private theorem contDiff_radialPoint : ContDiff ℝ ∞ radialPoint :=
  ((contDiff_const.add contDiff_snd).div_const 2).smul (contDiff_coe_stereoInv.comp contDiff_fst)

variable {P : Surface (𝓡 4) E4}

/-- All positive bases of a surface in the shell are on one side of a pair of forms. -/
private theorem wedge_pos_of_place {c : (E3 × ℝ →L[ℝ] ℝ) × (E3 × ℝ →L[ℝ] ℝ)} {q : E3 × ℝ}
    (hq : 0 ≤ q.2) {e₁ e₂ : E3 × ℝ} (he : place q e₁ e₂ ∈ P.frames) (hw : 0 < wedge c e₂ e₁)
    {u v : E3 × ℝ} (huv : place q u v ∈ P.frames) : 0 < wedge c v u := by
  obtain ⟨α, β, γ, δ, hdet, h1, h2⟩ := P.frames_rel he huv rfl
  have hinj := injective_fderiv_radialPoint hq
  obtain rfl : u = α • e₁ + β • e₂ := hinj (by
    rw [map_add, map_smul, map_smul]
    exact h1)
  obtain rfl : v = γ • e₁ + δ • e₂ := hinj (by
    rw [map_add, map_smul, map_smul]
    exact h2)
  have e : wedge c (γ • e₁ + δ • e₂) (α • e₁ + β • e₂) = (α * δ - β * γ) * wedge c e₂ e₁ := by
    simp only [wedge, map_add, map_smul, smul_eq_mul]
    ring
  rw [e]
  exact mul_pos hdet hw

variable {m m' : ℕ} {L : Link (𝓡 3) E3 m} {L' : Link (𝓡 3) E3 m'} {K K' : SphereLink}
  {S : LinkCobordism L L'} {E : Lasagna.Diagram (fun _ : Unit => K) K'}

/-- Inside the shell a parametrization of the cobordism gives a positive basis of the surface, in
one of the two orders, which is the same nearby. -/
private theorem eventually_place_mem_frames (hP : P.carrier = radialPoint '' S.surface)
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E3 × ℝ} (hφ : IsPositiveChart S.carrier S.coframe V φ)
    {r₀ : ℝ × ℝ} (hr₀ : r₀ ∈ V) (ht : (φ r₀).2 ∈ Ioo (0 : ℝ) 1) :
    (∀ᶠ r in 𝓝 r₀, place (φ r) (fderiv ℝ φ r (1, 0)) (fderiv ℝ φ r (0, 1)) ∈ P.frames) ∨
      ∀ᶠ r in 𝓝 r₀, place (φ r) (fderiv ℝ φ r (0, 1)) (fderiv ℝ φ r (1, 0)) ∈ P.frames := by
  obtain ⟨N, hN, -, -, hNt⟩ := P.exists_continuousOn_field
  obtain ⟨n, hn, m, hmc, hm⟩ : ∃ n : E4 → E4, ContinuousOn n P.carrier ∧
      ∃ m : E4 → E4, ContDiff ℝ ∞ m ∧ P.IsPartner n m :=
    ⟨_, (contMDiff_snd_tangentBundle_modelSpace E4 (𝓡 4) (n := ∞)).continuous.comp_continuousOn
      hN, P.exists_partner ((contMDiff_snd_tangentBundle_modelSpace E4 (𝓡 4)
        (n := ∞)).continuous.comp_continuousOn hN) hNt⟩
  have hφc : ContinuousOn φ V := hφ.contDiffOn.continuousOn
  have hU : IsOpen (V ∩ φ ⁻¹' (Prod.snd ⁻¹' Ioo (0 : ℝ) 1)) :=
    hφc.isOpen_inter_preimage hφ.isOpen (isOpen_Ioo.preimage continuous_snd)
  set U := V ∩ φ ⁻¹' (Prod.snd ⁻¹' Ioo (0 : ℝ) 1)
  have hmem : ∀ r ∈ U, radialPoint (φ r) ∈ P.carrier := fun r hr =>
    hP ▸ ⟨φ r, ⟨hφ.mapsTo hr.1, Ioo_subset_Icc_self hr.2⟩, rfl⟩
  -- the velocities lie in the planes
  have hspan : ∀ r ∈ U, ∀ f ∈ P.frames, f.1.proj = radialPoint (φ r) → ∀ e : ℝ × ℝ,
      fderiv ℝ radialPoint (φ r) (fderiv ℝ φ r e) ∈
        Submodule.span ℝ ({f.1.snd, f.2.snd} : Set E4) := by
    intro r hr f hf hfr e
    have hline : Continuous fun s : ℝ => r + s • e := by fun_prop
    have hT : IsOpen ((fun s : ℝ => r + s • e) ⁻¹' U) := hU.preimage hline
    have h0 : (0 : ℝ) ∈ (fun s : ℝ => r + s • e) ⁻¹' U := by simpa using hr
    have hd : HasDerivAt (fun s : ℝ => radialPoint (φ (r + s • e)))
        (fderiv ℝ radialPoint (φ r) (fderiv ℝ φ r e)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => r + s • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add r
      have h2 : HasFDerivAt φ (fderiv ℝ φ r) (r + (0 : ℝ) • e) := by
        simpa using (hφ.differentiableAt hr.1).hasFDerivAt
      have h3 : HasFDerivAt radialPoint (fderiv ℝ radialPoint (φ r)) (φ (r + (0 : ℝ) • e)) := by
        simpa using (contDiff_radialPoint.differentiable (by simp) (φ r)).hasFDerivAt
      exact h3.comp_hasDerivAt (0 : ℝ) (h2.comp_hasDerivAt (0 : ℝ) h1)
    exact P.mem_span_frames_of_hasDerivWithinAt (hT.uniqueDiffWithinAt h0) h0 hd.hasDerivWithinAt
      (fun s hs => hmem _ hs) hf (by simpa using hfr)
  let g : ℝ × ℝ → ℝ := fun r => vol (fderiv ℝ radialPoint (φ r) (fderiv ℝ φ r (1, 0)))
    (fderiv ℝ radialPoint (φ r) (fderiv ℝ φ r (0, 1))) (n (radialPoint (φ r)))
    (m (radialPoint (φ r)))
  have hD : Continuous (fderiv ℝ radialPoint) := contDiff_radialPoint.continuous_fderiv (by simp)
  have hfd : ∀ e : ℝ × ℝ, ContinuousOn
      (fun r => fderiv ℝ radialPoint (φ r) (fderiv ℝ φ r e)) U := fun e =>
    (hD.comp_continuousOn (hφc.mono inter_subset_left)).clm_apply
      (((hφ.contDiffOn.continuousOn_fderiv_of_isOpen hφ.isOpen (by simp)).mono
        inter_subset_left).clm_apply continuousOn_const)
  have hrad : ContinuousOn (fun r => radialPoint (φ r)) U :=
    contDiff_radialPoint.continuous.comp_continuousOn (hφc.mono inter_subset_left)
  have hg : ContinuousOn g U := continuousOn_vol (hfd _) (hfd _) (hn.comp hrad hmem)
    (hmc.continuous.comp_continuousOn hrad)
  have hr₀U : r₀ ∈ U := ⟨hr₀, ht⟩
  have hframe : ∀ r ∈ U, ∃ f ∈ P.frames, f.1.proj = radialPoint (φ r) := fun r hr => by
    obtain ⟨O, T₁, T₂, hO, -, -, hT⟩ := P.exists_local_frames (hmem r hr)
    exact ⟨_, hT _ ⟨hmem r hr, mem_of_mem_nhds hO⟩, rfl⟩
  have hne : g r₀ ≠ 0 := by
    obtain ⟨f, hf, hfr⟩ := hframe r₀ hr₀U
    refine vol_ne_zero_of_mem_span (a := fibreVec f.1) (b := fibreVec f.2) ?_
      (hspan r₀ hr₀U f hf hfr _) (hspan r₀ hr₀U f hf hfr _) fun x y hxy => ?_
    · exact hfr ▸ (hm f hf).ne'
    · have h1 : fderiv ℝ radialPoint (φ r₀) (fderiv ℝ φ r₀ (x, y)) = 0 := by
        rw [continuousLinearMap_apply_prodMk, map_add, map_smul, map_smul]
        exact hxy
      have h2 := hφ.injective_fderiv hr₀ ((injective_fderiv_radialPoint ht.1.le
        (h1.trans (map_zero _).symm)).trans (map_zero _).symm)
      exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  have hgc : ContinuousAt g r₀ := hg.continuousAt (hU.mem_nhds hr₀U)
  rcases hne.lt_or_gt with hneg | hpos
  · right
    filter_upwards [hgc.eventually_lt_const hneg, hU.mem_nhds hr₀U] with r hr hrU
    obtain ⟨f, hf, hfr⟩ := hframe r hrU
    refine Surface.mem_frames_of_vol_pos hm hf hfr (hspan r hrU f hf hfr _)
      (hspan r hrU f hf hfr _) ?_
    have e : vol (fderiv ℝ radialPoint (φ r) (fderiv ℝ φ r (0, 1)))
        (fderiv ℝ radialPoint (φ r) (fderiv ℝ φ r (1, 0))) (n (radialPoint (φ r)))
        (m (radialPoint (φ r))) = -g r := by
      simp only [g, vol_eq]
      ring
    rw [e]
    exact neg_pos.2 hr
  · left
    filter_upwards [hgc.eventually_const_lt hpos, hU.mem_nhds hr₀U] with r hr hrU
    obtain ⟨f, hf, hfr⟩ := hframe r hrU
    exact Surface.mem_frames_of_vol_pos hm hf hfr (hspan r hrU f hf hfr _)
      (hspan r hrU f hf hfr _) hr

/-- **Near its ends** a surface in the shell has the orientation of the link: (outwards, direction
of the link) is positive. -/
private theorem place_mem_frames_of_crosses {n : ℕ} {M : Link (𝓡 3) E3 n} {J : SphereLink}
    (hJ : IsVerticalLink J M) {a b t₀ : ℝ} (ha : 0 < a) (hab : a < b) (ht₀ : t₀ ∈ Icc a b)
    (hsub : ∀ i s, ∀ t ∈ Icc a b, t • (stereoInv (M i s) : E4) ∈ P.carrier)
    {φ : Ball (Manifold.Orientation.euclidean 4)}
    (hφ : ∀ p ∈ closedBall (0 : E4) 1, φ.toFun p = t₀ • p) (hc : P.Crosses φ J)
    (i : Fin n) (s : ℝ) {t : ℝ} (ht : (1 + t) / 2 ∈ Icc a b) :
    place (M i s, t) (0, 1) (deriv (M i) s, 0) ∈ P.frames := by
  set v : TangentBundle (𝓡 3) (sphere (0 : E4) 1) :=
    ⟨M.toSphere i s, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (M.toSphere i) s (1 : ℝ)⟩ with hv
  have hvJ : v ∈ J.tangents := hJ.1 ▸ ⟨i, s, 1, one_pos, rfl⟩
  obtain ⟨A, hA, hfr⟩ := (hc.exists_centred (ha.trans_le ht₀.1) hφ).1 v hvJ
  have hcone := P.cone_mem_frames (M := J) ha hab (fun p hp t ht => by
    obtain ⟨w, hw, rfl⟩ := hp
    rw [hJ.1] at hw
    obtain ⟨j, u, c, -, rfl⟩ := hw
    exact hsub j u t ht) hvJ ht₀ hA hfr _ ht
  have h := P.mem_frames_of_combination hcone (a := 1 / 2) (b := 0) (c := 0) (d := 1)
    (by norm_num)
  have e₁ : fderiv ℝ radialPoint (M i s, t) (0, 1) =
      (1 / 2 : ℝ) • (v.proj : E4) + (0 : ℝ) • ((1 + t) / 2) • sphereVec v := by
    rw [RadialShells.fderiv_radialPoint, map_zero, smul_zero, zero_smul]
    rfl
  have e₂ : fderiv ℝ radialPoint (M i s, t) (deriv (M i) s, 0) =
      (0 : ℝ) • (v.proj : E4) + (1 : ℝ) • ((1 + t) / 2) • sphereVec v := by
    rw [RadialShells.fderiv_radialPoint, hv, RadialShells.sphereVec_toSphere, zero_div, zero_smul,
      zero_smul, one_smul, one_smul]
  rw [place, e₁, e₂]
  exact h

/-- A surface which contains the product of a link with the shell and crosses the outer sphere along
the link has the orientation of the product cobordism there. -/
theorem orientsShell_cylinder {n : ℕ} {M : Link (𝓡 3) E3 n} {J : SphereLink}
    (hJ : IsVerticalLink J M)
    (hP : ∀ q ∈ (LinkCobordism.cylinder M).surface, radialPoint q ∈ P.carrier)
    (hc : P.Crosses Ball.standard J) :
    OrientsShell P.frames (LinkCobordism.cylinder M) := by
  rintro ⟨x, t⟩ ⟨hx, ht0, ht1⟩ u v huv
  obtain ⟨i, s, rfl⟩ := Link.mem_carrier.1 hx
  have ht0' : 0 ≤ t := ht0
  have ht1' : t ≤ 1 := ht1
  refine wedge_pos_of_place ht0 (place_mem_frames_of_crosses hJ (a := 1 / 2) (b := 1) (by norm_num)
    (by norm_num) ⟨by norm_num, le_rfl⟩ (fun j r ρ hρ => ?_) (fun p _ => (one_smul ℝ p).symm) hc i s
    ⟨by linarith, by linarith⟩) ?_ huv
  · have h := hP (M j r, 2 * ρ - 1) ⟨Link.mem_carrier.2 ⟨j, r, rfl⟩,
      show 0 ≤ 2 * ρ - 1 by linarith [hρ.1], show 2 * ρ - 1 ≤ 1 by linarith [hρ.2]⟩
    rwa [radialPoint, show (1 + (2 * ρ - 1)) / 2 = ρ by ring] at h
  · show 0 < wedge (collarCoframe (M.velocityAt (M i s))) _ _
    rw [M.velocityAt_apply]
    exact wedge_collarCoframe_pos (M.deriv_ne_zero i s)

open scoped Classical in
/-- **Every shell is an oriented shell**: it is the shell of a cobordism with the same points and
with its orientation. -/
theorem exists_isOrientedShellOver (hK : IsVerticalLink K L) (hK' : IsVerticalLink K' L')
    (hE : E.IsShellOver S) :
    ∃ T : LinkCobordism L L', T.carrier = S.carrier ∧ IsOrientedShellOver E T := by
  obtain ⟨ε, hε, hbot⟩ := S.bottom'
  obtain ⟨ε', hε', htop⟩ := S.top'
  obtain ⟨δ, hδ, hδε, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ < 1 :=
    ⟨min ε 1 / 2, by positivity, by linarith [min_le_left ε 1, lt_min hε one_pos],
      by linarith [min_le_right ε 1, lt_min hε one_pos]⟩
  obtain ⟨δ', hδ', hδε', hδ1'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε' ∧ δ < 1 :=
    ⟨min ε' 1 / 2, by positivity, by linarith [min_le_left ε' 1, lt_min hε' one_pos],
      by linarith [min_le_right ε' 1, lt_min hε' one_pos]⟩
  -- at the ends (outwards, direction of the link) is positive
  have hlow : ∀ i s, ∀ t ∈ Icc 0 δ, place (L i s, t) (0, 1) (deriv (L i) s, 0) ∈
      E.surface.frames := fun i s t ht =>
    place_mem_frames_of_crosses hK (a := 1 / 2) (b := (1 + δ) / 2) (by norm_num) (by linarith)
      ⟨le_rfl, by linarith⟩ (fun j u r hr => hE.2 ▸ ⟨(L j u, 2 * r - 1),
        ⟨((hbot _ (show 2 * r - 1 < ε by linarith [hr.2])).1 _).2 (mem_iUnion.2 ⟨j, u, rfl⟩),
          show 0 ≤ 2 * r - 1 by linarith [hr.1], show 2 * r - 1 ≤ 1 by linarith [hr.2]⟩, by
        simp only [radialPoint]
        congr 1
        ring⟩) hE.1 (E.crosses' ()) i s ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hhigh : ∀ i s, ∀ t ∈ Icc (1 - δ') 1, place (L' i s, t) (0, 1) (deriv (L' i) s, 0) ∈
      E.surface.frames := fun i s t ht =>
    place_mem_frames_of_crosses hK' (a := 1 - δ' / 2) (b := 1) (by linarith) (by linarith)
      ⟨by linarith, le_rfl⟩ (fun j u r hr => hE.2 ▸ ⟨(L' j u, 2 * r - 1),
        ⟨((htop _ (show 1 - ε' < 2 * r - 1 by linarith [hr.1])).1 _).2 (mem_iUnion.2 ⟨j, u, rfl⟩),
          show 0 ≤ 2 * r - 1 by linarith [hr.1], show 2 * r - 1 ≤ 1 by linarith [hr.2]⟩, by
        simp only [radialPoint]
        congr 1
        ring⟩) (fun p _ => (one_smul ℝ p).symm) E.crosses_standard' i s
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hends : ∀ q ∈ S.surface, q.2 ≤ δ ∨ 1 - δ' ≤ q.2 → ∀ u v, place q u v ∈ E.surface.frames →
      0 < wedge (S.coframe q) v u := by
    rintro ⟨x, t⟩ ⟨hq, ht0, ht1⟩ (ht | ht) u v huv
    · obtain ⟨i, s, rfl⟩ := Link.mem_carrier.1 (((hbot t (ht.trans_lt hδε)).1 x).1 hq)
      refine wedge_pos_of_place ht0 (hlow i s t ⟨ht0, ht⟩) ?_ huv
      rw [(hbot t (ht.trans_lt hδε)).2 i s]
      exact wedge_collarCoframe_pos (L.deriv_ne_zero i s)
    · have ht' : 1 - ε' < t := by linarith [show 1 - δ' ≤ t from ht]
      obtain ⟨i, s, rfl⟩ := Link.mem_carrier.1 (((htop t ht').1 x).1 hq)
      refine wedge_pos_of_place ht0 (hhigh i s t ⟨ht, ht1⟩) ?_ huv
      rw [(htop t ht').2 i s]
      exact wedge_collarCoframe_pos (L'.deriv_ne_zero i s)
  let χ : E3 × ℝ → Bool := fun q => decide (q.2 ∈ Icc (0 : ℝ) 1 ∧
    ∃ u v, place q u v ∈ E.surface.frames ∧ wedge (S.coframe q) v u < 0)
  have hχe : ∀ q ∈ S.carrier, q.2 ≤ δ ∨ 1 - δ' ≤ q.2 → χ q = false := fun q hq hq' =>
    decide_eq_false fun ⟨ht, u, v, huv, h⟩ => (hends q ⟨hq, ht⟩ hq' u v huv).not_gt h
  have hχ : ContinuousOn χ S.carrier := by
    intro q hq
    by_cases hq' : q.2 < δ ∨ 1 - δ' < q.2
    · refine (continuousWithinAt_const (b := false)).congr_of_eventuallyEq ?_
        (hχe q hq (hq'.imp le_of_lt le_of_lt))
      have ho : IsOpen {p : E3 × ℝ | p.2 < δ ∨ 1 - δ' < p.2} :=
        (isOpen_lt continuous_snd continuous_const).union
          (isOpen_lt continuous_const continuous_snd)
      filter_upwards [inter_mem_nhdsWithin S.carrier (ho.mem_nhds hq')] with p hp
      exact hχe p hp.1 (hp.2.imp le_of_lt le_of_lt)
    rw [not_or, not_lt, not_lt] at hq'
    obtain ⟨V, φ, hφ, r, hr, rfl⟩ := S.exists_chart' q hq
    have ht : (φ r).2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq'.1], by linarith [hq'.2]⟩
    obtain ⟨b, hb⟩ : ∃ b, ∀ᶠ x in 𝓝 r, χ (φ x) = b := by
      have hnear : ∀ᶠ x in 𝓝 r, x ∈ V ∧ (φ x).2 ∈ Ioo (0 : ℝ) 1 :=
        (hφ.isOpen.eventually_mem hr).and ((continuous_snd.continuousAt.comp
          (hφ.differentiableAt hr).continuousAt).eventually_mem (isOpen_Ioo.mem_nhds ht))
      rcases eventually_place_mem_frames hE.2 hφ hr ht with h | h
      · refine ⟨true, (h.and hnear).mono fun x hx => decide_eq_true
          ⟨Ioo_subset_Icc_self hx.2.2, _, _, hx.1, ?_⟩⟩
        have := hφ.wedge_pos hx.2.1
        simp only [wedge] at this ⊢
        linarith
      · exact ⟨false, (h.and hnear).mono fun x hx => decide_eq_false fun ⟨_, u, v, huv, hneg⟩ =>
          (wedge_pos_of_place hx.2.2.1.le hx.1 (hφ.wedge_pos hx.2.1) huv).not_gt hneg⟩
    obtain ⟨N, hN, hNo, hrN⟩ := _root_.eventually_nhds_iff.1 (hb.and (hφ.isOpen.mem_nhds hr))
    obtain ⟨U, hU, hUe⟩ := hφ.exists_isOpen_image (fun x hx => (hN x hx).2) hNo
    refine (continuousWithinAt_const (b := b)).congr_of_eventuallyEq ?_ (hN r hrN).1
    filter_upwards [inter_mem_nhdsWithin S.carrier (hU.mem_nhds (hUe.subset ⟨r, hrN, rfl⟩).2)]
      with y hy
    obtain ⟨x, hx, rfl⟩ := hUe.superset hy
    exact (hN x hx).1
  refine ⟨S.recoloured (a := fun _ => false) (b := fun _ => false) χ hχ
    (fun i s => hχe _ (((hbot 0 hε).1 _).2 (mem_iUnion.2 ⟨i, s, rfl⟩)) (Or.inl hδ.le))
    (fun i s => hχe _ (((htop 1 (by linarith)).1 _).2 (mem_iUnion.2 ⟨i, s, rfl⟩))
      (Or.inr (by simp only; linarith))), rfl, ⟨hE.1, hE.2⟩, fun q hq u v huv => ?_⟩
  change 0 < wedge (turnCoframe (χ q) (S.coframe q)) v u
  have hturn : ∀ a b, wedge (turnCoframe true (S.coframe q)) a b = -wedge (S.coframe q) a b :=
    fun a b => (wedge_turnCoframe true _ a b).trans (neg_one_mul _)
  cases hχq : χ q
  · by_cases hq' : q.2 ≤ δ ∨ 1 - δ' ≤ q.2
    · exact hends q hq hq' u v huv
    rw [not_or, not_le, not_le] at hq'
    obtain ⟨V, φ, hφ, r, hr, rfl⟩ := S.exists_chart' q hq.1
    have ht : (φ r).2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq'.1], by linarith [hq'.2]⟩
    rcases eventually_place_mem_frames hE.2 hφ hr ht with h | h
    · refine absurd ⟨hq.2, _, _, h.self_of_nhds, ?_⟩ (of_decide_eq_false hχq)
      have := hφ.wedge_pos hr
      simp only [wedge] at this ⊢
      linarith
    · exact wedge_pos_of_place hq.2.1 h.self_of_nhds (hφ.wedge_pos hr) huv
  · obtain ⟨-, u', v', h', hneg⟩ := of_decide_eq_true hχq
    exact wedge_pos_of_place hq.2.1 h' ((hturn v' u').symm ▸ neg_pos.2 hneg) huv

end FoamCat

end
