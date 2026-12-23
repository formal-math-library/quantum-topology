/-
Diffeomorphisms of the sphere that fix a half sphere round a link.
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.BallMap
import Canon.Lemmas.Lasagna.GlTwo.Natural.Image

/-!
# Diffeomorphisms that fix a half sphere round a link

A diffeomorphism that keeps the orientation and fixes an open half sphere, or its image under
another one, that holds a link acts on it as the identity: it is moved to one that fixes a half
space and the pole, and that one ends a motion of space which fixes the link.  So two
diffeomorphisms that agree on such a set, say on a round ball of space, give one isomorphism.

## Main results

* `Lasagna.GlTwo.SphereTheory.act_self_of_fixed_convex`: for a fixed convex set and pole;
* `Lasagna.GlTwo.SphereTheory.transport_congr_side`: two diffeomorphisms that agree on the image
  of a half sphere;
* `Lasagna.GlTwo.SphereTheory.transport_congr_ball`: in particular on a ball.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

/-- A diffeomorphism that fixes the pole and a convex open set ends a motion of space that fixes
the set. -/
theorem exists_motion_fixing (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hpole : g Pole.pole = Pole.pole) {O : Set R3} (hO : IsOpen O) (hc : Convex ℝ O) {o : R3}
    (ho : o ∈ O) (hfix : ∀ u ∈ O, g (Knot.stereoInv u) = Knot.stereoInv u)
    (hinj : ∀ u, Function.Injective (fderiv ℝ (spaceMap g 0 0) u)) :
    ∃ G : SpaceMotion ℝ, (∀ u, G.toFun 0 u = u) ∧
      (∀ u, g (Knot.stereoInv u) = Knot.stereoInv (G.toFun 1 u)) ∧
      ∀ t, ∀ u ∈ O, G.toFun t u = u := by
  have hgc : g (turnedPole 0) = turnedPole 0 := by rw [turnedPole_zero, hpole]
  have hread : ∀ u, Knot.stereoInv (spaceMap g 0 0 u) = g (Knot.stereoInv u) := fun u => by
    have e : ∀ z : S3, Manifold.sphereEquiv (poleTurn 0) z = z := fun z =>
      Subtype.ext (by simp [poleTurn_zero])
    have h := turn_spaceMap hgc u
    rwa [e, e] at h
  have hf : ∀ u ∈ O, spaceMap g 0 0 u = u := fun u hu =>
    Knot.stereoInv_injective ((hread u).trans (hfix u hu))
  have hsm := contDiff_spaceMap hgc
  -- the motion read from the point `o`
  let F : SpaceMotion ℝ :=
    { toFun := fun _ u => spaceMap g 0 0 (u + o) - o
      contDiff' := (hsm.comp (contDiff_snd.add contDiff_const)).sub contDiff_const
      injective' := fun _ u v h => add_right_cancel
        (injective_spaceMap hgc (sub_left_injective h))
      fderiv_injective' := fun _ u => by
        show Function.Injective (fderiv ℝ (fun v => spaceMap g 0 0 (v + o) - o) u)
        rw [fderiv_sub_const, fderiv_comp_add_right]
        exact hinj _ }
  have hF : ∀ u, u + o ∈ O → F.toFun 0 u = u := fun u hu => by
    show spaceMap g 0 0 (u + o) - o = u
    rw [hf _ hu, add_sub_cancel_right]
  have hd : fderiv ℝ (F.toFun 0) 0 = ContinuousLinearMap.id ℝ R3 := by
    have e : F.toFun 0 =ᶠ[𝓝 0] id := by
      refine eventually_of_mem ((hO.preimage (continuous_add_const o)).mem_nhds ?_) hF
      simpa using ho
    rw [e.fderiv_eq, fderiv_id]
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, u + o ∈ O → F.shrink.toFun (s, 0) u = u := by
    intro s hs u hu
    by_cases h0 : s = 0
    · subst h0
      rw [F.shrink_zero, hd]
      rfl
    show F.shrinkFun (s, 0) u = u
    have hsu : s • u + o ∈ O := by
      convert hc ho hu (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s) using 1
      simp only [sub_smul, one_smul, smul_add]
      abel
    rw [F.shrinkFun_of_ne_zero h0, hF _ hsu, hF 0 (by simpa using ho)]
    simp [smul_smul, inv_mul_cancel₀ h0]
  refine ⟨⟨fun t u => F.shrink.toFun (ramp t, 0) (u - o) + o, ?_, fun t u v h => ?_, fun t u => ?_⟩,
    fun u => ?_, fun u => ?_, fun t u hu => ?_⟩
  · exact (F.shrink.contDiff'.comp (f := fun x : ℝ × R3 => ((ramp x.1, (0 : ℝ)), x.2 - o))
      (((contDiff_ramp.comp contDiff_fst).prodMk contDiff_const).prodMk
        (contDiff_snd.sub contDiff_const))).add contDiff_const
  · exact sub_left_injective (F.shrink.injective' _ (add_right_cancel h))
  · show Function.Injective (fderiv ℝ (fun v => F.shrink.toFun (ramp t, 0) (v - o) + o) u)
    rw [fderiv_add_const, fderiv_comp_sub]
    exact F.shrink.fderiv_injective' _ _
  · show F.shrink.toFun (ramp 0, 0) (u - o) + o = u
    rw [ramp_zero, F.shrink_zero, hd]
    simp
  · show _ = Knot.stereoInv (F.shrink.toFun (ramp 1, 0) (u - o) + o)
    rw [ramp_one, F.shrink_one, ← hread]
    simp [F]
  · show F.shrink.toFun (ramp t, 0) (u - o) + o = u
    rw [hs _ (ramp_mem t) _ (by simpa using hu), sub_add_cancel]

/-- The linear parts of a diffeomorphism read in space are injective. -/
theorem injective_fderiv_read (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (hpole : g Pole.pole = Pole.pole)
    (u : R3) : Function.Injective (fderiv ℝ (spaceMap g 0 0) u) :=
  injective_fderiv_spaceMap (by rw [turnedPole_zero, hpole]) u

namespace SphereTheory

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)

/-- A diffeomorphism that fixes the pole and a convex open set round a link acts on the link as
the identity. -/
theorem act_self_of_fixed_convex {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hpole : g Pole.pole = Pole.pole) {O : Set R3} (hO : IsOpen O) (hc : Convex ℝ O) {o : R3}
    (ho : o ∈ O) (hfix : ∀ u ∈ O, g (Knot.stereoInv u) = Knot.stereoInv u) {L : SpaceLink}
    (hL : L.2.carrier ⊆ O) (hi : RoundLink.IsImage g L.round L.round) (h : ℤ) (x : A.space L h) :
    B.act g hg L L hi h x = x := by
  obtain ⟨G, h0, h1, hG⟩ :=
    exists_motion_fixing g hpole hO hc ho hfix (injective_fderiv_read g hpole)
  have key := B.transport_motion' g hg hpole G h0 h1 L L hi
    (Knot.LinkCobordism.cylinder L.2) (fun t _ z => ?_) h ((B.chart L h).symm x)
  · simpa [act, A.map_cylinder'] using key
  show z ∈ L.2.carrier ↔ _
  rw [image_congr fun y hy => hG t y (hL hy), image_id']

/-- The transports by two diffeomorphisms with the same values are equal. -/
theorem transport_congr {g g' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (e : ∀ z, g z = g' z) {hg hg'}
    {K K' : RoundLink} {hi : RoundLink.IsImage g K K'} {hi' : RoundLink.IsImage g' K K'} (h : ℤ)
    (x : B.space K h) : B.transport g hg K K' hi h x = B.transport g' hg' K K' hi' h x := by
  obtain rfl : g = g' := Diffeomorph.ext e
  rfl

/-- A diffeomorphism that fixes an open half sphere, seen through a diffeomorphism `φ`, which
holds a link transports the homology of the link to itself as the identity. -/
theorem transport_self_of_fixed_side {g φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hφ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) φ)
    (hfix : ∀ z, 0 < (φ z : EuclideanSpace ℝ (Fin 4)) 0 → g z = z) {L : SpaceLink}
    (hL : ∀ y ∈ L.2.carrier, 0 < (φ (Knot.stereoInv y) : EuclideanSpace ℝ (Fin 4)) 0)
    (hi : RoundLink.IsImage g L.round L.round) (h : ℤ) (x : B.space L.round h) :
    B.transport g hg L.round L.round hi h x = x := by
  set g' := φ.symm.trans (g.trans φ)
  have hg' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g' :=
    hφ.diffeomorph_symm.diffeomorph_trans (hg.diffeomorph_trans hφ)
  have happ : ∀ z, g' z = φ (g (φ.symm z)) := fun z => rfl
  have hside : ∀ z : S3, 0 < (z : EuclideanSpace ℝ (Fin 4)) 0 → g' z = z := fun z hz => by
    rw [happ, hfix _ (by rwa [φ.apply_symm_apply]), φ.apply_symm_apply]
  -- the pole is a limit of points of the positive side
  have hpole : g' Pole.pole = Pole.pole := by
    have hc : Continuous fun s : ℝ => pencilPoint s 1 :=
      (contMDiff_pencilPoint contDiff_id contDiff_const fun _ => by positivity).continuous
    have h0 : pencilPoint 0 1 = Pole.pole := by
      refine Subtype.ext ?_
      rw [coe_pencilPoint (by norm_num)]
      ext i
      fin_cases i <;> simp [Pole.pole]
    have key : EqOn (fun s : ℝ => g' (pencilPoint s 1)) (fun s => pencilPoint s 1) (Ioi 0) :=
      fun s hs => hside _ (by
        rw [coe_pencilPoint (by positivity)]
        simpa using mul_pos (inv_pos.2 (Real.sqrt_pos.2 (show 0 < s ^ 2 + 1 ^ 2 by positivity)))
          (show 0 < s from hs))
    have := key.closure (g'.continuous.comp hc) hc
      (show (0 : ℝ) ∈ closure (Ioi 0) by rw [closure_Ioi]; exact self_mem_Ici)
    simpa [h0] using this
  have hfix' : ∀ u ∈ {u : R3 | 0 < u 0}, g' (Knot.stereoInv u) = Knot.stereoInv u := fun u hu =>
    hside _ (by rw [stereoInv_zero_eq]; exact div_pos (mul_pos two_pos hu) (by positivity))
  -- the link moved to the positive side
  obtain ⟨L', hL', -⟩ := exists_image φ L fun i t => by
    obtain ⟨v, hv, -⟩ := exists_side_pos (hL _ (mem_iUnion.2 ⟨i, t, rfl⟩))
    rw [← hv]
    exact Knot.stereoInv_ne_spherePole v
  have hsub : L'.2.carrier ⊆ {u : R3 | 0 < u 0} := fun v hv => by
    obtain ⟨y, hy, e⟩ := hL'.exists_preimage hv
    obtain ⟨v', hv', hpos⟩ := exists_side_pos (hL y hy)
    rw [← hv'] at e
    rwa [Knot.stereoInv_injective e]
  have hi' : RoundLink.IsImage g' L'.round L'.round := by
    refine ⟨Equiv.refl _, fun _ t => t, fun i => ⟨contDiff_id, fun t => by simp, fun _ => rfl,
      fun t => ?_⟩⟩
    rw [round_apply]
    exact (hfix' _ (hsub (mem_iUnion.2 ⟨i, t, rfl⟩))).trans (round_apply L' i t).symm
  have hid : ∀ y, B.transport g' hg' L'.round L'.round hi' h y = y := fun y => by
    have key := B.act_self_of_fixed_convex hg' hpole (isOpen_lt continuous_const (by fun_prop))
      (convex_halfSpace_gt
        (f := fun u : R3 => u 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
      (show (EuclideanSpace.single 0 1 : R3) ∈ {u : R3 | 0 < u 0} by simp) hfix' hsub hi' h
      (B.chart L' h y)
    simpa [act] using key
  refine (B.transport φ hφ L.round L'.round hL' h).injective ?_
  rw [← B.transport_trans' g φ hg hφ (hg.diffeomorph_trans hφ) _ _ _ hi hL' (hi.comp hL'),
    ← hid (B.transport φ hφ L.round L'.round hL' h x),
    ← B.transport_trans' φ g' hφ hg' (hφ.diffeomorph_trans hg') _ _ _ hL' hi' (hL'.comp hi')]
  exact B.transport_congr (fun z => by simp [happ]) h x

/-- Two diffeomorphisms that agree on an open half sphere, seen through a diffeomorphism `φ`,
which holds a link give one isomorphism. -/
theorem transport_congr_side {g g' φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hg' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g')
    (hφ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) φ)
    (heq : ∀ z, 0 < (φ z : EuclideanSpace ℝ (Fin 4)) 0 → g z = g' z) {L : SpaceLink}
    (hL : ∀ y ∈ L.2.carrier, 0 < (φ (Knot.stereoInv y) : EuclideanSpace ℝ (Fin 4)) 0)
    {K : RoundLink} (hi : RoundLink.IsImage g L.round K) (hi' : RoundLink.IsImage g' L.round K)
    (h : ℤ) (x : B.space L.round h) :
    B.transport g hg L.round K hi h x = B.transport g' hg' L.round K hi' h x := by
  set d := g'.trans g.symm
  have hd := hg'.diffeomorph_trans hg.diffeomorph_symm
  have hfix : ∀ z, 0 < (φ z : EuclideanSpace ℝ (Fin 4)) 0 → d z = z := fun z hz => by
    show g.symm (g' z) = z
    rw [← heq z hz, g.symm_apply_apply]
  have hid : RoundLink.IsImage d L.round L.round :=
    ⟨Equiv.refl _, fun _ t => t, fun i => ⟨contDiff_id, fun t => by simp, fun _ => rfl, fun t => by
      rw [round_apply]
      exact (hfix _ (hL _ (mem_iUnion.2 ⟨i, t, rfl⟩))).trans (round_apply L i t).symm⟩⟩
  rw [← B.transport_self_of_fixed_side hd hφ hfix hL hid h x,
    ← B.transport_trans' d g hd hg (hd.diffeomorph_trans hg) _ _ _ hid hi (hid.comp hi),
    B.transport_self_of_fixed_side hd hφ hfix hL hid h x]
  exact B.transport_congr (fun z => by simp [d]) h x

/-- Two diffeomorphisms that agree on a round ball of space round a link give one isomorphism. -/
theorem transport_congr_ball {g g' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hg' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g')
    {o : R3} {r : ℝ} (hr : 0 < r)
    (heq : ∀ u ∈ Metric.ball o r, g (Knot.stereoInv u) = g' (Knot.stereoInv u))
    {L : SpaceLink} (hL : L.2.carrier ⊆ Metric.ball o r) {K : RoundLink}
    (hi : RoundLink.IsImage g L.round K) (hi' : RoundLink.IsImage g' L.round K) (h : ℤ)
    (x : B.space L.round h) :
    B.transport g hg L.round K hi h x = B.transport g' hg' L.round K hi' h x := by
  refine B.transport_congr_side hg hg' (preserves_ballMap o hr) (fun z hz => ?_)
    (fun y hy => (ballMap_pos_iff o hr y).2 (by rw [← dist_eq_norm]; exact hL hy)) hi hi' h x
  have hne : z ≠ Knot.spherePole := fun e => by
    rw [e, spherePole_eq_pole, ballMap_pole_zero o hr] at hz
    linarith
  rw [← Knot.stereoInv_stereoProj_of_ne_spherePole hne] at hz ⊢
  exact heq _ (by rw [Metric.mem_ball, dist_eq_norm]; exact (ballMap_pos_iff o hr _).1 hz)

end SphereTheory

end Lasagna.GlTwo

end
