/-
A link homology of the sphere made from one of space is natural in cobordisms.
-/
import Canon.Lemmas.Lasagna.GlTwo.Natural.Turn
import Canon.Lemmas.Lasagna.Pole.Push
import Canon.Lemmas.Lasagna.Pole.Tilt
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Naturality in cobordisms of the sphere

A diffeomorphism that fixes the pole is the end of a motion of space, so commutes with the maps of
cobordisms.  Any other is a rotation followed by such a one, and after a tilt, pushed to the image,
the rotation commutes slab by slab.

## Main results

* `SphereTheory.act_fixed`: a diffeomorphism that fixes the pole commutes with cobordisms;
* `Lasagna.GlTwo.SphereTheory.isNatural`: every structure on the sphere is natural.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

open LevelFamily

/-- A diffeomorphism of the sphere read as a motion that does not depend on the time. -/
def diffeoMotion (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) : Motion :=
  Motion.ofDiffeos (fun _ => g) (g.contMDiff.comp contMDiff_snd)

theorem stereoInv_diffeoMotion {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {u : ℝ} {y : R3}
    (h : g (Knot.stereoInv y) ≠ Knot.spherePole) :
    Knot.stereoInv ((diffeoMotion g).toFun (u, y)) = g (Knot.stereoInv y) :=
  Knot.stereoInv_stereoProj_of_ne_spherePole h

/-- A diffeomorphism of the sphere read as a change between two open sets of space. -/
def diffeoChange (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) : Pole.SpaceChange where
  toOpenPartialHomeomorph :=
    { toFun := fun y => (diffeoMotion g).toFun (1, y)
      invFun := fun x => (diffeoMotion g.symm).toFun (1, x)
      source := {y | ((1 : ℝ), y) ∈ (diffeoMotion g).source}
      target := {x | ((1 : ℝ), x) ∈ (diffeoMotion g.symm).source}
      map_source' := fun y hy => by
        show g.symm (Knot.stereoInv ((diffeoMotion g).toFun (1, y))) ≠ Knot.spherePole
        rw [stereoInv_diffeoMotion hy, Diffeomorph.symm_apply_apply]
        exact Knot.stereoInv_ne_spherePole y
      map_target' := fun x hx => by
        show g (Knot.stereoInv ((diffeoMotion g.symm).toFun (1, x))) ≠ Knot.spherePole
        rw [stereoInv_diffeoMotion hx, Diffeomorph.apply_symm_apply]
        exact Knot.stereoInv_ne_spherePole x
      left_inv' := fun y hy => by
        show Knot.stereoProj ((g.symm (Knot.stereoInv ((diffeoMotion g).toFun (1, y))) : S3) :
          EuclideanSpace ℝ (Fin 4)) = y
        rw [stereoInv_diffeoMotion hy, Diffeomorph.symm_apply_apply,
          Knot.stereoProj_stereoInv]
      right_inv' := fun x hx => by
        show Knot.stereoProj ((g (Knot.stereoInv ((diffeoMotion g.symm).toFun (1, x))) : S3) :
          EuclideanSpace ℝ (Fin 4)) = x
        rw [stereoInv_diffeoMotion hx, Diffeomorph.apply_symm_apply,
          Knot.stereoProj_stereoInv]
      open_source := (diffeoMotion g).isOpen_source'.preimage
        (continuous_const.prodMk continuous_id)
      open_target := (diffeoMotion g.symm).isOpen_source'.preimage
        (continuous_const.prodMk continuous_id)
      continuousOn_toFun := (diffeoMotion g).contDiffOn'.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ hy => hy
      continuousOn_invFun := (diffeoMotion g.symm).contDiffOn'.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ hx => hx }
  contDiffOn' := (diffeoMotion g).contDiffOn'.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy => hy
  contDiffOn_symm' := (diffeoMotion g.symm).contDiffOn'.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx => hx

/-- A diffeomorphism that fixes the pole and keeps the orientation ends a motion of space. -/
theorem exists_motion_fixed (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hpole : g Pole.pole = Pole.pole) :
    ∃ G : SpaceMotion ℝ, (∀ y, G.toFun 0 y = y) ∧
      ∀ y, Knot.stereoInv (G.toFun 1 y) = g (Knot.stereoInv y) := by
  have hgc : g (turnedPole 0) = turnedPole 0 := by rw [turnedPole_zero, hpole]
  obtain ⟨G, h0, h1⟩ := exists_motion_spaceMap hg hgc
  refine ⟨G, h0, fun y => ?_⟩
  have e : ∀ z : S3, Manifold.sphereEquiv (poleTurn 0) z = z := fun z =>
    Subtype.ext (by simp [poleTurn_zero])
  have h := turn_spaceMap hgc y
  rw [e, e] at h
  rw [h1, h]

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)

/-- **A diffeomorphism that fixes the pole commutes with cobordisms.** -/
theorem SphereTheory.act_fixed {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {W : LevelFamily Q} {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hpole : g Pole.pole = Pole.pole) {τ : ℝ → Q} (hτ : W.IsTransversal τ)
    {L M L' M' : SpaceLink} (hL : W.IsLevelLink (τ 0) L) (hM : W.IsLevelLink (τ 1) M)
    (hL' : RoundLink.IsImage g L.round L'.round) (hM' : RoundLink.IsImage g M.round M'.round)
    {S : Knot.LinkCobordism L.2 M.2} (hS : W.IsPathCobordism τ S)
    {S' : Knot.LinkCobordism L'.2 M'.2}
    (hS' : ∀ G : SpaceMotion ℝ, (∀ y, G.toFun 0 y = y) →
      (∀ y, Knot.stereoInv (G.toFun 1 y) = g (Knot.stereoInv y)) →
      (moved W (Motion.ofSpaceMotion G) univ isOpen_univ
        fun _ _ _ _ _ _ => mem_univ _).IsPathCobordism (fun t => (1, τ t)) S')
    (h : ℤ) (x : A.space L h) :
    A.map S' h (B.act g hg L L' hL' h x) = B.act g hg M M' hM' h (A.map S h x) := by
  obtain ⟨G, h0, h1⟩ := exists_motion_fixed g hg hpole
  obtain ⟨PL, PM, hPL, hPM, hsq⟩ := A.exists_tracks_square (G := Motion.ofSpaceMotion G)
    (hA := fun _ _ _ _ y _ => mem_univ _) (fun y _ => h0 y)
    (fun u _ _ y _ => Motion.spaceDet_pos _ (fun y' _ => h0 y') fun _ _ => mem_univ _)
    (φ := g) (fun _ _ y _ => h1 y) hτ hL hM hL' hM' hS (hS' G h0 h1)
  rw [B.act_eq_map_motion (hD := isOpen_univ) (hA := fun _ _ _ _ y _ => mem_univ _) h0
      (subset_univ _) hg hpole (fun y => (h1 y).symm) (hτ.2.2.1 0) hL hL' hPL,
    B.act_eq_map_motion (hD := isOpen_univ) (hA := fun _ _ _ _ y _ => mem_univ _) h0
      (subset_univ _) hg hpole (fun y => (h1 y).symm) (hτ.2.2.1 1) hM hM' hPM]
  exact hsq h x

/-- In the family turned and then moved by a motion of space that ends with `g₀`, the image under
the composite `g` is the cobordism of the moved path. -/
theorem isPathCobordism_turned_moved {L M L' M' : SpaceLink} {S : Knot.LinkCobordism L.2 M.2}
    {a : S3} (hmiss : ∀ p ∈ S.carrier, Knot.stereoInv p.1 ≠ a) {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hga : ∀ z, g z = Knot.spherePole ↔ z = a) {τ : ℝ → ℝ}
    (hτ : (ofCobordism S).IsTransversal τ) (hS : (ofCobordism S).IsPathCobordism τ S)
    {S' : Knot.LinkCobordism L'.2 M'.2} (hpush : Pole.IsPushed (diffeoChange g) S S')
    (G : SpaceMotion ℝ)
    (h1 : ∀ y, Knot.stereoInv (G.toFun 1 y) =
      g ((Pole.sphereTurn a).symm (Knot.stereoInv y))) :
    (moved (turnedFamily S a hmiss) (Motion.ofSpaceMotion G) univ isOpen_univ
      fun _ _ _ _ _ _ => mem_univ _).IsPathCobordism (fun t => (1, ((1 : ℝ), τ t))) S' := by
  obtain ⟨-, hTcar, hTch⟩ := hpush
  have hτT : (turnedFamily S a hmiss).IsTransversal fun t => ((1 : ℝ), τ t) :=
    isTransversal_moved_const hτ (mem_univ _)
  -- the two motions make the one of `g`
  have hU : ∀ u ∈ (univ : Set ℝ), ∀ q ∈ (ofCobordism S).dom, ∀ w,
      (q, w) ∈ (ofCobordism S).carrier → (u, w) ∈ (diffeoMotion g).source :=
    fun u _ q _ w hw e => hmiss (w, q) hw ((hga _).1 e)
  have hone : ∀ {w : R3}, ((1 : ℝ), w) ∈ (turnMotion a).source →
      Knot.stereoInv (G.toFun 1 ((turnMotion a).toFun (1, w))) = g (Knot.stereoInv w) := by
    intro w hw
    rw [h1, turnMotion, Motion.stereoInv_ofDiffeos hw]
    simp
  have hTg : (moved (ofCobordism S) (diffeoMotion g) univ isOpen_univ hU).IsPathCobordism
      (fun t => (1, τ t)) S' := by
    refine isPathCobordism_moved (mem_univ _) hτ hS hTcar hTch fun p hp => ?_
    exact Motion.spaceDet_ofDiffeos_pos hg (fun e => hmiss p hp ((hga _).1 e))
  have tg := isTransversal_moved_const (hD := isOpen_univ) (hA := hU) hτ (mem_univ (1 : ℝ))
  have tA := isTransversal_moved_const (hD := isOpen_univ) (G := Motion.ofSpaceMotion G)
    (hA := fun _ _ _ _ w _ => mem_univ _) hτT (mem_univ (1 : ℝ))
  refine hTg.congr tg tA ((isPulled_moved contDiff_const τ).agreeAlong
    (((isPulled_moved contDiff_const _).trans (isPulled_moved contDiff_const τ)).congr
      fun z hz => ?_) hτ.1 fun z => ?_)
  · obtain ⟨hzG, hzT, -⟩ := hz
    have hnhds : ∀ᶠ w : R3 × ℝ in 𝓝 z, ((1 : ℝ), w.1) ∈ (Motion.ofSpaceMotion G).target ∧
        ((1 : ℝ), (Motion.ofSpaceMotion G).inv (1, w.1)) ∈ (turnMotion a).target := by
      have hc : ContinuousAt (fun w : R3 × ℝ => ((1 : ℝ), w.1)) z := by fun_prop
      have hi : ContinuousAt (Motion.ofSpaceMotion G).inv (1, z.1) :=
        ((Motion.ofSpaceMotion G).inv_local hzG).2.continuousAt
      exact (hc.eventually ((Motion.ofSpaceMotion G).isOpen_target.mem_nhds hzG)).and
        ((continuousAt_const.prodMk (hi.comp (f := fun w : R3 × ℝ => ((1 : ℝ), w.1)) hc)).eventually
          ((turnMotion a).isOpen_target.mem_nhds hzT))
    filter_upwards [hnhds] with w hw
    obtain ⟨-, e1⟩ := (Motion.ofSpaceMotion G).inv_spec hw.1
    obtain ⟨hs2, e2⟩ := (turnMotion a).inv_spec hw.2
    set v := (turnMotion a).inv (1, (Motion.ofSpaceMotion G).inv (1, w.1))
    have hv : Knot.stereoInv w.1 = g (Knot.stereoInv v) := by
      have e := hone hs2
      rw [e2] at e
      exact (congrArg Knot.stereoInv e1).symm.trans e
    have hgs : ((1 : ℝ), v) ∈ (diffeoMotion g).source := fun e =>
      Knot.stereoInv_ne_spherePole _ (hv.trans e)
    have hgv : (diffeoMotion g).toFun (1, v) = w.1 :=
      Knot.stereoInv_injective ((Motion.stereoInv_ofDiffeos hgs).trans hv.symm)
    refine Prod.ext ?_ rfl
    show (diffeoMotion g).inv (1, w.1) = v
    rw [← hgv]
    exact (diffeoMotion g).inv_apply hgs
  · refine (mem_moved_iff (hD := isOpen_univ) (mem_univ _) (hτT.2.2.1 _)).trans
      (Iff.trans ?_ (mem_moved_iff (hD := isOpen_univ) (mem_univ _) (mem_univ _)).symm)
    have heq : ∀ w, (τ z.2, w) ∈ (ofCobordism S).carrier →
        G.toFun 1 ((turnMotion a).toFun (1, w)) = (diffeoMotion g).toFun (1, w) := fun w hw =>
      Knot.stereoInv_injective ((hone (mem_source_turnMotion.2 (hmiss _ hw))).trans
        (Motion.stereoInv_ofDiffeos (hU 1 (mem_univ _) _ (mem_univ _) w hw)).symm)
    constructor
    · rintro ⟨v, hv, e⟩
      obtain ⟨w, hw, rfl⟩ := (mem_moved_iff (hD := isOpen_univ) (mem_univ _) (mem_univ _)).1 hv
      exact ⟨w, hw, (heq w hw).symm.trans e⟩
    · rintro ⟨w, hw, e⟩
      exact ⟨_, (mem_moved_iff (hD := isOpen_univ) (mem_univ _) (mem_univ _)).2 ⟨w, hw, rfl⟩,
        (heq w hw).trans e⟩

/-- Links and cobordisms: the case of a diffeomorphism that fixes the pole. -/
theorem SphereTheory.act_image_fixed {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hpole : g Pole.pole = Pole.pole) {L M L' M' : SpaceLink}
    (hL : RoundLink.IsImage g L.round L'.round) (hM : RoundLink.IsImage g M.round M'.round)
    {S : Knot.LinkCobordism L.2 M.2} {S' : Knot.LinkCobordism L'.2 M'.2}
    (himg : IsImageCobordism g S S') (h : ℤ) (y : A.space L h) :
    A.map S' h (B.act g hg L L' hL h y) = B.act g hg M M' hM h (A.map S h y) := by
  obtain ⟨-, hcar, hch⟩ := himg
  obtain ⟨τ, -, -, -, -, -, -, -, hτ, hS⟩ := exists_profile S
  refine B.act_fixed hg hpole hτ (hS.isLevelLink_zero hτ) (hS.isLevelLink_one hτ) hL hM hS
    (fun G h0 h1 => ?_) h y
  refine isPathCobordism_moved (mem_univ _) hτ hS ?_ (fun V φ hφ => hch V φ _ hφ fun q _ =>
    ⟨rfl, h1 _⟩) fun p _ => Motion.spaceDet_pos _ (fun y' _ => h0 y') fun _ _ => mem_univ _
  ext ⟨z, t⟩
  constructor
  · intro hz
    obtain ⟨w, hw, he⟩ := (hcar z t).1 hz
    exact ⟨(w, t), hw, Prod.ext (Knot.stereoInv_injective ((h1 w).trans he.symm)) rfl⟩
  · rintro ⟨⟨w, t'⟩, hw, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact (hcar _ _).2 ⟨w, hw, h1 w⟩

/-- A cobordism in tilted position and its image: rotate, then fix the pole. -/
theorem SphereTheory.act_image_turned {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g) {a₀ : R3}
    (ha₀ : g (Knot.stereoInv a₀) = Knot.spherePole) {L M L' M' : SpaceLink}
    (hL : RoundLink.IsImage g L.round L'.round) (hM : RoundLink.IsImage g M.round M'.round)
    {S : Knot.LinkCobordism L.2 M.2} {S' : Knot.LinkCobordism L'.2 M'.2}
    (hpush : Pole.IsPushed (diffeoChange g) S S')
    (hcurvy : ∀ c, Pole.IsCurvy {x | (x, c) ∈ S.carrier})
    (hreg : {c | ¬ Pole.IsRegularLevel S c}.Countable) (h : ℤ) (y : A.space L h) :
    A.map S' h (B.act g hg L L' hL h y) = B.act g hg M M' hM h (A.map S h y) := by
  set a := Knot.stereoInv a₀ with ha
  have hga : ∀ z, g z = Knot.spherePole ↔ z = a := fun z => by
    rw [← ha₀]
    exact g.injective.eq_iff
  have hmiss : ∀ p ∈ S.carrier, Knot.stereoInv p.1 ≠ a := fun p hp e =>
    (diffeoChange g).mem_timed_source.1 (hpush.1 hp) ((hga _).2 e)
  obtain ⟨n, c, hn, hc0, hcn, hmono, hcreg, hpath⟩ := Pole.exists_slabs_of_missed S hcurvy hreg
    (a := a₀) fun t ht => hmiss _ ht rfl
  obtain ⟨τ, hτ0, hτ1, -, hτd, hτs, -, -, hτ, hS⟩ := exists_profile S
  have hL₀ : (ofCobordism S).IsLevelLink 0 L := hτ0 ▸ hS.isLevelLink_zero hτ
  have hM₀ : (ofCobordism S).IsLevelLink 1 M := hτ1 ▸ hS.isLevelLink_one hτ
  set R := Pole.sphereTurn a with hR
  set g₀ := R.symm.trans g
  have hgg₀ : R.trans g₀ = g := Diffeomorph.ext fun z => by simp [g₀]
  have hpole : g₀ Pole.pole = Pole.pole := by
    show g (R.symm Pole.pole) = Pole.pole
    conv_lhs => rw [← Pole.sphereTurn_self a, hR, Diffeomorph.symm_apply_apply]
    exact ha₀.trans spherePole_eq_pole
  have hg₀ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g₀ :=
    (Pole.preserves_sphereTurn a).diffeomorph_symm.diffeomorph_trans hg
  have himg₁ : ∀ {c : ℝ} {K : SpaceLink}, (ofCobordism S).IsLevelLink c K → ∀ {K' : SpaceLink},
      RoundLink.IsImage g K.round K'.round → ∃ K₁ : SpaceLink,
        RoundLink.IsImage R K.round K₁.round ∧ RoundLink.IsImage g₀ K₁.round K'.round := by
    intro c K hK K' hK'
    obtain ⟨K₁, hK₁, hcomp⟩ := exists_image R K fun i t => by
      rw [spherePole_eq_pole, ne_eq, Pole.sphereTurn_eq_pole_iff]
      exact hmiss (K.2 i t, c) ((Set.ext_iff.1 hK.1 _).1 (mem_iUnion.2 ⟨i, t, rfl⟩))
    exact ⟨K₁, hK₁, hcomp g₀ K' (hgg₀.symm ▸ hK')⟩
  obtain ⟨L₁, hL₁, hL₁'⟩ := himg₁ hL₀ hL
  obtain ⟨M₁, hM₁, hM₁'⟩ := himg₁ hM₀ hM
  have hl₀ : (turnedFamily S a hmiss).IsLevelLink (1, τ 0) L₁ := by
    rw [hτ0]; exact isLevelLink_turnedFamily hmiss hL₀ hL₁
  have hl₁ : (turnedFamily S a hmiss).IsLevelLink (1, τ 1) M₁ := by
    rw [hτ1]; exact isLevelLink_turnedFamily hmiss hM₀ hM₁
  have hτT : (turnedFamily S a hmiss).IsTransversal fun t => ((1 : ℝ), τ t) :=
    isTransversal_moved_const hτ (mem_univ _)
  obtain ⟨S₁, hS₁⟩ := exists_pathCobordism hτT (L := L₁) (M := M₁) hl₀ hl₁
  have hgt : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (R.trans g₀) := hgg₀.symm ▸ hg
  have hact : ∀ {K K' K₁ : SpaceLink} (hK : RoundLink.IsImage g K.round K'.round)
      (hK₁ : RoundLink.IsImage R K.round K₁.round)
      (hK₁' : RoundLink.IsImage g₀ K₁.round K'.round) (w : A.space K h),
      B.act g hg K K' hK h w =
        B.act g₀ hg₀ K₁ K' hK₁' h (B.act R (Pole.preserves_sphereTurn a) K K₁ hK₁ h w) := by
    intro K K' K₁ hK hK₁ hK₁' w
    have e : ∀ g' (_ : g' = g) hg' (hK' : RoundLink.IsImage g' K.round K'.round),
        B.act g' hg' K K' hK' h w = B.act g hg K K' hK h w := by
      rintro _ rfl _ _
      rfl
    exact (e _ hgg₀ hgt (hgg₀.symm ▸ hK)).symm.trans
      (B.act_trans (Pole.preserves_sphereTurn a) hg₀ hgt hK₁ hK₁' (hgg₀.symm ▸ hK) h w)
  have hturn := B.act_turn hmiss hn hc0 hcn hmono hcreg (fun j hj => hpath j hj)
    hτ0 hτ1 hτd hτs hτ hS hL₁ hM₁ hS₁ h y
  rw [hact hL hL₁ hL₁', hact hM hM₁ hM₁', ← hturn]
  exact B.act_fixed hg₀ hpole hτT hl₀ hl₁ hL₁' hM₁' hS₁
    (fun G _ h1 => isPathCobordism_turned_moved hmiss hg hga hτ hS hpush G h1) h _

/-- **A link homology of the sphere is natural in cobordisms.** -/
theorem SphereTheory.isNatural : B.IsNatural := by
  intro g hg L M L' M' hL hM S S' himg h x
  suffices key : ∀ y, A.map S' h (B.act g hg L L' hL h y) =
      B.act g hg M M' hM h (A.map S h y) by
    simpa [SphereTheory.act] using key (B.chart L h x)
  intro y
  by_cases hfix : g.symm Pole.pole = Pole.pole
  · refine B.act_image_fixed hg ?_ hL hM himg h y
    conv_lhs => rw [← hfix, Diffeomorph.apply_symm_apply]
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, g (Knot.stereoInv a₀) = Knot.spherePole :=
    ⟨_, by rw [Knot.stereoInv_stereoProj_of_ne_spherePole (y := g.symm Pole.pole)
      (spherePole_eq_pole ▸ hfix), Diffeomorph.apply_symm_apply, spherePole_eq_pole]⟩
  obtain ⟨hsrc, hcar, hch⟩ := himg
  have hne : ∀ p ∈ S.carrier, g (Knot.stereoInv p.1) ≠ Knot.spherePole := fun p hp e => by
    obtain ⟨z, hz⟩ := hsrc p hp
    exact Knot.stereoInv_ne_spherePole z (hz.trans e)
  set f := diffeoChange g
  have hfg : ∀ p ∈ S.carrier,
      Knot.stereoInv (f.timed p).1 = g (Knot.stereoInv p.1) := fun p hp =>
    stereoInv_diffeoMotion (u := 1) (hne p hp)
  have hpush : Pole.IsPushed f S S' := by
    refine ⟨fun p hp => f.mem_timed_source.2 (hne p hp), ?_, fun V φ hφ => hch V φ _ hφ fun q hq =>
      ⟨rfl, hfg _ (hφ.mapsTo hq)⟩⟩
    ext ⟨z, t⟩
    constructor
    · intro hz
      obtain ⟨w, hw, he⟩ := (hcar z t).1 hz
      exact ⟨(w, t), hw, Prod.ext (Knot.stereoInv_injective ((hfg _ hw).trans he.symm)) rfl⟩
    · rintro ⟨⟨w, t'⟩, hw, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact (hcar _ _).2 ⟨w, hw, hfg _ hw⟩
  obtain ⟨S₀, ψ, δ, K, hiso, hS₀, hS₀ch, hψs, hψ0, -, hδ, hψfix, hKc, hKU, hψK, hcurvy, hreg⟩ :=
    Pole.exists_tilted S (U := {w : R3 | g (Knot.stereoInv w) ≠ Knot.spherePole})
      (isOpen_ne.preimage (g.continuous.comp Knot.contMDiff_stereoInv.continuous)) hne
  obtain ⟨T₀, hisoT, hpush₀⟩ :=
    hpush.exists_moved ψ hψs hψ0 hδ hψfix hKc hKU hψK hS₀ hS₀ch
  rw [A.map_isotopic' S S₀ hiso, A.map_isotopic' S' T₀ hisoT]
  exact B.act_image_turned hg ha₀ hL hM hpush₀ hcurvy hreg h y

end Lasagna.GlTwo

end
