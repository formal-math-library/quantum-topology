/-
The lasagna machine over a commutative ring: is natural (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Natural.IsNatural
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Natural.Turn

/-!
# Over a commutative ring: is natural

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Natural.IsNatural`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SphereTheory.act_fixed`: **A diffeomorphism that fixes the pole commutes with cobordisms.**
* `SphereTheory.act_image_fixed`: links and cobordisms: the case of a diffeomorphism that fixes
  the pole.
* `SphereTheory.act_image_turned`: a cobordism in tilted position and its image: rotate, then fix
  the pole.
* `SphereTheory.isNatural`: **A link homology of the sphere is natural in cobordisms.**
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

open LevelFamily

variable {k : Type} [CommRing k] {A : SpaceTheory k} (B : SphereTheory A)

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

end KhovanovStudies.RingMachine

end
