/-
Images of links under diffeomorphisms of the sphere, and their isomorphisms read in space.
-/
import Canon.Lemmas.Lasagna.GlTwo.Natural.Motions
import Canon.Lemmas.Lasagna.GlTwo.Natural.Square

/-!
# Diffeomorphisms acting on links of space

The isomorphism of a diffeomorphism of the sphere between links of space, the links of space that
are images of others, and the cases in which the isomorphism is the map of a track in a moved
family.

## Main definitions and results

* `Lasagna.GlTwo.SphereTheory.act`: the isomorphism, with `act_trans`;
* `SphereTheory.act_eq_map_diffeos`, `SphereTheory.act_eq_map_motion`: it is a track's map;
* `SpaceTheory.exists_tracks_square`: two tracks that make a square with a moved cobordism;
* `LevelFamily.isLevelLink_moved_of_isImage`: the image link is the moved level link.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

/-- The link of the sphere of a link of space. -/
abbrev SpaceLink.round (L : SpaceLink) : RoundLink := ⟨L.1, L.2.associatedSphereLink⟩

/-- A monotone lift of a map of degree one of the circle is surjective. -/
theorem surjective_of_add_two_pi {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hp : ∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) : Function.Surjective θ := by
  intro y
  have hnat : ∀ (n : ℕ) (t : ℝ), θ (t + n * (2 * Real.pi)) = θ t + n * (2 * Real.pi) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro t
      push_cast
      rw [show t + (n + 1) * (2 * Real.pi) = t + n * (2 * Real.pi) + 2 * Real.pi by ring, hp, ih]
      ring
  obtain ⟨n, hn⟩ := exists_nat_ge (|y - θ 0| / (2 * Real.pi))
  rw [div_le_iff₀ Real.two_pi_pos] at hn
  obtain ⟨h₁, h₂⟩ := abs_le.1 hn
  have hu := hnat n 0
  have hl := hnat n (-(n * (2 * Real.pi)))
  simp only [zero_add, neg_add_cancel] at hu hl
  have hle : -((n : ℝ) * (2 * Real.pi)) ≤ n * (2 * Real.pi) := by linarith [abs_nonneg (y - θ 0)]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hle hθ.continuousOn
    (show y ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  exact ⟨t, ht⟩

/-- A link whose points a diffeomorphism keeps off the pole has an image in space. -/
theorem exists_image (φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (L : SpaceLink)
    (h : ∀ i t, φ (Knot.stereoInv (L.2 i t)) ≠ Knot.spherePole) :
    ∃ K : SpaceLink, RoundLink.IsImage φ L.round K.round ∧
      ∀ (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (N : SpaceLink), RoundLink.IsImage (φ.trans g) L.round N.round →
        RoundLink.IsImage g K.round N.round := by
  obtain ⟨K, hK⟩ := exists_toSphere_eq (L.2.associatedSphereLink.mapDiffeo φ) fun i t => by
    rw [Knot.Link.mapDiffeo_apply, Knot.Link.Isotopy.associatedSphereLink_coe]
    exact h i t
  have hKi : ∀ i t, Knot.stereoInv (K i t) = φ (L.2.associatedSphereLink i t) := fun i t => by
    rw [← Knot.Link.toSphere_apply, hK, Knot.Link.mapDiffeo_apply]
  refine ⟨⟨L.1, K⟩, ⟨Equiv.refl _, fun _ t => t, fun i => ⟨contDiff_id, fun t => by simp,
    fun _ => rfl, fun t => ?_⟩⟩, ?_⟩
  · exact (hKi i t).symm.trans (Knot.Link.Isotopy.associatedSphereLink_coe K i t).symm
  · rintro g N ⟨e, θ, hθ⟩
    refine ⟨e, θ, fun i => ⟨(hθ i).1, (hθ i).2.1, (hθ i).2.2.1, fun t => ?_⟩⟩
    show g (K.associatedSphereLink i t) = _
    rw [Knot.Link.Isotopy.associatedSphereLink_coe, hKi, ← (hθ i).2.2.2 t]
    rfl

namespace LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q} {G : Motion}
  {D : Set ℝ} {hD : IsOpen D}
  {hA : ∀ u ∈ D, ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier → (u, y) ∈ G.source}

/-- The image of a level link under the diffeomorphism that the motion reads is the moved level
link. -/
theorem isLevelLink_moved_of_isImage {u : ℝ} {q : Q} {L L' : SpaceLink} (hu : u ∈ D)
    (hq : q ∈ W.dom) (hL : W.IsLevelLink q L) {φ : S3 → S3}
    (hread : ∀ y ∈ L.2.carrier, Knot.stereoInv (G.toFun (u, y)) = φ (Knot.stereoInv y))
    (himg : RoundLink.IsImage φ L.round L'.round)
    (hdet : ∀ y ∈ L.2.carrier, 0 < spaceDet (G.spaceDeriv (u, y))) :
    (moved W G D hD hA).IsLevelLink (u, q) L' := by
  obtain ⟨e, θ, hθ⟩ := himg
  have hp : ∀ i t, L'.2 (e i) (θ i t) = G.toFun (u, L.2 i t) := fun i t => by
    refine Knot.stereoInv_injective ?_
    have h := (hθ i).2.2.2 t
    simp only [SpaceLink.round, Knot.Link.Isotopy.associatedSphereLink_coe] at h
    rw [hread _ (mem_iUnion.2 ⟨i, t, rfl⟩), h]
  have hsurj : ∀ i, Function.Surjective (θ i) := fun i =>
    surjective_of_add_two_pi (hθ i).1.continuous (hθ i).2.2.1
  refine isLevelLink_moved (hD := hD) (hA := hA) hu hq hL ?_ (fun i s => ?_) hdet
  · ext x
    constructor
    · intro hx
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨t, rfl⟩ := hsurj (e.symm i) s
      refine ⟨L.2 (e.symm i) t, mem_iUnion.2 ⟨_, t, rfl⟩, ?_⟩
      show G.toFun (u, _) = _
      rw [← hp, e.apply_symm_apply]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨e i, θ i t, hp i t⟩
  obtain ⟨t, rfl⟩ := hsurj (e.symm i) s
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  have hk := (hθ j).2.1 t
  refine ⟨j, t, (deriv (θ j) t)⁻¹, inv_pos.2 hk, hp j t, ?_⟩
  have hs : (u, L.2 j t) ∈ G.source :=
    hA u hu q hq _ ((Set.ext_iff.1 hL.1 _).1 (mem_iUnion.2 ⟨j, t, rfl⟩))
  have h1 : HasDerivAt (fun r => G.toFun (u, L.2 j r))
      (G.spaceDeriv (u, L.2 j t) (deriv (L.2 j) t)) t :=
    ((G.contDiffOn'.contDiffAt (G.isOpen_source'.mem_nhds hs)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t u).prodMk
        ((L.2.contDiff j).differentiable (by simp) t).hasDerivAt)
  have h2 : HasDerivAt (fun r => L'.2 (e j) (θ j r))
      (deriv (θ j) t • deriv (L'.2 (e j)) (θ j t)) t :=
    (((L'.2.contDiff (e j)).differentiable (by simp) _).hasDerivAt).scomp t
      ((hθ j).1.differentiable (by simp) t).hasDerivAt
  have h := (h2.congr_of_eventuallyEq (Eventually.of_forall fun r => (hp j r).symm)).unique h1
  rw [← h, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]

/-- The points of a track are the moved points of the first link. -/
theorem track_carrier {q : Q} (hq : q ∈ W.dom) (h01 : Icc 0 1 ⊆ D) {L L' : SpaceLink}
    (hL : W.IsLevelLink q L) {P : Knot.LinkCobordism L.2 L'.2}
    (hP : (moved W G D hD hA).IsPathCobordism (fun t => (ramp t, q)) P) (t : ℝ) (x : R3) :
    (x, t) ∈ P.carrier ↔ x ∈ (fun y => G.toFun (ramp t, y)) '' L.2.carrier := by
  rw [hP.1, hL.1]
  exact mem_moved_iff (hD := hD) (hA := hA) (h01 (ramp_mem t)) hq

end LevelFamily

/-- A link is its own image under the identity. -/
theorem RoundLink.isImage_id (K : RoundLink) : RoundLink.IsImage id K K :=
  ⟨Equiv.refl _, fun _ t => t,
    fun _ => ⟨contDiff_id, fun t => by simp, fun _ => rfl, fun _ => rfl⟩⟩

/-- **A motion gives two tracks that make a square with a path cobordism and the moved one.** -/
theorem SpaceTheory.exists_tracks_square {k : Type} [Field k] (A : SpaceTheory k) {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q}
    {G : Motion} {hA : ∀ u ∈ (univ : Set ℝ), ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier →
      (u, y) ∈ G.source}
    (h0 : ∀ y, (0, y) ∈ G.source → G.toFun (0, y) = y)
    (hdet : ∀ u, ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier → 0 < spaceDet (G.spaceDeriv (u, y)))
    {φ : S3 → S3}
    (hread : ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier →
      Knot.stereoInv (G.toFun (1, y)) = φ (Knot.stereoInv y))
    {τ : ℝ → Q} (hτ : W.IsTransversal τ) {L M L' M' : SpaceLink} (hL : W.IsLevelLink (τ 0) L)
    (hM : W.IsLevelLink (τ 1) M) (hL' : RoundLink.IsImage φ L.round L'.round)
    (hM' : RoundLink.IsImage φ M.round M'.round) {S : Knot.LinkCobordism L.2 M.2}
    (hS : W.IsPathCobordism τ S) {S' : Knot.LinkCobordism L'.2 M'.2}
    (hS' : (LevelFamily.moved W G univ isOpen_univ hA).IsPathCobordism (fun t => (1, τ t)) S') :
    ∃ (PL : Knot.LinkCobordism L.2 L'.2) (PM : Knot.LinkCobordism M.2 M'.2),
      (LevelFamily.moved W G univ isOpen_univ hA).IsPathCobordism (fun t => (ramp t, τ 0)) PL ∧
      (LevelFamily.moved W G univ isOpen_univ hA).IsPathCobordism (fun t => (ramp t, τ 1)) PM ∧
      ∀ h x, A.map S' h (A.map PL h x) = A.map PM h (A.map S h x) := by
  obtain ⟨hr0, hr1⟩ := hτ.isRegular_ends
  have hat : ∀ {q}, W.IsRegular q → ∀ {K}, W.IsLevelLink q K → ∀ {u} {ψ : S3 → S3} {K'},
      (∀ y, (q, y) ∈ W.carrier → Knot.stereoInv (G.toFun (u, y)) = ψ (Knot.stereoInv y)) →
      RoundLink.IsImage ψ K.round K'.round →
      (LevelFamily.moved W G univ isOpen_univ hA).IsLevelLink (u, q) K' :=
    fun {q} hq {K} hK {u} {ψ} {K'} hr hi => LevelFamily.isLevelLink_moved_of_isImage
      (mem_univ _) hq.1 hK (fun y hy => hr y ((Set.ext_iff.1 hK.1 y).1 hy)) hi
      fun y hy => hdet u q hq.1 y ((Set.ext_iff.1 hK.1 y).1 hy)
  have hid : ∀ {q}, q ∈ W.dom → ∀ y, (q, y) ∈ W.carrier →
      Knot.stereoInv (G.toFun (0, y)) = id (Knot.stereoInv y) := fun hq y hy => by
    rw [h0 y (hA 0 (mem_univ _) _ hq y hy), id_eq]
  have tPL := LevelFamily.isTransversal_moved_ramp (hD := isOpen_univ) (hA := hA) hr0
    (subset_univ (Icc (0 : ℝ) 1))
  have tPM := LevelFamily.isTransversal_moved_ramp (hD := isOpen_univ) (hA := hA) hr1
    (subset_univ (Icc (0 : ℝ) 1))
  obtain ⟨PL, hPL⟩ := LevelFamily.exists_pathCobordism tPL (L := L) (M := L')
    (by simpa using hat hr0 hL (hid hr0.1) (RoundLink.isImage_id _))
    (by simpa using hat hr0 hL (hread _ hr0.1) hL')
  obtain ⟨PM, hPM⟩ := LevelFamily.exists_pathCobordism tPM (L := M) (M := M')
    (by simpa using hat hr1 hM (hid hr1.1) (RoundLink.isImage_id _))
    (by simpa using hat hr1 hM (hread _ hr1.1) hM')
  exact ⟨PL, PM, hPL, hPM, fun h x => DFunLike.congr_fun (A.map_moved_square
    (subset_univ _) h0 hτ hL (hat hr1 hM (hread _ hr1.1) hM') hS hS' hPL hPM h) x⟩

namespace SphereTheory

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)

/-- The isomorphism of a diffeomorphism between links of space. -/
def act (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (L L' : SpaceLink) (hL : RoundLink.IsImage g L.round L'.round) (h : ℤ) :
    A.space L h ≃ₗ[k] A.space L' h :=
  (B.chart L h).symm.trans ((B.transport g hg _ _ hL h).trans (B.chart L' h))

/-- A composite acts by the composite. -/
theorem act_trans {g g' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hg' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g')
    (hgg' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (g.trans g'))
    {L L' L'' : SpaceLink} (hL : RoundLink.IsImage g L.round L'.round)
    (hL' : RoundLink.IsImage g' L'.round L''.round)
    (hL'' : RoundLink.IsImage (g.trans g') L.round L''.round) (h : ℤ) (x : A.space L h) :
    B.act (g.trans g') hgg' L L'' hL'' h x =
      B.act g' hg' L' L'' hL' h (B.act g hg L L' hL h x) := by
  simp [act, B.transport_trans' g g' hg hg' hgg' _ _ _ hL hL' hL'']

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q} {D : Set ℝ}
  {hD : IsOpen D} {q : Q}

/-- The last stage of a family that starts at rest acts by the map of its track. -/
theorem act_eq_map_diffeos {G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    {hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => G q.1 q.2}
    {hA : ∀ u ∈ D, ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier → (u, y) ∈ (Motion.ofDiffeos G hG).source}
    (h0 : ∀ x, G 0 x = x) (h01 : Icc 0 1 ⊆ D) {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hg1 : G 1 = g)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hq : q ∈ W.dom) {L L' : SpaceLink} (hL : W.IsLevelLink q L)
    (himg : RoundLink.IsImage g L.round L'.round) {P : Knot.LinkCobordism L.2 L'.2}
    (hP : (LevelFamily.moved W (Motion.ofDiffeos G hG) D hD hA).IsPathCobordism
      (fun t => (ramp t, q)) P) (h : ℤ) (x : A.space L h) :
    B.act g hg L L' himg h x = A.map P h x := by
  subst hg1
  have hG' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 => G (ramp p.1) p.2 :=
    hG.comp ((contDiff_ramp.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have key := B.transport_track' (fun t => G (ramp t)) hG' (fun z => by simp [h0])
  simp only [ramp_one] at key
  have hcar : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, (z, t) ∈ P.carrier ↔
      Knot.stereoInv z ∈ G (ramp t) '' (Knot.stereoInv '' L.2.carrier) := by
    intro t _ z
    rw [LevelFamily.track_carrier hq h01 hL hP]
    have hsrc : ∀ y ∈ L.2.carrier, (ramp t, y) ∈ (Motion.ofDiffeos G hG).source := fun y hy =>
      hA _ (h01 (ramp_mem t)) q hq y ((Set.ext_iff.1 hL.1 y).1 hy)
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, mem_image_of_mem _ hy, (Motion.stereoInv_ofDiffeos (hsrc y hy)).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, e⟩
      exact ⟨y, hy, Knot.stereoInv_injective ((Motion.stereoInv_ofDiffeos (hsrc y hy)).trans e)⟩
  simpa [act] using key hg L L' himg P hcar h ((B.chart L h).symm x)

/-- A diffeomorphism that fixes the pole and ends a motion of space from rest acts by the map of
the track. -/
theorem act_eq_map_motion {G : SpaceMotion ℝ}
    {hA : ∀ u ∈ D, ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier →
      (u, y) ∈ (Motion.ofSpaceMotion G).source}
    (h0 : ∀ y, G.toFun 0 y = y) (h01 : Icc 0 1 ⊆ D) {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hpole : g Pole.pole = Pole.pole)
    (h1 : ∀ y, g (Knot.stereoInv y) = Knot.stereoInv (G.toFun 1 y)) (hq : q ∈ W.dom)
    {L L' : SpaceLink} (hL : W.IsLevelLink q L)
    (himg : RoundLink.IsImage g L.round L'.round) {P : Knot.LinkCobordism L.2 L'.2}
    (hP : (LevelFamily.moved W (Motion.ofSpaceMotion G) D hD hA).IsPathCobordism
      (fun t => (ramp t, q)) P) (h : ℤ) (x : A.space L h) :
    B.act g hg L L' himg h x = A.map P h x := by
  have key := B.transport_motion' g hg hpole (G.reparam ramp contDiff_ramp)
    (fun y => by simp [SpaceMotion.reparam, h0]) (fun y => by simp [SpaceMotion.reparam, h1])
    L L' himg P (fun t _ z => LevelFamily.track_carrier hq h01 hL hP t z) h
    ((B.chart L h).symm x)
  simpa [act] using key

end SphereTheory

end Lasagna.GlTwo

end
