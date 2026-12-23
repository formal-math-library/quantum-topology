/-
The lasagna machine without quantum degrees: products for balls from products on separated links
(Ball, Straighten).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Ball.Straighten

/-!
# Without quantum degrees: products for balls from products on separated links

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Ball.Straighten`,
whose other lemmas are used as they are.

## Main definitions and results

* `SphereTheory.act_mul_natural`
* `SphereTheory.act_mul_of_family`
* `SphereTheory.act_prodAlong`
* `SphereTheory.act_prodAlong_trans`
* `SphereTheory.map_prodAlong`
* `SphereTheory.prodAlong`
* `SphereTheory.prodAlong_eq_of_family`
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

variable {L K L' K' : SpaceLink}

namespace Straightens

open Lasagna.GlTwo.Straightens

variable {φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}

end Straightens

namespace SphereTheory

open Lasagna.GlTwo.SphereTheory

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (P : SplitProduct A)

/-- The product of two links that `φ` straightens. -/
def prodAlong (φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
    (hφ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) φ)
    (hd : ∀ i j s t, L.2 i s ≠ K.2 j t) (hs : Straightens φ L K) {a b c : ℤ} (hc : a + b = c) :
    A.space L a →ₗ[k] A.space K b →ₗ[k] A.space (L.union K hd) c :=
  ((P.mul (hs.isSeparated hs.isImage_imageLeft hs.isImage_imageRight) hc).compl₁₂
    (B.act φ hφ L _ hs.isImage_imageLeft a).toLinearMap
    (B.act φ hφ K _ hs.isImage_imageRight b).toLinearMap).compr₂
    (B.act φ hφ (L.union K hd)
      (hs.imageLeft.join hs.imageRight (hs.isSeparated hs.isImage_imageLeft hs.isImage_imageRight))
      (hs.isImage_imageLeft.join hd
        (hs.isSeparated hs.isImage_imageLeft hs.isImage_imageRight) hs.isImage_imageRight)
      c).symm.toLinearMap

variable {φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
  (hφ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) φ)

/-- Through any images: cobordisms on the two sides act on the factors. -/
theorem act_mul_natural {M N Li Ki Mi Ni : SpaceLink} {hd : ∀ i j s t, L.2 i s ≠ K.2 j t}
    {hd' : ∀ i j s t, M.2 i s ≠ N.2 j t} {S : Knot.LinkCobordism L.2 M.2}
    {S' : Knot.LinkCobordism K.2 N.2}
    {T : Knot.LinkCobordism (L.union K hd).2 (M.union N hd').2} (hT : IsUnionOf T S S')
    (hS : ∀ p ∈ S.carrier, ∃ x : R3, Knot.stereoInv x = φ (Knot.stereoInv p.1) ∧ x 0 < 0)
    (hS' : ∀ p ∈ S'.carrier, ∃ x : R3, Knot.stereoInv x = φ (Knot.stereoInv p.1) ∧ 0 < x 0)
    (hL : RoundLink.IsImage φ L.round Li.round) (hK : RoundLink.IsImage φ K.round Ki.round)
    (hM : RoundLink.IsImage φ M.round Mi.round) (hN : RoundLink.IsImage φ N.round Ni.round)
    (h : IsSeparated Li Ki) (h' : IsSeparated Mi Ni) {a b c : ℤ} (hc : a + b = c)
    (x : A.space L a) (y : A.space K b) :
    B.act φ hφ (M.union N hd') (Mi.join Ni h') (hM.join hd' h' hN) c
      (A.map T c ((B.act φ hφ (L.union K hd) (Li.join Ki h) (hL.join hd h hK) c).symm
        (P.mul h hc (B.act φ hφ L Li hL a x) (B.act φ hφ K Ki hK b y)))) =
      P.mul h' hc (B.act φ hφ M Mi hM a (A.map S a x))
        (B.act φ hφ N Ni hN b (A.map S' b y)) := by
  have hne : ∀ p ∈ T.carrier, φ (Knot.stereoInv p.1) ≠ Knot.spherePole := by
    intro p hp
    rw [hT.1] at hp
    obtain ⟨z, hz, -⟩ | ⟨z, hz, -⟩ := hp.imp (hS p) (hS' p) <;>
      exact hz ▸ Knot.stereoInv_ne_spherePole z
  have mS : S.carrier ⊆ T.carrier := hT.1 ▸ subset_union_left
  have mS' : S'.carrier ⊆ T.carrier := hT.1 ▸ subset_union_right
  have hdisj : Disjoint S.carrier S'.carrier := disjoint_left.2 fun p hp hp' => by
    obtain ⟨z, hz, hlt⟩ := hS p hp
    obtain ⟨z', hz', hgt⟩ := hS' p hp'
    rw [Knot.stereoInv_injective (hz.trans hz'.symm)] at hlt
    exact lt_asymm hlt hgt
  have hex : ∀ {X Y X' Y' : SpaceLink} (R : Knot.LinkCobordism X.2 Y.2), R.carrier ⊆ T.carrier →
      (∀ y ∈ X.2.carrier, φ (Knot.stereoInv y) ≠ Knot.spherePole) →
      (∀ y ∈ Y.2.carrier, φ (Knot.stereoInv y) ≠ Knot.spherePole) →
      RoundLink.IsImage φ X.round X'.round → RoundLink.IsImage φ Y.round Y'.round →
        ∃ R' : Knot.LinkCobordism X'.2 Y'.2,
          IsCarried (sweep (diffeoMotion φ) fun _ => 1) R R' := fun {X Y X' Y'} R hR hX hY hX' hY'
              =>
    exists_carried R (G := diffeoMotion φ) contDiff_const ⟨1, one_pos, fun _ _ => rfl, fun _ _ =>
        rfl⟩
      (fun _ p hp => hne p (hR hp))
      (fun _ p hp => Motion.spaceDet_ofDiffeos_pos hφ (hne p (hR hp)))
      (fun y hy => stereoInv_diffeoMotion (hX y hy)) (fun y hy => stereoInv_diffeoMotion (hY y hy))
      hX' hY'
  have hend : ∀ {X X' : SpaceLink}, RoundLink.IsImage φ X.round X'.round →
      ∀ y ∈ X.2.carrier, φ (Knot.stereoInv y) ≠ Knot.spherePole := fun {X X'} h y hy => by
    obtain ⟨z, -, hz⟩ := h.exists_image_mem hy
    exact hz ▸ Knot.stereoInv_ne_spherePole z
  have hU : RoundLink.IsImage φ (L.union K hd).round (Li.join Ki h).round :=
    hL.join hd h hK
  have hU' : RoundLink.IsImage φ (M.union N hd').round (Mi.join Ni h').round :=
    hM.join hd' h' hN
  obtain ⟨Si, cS⟩ := hex S mS (hend hL) (hend hM) hL hM
  obtain ⟨Si', cS'⟩ := hex S' mS' (hend hK) (hend hN) hK hN
  obtain ⟨Ti, cT⟩ := hex T Subset.rfl (hend hU) (hend hU') hU hU'
  have iS := isImageCobordism_of_carried (fun p hp => hne p (mS hp)) cS
  have iS' := isImageCobordism_of_carried (fun p hp => hne p (mS' hp)) cS'
  have iT := isImageCobordism_of_carried hne cT
  rw [← B.act_natural φ hφ hU hU' iT, LinearEquiv.apply_symm_apply,
    P.mul_natural' h h' 0 Si Si' Ti (fun p hp => ?_) (fun p hp => ?_)
      (cT.isUnionOf cS cS' hT hdisj) hc, B.act_natural φ hφ hL hM iS,
    B.act_natural φ hφ hK hN iS']
  · obtain ⟨q, hq, e⟩ := (iS.2.1 p.1 p.2).1 hp
    obtain ⟨z, hz, hlt⟩ := hS _ hq
    rwa [Knot.stereoInv_injective (e.trans hz.symm)]
  · obtain ⟨q, hq, e⟩ := (iS'.2.1 p.1 p.2).1 hp
    obtain ⟨z, hz, hgt⟩ := hS' _ hq
    rwa [Knot.stereoInv_injective (e.trans hz.symm)]

variable {hd : ∀ i j s t, L.2 i s ≠ K.2 j t}

/-- Any images compute the product. -/
theorem act_prodAlong (hs : Straightens φ L K) {Li Ki : SpaceLink}
    (hL : RoundLink.IsImage φ L.round Li.round) (hK : RoundLink.IsImage φ K.round Ki.round)
    {a b c : ℤ} (hc : a + b = c) (x : A.space L a) (y : A.space K b) :
    B.act φ hφ (L.union K hd) (Li.join Ki (hs.isSeparated hL hK))
        (hL.join hd (hs.isSeparated hL hK) hK) c (SphereTheory.prodAlong B P φ hφ hd hs hc x y) =
      P.mul (hs.isSeparated hL hK) hc (B.act φ hφ L Li hL a x) (B.act φ hφ K Ki hK b y) := by
  have h := SphereTheory.act_mul_natural B P hφ (hd := hd) (hd' := hd) (isUnionOf_cylinder hd)
    (fun p hp => hs.left _ hp) (fun p hp => hs.right _ hp) hs.isImage_imageLeft
    hs.isImage_imageRight hL hK (hs.isSeparated hs.isImage_imageLeft hs.isImage_imageRight)
    (hs.isSeparated hL hK) hc x y
  simp only [A.map_cylinder', LinearMap.id_apply] at h
  exact h

/-- **The product is natural in cobordisms that `φ` keeps on the two sides.** -/
theorem map_prodAlong {M N : SpaceLink} {hd' : ∀ i j s t, M.2 i s ≠ N.2 j t}
    (hs : Straightens φ L K) (hs' : Straightens φ M N) {S : Knot.LinkCobordism L.2 M.2}
    {S' : Knot.LinkCobordism K.2 N.2}
    {T : Knot.LinkCobordism (L.union K hd).2 (M.union N hd').2} (hT : IsUnionOf T S S')
    (hS : ∀ p ∈ S.carrier, ∃ x : R3, Knot.stereoInv x = φ (Knot.stereoInv p.1) ∧ x 0 < 0)
    (hS' : ∀ p ∈ S'.carrier, ∃ x : R3, Knot.stereoInv x = φ (Knot.stereoInv p.1) ∧ 0 < x 0)
    {a b c : ℤ} (hc : a + b = c) (x : A.space L a) (y : A.space K b) :
    A.map T c (SphereTheory.prodAlong B P φ hφ hd hs hc x y) =
      SphereTheory.prodAlong B P φ hφ hd' hs' hc (A.map S a x) (A.map S' b y) := by
  refine (B.act φ hφ _ _ (hs'.isImage_imageLeft.join hd' (hs'.isSeparated hs'.isImage_imageLeft
    hs'.isImage_imageRight) hs'.isImage_imageRight) c).injective ?_
  rw [SphereTheory.act_prodAlong B P hφ hs' hs'.isImage_imageLeft hs'.isImage_imageRight hc,
    ← SphereTheory.act_mul_natural B P hφ hT hS hS' hs.isImage_imageLeft hs.isImage_imageRight
      hs'.isImage_imageLeft hs'.isImage_imageRight
      (hs.isSeparated hs.isImage_imageLeft hs.isImage_imageRight)
      (hs'.isSeparated hs'.isImage_imageLeft hs'.isImage_imageRight) hc]
  rfl

/-- **The product is covariant in diffeomorphisms.** -/
theorem act_prodAlong_trans {g ψ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hψ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) ψ)
    (hgψ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (g.trans ψ))
    (hs : Straightens (g.trans ψ) L K) (hs' : Straightens ψ L' K')
    {hd' : ∀ i j s t, L'.2 i s ≠ K'.2 j t} (hL : RoundLink.IsImage g L.round L'.round)
    (hK : RoundLink.IsImage g K.round K'.round) {a b c : ℤ} (hc : a + b = c)
    (x : A.space L a) (y : A.space K b) :
    B.act g hg (L.union K hd) (L'.union K' hd') (hL.union hd hd' hK) c
        (SphereTheory.prodAlong B P (g.trans ψ) hgψ hd hs hc x y) =
      SphereTheory.prodAlong B P ψ hψ hd' hs' hc (B.act g hg L L' hL a x) (B.act g hg K K' hK b y)
          := by
  have iL : RoundLink.IsImage (g.trans ψ) L.round hs'.imageLeft.round :=
    hL.comp hs'.isImage_imageLeft
  have iK : RoundLink.IsImage (g.trans ψ) K.round hs'.imageRight.round :=
    hK.comp hs'.isImage_imageRight
  refine (B.act ψ hψ _ _ (hs'.isImage_imageLeft.join hd' (hs'.isSeparated hs'.isImage_imageLeft
    hs'.isImage_imageRight) hs'.isImage_imageRight) c).injective ?_
  rw [SphereTheory.act_prodAlong B P hψ hs' hs'.isImage_imageLeft hs'.isImage_imageRight hc,
    ← B.act_trans hg hψ hgψ _ _ (iL.join hd (hs.isSeparated iL iK) iK),
    SphereTheory.act_prodAlong B P hgψ hs iL iK hc, B.act_trans hg hψ hgψ hL hs'.isImage_imageLeft
        iL,
    B.act_trans hg hψ hgψ hK hs'.isImage_imageRight iK]

/-- **A family that keeps two separated links on their sides of a plane commutes with their
product.** -/
theorem act_mul_of_family {G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => G q.1 q.2)
    (h0 : ∀ z, G 0 z = z)
    (hor : ∀ u ∈ Icc (0 : ℝ) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (G u))
    {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hg1 : G 1 = g)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g) (c₀ : ℝ)
    (hneg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ L.2.carrier,
      ∃ x : R3, Knot.stereoInv x = G u (Knot.stereoInv y) ∧ x 0 < c₀)
    (hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ K.2.carrier,
      ∃ x : R3, Knot.stereoInv x = G u (Knot.stereoInv y) ∧ c₀ < x 0)
    (h : IsSeparated L K) (h' : IsSeparated L' K') (hL : RoundLink.IsImage g L.round L'.round)
    (hK : RoundLink.IsImage g K.round K'.round) {a b c : ℤ} (hc : a + b = c)
    (x : A.space L a) (y : A.space K b) :
    B.act g hg (L.join K h) (L'.join K' h') (hL.join_join h h' hK) c
        (P.mul h hc x y) =
      P.mul h' hc (B.act g hg L L' hL a x) (B.act g hg K K' hK b y) := by
  subst hg1
  have hI : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set H : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := fun u => G (Real.smoothTransition u)
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => H q.1 q.2 :=
    hG.comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hH0 : ∀ z, H 0 z = z := fun z => by simp [H, h0]
  set M := Motion.ofDiffeos H hH
  have hsrcL : ∀ u, ∀ y ∈ L.2.carrier, (u, y) ∈ M.source := fun u y hy e => by
    obtain ⟨z, hz, -⟩ := hneg _ (hI u) y hy
    exact Knot.stereoInv_ne_spherePole z (hz.trans e)
  have hsrcK : ∀ u, ∀ y ∈ K.2.carrier, (u, y) ∈ M.source := fun u y hy e => by
    obtain ⟨z, hz, -⟩ := hpos _ (hI u) y hy
    exact Knot.stereoInv_ne_spherePole z (hz.trans e)
  have hmem : ∀ {y}, y ∈ (L.join K h).2.carrier → y ∈ L.2.carrier ∨ y ∈ K.2.carrier := fun {y} hy =>
    (Set.ext_iff.1 (isUnionOf_cylinder h.disjoint).1 (y, (0 : ℝ))).1 hy
  have hsrc : ∀ u, ∀ y ∈ (L.join K h).2.carrier, (u, y) ∈ M.source := fun u y hy =>
    (hmem hy).elim (hsrcL u y) (hsrcK u y)
  have hor' : ∀ u, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (H u) :=
    fun u => hor _ (hI u)
  have hH1 : H 1 = G 1 := congrArg G Real.smoothTransition.one
  have hex : ∀ {X X' : SpaceLink}, (∀ u, ∀ y ∈ X.2.carrier, (u, y) ∈ M.source) →
      ∀ hX : RoundLink.IsImage (G 1) X.round X'.round, ∃ S : Knot.LinkCobordism X.2 X'.2,
        IsCarried (sweep M ramp) (Knot.LinkCobordism.cylinder X.2) S ∧
          ∀ n z, B.act (G 1) hg X X' hX n z = A.map S n z :=
    fun hX hX' => B.exists_track hH hH0 hor' hH1 hg hX hX'
  obtain ⟨SL, cL, eL⟩ := hex hsrcL hL
  obtain ⟨SK, cK, eK⟩ := hex hsrcK hK
  obtain ⟨T, cT, eT⟩ := hex hsrc (hL.join_join h h' hK)
  have hdisj : Disjoint (Knot.LinkCobordism.cylinder L.2).carrier
      (Knot.LinkCobordism.cylinder K.2).carrier := disjoint_left.2 fun p hp hp' => by
    obtain ⟨x, hx, h₁⟩ := hneg 0 ⟨le_rfl, zero_le_one⟩ _ hp
    obtain ⟨x', hx', h₂⟩ := hpos 0 ⟨le_rfl, zero_le_one⟩ _ hp'
    rw [Knot.stereoInv_injective (hx.trans hx'.symm)] at h₁
    exact lt_asymm h₁ h₂
  rw [eT, eL, eK, P.mul_natural' h h' c₀ SL SK T (fun p hp => ?_) (fun p hp => ?_)
    (cT.isUnionOf cL cK (isUnionOf_cylinder h.disjoint) hdisj) hc]
  · rw [cL.carrier] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨x, hx, hlt⟩ := hneg _ (hI (ramp q.2)) q.1 hq
    rwa [show (sweep M ramp q).1 = x from Knot.stereoInv_injective
      ((Motion.stereoInv_ofDiffeos (hsrcL _ _ hq)).trans hx.symm)]
  · rw [cK.carrier] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨x, hx, hgt⟩ := hpos _ (hI (ramp q.2)) q.1 hq
    rwa [show (sweep M ramp q).1 = x from Knot.stereoInv_injective
      ((Motion.stereoInv_ofDiffeos (hsrcK _ _ hq)).trans hx.symm)]

/-- **Straightenings joined by a family give one product.** -/
theorem prodAlong_eq_of_family {G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => G q.1 q.2)
    (h0 : ∀ z, G 0 z = z)
    (hor : ∀ u ∈ Icc (0 : ℝ) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (G u))
    (hfam : ∀ u ∈ Icc (0 : ℝ) 1, Straightens (φ.trans (G u)) L K)
    {φ' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (e : φ.trans (G 1) = φ')
    (hφ' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) φ')
    (hs : Straightens φ L K) (hs' : Straightens φ' L K) {a b c : ℤ} (hc : a + b = c)
    (x : A.space L a) (y : A.space K b) :
    SphereTheory.prodAlong B P φ' hφ' hd hs' hc x y =
        SphereTheory.prodAlong B P φ hφ hd hs hc x y := by
  subst e
  have iL := hs.isImage_imageLeft
  have iK := hs.isImage_imageRight
  have hg := hor 1 ⟨zero_le_one, le_rfl⟩
  have hs₁ : Straightens (G 1) hs.imageLeft hs.imageRight :=
    Straightens.of_comp (g := φ) (ψ := G 1) hs' iL iK
  have iL' := hs₁.isImage_imageLeft
  have iK' := hs₁.isImage_imageRight
  have tL : RoundLink.IsImage (φ.trans (G 1)) L.round hs₁.imageLeft.round := iL.comp iL'
  have tK : RoundLink.IsImage (φ.trans (G 1)) K.round hs₁.imageRight.round := iK.comp iK'
  have h := hs.isSeparated iL iK
  have h' := hs'.isSeparated tL tK
  refine (B.act (φ.trans (G 1)) hφ' _ _ (tL.join hd h' tK) c).injective ?_
  rw [SphereTheory.act_prodAlong B P hφ' hs' tL tK hc, B.act_trans hφ hg hφ' (iL.join hd h iK)
      (iL'.join_join h h' iK') (tL.join hd h' tK),
    SphereTheory.act_prodAlong B P hφ hs iL iK hc, B.act_trans hφ hg hφ' iL iL' tL,
    B.act_trans hφ hg hφ' iK iK' tK]
  refine (SphereTheory.act_mul_of_family B P hG h0 hor rfl hg 0 (fun u hu x hx => ?_) (fun u hu x
      hx => ?_)
    h h' iL' iK' hc _ _).symm
  · obtain ⟨y, hy, e⟩ := iL.exists_preimage hx
    rw [e]
    exact (hfam u hu).left y hy
  · obtain ⟨y, hy, e⟩ := iK.exists_preimage hx
    rw [e]
    exact (hfam u hu).right y hy

end SphereTheory

end FloerLinks.LasagnaMachine

end
