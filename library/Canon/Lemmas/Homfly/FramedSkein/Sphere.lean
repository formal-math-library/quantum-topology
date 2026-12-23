import Canon.Homfly.FramedSkeinMap
import Canon.Lemmas.Homfly.FramedSkein.Projections
import Canon.Lemmas.Skein.OrientedSphereIsotopy

/-!
# The framed HOMFLYPT skein of the 3-sphere is that of Euclidean 3-space

## Main results

* `Homfly.FramedSkein.bijective_map_signedStereoInv`: the inverse stereographic projection induces a
  bijection from the framed HOMFLYPT skein of `ℝ³` onto that of the 3-sphere.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Homfly.FramedSkein

open Skein

/-- **The framed HOMFLYPT skein of the 3-sphere is that of `ℝ³`.** The inverse stereographic
projection, with the sign for which it takes the standard orientation of `ℝ³` to the orientation `o`
of the 3-sphere, induces a bijection of framed HOMFLYPT skeins. -/
theorem bijective_map_signedStereoInv {R : Type*} [CommRing R] (a z δ : R)
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {ε : ℝ}
    (hε : ε * ε = 1) (hεo : (Manifold.Orientation.euclidean 3).Preserves o (signedStereoInv ε)) :
    Bijective (map a z δ (contMDiff_signedStereoInv ε) (signedStereoInv_injective hε) hεo) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hσ {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandFamily (𝓡 3) b) :
      IsBandFamily (𝓡 3) fun i p => signedStereoInv ε (b i p) :=
    hb.comp_of_preserves (contMDiff_signedStereoInv ε) (signedStereoInv_injective hε) hεo
  -- every isotopy class of the 3-sphere comes from `ℝ³`
  have hsurj (c : OrientedLinkClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
      ∃ K : OrientedFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
        OrientedLinkClass.mk _ (hσ K.2.2) = c := by
    induction c using Quotient.inductionOn with
    | _ L =>
      let L' : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨_, _, _, L.2.2, rfl⟩
      obtain ⟨g, V, hg, hCV, hV, hgo, h⟩ := exists_projection_sphere hε hεo L'.isCompact_coe
        fun h => by
          have h1 : signedStereoInv ε 0 ∈ interior (L' : Set _) := by simp [h]
          simp [L'.interior_coe hE] at h1
      have hb := L.2.2.comp_of_preservesAt hg hV hgo hCV
      exact ⟨⟨_, _, hb⟩, h L.2.2 hCV (hσ hb)⟩
  choose κ hκ using hsurj
  let f (c : OrientedLinkClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
      FramedSkein (Manifold.Orientation.euclidean 3) a z δ := mk _ a z δ _ (κ c).2.2
  have key {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandFamily (𝓡 3) b)
      {c : OrientedLinkClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      (h : OrientedLinkClass.mk _ (hσ hb) = c) : f c = mk _ a z δ b hb :=
    mk_congr _ _ _ _ (Quotient.sound (OrientedFramedLink.isotopic_of_signedStereoInv hε hεo
      (L := κ c) (L' := ⟨n, b, hb⟩) (hσ (κ c).2.2) (hσ hb) (Quotient.exact ((hκ c).trans h.symm))))
  have proj {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hC : IsCompact C)
      (hCne : C ≠ univ) :
      ∃ (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3))
        (V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)), ContMDiff (𝓡 3) (𝓡 3) ∞ g ∧ C ⊆ V ∧
        InjOn g V ∧ (∀ y ∈ V, o.PreservesAt (Manifold.Orientation.euclidean 3) g y) ∧
        ∀ {n : ℕ} {b : Fin n → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
          (hb : IsBandFamily (𝓡 3) b), bandSet b ⊆ C →
            ∃ hb' : IsBandFamily (𝓡 3) fun i q => g (b i q),
              f (OrientedLinkClass.mk b hb) = mk _ a z δ _ hb' := by
    obtain ⟨g, V, hg, hCV, hV, hgo, h⟩ := exists_projection_sphere hε hεo hC hCne
    exact ⟨g, V, hg, hCV, hV, hgo, fun hb hbC =>
      have hb' := hb.comp_of_preservesAt hg hV hgo (hbC.trans hCV)
      ⟨hb', key hb' (h hb (hbC.trans hCV) (hσ hb'))⟩⟩
  -- the inverse map
  let F : FramedSkein o a z δ →ₗ[R] FramedSkein (Manifold.Orientation.euclidean 3) a z δ :=
    lift f
      (fun n m bp bm bz hp hm hz h => by
        obtain ⟨C, hC, hCne, hpC, hmC, hzC, h⟩ :=
          h.exists_isCompact (o' := Manifold.Orientation.euclidean 3) hE
        obtain ⟨g, V, hg, hCV, hV, hgo, hL⟩ := proj hC hCne
        obtain ⟨hp', ep⟩ := hL hp hpC
        obtain ⟨hm', em⟩ := hL hm hmC
        obtain ⟨hz', ez⟩ := hL hz hzC
        rw [ep, em, ez]
        exact mk_triple _ _ _ (h hg hCV hV hgo))
      (fun n b k c hb hc h => by
        obtain ⟨C, hC, hCne, hbC, hcC, h⟩ :=
          h.exists_isCompact (o' := Manifold.Orientation.euclidean 3) hE
        obtain ⟨g, V, hg, hCV, hV, hgo, hL⟩ := proj hC hCne
        obtain ⟨hb', eb⟩ := hL hb hbC
        obtain ⟨hc', ec⟩ := hL hc hcC
        have ht := h hg hCV hV hgo
        rw [eb, ec, ← mk_twist ht.1 ht.2.1 ht]
        exact mk_congr _ _ _ _ (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i =>
          (congrFun (update_comp_left g b k c) i).symm))
      (fun n b φ hb hb' hφ hd => by
        obtain ⟨C, hC, hCne, hbC, hbC', h⟩ :=
          exists_isCompact (o' := Manifold.Orientation.euclidean 3) hE hb hφ hd a z δ
        obtain ⟨g, V, hg, hCV, hV, hgo, hL⟩ := proj hC hCne
        obtain ⟨hg₁, e₁⟩ := hL hb hbC
        obtain ⟨hg₂, e₂⟩ := hL hb' hbC'
        rw [e₁, e₂]
        exact h hg hCV hV hgo hg₁ hg₂)
  have hF {n : ℕ} {b : Fin n → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
      (hb : IsBandFamily (𝓡 3) b) : F (mk o a z δ b hb) = f (OrientedLinkClass.mk b hb) :=
    lift_mk _ _ _ _ b hb
  let G := map a z δ (contMDiff_signedStereoInv ε) (signedStereoInv_injective hε) hεo
  have h₁ : F.comp G = .id := hom_ext fun n b hb => by
    rw [LinearMap.comp_apply, map_mk, hF]
    exact key hb rfl
  have h₂ : G.comp F = .id := hom_ext fun n b hb => by
    rw [LinearMap.comp_apply, hF, map_mk]
    exact mk_congr _ _ _ _ (hκ _)
  exact bijective_iff_has_inverse.2 ⟨F, LinearMap.congr_fun h₁, LinearMap.congr_fun h₂⟩

/-- For each orientation of the 3-sphere some orientation-preserving embedding of `ℝ³` induces a
bijection of framed HOMFLYPT skeins. -/
theorem exists_bijective_map_sphere {R : Type*} [CommRing R] (a z δ : R)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ (j : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (hj : ContMDiff (𝓡 3) (𝓡 3) ∞ j) (hinj : Injective j)
      (ho : (Manifold.Orientation.euclidean 3).Preserves o j),
      Bijective (map a z δ hj hinj ho) := by
  obtain ⟨ε, hε, hεo⟩ := exists_sign_preserves o
  exact ⟨_, _, _, _, bijective_map_signedStereoInv a z δ hε hεo⟩

end Homfly.FramedSkein
