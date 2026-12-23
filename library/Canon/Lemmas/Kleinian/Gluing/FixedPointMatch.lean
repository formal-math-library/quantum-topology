/-
The boundary values at a fixed point of the gluing map in the original normalisations.
-/
import Canon.Lemmas.Kleinian.Gluing.FixedPointSolution
import Canon.Lemmas.Kleinian.Gluing.FrontierRigidity
import Canon.Lemmas.Kleinian.Teichmueller.Isotopy
import Canon.Lemmas.Hyperbolic.OrientationSign

/-!
# Deformations in the original normalisations

A Möbius transformation `n` brings a group into the normalisation of a frame, so a deformation
`x` gives the homeomorphism `n⁻¹ x n` of the sphere, which conjugates the group into Möbius
transformations and is isotopic to the identity through such maps.  At a fixed point of the gluing
map the homeomorphisms of two paired discs differ on the boundary, through the gluing map, by a
Möbius transformation which carries the image of one disc onto the exterior of that of the other.

## Main definitions

* `Kleinian.Teichmueller.conjugatedMap n F`: the homeomorphism `n⁻¹ F n`.

## Main results

* `Kleinian.Teichmueller.Deformation.exists_sphere_isotopy`: the isotopy.
* `Kleinian.Gluing.exists_reversing_of_one`: one reversing element gives all.
* `Kleinian.Gluing.Setup.IsValid.exists_moebius_match`: the matching transformation.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller Kleinian.Skinning

namespace Kleinian.Teichmueller

variable {A : Frame}

/-- The homeomorphism of the sphere `n⁻¹ F n`. -/
def conjugatedMap (n : SL(2, ℂ)) (F : ℂ ≃ₜ ℂ) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (moebiusHomeomorph n).trans (F.onePointCongr.trans (moebiusHomeomorph n⁻¹))

/-- Its values. -/
theorem conjugatedMap_apply (n : SL(2, ℂ)) (F : ℂ ≃ₜ ℂ) (u : OnePoint ℂ) :
    conjugatedMap n F u =
      moebiusAtInfinity n⁻¹ (F.onePointCongr (moebiusAtInfinity n u)) := rfl

/-- A map conjugating the group into transformations conjugates the group of the other
normalisation into transformations. -/
theorem exists_conjugatedMap_eq {n g : SL(2, ℂ)} {F : ℂ ≃ₜ ℂ}
    {b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : Conjugates F ((n * g * n⁻¹ : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
      b) :
    ∃ B : SL(2, ℂ), ∀ u,
      conjugatedMap n F (moebiusAtInfinity g u) = moebiusAtInfinity B (conjugatedMap n F u) := by
  refine ⟨n⁻¹ * b.out * n, fun u => ?_⟩
  have e := h (moebiusAtInfinity n u)
  rw [sphereMoebius_mk, sphereMoebius_eq_out, ← moebiusAtInfinity_mul, inv_mul_cancel_right,
    moebiusAtInfinity_mul] at e
  rw [conjugatedMap_apply, conjugatedMap_apply, e, moebiusAtInfinity_mul, moebiusAtInfinity_mul]
  congr 2
  rw [← moebiusAtInfinity_mul, mul_inv_cancel, moebiusAtInfinity_one]

/-- **The isotopy in another normalisation.** -/
theorem Deformation.exists_sphere_isotopy (x : Deformation A) (n : SL(2, ℂ))
    (G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hG : ∀ g : SL(2, ℂ), moebius g ∈ G →
      ((n * g * n⁻¹ : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ A.group) :
    ∃ Ψ : ℝ → OnePoint ℂ ≃ₜ OnePoint ℂ, (∀ u, Continuous fun t => Ψ t u) ∧
      Ψ 0 = Homeomorph.refl _ ∧ Ψ 1 = conjugatedMap n x.map ∧
      ∀ t, ∀ g ∈ G, g ∈ orientationPreserving →
        ∃ B : SL(2, ℂ), ∀ u, Ψ t (sphereMap g u) = moebiusAtInfinity B (Ψ t u) := by
  obtain ⟨Φ, hc, h0, h1, hb⟩ := x.exists_isotopy
  refine ⟨fun t => conjugatedMap n (Φ t), fun u => ?_, Homeomorph.ext fun u => ?_, ?_, ?_⟩
  · simp only [conjugatedMap_apply]
    exact (moebiusHomeomorph n⁻¹).continuous.comp (hc _)
  · have e : ∀ v, (Homeomorph.refl ℂ).onePointCongr v = v := fun v => by
      induction v using OnePoint.rec <;> rfl
    rw [conjugatedMap_apply, h0, e, ← moebiusAtInfinity_mul, inv_mul_cancel,
      moebiusAtInfinity_one]
    rfl
  · rw [← h1]
  · rintro t _ hg ⟨g, rfl⟩
    obtain ⟨b, hb⟩ := hb t _ (hG g hg)
    obtain ⟨B, hB⟩ := exists_conjugatedMap_eq hb
    exact ⟨B, fun u => by rw [sphereMap_moebius, hB]⟩

end Kleinian.Teichmueller

namespace Kleinian.Gluing

/-- **One reversing element gives all.**  If a map conjugates the preserving elements of a group
into Möbius transformations and one reversing element, on a set, into a reversing one,
it does so for every reversing element. -/
theorem exists_reversing_of_one {G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {Λ : Set (OnePoint ℂ)}
    (ψ : OnePoint ℂ → OnePoint ℂ)
    (hpos : ∀ g ∈ G, g ∈ orientationPreserving →
      ∃ B : SL(2, ℂ), ∀ u, ψ (sphereMap g u) = moebiusAtInfinity B (ψ u))
    {r : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hr : r ∈ G) (hro : r ∉ orientationPreserving)
    (hψ : ∃ B : SL(2, ℂ), ∀ u ∈ Λ, ψ (sphereMap r u) = moebiusAtInfinity B ((ψ u).map conj))
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ G) (hgo : g ∉ orientationPreserving) :
    ∃ B : SL(2, ℂ), ∀ u ∈ Λ, ψ (sphereMap g u) = moebiusAtInfinity B ((ψ u).map conj) := by
  obtain ⟨B, hB⟩ := hψ
  obtain ⟨C, hC⟩ := hpos (g * r⁻¹) (mul_mem hg (inv_mem hr))
    (mul_mem_orientationPreserving_iff.2 (by simp only [hgo, inv_mem_iff, hro]))
  refine ⟨C * B, fun u hu => ?_⟩
  rw [moebiusAtInfinity_mul, ← hB u hu, ← hC, ← sphereMap_mul, inv_mul_cancel_right]

/-- The exterior on the sphere of a plane set, when the exterior in the plane is regular there. -/
theorem coe_compl_closure_eq {V W : Set ℂ} (hVW : V = (closure W)ᶜ)
    (hreg : interior (closure ((↑) '' V)) = ((↑) '' V : Set (OnePoint ℂ))) :
    ((↑) '' V : Set (OnePoint ℂ)) = (closure ((↑) '' W))ᶜ := by
  have hpre : ((↑) : ℂ → OnePoint ℂ) ⁻¹' (closure ((↑) '' W))ᶜ = (closure W)ᶜ := by
    rw [preimage_compl, OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage
      OnePoint.continuous_coe, preimage_image_eq _ OnePoint.coe_injective]
  refine Subset.antisymm ?_ ?_
  · rw [image_subset_iff, hpre, hVW]
  · rw [← hreg]
    refine interior_maximal ?_ isClosed_closure.isOpen_compl
    refine (OnePoint.denseRange_coe.open_subset_closure_inter
      isClosed_closure.isOpen_compl).trans (closure_mono ?_)
    rintro _ ⟨hz, z, rfl⟩
    refine mem_image_of_mem _ ?_
    rw [hVW, ← hpre]
    exact hz

namespace Setup

variable {I J : Type*} {S : Setup I J}

/-- **The matching transformation.**  At a fixed point, if in other normalisations a Jordan disc
`U` and its partner `U'` are the discs of the setting and `E` is the gluing map on the frontier,
the deformations match `E` on the frontier by a Möbius transformation that carries the image of
the disc onto the exterior of that of the partner. -/
theorem IsValid.exists_moebius_match (hS : S.IsValid) {x z : ∀ i, Deformation (S.frame i)}
    (hxz : ∀ i, x i ≈ z i)
    (hfix : ∀ j, ∀ xj : Deformation (S.side (S.τ j)), ∀ zj : Deformation (S.side j),
      Transported (S.chart (S.τ j)) (x (S.piece (S.τ j))) xj →
      Transported (S.chart j) (z (S.piece j)) zj →
      DifferentiableOn ℂ (fun w => xj.map (S.glue j (zj.map.symm w))) (zj.map '' S.disc j))
    {j : J} (n n' : SL(2, ℂ)) {U U' : Set (OnePoint ℂ)} (hU : IsJordanDisc U)
    (hdisc : (fun u => sphereMoebius (S.chart j) (moebiusAtInfinity n u)) '' U =
      (↑) '' S.disc j)
    (hdisc' : (fun u => sphereMoebius (S.chart (S.τ j)) (moebiusAtInfinity n' u)) '' U' =
      (↑) '' S.disc (S.τ j))
    (E : OnePoint ℂ → OnePoint ℂ)
    (hE : ∀ u ∈ frontier U,
      (S.glue j).onePointCongr (sphereMoebius (S.chart j) (moebiusAtInfinity n u)) =
        sphereMoebius (S.chart (S.τ j)) (moebiusAtInfinity n' (E u))) :
    ∃ B : SL(2, ℂ),
      (∀ u ∈ frontier U, moebiusAtInfinity B (conjugatedMap n (z (S.piece j)).map u) =
        conjugatedMap n' (z (S.piece (S.τ j))).map (E u)) ∧
      moebiusAtInfinity B '' (conjugatedMap n (z (S.piece j)).map '' U) =
        (closure (conjugatedMap n' (z (S.piece (S.τ j))).map '' U'))ᶜ := by
  obtain ⟨zj, hzj⟩ := exists_transported (hS.carries j) (z (S.piece j))
  obtain ⟨zt, hzt⟩ := exists_transported (hS.carries (S.τ j)) (z (S.piece (S.τ j)))
  obtain ⟨himg, hbd⟩ := hS.image_disc_eq_of_fixed hxz hfix hzj hzt
  obtain ⟨c, hc⟩ := hzj
  obtain ⟨c', hc'⟩ := hzt
  set γ : OnePoint ℂ ≃ₜ OnePoint ℂ :=
    (moebiusHomeomorph n).trans (moebiusHomeomorph (S.chart j).out) with hγ
  set γ' : OnePoint ℂ ≃ₜ OnePoint ℂ :=
    (moebiusHomeomorph n').trans (moebiusHomeomorph (S.chart (S.τ j)).out) with hγ'
  have eγ : ∀ u, γ u = sphereMoebius (S.chart j) (moebiusAtInfinity n u) := fun u => by
    rw [sphereMoebius_eq_out]
    rfl
  have eγ' : ∀ u, γ' u = sphereMoebius (S.chart (S.τ j)) (moebiusAtInfinity n' u) := fun u => by
    rw [sphereMoebius_eq_out]
    rfl
  set ψ := conjugatedMap n (z (S.piece j)).map
  set ψ' := conjugatedMap n' (z (S.piece (S.τ j))).map
  -- the deformed normalisations
  have key : ∀ u, zj.map.onePointCongr (γ u) =
      moebiusAtInfinity (c.out * n) (ψ u) := fun u => by
    rw [eγ, hc, sphereMoebius_eq_out, moebiusAtInfinity_mul]
    congr 1
    show _ = moebiusAtInfinity n (conjugatedMap n _ u)
    rw [conjugatedMap_apply, ← moebiusAtInfinity_mul, mul_inv_cancel, moebiusAtInfinity_one]
  have key' : ∀ u, zt.map.onePointCongr (γ' u) =
      moebiusAtInfinity (c'.out * n') (ψ' u) := fun u => by
    rw [eγ', hc', sphereMoebius_eq_out, moebiusAtInfinity_mul]
    congr 1
    show _ = moebiusAtInfinity n' (conjugatedMap n' _ u)
    rw [conjugatedMap_apply, ← moebiusAtInfinity_mul, mul_inv_cancel, moebiusAtInfinity_one]
  have hγU : γ '' U = (↑) '' S.disc j := by rw [← hdisc]; exact image_congr fun u _ => eγ u
  have hγU' : γ' '' U' = (↑) '' S.disc (S.τ j) := by
    rw [← hdisc']; exact image_congr fun u _ => eγ' u
  refine ⟨(c'.out * n')⁻¹ * (c.out * n), fun u hu => ?_, ?_⟩
  · rw [moebiusAtInfinity_mul, ← key]
    have h' : zt.map.onePointCongr ((S.glue j).onePointCongr (γ u)) =
        zj.map.onePointCongr (γ u) := by
      have hmem : γ u ∈ frontier ((↑) '' S.disc j : Set (OnePoint ℂ)) := by
        rw [← hγU, ← γ.image_frontier]
        exact mem_image_of_mem _ hu
      generalize γ u = v at hmem ⊢
      induction v using OnePoint.rec with
      | infty => rfl
      | coe w =>
        have hw : w ∈ frontier (S.disc j) := by
          have := OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage
            OnePoint.continuous_coe (((↑) : ℂ → OnePoint ℂ) '' S.disc j)
          rw [preimage_image_eq _ OnePoint.coe_injective] at this
          rw [← this]
          exact hmem
        simp only [onePointCongr_coe, hbd w hw]
    rw [← h', eγ, hE u hu, ← eγ', key', moebiusAtInfinity_inv_apply]
  · have h1 : moebiusAtInfinity (c.out * n) '' (ψ '' U) = (↑) '' (zj.map '' S.disc j) := by
      rw [image_image]
      simp only [← key]
      rw [← image_image zj.map.onePointCongr γ, hγU, image_image, image_image]
      simp only [onePointCongr_coe]
    have h2 : moebiusAtInfinity (c'.out * n') '' (ψ' '' U') =
        (↑) '' (zt.map '' S.disc (S.τ j)) := by
      rw [image_image]
      simp only [← key']
      rw [← image_image zt.map.onePointCongr γ', hγU', image_image, image_image]
      simp only [onePointCongr_coe]
    have hreg : interior (closure ((↑) '' (zj.map '' S.disc j) : Set (OnePoint ℂ))) =
        (↑) '' (zj.map '' S.disc j) := by
      rw [← h1, show moebiusAtInfinity (c.out * n) = ⇑(moebiusHomeomorph (c.out * n)) from rfl,
        ← Homeomorph.image_closure, ← Homeomorph.image_closure, ← Homeomorph.image_interior,
        ← Homeomorph.image_interior, hU.interior_closure.1]
    have h3 := coe_compl_closure_eq himg hreg
    rw [← h1, ← h2, show moebiusAtInfinity (c'.out * n') =
      ⇑(moebiusHomeomorph (c'.out * n')) from rfl, ← Homeomorph.image_closure,
      ← Homeomorph.image_compl] at h3
    have h4 := congrArg (moebiusAtInfinity (c'.out * n')⁻¹ '' ·) h3
    simp only [image_image, moebiusHomeomorph_apply, moebiusAtInfinity_inv_apply, image_id'] at h4
    rw [← h4, image_image]
    simp only [moebiusAtInfinity_mul]

end Setup

end Kleinian.Gluing
