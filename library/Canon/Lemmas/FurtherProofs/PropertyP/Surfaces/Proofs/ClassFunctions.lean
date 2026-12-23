/-
Functions on the classes of maps of closed surfaces to the circle, modulo two.
-/
import Canon.Lemmas.Manifold.Integral.PreservesPullback
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.OddPairs
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleDegree
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Bridge.Proofs.Surface.Genus
import Canon.Bridge.Proofs.Surface.DehnLickorish.StandardSystem

/-!
# Functions on the classes of maps to the circle

The classes of maps of a closed oriented surface to the circle form the standard symplectic lattice.
The diffeomorphisms that induce its isometries preserve orientations, as the pairing of the maps is
a non-zero multiple of its form.  So any two functions on the classes of two surfaces of one genus
that have odd values agree modulo two after a diffeomorphism that preserves orientations.

## Main results

* `FurtherProofs.PropertyP.IsClassLattice.preserves`
* `FurtherProofs.PropertyP.exists_diffeomorph_forall_even`
-/

open Set Function Topology Bruschlinsky
open Canon (IsAnnularBand)
open Canon.IsAnnularBand (dualMap)
open Surface.Johnson (Homology form)
open StableMappingClass.Unimodular (isometries)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] {g : ℕ} {o o' : Manifold.Orientation (𝓡 2) S}

/-- A diffeomorphism that preserves orientations keeps the pairing. -/
theorem circlePairing_comp {Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} (hΦ : o.Preserves o' Φ) {f b : S → ℂ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) (hf1 : ∀ s, ‖f s‖ = 1)
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1) :
    circlePairing o (f ∘ Φ) (b ∘ Φ) = circlePairing o' f b := by
  rw [circlePairing, circlePairing, ← Manifold.integral_pullback_of_preserves (by simp) Φ hΦ
    (isSmoothForm_angularWedge hf hf1 hb hb1)]
  congr 1
  funext s
  have hs := Φ.mdifferentiable (by simp) s
  rw [angularWedge, angularWedge, Manifold.pullback_wedgeOne]
  exact congrArg₂ (Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ))
    (angularForm_comp (hf.mdifferentiableAt (by simp)) hs (.of_forall fun _ => rfl))
    (angularForm_comp (hb.mdifferentiableAt (by simp)) hs (.of_forall fun _ => rfl))

variable (o) in
/-- On a closed surface of positive genus there are two maps to the circle that pair to one, up to
sign. -/
theorem exists_abs_circlePairing_eq_one (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) :
    ∃ f b : C(S, Circle), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun s => (f s : ℂ)) ∧
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun s => (b s : ℂ)) ∧
      |circlePairing o (fun s => (f s : ℂ)) fun s => b s| = 1 := by
  obtain ⟨c, -, hc⟩ := Canon.ClosedOrientedManifold.exists_humphriesCurves
    { carrier := S, orientation := o.toOther } (by omega) hS.isSurfaceOfType_other
  have hm : ∀ i, 1 ≤ i → i ≤ 2 → i ∈ Surface.humphriesIndices g := fun i h1 h2 => by
    unfold Surface.humphriesIndices
    split_ifs <;> simp <;> omega
  have hcross := (hc 1 (hm 1 le_rfl (by omega)) 2 (hm 2 (by omega) le_rfl)).1 (.inl ⟨le_rfl, rfl⟩)
  obtain ⟨e, he, he0, -⟩ := Canon.exists_annularBand_subset o.toOther (γ := c 2) isOpen_univ
    (subset_univ _)
  obtain ⟨e', he', he0', -⟩ := Canon.exists_annularBand_subset o.toOther (γ := c 1) isOpen_univ
    (subset_univ _)
  let u (f : ℝ × ℝ → S) (hf : IsAnnularBand (𝓡 2) f) : C(S, Circle) :=
    ⟨dualMap f, continuous_induced_rng.2 hf.contMDiff_dualMap.continuous⟩
  obtain ⟨p, hp⟩ := ncard_eq_one.1 hcross.2
  obtain ⟨k, hk, hd⟩ := exists_hasDegree_dualMap he' (d := he.parallel 0)
    (he0' ▸ he0 ▸ hcross.1) (he0' ▸ he0 ▸ hp)
  refine ⟨u e he, u e' he', he.contMDiff_dualMap, he'.contMDiff_dualMap,
    (abs_circlePairing_dualMap o he he'.contMDiff_dualMap (fun s => Circle.norm_coe _) hd).trans ?_⟩
  rcases hk with rfl | rfl <;> norm_num

variable (o) in
/-- The diffeomorphisms that induce isometries of the lattice preserve orientations. -/
theorem IsClassLattice.preserves {M : Homology g →+ H1 S} (hM : IsClassLattice M)
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) {A : Homology g ≃ₗ[ℤ] Homology g}
    (hA : A ∈ isometries (form (g := g))) {Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S}
    (hΦ : ∀ v, pullback (Φ.toHomeomorph : C(S, S)) (M v) = M (A v)) : o.Preserves o Φ := by
  have := hS.pathConnectedSpace
  obtain ⟨f, b, hf, hb, h1⟩ := exists_abs_circlePairing_eq_one o hS hg
  obtain ⟨k, hk⟩ := hM.exists_circlePairing_eq_form o
  obtain ⟨v, hv⟩ := hM.surjective (cls f)
  obtain ⟨w, hw⟩ := hM.surjective (cls b)
  refine (o.preserves_or_neg_of_diffeomorph o Φ).resolve_right fun h => ?_
  have h2 := circlePairing_comp h hf (fun _ => Circle.norm_coe _) hb fun _ => Circle.norm_coe _
  have h3 := hk (f := f.comp (Φ.toHomeomorph : C(S, S))) (b := b.comp (Φ.toHomeomorph : C(S, S)))
    (hf.comp Φ.contMDiff) (hb.comp Φ.contMDiff) (v := A v) (w := A w)
    (by rw [← pullback_cls, ← hv, hΦ]) (by rw [← pullback_cls, ← hw, hΦ])
  have h4 : form (A v) (A w) = form v w := hA v w
  rw [h4, ← hk hf hb hv.symm hw.symm] at h3
  have h5 : circlePairing o (fun s => (f s : ℂ)) (fun s => b s) = -circlePairing o _ _ :=
    (h3.symm.trans h2).trans (circlePairing_neg_orientation o)
  rw [self_eq_neg.1 h5, abs_zero] at h1
  exact zero_ne_one h1

/-- **Functions on the classes of maps to the circle, modulo two.**  Let two functions on the
classes of maps of two closed surfaces of one genus to the circle have odd values.  A diffeomorphism
that preserves orientations carries one to the other, modulo two. -/
theorem exists_diffeomorph_forall_even {S' : Type} [TopologicalSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
    (o' : Manifold.Orientation (𝓡 2) S') (o : Manifold.Orientation (𝓡 2) S)
    (hS' : Surface.IsOfType S' g 0 0) (hS : Surface.IsOfType S g 0 0) {a' : H1 S' →+ ℤ}
    {a : H1 S →+ ℤ} (ha' : ∃ c, Odd (a' c)) (ha : ∃ c, Odd (a c)) :
    ∃ Φ : S' ≃ₘ⟮𝓡 2, 𝓡 2⟯ S, o'.Preserves o Φ ∧
      ∀ c, Even (a' (pullback (Φ.toHomeomorph : C(S', S)) c) + a c) := by
  obtain ⟨H, hH⟩ := Surface.exists_diffeomorph_of_isOfType o' o hS' hS
  obtain ⟨M, hM⟩ := exists_isClassLattice o hS
  have key : ∀ f : H1 S →+ ℤ, (∃ c, Odd (f c)) → ∃ v w, (∀ u, f (M u) = form v u) ∧
      Odd (form v w) := fun f ⟨c, hc⟩ => by
    obtain ⟨v, hv⟩ := exists_form_eq (f.comp M)
    obtain ⟨w, rfl⟩ := hM.surjective c
    exact ⟨v, w, hv, hv w ▸ hc⟩
  obtain ⟨v', w', hv', hvw'⟩ := key (a'.comp (pullback (H.toHomeomorph : C(S', S))).toAddMonoidHom)
    (ha'.elim fun c hc => by
      obtain ⟨d, rfl⟩ := (pullbackEquiv H.toHomeomorph).surjective c
      exact ⟨d, hc⟩)
  obtain ⟨v, w, hv, hvw⟩ := key a ha
  obtain ⟨A, hA, ⟨p, hp⟩, -⟩ := exists_isometry_of_odd hvw hvw'
  obtain ⟨Φ, hΦ⟩ := hM.exists_diffeomorph A hA
  have hg : 1 ≤ g := by
    by_contra! h
    obtain rfl : g = 0 := by omega
    rw [Subsingleton.elim v 0, map_zero] at hvw
    simp at hvw
  refine ⟨H.trans Φ, (hM.preserves o hS hg hA hΦ).comp hH (Φ.mdifferentiable (by simp))
    (H.mdifferentiable (by simp)), fun c => ?_⟩
  obtain ⟨u, rfl⟩ := hM.surjective c
  have h1 : a' (pullback ((H.trans Φ).toHomeomorph : C(S', S)) (M u)) = form v' (A u) := by
    rw [← hv', ← hΦ]
    exact congrArg a' (pullback_comp (H.toHomeomorph : C(S', S)) (Φ.toHomeomorph : C(S, S)) (M u))
  have h2 : form v' (A u) + 2 * form p (A u) = form v u := by
    rw [← hA v u, hp, map_add, map_smul]
    rfl
  rw [h1, hv, ← h2]
  exact ⟨form v' (A u) + form p (A u), by ring⟩

end FurtherProofs.PropertyP
