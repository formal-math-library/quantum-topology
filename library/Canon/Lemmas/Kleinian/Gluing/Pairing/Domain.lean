/-
The pairing map of two filled domains with matched bent surfaces.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.Equivariance
import Canon.Lemmas.Kleinian.Gluing.Pairing.Extension
import Canon.Lemmas.Kleinian.Gluing.Pairing.Restrict
import Canon.Lemmas.Kleinian.Gluing.Pairing.Translates
import Canon.Lemmas.Manifold3.Pattern.Step.FacesMatched

/-!
# Pairing two filled domains

Two classes of forgotten planes with isomorphic groups, whose planes and kept planes touching them
correspond so that the bent surfaces carry matched complexes with the same symmetries, have filled
domains paired by an equivariant homeomorphism, reversing quasiconformal with its inverse.

## Main results

* `Kleinian.Gluing.Pairing.exists_pairing`: the pairing map and its inverse.
-/

open Set Filter Topology
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace Hyperbolic.RightAngledWalls

variable {ι κ : Type*} (P : RightAngledWalls ι) (e : κ ≃ ι)

/-- The caps of a family read along a bijection. -/
theorem caps_comap (A : Set ι) : (P.comap e e.injective).caps (e ⁻¹' A) = P.caps A := by
  ext x
  simp only [caps, mem_iUnion₂]
  exact ⟨fun ⟨i, hi, hx⟩ => ⟨e i, hi, hx⟩,
    fun ⟨i, hi, hx⟩ => ⟨e.symm i, by simpa using hi, by simpa [comap] using hx⟩⟩

/-- The corners of a family read along a bijection. -/
theorem corners_comap (A : Set ι) :
    (P.comap e e.injective).corners (e ⁻¹' A) = P.corners A := by
  ext x
  refine ⟨fun ⟨a, ha, b, hb, c, hc, d, hd, hx⟩ => ⟨e a, ha, e b, hb, e c, hc, e d, hd, hx⟩,
    fun ⟨a, ha, b, hb, c, hc, d, hd, hx⟩ => ⟨e.symm a, by simpa using ha, e.symm b,
      by simpa using hb, e.symm c, by simpa using hc, e.symm d, by simpa using hd, ?_⟩⟩
  simpa [comap] using hx

end Hyperbolic.RightAngledWalls

namespace Kleinian.Gluing.Pairing

variable {ι ι' V : Type*}

/-- The chamber of a family read along a bijection. -/
theorem chamberDomain_comap {κ : Type*} (P : RightAngledWalls ι) (e : κ ≃ ι) (A : Set ι) :
    chamberDomain (P.comap e e.injective) (e ⁻¹' A) = chamberDomain P A := by
  ext x
  rw [chamberDomain, chamberDomain, RightAngledWalls.caps_comap, RightAngledWalls.corners_comap]
  refine and_congr_right fun _ => ⟨fun h i hi => ?_, fun h i hi => h (e i) hi⟩
  simpa [RightAngledWalls.comap] using h (e.symm i) (by simpa using hi)

variable {P : RightAngledWalls ι} {π πA : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  {K A : Set ι}

/-- One side: a map of the filled domain extending the map of the bent surfaces along a
homomorphism is continuous and reversing quasiconformal. -/
theorem exists_domain_map (hA : P.IsForgottenClass π K A πA) (hP : P.IsLocallyFinite)
    (hπ : P.IsPermutedBy π) (hK : (P.restrict K).IsPermutedBy π)
    (θ : ↥(P.tileStab K A πA) →* (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (horient : ∀ a, θ a ∈ orientationPreserving ↔
      (a : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving)
    {κ : Type*} (e : κ ≃ ↥(A ∪ P.orthogonalPlanes K A)) {A₀ : Set κ}
    (hA₀ : A₀ = e ⁻¹' (Subtype.val ⁻¹' A))
    {Q : RightAngledWalls κ} {S : Set (Finset V)} {pos pos' : V → Fin 4 → ℝ}
    (hm : IsMatched ((P.restrict (A ∪ P.orthogonalPlanes K A)).comap e e.injective) Q A₀ S
      pos pos')
    (hv : IsPosed ((P.restrict (A ∪ P.orthogonalPlanes K A)).comap e e.injective) S pos)
    (hv' : IsPosed Q S pos')
    {L : ℝ} (hL : ∀ c ∈ S, Comparable L (cellForm pos) (cellForm pos') (coords {c}))
    (hpairs : ∀ k ∈ coords S, point pos k ∈
        feetDomain ((P.restrict (A ∪ P.orthogonalPlanes K A)).comap e e.injective) A₀ →
      ∀ N : Finset κ, (↑N : Set κ) ⊆ A₀ →
      (∀ i ∈ N, lorentz (((P.restrict (A ∪ P.orthogonalPlanes K A)).comap e
        e.injective).wall i).normalVector (point pos k) = 0) →
      (N.Nonempty → lorentz (point pos k) (point pos k) < 0) →
      ∃ s T, k.support ⊆ s ∧ N ⊆ T ∧
        IsPair ((P.restrict (A ∪ P.orthogonalPlanes K A)).comap e e.injective) S pos s T ∧
        IsPair Q S pos' s T ∧
        IsReversedPair ((P.restrict (A ∪ P.orthogonalPlanes K A)).comap e e.injective) Q
          pos pos' s T)
    (hsymm : ∀ a : P.tileStab K A πA, (a : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ πA → ∃ σ τ,
      IsComplexSymmetry ((P.restrict (A ∪ P.orthogonalPlanes K A)).comap e e.injective) A₀ S
          pos (a : UpperHalfSpace ≃ᵢ UpperHalfSpace) σ τ ∧
        IsComplexSymmetry Q A₀ S pos' (θ a) σ τ)
    (hrefl : ∀ a : P.tileStab K A πA, ∀ i : κ, i ∉ A₀ →
      (a : UpperHalfSpace ≃ᵢ UpperHalfSpace) = (P.wall (e i)).refl → θ a = (Q.wall i).refl) :
    ∃ F : OnePoint ℂ → OnePoint ℂ,
      (∀ g : P.tileStab K A πA, ∀ c ∈ P.tileChamber K A,
        F (sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) c) =
          sphereMap (θ g) (pairMap ((P.restrict (A ∪ P.orthogonalPlanes K A)).comap e e.injective)
            Q A₀ S pos pos' c)) ∧
      (∀ g : P.tileStab K A πA, ∀ x ∈ P.filledDomain K A πA,
        F (sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) x) = sphereMap (θ g) (F x)) ∧
      ContinuousOn F (P.filledDomain K A πA) ∧
      IsReversingQuasiconformalOn F (P.filledDomain K A πA) := by
  set PT := (P.restrict (A ∪ P.orthogonalPlanes K A)).comap e e.injective with hPT
  have hD : chamberDomain PT A₀ = P.tileChamber K A := by
    rw [hPT, hA₀, chamberDomain_comap, hA.chamberDomain_restrict]
  have hmem : ∀ i, i ∈ A₀ ↔ (e i : ι) ∈ A := fun i => by rw [hA₀]; rfl
  have hkept : ∀ k ∈ P.orthogonalPlanes K A, k ∉ A := fun k hk h => hA.notMem k h hk.1
  obtain ⟨F, hF, hequiv⟩ := exists_extension hA θ (m := pairMap PT Q A₀ S pos pos') hP hπ hK
    (fun a ha c hc => by
      obtain ⟨σ, τ, hg, hg'⟩ := hsymm a ha
      exact hm.pairMap_sphereMap hg hg' (hD ▸ hc)
        (hD ▸ hA.sphereMap_mem_tileChamber hπ hK ha hc))
    fun a k hk ha c hc h0 => by
      have hkA : e.symm ⟨k, Or.inr hk⟩ ∉ A₀ := fun h => hkept k hk <| by
        simpa using (hmem _).1 h
      rw [hrefl a _ hkA (by rw [e.apply_symm_apply]; exact ha), Wall.sphereMap_refl_eq_self_iff]
      refine hm.idealValue_pairMap_eq_zero (hD ▸ hc) hkA ?_
      show (P.wall (e (e.symm ⟨k, Or.inr hk⟩))).idealValue c = 0
      rw [e.apply_symm_apply]
      exact h0
  have hkey := hm.isReversingQuasiconformalOn_of_translates
    (fun c R => ((hP.restrict _) c R).preimage e.injective.injOn) hv hv' hL hpairs
    (F := F) (U := P.filledDomain K A πA) RightAngledWalls.isOpen_filledDomain
    (Γ := range fun a : P.tileStab K A πA => ((a : UpperHalfSpace ≃ᵢ UpperHalfSpace), θ a))
  refine ⟨F, hF, hequiv, hkey ?_ ?_ (fun x hx => ?_) ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact (horient a).symm
  · rintro _ ⟨a, rfl⟩ w hw hgw
    rw [hD, ← hA.filledDomain_inter_eq hP hπ hK]
    refine ⟨?_, fun k hk => ?_⟩
    · have := (RightAngledWalls.sphereMap_image_filledDomain (inv_mem a.2)).subset
        (mem_image_of_mem _ hgw)
      rwa [sphereMap_inv_apply] at this
    · have := hw (e.symm ⟨k, Or.inr hk⟩) fun h => hkept k hk (by simpa using (hmem _).1 h)
      simpa [hPT, RightAngledWalls.comap, RightAngledWalls.restrict] using this
  · obtain ⟨G, hG, hGle, hcov⟩ := hA.exists_finite_cover hP hx
    have : Finite G := hG.to_subtype
    refine ⟨range fun g : G => ((g : UpperHalfSpace ≃ᵢ UpperHalfSpace), θ ⟨g, hGle g.2⟩),
      range_subset_iff.2 fun g => ⟨⟨g, hGle g.2⟩, rfl⟩, finite_range _,
      mem_of_superset hcov (iUnion₂_subset fun g hg => ?_)⟩
    rintro y ⟨c, hc, rfl⟩
    rw [← hD] at hc
    exact mem_iUnion₂.2 ⟨((g : UpperHalfSpace ≃ᵢ UpperHalfSpace), θ ⟨g, hGle hg⟩),
      ⟨⟨g, hg⟩, rfl⟩, c, hc, rfl⟩
  · rintro _ ⟨a, rfl⟩ w hw
    exact hF a w (hD ▸ hw)

variable {P' : RightAngledWalls ι'} {π' πA' : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  {K' A' : Set ι'}

/-- **The pairing of two filled domains.** -/
theorem exists_pairing (hA : P.IsForgottenClass π K A πA) (hP : P.IsLocallyFinite)
    (hπ : P.IsPermutedBy π) (hK : (P.restrict K).IsPermutedBy π)
    (hA' : P'.IsForgottenClass π' K' A' πA') (hP' : P'.IsLocallyFinite)
    (hπ' : P'.IsPermutedBy π') (hK' : (P'.restrict K').IsPermutedBy π')
    (θ : ↥(P.tileStab K A πA) ≃* ↥(P'.tileStab K' A' πA'))
    (horient : ∀ a : P.tileStab K A πA,
      (θ a : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving ↔
      (a : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving)
    (hπA : ∀ a : P.tileStab K A πA, (θ a : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ πA' ↔
      (a : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ πA)
    (e : ↥(A ∪ P.orthogonalPlanes K A) ≃ ↥(A' ∪ P'.orthogonalPlanes K' A'))
    (hmem : ∀ i, (e i : ι') ∈ A' ↔ (i : ι) ∈ A)
    (hrefl : ∀ a : P.tileStab K A πA, ∀ i : ↥(A ∪ P.orthogonalPlanes K A), (i : ι) ∉ A →
      (a : UpperHalfSpace ≃ᵢ UpperHalfSpace) = (P.wall i).refl →
        (θ a : UpperHalfSpace ≃ᵢ UpperHalfSpace) = (P'.wall (e i)).refl)
    {S : Set (Finset V)} {pos pos' : V → Fin 4 → ℝ}
    (hm : IsMatched (P.restrict (A ∪ P.orthogonalPlanes K A))
      ((P'.restrict (A' ∪ P'.orthogonalPlanes K' A')).comap e e.injective)
      (Subtype.val ⁻¹' A) S pos pos')
    (hv : IsPosed (P.restrict (A ∪ P.orthogonalPlanes K A)) S pos)
    (hv' : IsPosed ((P'.restrict (A' ∪ P'.orthogonalPlanes K' A')).comap e e.injective) S pos')
    {L : ℝ} (hL : ∀ c ∈ S, Comparable L (cellForm pos) (cellForm pos') (coords {c}))
    (hpairs : ∀ k ∈ coords S, point pos k ∈
        feetDomain (P.restrict (A ∪ P.orthogonalPlanes K A)) (Subtype.val ⁻¹' A) →
      ∀ N : Finset ↥(A ∪ P.orthogonalPlanes K A),
      (↑N : Set ↥(A ∪ P.orthogonalPlanes K A)) ⊆ Subtype.val ⁻¹' A →
      (∀ i ∈ N, lorentz ((P.restrict (A ∪ P.orthogonalPlanes K A)).wall i).normalVector
        (point pos k) = 0) →
      (N.Nonempty → lorentz (point pos k) (point pos k) < 0) →
      ∃ s T, k.support ⊆ s ∧ N ⊆ T ∧
        IsPair (P.restrict (A ∪ P.orthogonalPlanes K A)) S pos s T ∧
        IsPair ((P'.restrict (A' ∪ P'.orthogonalPlanes K' A')).comap e e.injective) S pos' s T ∧
        IsReversedPair (P.restrict (A ∪ P.orthogonalPlanes K A))
          ((P'.restrict (A' ∪ P'.orthogonalPlanes K' A')).comap e e.injective) pos pos' s T)
    (hsymm : ∀ a : P.tileStab K A πA, (a : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ πA → ∃ σ τ,
      IsComplexSymmetry (P.restrict (A ∪ P.orthogonalPlanes K A)) (Subtype.val ⁻¹' A) S pos
          (a : UpperHalfSpace ≃ᵢ UpperHalfSpace) σ τ ∧
        IsComplexSymmetry ((P'.restrict (A' ∪ P'.orthogonalPlanes K' A')).comap e e.injective)
          (Subtype.val ⁻¹' A) S pos' (θ a : UpperHalfSpace ≃ᵢ UpperHalfSpace) σ τ) :
    ∃ f g : OnePoint ℂ → OnePoint ℂ,
      MapsTo f (P.filledDomain K A πA) (P'.filledDomain K' A' πA') ∧
      MapsTo g (P'.filledDomain K' A' πA') (P.filledDomain K A πA) ∧
      InvOn g f (P.filledDomain K A πA) (P'.filledDomain K' A' πA') ∧
      (ContinuousOn f (P.filledDomain K A πA) ∧
        IsReversingQuasiconformalOn f (P.filledDomain K A πA)) ∧
      (ContinuousOn g (P'.filledDomain K' A' πA') ∧
        IsReversingQuasiconformalOn g (P'.filledDomain K' A' πA')) ∧
      ∀ a : P.tileStab K A πA, ∀ x ∈ P.filledDomain K A πA,
        f (sphereMap (a : UpperHalfSpace ≃ᵢ UpperHalfSpace) x) =
          sphereMap (θ a : UpperHalfSpace ≃ᵢ UpperHalfSpace) (f x) := by
  set PT := P.restrict (A ∪ P.orthogonalPlanes K A)
  set Q := (P'.restrict (A' ∪ P'.orthogonalPlanes K' A')).comap e e.injective
  set A₀ : Set ↥(A ∪ P.orthogonalPlanes K A) := Subtype.val ⁻¹' A
  have hA₀ : A₀ = e ⁻¹' (Subtype.val ⁻¹' A') := Set.ext fun i => (hmem i).symm
  obtain ⟨F, hF, hFequiv, hFc, hFq⟩ := exists_domain_map (Q := Q) hA hP hπ hK
    ((P'.tileStab K' A' πA').subtype.comp θ.toMonoidHom) horient (Equiv.refl _) rfl
    (A₀ := A₀) hm hv hv' hL hpairs hsymm hrefl
  obtain ⟨H, hH, -, hHc, hHq⟩ := exists_domain_map (Q := PT) hA' hP' hπ' hK'
    ((P.tileStab K A πA).subtype.comp θ.symm.toMonoidHom)
    (fun a => by simpa using (horient (θ.symm a)).symm) e hA₀ hm.symm hv' hv
    (fun c hc => (hL c hc).symm) (hm.pairs_symm hpairs)
    (fun a ha => by
      obtain ⟨σ, τ, h₁, h₂⟩ := hsymm (θ.symm a) ((hπA _).1 (by simpa using ha))
      rw [θ.apply_symm_apply] at h₂
      exact ⟨σ, τ, h₂, h₁⟩)
    fun a i hi ha => by
      have hk : (i : ι) ∈ P.orthogonalPlanes K A := i.2.resolve_left hi
      let a₀ : P.tileStab K A πA :=
        ⟨(P.wall i).refl, Subgroup.mem_sup_right (P.refl_mem_restrict_group hk)⟩
      have : θ a₀ = a := Subtype.ext ((hrefl a₀ i hi rfl).trans ha.symm)
      show (θ.symm a : UpperHalfSpace ≃ᵢ UpperHalfSpace) = _
      rw [← this, θ.symm_apply_apply]
      rfl
  have hDP : chamberDomain PT A₀ = P.tileChamber K A := hA.chamberDomain_restrict
  have hDQ : chamberDomain Q A₀ = P'.tileChamber K' A' := by
    rw [hA₀, chamberDomain_comap, hA'.chamberDomain_restrict]
  refine ⟨F, H, fun x hx => ?_, fun x hx => ?_, ⟨fun x hx => ?_, fun x hx => ?_⟩, ⟨hFc, hFq⟩,
    ⟨hHc, hHq⟩, hFequiv⟩
  · obtain ⟨a, ha, c, hc, rfl⟩ := hA.exists_sphereMap_eq hP hx
    rw [hF ⟨a, ha⟩ c hc]
    exact (RightAngledWalls.sphereMap_image_filledDomain (θ ⟨a, ha⟩).2).subset
      (mem_image_of_mem _ (RightAngledWalls.tileChamber_subset_filledDomain
        (hDQ ▸ hm.mapsTo_pairMap (hDP ▸ hc))))
  · obtain ⟨a, ha, c, hc, rfl⟩ := hA'.exists_sphereMap_eq hP' hx
    rw [hH ⟨a, ha⟩ c hc]
    exact (RightAngledWalls.sphereMap_image_filledDomain (θ.symm ⟨a, ha⟩).2).subset
      (mem_image_of_mem _ (RightAngledWalls.tileChamber_subset_filledDomain
        (hDP ▸ hm.symm.mapsTo_pairMap (hDQ ▸ hc))))
  · obtain ⟨a, ha, c, hc, rfl⟩ := hA.exists_sphereMap_eq hP hx
    rw [hF ⟨a, ha⟩ c hc]
    refine (hH (θ ⟨a, ha⟩) _ (hDQ ▸ hm.mapsTo_pairMap (hDP ▸ hc))).trans ?_
    show sphereMap (θ.symm (θ ⟨a, ha⟩) : UpperHalfSpace ≃ᵢ UpperHalfSpace) _ = _
    rw [θ.symm_apply_apply]
    exact congrArg _ (hm.pairMap_pairMap (hDP ▸ hc))
  · obtain ⟨a, ha, c, hc, rfl⟩ := hA'.exists_sphereMap_eq hP' hx
    rw [hH ⟨a, ha⟩ c hc]
    refine (hF (θ.symm ⟨a, ha⟩) _ (hDP ▸ hm.symm.mapsTo_pairMap (hDQ ▸ hc))).trans ?_
    show sphereMap (θ (θ.symm ⟨a, ha⟩) : UpperHalfSpace ≃ᵢ UpperHalfSpace) _ = _
    rw [θ.apply_symm_apply]
    exact congrArg _ (hm.symm.pairMap_pairMap (hDQ ▸ hc))

end Kleinian.Gluing.Pairing

end
