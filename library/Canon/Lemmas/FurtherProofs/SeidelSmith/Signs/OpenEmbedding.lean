/-
Floer cohomology with signs in an open part of a manifold.
-/
import Canon.Lemmas.FloerApplications.Sutured.EmbeddingPullback
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Homotopy
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.DiscsInSubmanifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CornerSections
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedCount
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Naturality

/-!
# Open parts of a manifold

A system of orientations uses the path of almost complex structures on `[0, 1]` only.  So a local
diffeomorphism onto an open part of a manifold that carries one path to another there pulls systems
of orientations back with the signs of all discs.  If the open part contains the discs between two
subsets and their common points, the cohomologies with signs are isomorphic.

## Main definitions and results

* `SeidelSmith.changePath`: the system for another path that agrees on `[0, 1]`.
* `SeidelSmith.exists_signedCount_eq_of_isLocalDiffeomorph`: the signed numbers in an open part.
* `SeidelSmith.exists_signedCohomology_equiv_of_isLocalDiffeomorph`: the cohomology of an open part.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation Function FarFloer.Sutured
open HeegaardFloer.ModuliTransport HeegaardFloer.NearlySymmetricTransport
open EmbeddedKahler (rigidStrips)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

section Path

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {K K' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Operators use the path of structures on `[0, 1]` only. -/
theorem operator_congr_path (h : ∀ s ∈ Icc (0 : ℝ) 1, K s = K' s) (r : StripRep d X) :
    r.operator K' = r.operator K := by
  funext ξ p
  by_cases hp : p ∈ HeegaardFloer.strip
  · simp only [StripRep.operator, if_pos hp, h p.1 hp.1]
  · simp only [StripRep.operator, if_neg hp]

/-- Sums with spheres use the path of structures on `[0, 1]` only. -/
theorem isSphereSum_congr_path (h : ∀ s ∈ Icc (0 : ℝ) 1, K s = K' s) {r r' : StripRep d X} {n : ℕ}
    {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
    {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ} (hS : r.IsSphereSum K' r' M p v) :
    r.IsSphereSum K r' M p v :=
  { hS with
    almostComplex := fun s hs => h s hs ▸ hS.almostComplex s hs
    map_complexStructure := fun q hq => h q.1 hq.1 ▸ hS.map_complexStructure q hq
    apply_complexStructure := fun k => by
      obtain ⟨S, c, ρ, ⟨-, hin, -⟩, hp, -⟩ := hS.exists_sphere
      exact h _ (Ioo_subset_Icc_self (hin _ (hp k).le).1) ▸ hS.apply_complexStructure k
    operator_comp := by simpa only [operator_congr_path h] using hS.operator_comp }

/-- A system of orientations for a path is one for every path that agrees with it on `[0, 1]`. -/
def changePath (h : ∀ s ∈ Icc (0 : ℝ) 1, K s = K' s)
    (o : CoherentOrientation ({K} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) Tα Tβ) :
    CoherentOrientation ({K'} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) Tα Tβ where
  sign _ _ φ _ r b := o.sign φ K r b
  sign_eq_one_or _ _ φ _ r b := by
    rintro rfl hr hb
    exact o.sign_eq_one_or φ K r b rfl hr (operator_congr_path h r ▸ hb)
  sign_mul_relSign _ _ φ _ r b b' := by
    rintro rfl hr hb hb'
    rw [operator_congr_path h] at hb hb' ⊢
    exact o.sign_mul_relSign φ K r b b' rfl hr hb hb'
  sign_transport _ _ φ J r b b' σ hJ _ hr hb hb' hσ := by
    have e : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).operator (J τ) = (r τ).operator K := fun τ hτ => by
      rw [(hJ τ hτ).1, operator_congr_path h]
    exact o.sign_transport φ (fun _ => K) r b b' σ (fun τ hτ => ⟨rfl, (hJ τ hτ).2⟩)
      continuousOn_const hr (e 0 (left_mem_Icc.2 zero_le_one) ▸ hb)
      (e 1 (right_mem_Icc.2 zero_le_one) ▸ hb')
      (transportSign_congr (fun τ hτ ξ _ => congrFun (e τ hτ) ξ) hσ)
  sign_reframe _ _ φ _ r q b := by
    rintro rfl hr hq hmap hop hb
    simp only [operator_congr_path h] at hop hb
    exact o.sign_reframe φ K r q b rfl hr hq hmap hop hb
  sign_glue _ _ _ φ φ' _ r r' b b' R := by
    rintro rfl hr hr' hst hst' hseam hb hb'
    rw [operator_congr_path h] at hb hb'
    exact o.sign_glue φ φ' K r r' b b' R rfl hr hr' hst hst' hseam hb hb'
  sign_sphereSum _ _ φ φ' _ r r' b n M p v Q := by
    rintro rfl hr hr' hS hQ hb hb'
    rw [operator_congr_path h] at hb hb'
    exact o.sign_sphereSum φ φ' K r r' b n M p v Q rfl hr hr' (isSphereSum_congr_path h hS) hQ hb
      hb'

/-- Almost complex structures are asked for on `[0, 1]` only. -/
theorem isAlmostComplexPath_congr (h : ∀ s ∈ Icc (0 : ℝ) 1, K s = K' s)
    (hK : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K) : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K' :=
  ⟨fun s hs => h s hs ▸ hK.1 s hs, hK.2.congr fun a ha => by rw [h _ ha.1]⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Holomorphic discs use the path of structures on `[0, 1]` only. -/
theorem isHolomorphicDisk_congr_path (h : ∀ s ∈ Icc (0 : ℝ) 1, K s = K' s)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) K u) :
    IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) K' u :=
  isHolomorphicDisk_congr (O := univ) (fun s hs p _ => by rw [h s hs]) (fun _ => mem_univ _) hu

/-- So do the moduli spaces. -/
theorem mem_moduliSpace_congr_path (h : ∀ s ∈ Icc (0 : ℝ) 1, K s = K' s) {a b : X}
    {φ : WhitneyClass Tα Tβ a b} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) K Tα Tβ a b φ) :
    u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) K' Tα Tβ a b φ :=
  ⟨isAlmostComplexPath_congr h hu.1, hu.2.1, hu.2.2.1, isHolomorphicDisk_congr_path h hu.2.2.2⟩

variable {o : CoherentOrientation ({K} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) Tα Tβ}
  {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y} {O : Set C(closedBall (0 : ℂ) 1, X)}

/-- The signs of discs use the path of structures on `[0, 1]` only. -/
theorem hasDiskSign_changePath (h : ∀ s ∈ Icc (0 : ℝ) 1, K s = K' s) {ε : ℤ}
    (hO : o.HasDiskSign K φ O ε) : (changePath h o).HasDiskSign K' φ O ε := by
  obtain ⟨-, ⟨u₀, hu₀, hO'⟩, u, hu, r, b, hr, hmap, hl, hm, hn, hb, ⟨v, hv, ⟨hv₁, hv₂⟩, hpos⟩,
    hε⟩ := hO
  have hop := operator_congr_path h r
  exact ⟨rfl, ⟨u₀, mem_moduliSpace_congr_path h hu₀, hO'⟩, u, hu, r, b, hr, hmap,
    hl.congr_path hu₀.1 (isAlmostComplexPath_congr h hu₀.1) (S := univ)
      (fun s hs p _ => by rw [h s hs]) (by simp), hm, hn, hop ▸ hb,
    ⟨v, hv, ⟨hv₁, hop ▸ hv₂⟩, hpos⟩, hε⟩

/-- A disc has the same sign for the other path. -/
theorem diskSign_changePath (h : ∀ s ∈ Icc (0 : ℝ) 1, K s = K' s) :
    (changePath h o).diskSign K' φ O = o.diskSign K φ O := by
  classical
  have hiff : ∀ ε, (changePath h o).HasDiskSign K' φ O ε ↔ o.HasDiskSign K φ O ε := fun ε =>
    ⟨fun hO => hasDiskSign_changePath (fun s hs => (h s hs).symm) hO, hasDiskSign_changePath h⟩
  exact if_congr (hiff 1) rfl (if_congr (hiff (-1)) rfl rfl)

end Path

variable {d : ℕ} {Z X : Type} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : C(Z, X)} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X}

section Open

variable (hj : IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ j) (hi : Injective j)
  (hJJ : IntertwinesPaths j J' J) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
  (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hx : Tα ∩ Tβ ⊆ range j)
  (hd : ContainsDiscs J Tα Tβ (range j))
  (hfin : ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, (rigidStrips J Tα Tβ x y).Finite)
  (o : CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) Tα Tβ)
include hj hi hJJ hJ' hJ hx hd hfin

/-- **An open part of the manifold that contains the discs** has systems of orientations with the
same signed numbers of strips. -/
theorem exists_signedCount_eq_of_isLocalDiffeomorph :
    ∃ (o' : CoherentOrientation ({J'} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)) (j ⁻¹' Tα)
      (j ⁻¹' Tβ)) (σ : ↥(j ⁻¹' Tα ∩ j ⁻¹' Tβ) ≃ ↥(Tα ∩ Tβ)), (∀ x, (σ x : X) = j x) ∧
        ∀ x y, o'.signedCount J' x y (fun _ => True) =
          o.signedCount J (σ x) (σ y) (fun _ => True) := by
  -- the diffeomorphism onto the open part, and the structures carried along it
  let W : TopologicalSpace.Opens X := ⟨range j, hj.isOpen_range⟩
  have hjW := Manifold.isLocalDiffeomorph_codRestrict_opens hj W mem_range_self
  let Δ := hjW.diffeomorphOfBijective ⟨fun z z' h => hi (congrArg Subtype.val h), by
    rintro ⟨_, z, rfl⟩
    exact ⟨z, rfl⟩⟩
  let K := transport Δ.symm (restrictPath W J)
  have hK : Intertwines Δ K (restrictPath W J) := (intertwines_transport Δ.symm _).symm
  have hΔ : ∀ z, (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) j z : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Δ z := fun z =>
    (mfderiv_comp z ((contMDiff_subtype_val (n := ∞) (Δ z)).mdifferentiableAt (by simp))
      ((Δ.contMDiff z).mdifferentiableAt (by simp))).trans
        (congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L.comp _) (mfderiv_opens_val W (Δ z)))
  have hKJ : ∀ s ∈ Icc (0 : ℝ) 1, K s = J' s := fun s hs => funext fun z =>
    ContinuousLinearMap.ext fun v => ModuliTransport.mfderiv_injective Δ z <| by
      have h : (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) j z : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
          (J' s z v) = J s (j z) ((mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) j z :
            (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) v) := hJJ s hs z v
      rw [hΔ] at h
      exact (hK s z v).trans h.symm
  have himg : ∀ T : Set X, Δ '' (j ⁻¹' T) = ((↑) : W → X) ⁻¹' T := fun T => by
    ext ⟨_, z, rfl⟩
    exact Δ.injective.mem_set_image (a := z)
  have hP : MapsTo (fun _ => J) {K} {J} := fun _ _ => rfl
  have hPi : ∀ L ∈ ({K} : Set _), Intertwines Δ L (restrictPath W J) := fun _ h => h ▸ hK
  have hσ : Bijective (embPoint (himg Tα) (himg Tβ)) := by
    refine ⟨fun x y hxy => Subtype.ext (hi (congrArg Subtype.val hxy)), fun p => ?_⟩
    obtain ⟨z, hz⟩ := hx p.2
    exact ⟨⟨z, mem_preimage.2 (hz ▸ p.2.1), mem_preimage.2 (hz ▸ p.2.2)⟩, Subtype.ext hz⟩
  have hjo := (hj.isLocalHomeomorph.isOpenEmbedding_of_injective hi).isEmbedding
  refine ⟨changePath hKJ (embeddingOrientation (himg Tα) (himg Tβ) hP continuousOn_const
    (fun _ _ => hJ) hPi o), Equiv.ofBijective _ hσ, fun _ => rfl, fun x y =>
    signedCount_eq_of_diskSign_eq hJ hJ' hi
      (hfin _ (embPoint (himg Tα) (himg Tβ) x).2 _ (embPoint (himg Tα) (himg Tβ) y).2)
      (Φ := embClass (himg Tα) (himg Tβ)) (fun u hu => ?_) fun φ w hw => ?_⟩
  · obtain ⟨w, rfl⟩ := exists_comp_eq hjo
      (hd _ hu.left_mem _ hu.right_mem u hu.isWhitneyDisk hu.isHolomorphicDisk)
    have h := isHolomorphicDisk_comp hK.symm
      ((isHolomorphicDisk_inclDisk (compEquiv Δ w)).1 hu.isHolomorphicDisk)
    refine ⟨w, ⟨x.2, y.2, (isWhitneyDisk_comp_iff hi).1 hu.isWhitneyDisk, ?_⟩, rfl, rfl⟩
    have hw : (compEquiv Δ).symm (compEquiv Δ w) = w := (compEquiv Δ).symm_apply_apply w
    exact isHolomorphicDisk_congr_path hKJ (hw ▸ h)
  · exact (diskSign_changePath hKJ).trans (diskSign_embedding (himg Tα) (himg Tβ) hP
      continuousOn_const (fun _ _ => hJ) hPi o rfl
        (mem_moduliSpace_congr_path (fun s hs => (hKJ s hs).symm) hw))

/-- So it has the same cohomology with signs. -/
theorem exists_signedCohomology_equiv_of_isLocalDiffeomorph :
    ∃ o' : CoherentOrientation ({J'} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)) (j ⁻¹' Tα)
      (j ⁻¹' Tβ), ∀ (R : Type*) [CommRing R],
        (signedDifferential R o' J' ∘ₗ signedDifferential R o' J' = 0 ↔
          signedDifferential R o J ∘ₗ signedDifferential R o J = 0) ∧
        ∀ (deg : X → ℤ) (k : ℤ), Nonempty (SignedCohomology R o J deg k ≃ₗ[R]
          SignedCohomology R o' J' (deg ∘ j) k) := by
  obtain ⟨o', σ, hσ, h⟩ :=
    exists_signedCount_eq_of_isLocalDiffeomorph hj hi hJJ hJ' hJ hx hd hfin o
  exact ⟨o', fun R _ => (signedCohomology_equiv_of_signedCount_eq σ h R).imp_right
    fun h deg k => h deg (deg ∘ j) (fun x => congrArg deg (hσ x).symm) k⟩

end Open

end SeidelSmith
