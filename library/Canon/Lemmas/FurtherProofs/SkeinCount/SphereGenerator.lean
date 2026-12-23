/-
The class of the Riemann sphere generates its second homology.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.Zeros
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.Lemmas.SingularHomology.Reflection
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.DiscClass

/-!
# The class of a sphere

The class of the unit disc generates the homology of the plane relative to the complement of zero,
so the class of the Riemann sphere generates its second homology.

## Main results

* `SkeinCount.bijective_zsmul_discClass`: the disc.
* `SkeinCount.bijective_zsmul_sphereClass`: the sphere.
-/

open AlgebraicTopology CategoryTheory Metric Module Set
open Canon.Models.RiemannSphereOnePoint JHolomorphic SingularSubdivision

noncomputable section

namespace SkeinCount

/-- **The class of the disc generates** the homology of the plane away from zero. -/
theorem bijective_zsmul_discClass :
    Function.Bijective fun k : ℤ => k • discClass ({0}ᶜ : Set ℂ) fun z => z := by
  obtain ⟨h1, h2⟩ := (Basis.is_basis_iff_det Complex.basisOneI).2 det_corner_pos.ne'.isUnit
  have ha : SingularSimplex.affine (fun k : Fin 3 => corner k) =
      ⟨trianglePoint, continuous_trianglePoint⟩ :=
    ContinuousMap.ext fun t =>
      (Finset.sum_congr rfl fun k _ => Complex.real_smul : ∑ k, t.1 k • corner k = trianglePoint t)
  have h0 : (0 : ℂ) ∈ openSimplex fun k : Fin 3 => corner k :=
    ⟨⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩, fun _ => one_div_pos.2 three_pos,
      (DFunLike.congr_fun ha _).trans (trianglePoint_eq_zero_iff.2 ⟨rfl, rfl⟩)⟩
  have h := relativeHomology.bijective_smul_ofSimplex_affine ℤ (d := 1) (fun k : Fin 3 => corner k)
    (Basis.mk h1 h2.ge) (fun i => by fin_cases i <;> simp) h0
  rw [ha, SpineCalculus.ofSimplex_univ_eq_relChainClass, ← relChainClass_eq_of_homologousRel
    (n := 2) singularChainBoundary_discSimplex homologousRel_trianglePoint.symm,
    ← discClass_eq] at h
  exact (congrArg Function.Bijective (funext fun k => int_smul_eq_zsmul _ k _)).mp h

/-- Classes of discs are natural. -/
theorem map_discClass {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {L : Set Y}
    {L' : Set Z} (f : C(Y, Z)) (hf : MapsTo f L L') {u : ℂ → Y}
    (hu : ContinuousOn u (closedBall 0 1)) (hL : MapsTo u (sphere 0 1) L) :
    (relativeHomology.map ℤ f (subset_univ L) (subset_univ L') (mapsTo_univ _ _) hf 2).hom
      (discClass L u) = discClass L' (f ∘ u) := by
  rw [discClass_eq_relativeClass hu hL,
    discClass_eq_relativeClass (f.continuous.comp_continuousOn hu) (hf.comp hL),
    map_relativeClass f hf _ (range_subset_of_boundary (mapsTo_toSimplex hu hL)), push_single]
  rfl

/-- **A sphere as a disc.**  The class relative to `L` of a sphere which lies in `L` outside the
open unit disc is the class of its restriction to the disc. -/
theorem map_sphereClass_eq_discClass {Y : Type} [TopologicalSpace Y] {L : Set Y}
    {S : OnePoint ℂ → Y} (hS : Continuous S) (hout : ∀ z : ℂ, 1 ≤ ‖z‖ → S z ∈ L)
    (hinf : S OnePoint.infty ∈ L) :
    (relativeHomology.map ℤ (ContinuousMap.id Y) (subset_univ ∅) (subset_univ L) (mapsTo_univ _ _)
      (mapsTo_empty _ _) 2).hom (sphereClass S) = discClass L fun z => S z := by
  have hc : ContinuousOn (fun z : ℂ => S z) (closedBall 0 1) :=
    (hS.comp OnePoint.continuous_coe).continuousOn
  have hb : MapsTo (fun z : ℂ => S z) (sphere 0 1) L := fun z hz =>
    hout z (mem_sphere_zero_iff_norm.1 hz).ge
  let P : C(Splx 2, Y) := ContinuousMap.const _ (S OnePoint.infty)
  have hP : ∀ τ ∈ (Finsupp.single P (1 : ℤ)).support, range τ ⊆ L := fun τ hτ => by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
    rintro _ ⟨_, rfl⟩
    exact hinf
  let G : C(Splx 2 × unitInterval, Y) := ⟨fun x => S (collapseAt x.2 (discSimplex x.1)),
    hS.comp (continuousOn_collapseAt.comp_continuous
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_discSimplex.comp continuous_fst))
      fun x => ⟨x.2.2, discSimplex_mem_closedBall _⟩)⟩
  have hG : MapsTo G (triangleBoundary ×ˢ univ) L := fun x hx => by
    show S (collapseAt x.2 (discSimplex x.1)) ∈ L
    rcases collapseAt_of_norm_eq_one x.2.2.1 hx.1 with h | ⟨w, hw, h⟩
    · rwa [h]
    · rw [h]
      exact hout w hw
  obtain ⟨b, e, hbe, he⟩ := exists_eq_sbdry_add_of_homotopy (L := L)
    range_face_subset_triangleBoundary G (ContinuousMap.const _ (S OnePoint.infty))
    (Or.inr ⟨hG, fun _ _ => hinf⟩)
    (H₀ := toSimplex _ hc) (H₁ := sphereToSimplex S hS) (K₀ := P) (K₁ := P)
    (fun x => congrArg S (collapseAt_zero _)) (fun x => congrArg S (collapseAt_one _))
    (fun _ => rfl) fun _ => rfl
  have hT := sbdry_single_sub_const (g := sphereToSimplex S hS) fun _ ht =>
    sphereToSimplex_of_mem_triangleBoundary hS ht
  rw [sphereClass_eq_relativeClass hS, discClass_eq_relativeClass hc hb]
  refine (map_id_relativeClass (empty_subset L) _ ?_).trans ?_
  · rw [hT]
    simp
  refine relativeClass_eq_of_sub (b := b) (e := e - Finsupp.single P 1) (by rw [hT]; simp)
    (range_subset_of_boundary (mapsTo_toSimplex hc hb)) ?_ (range_subset_of_mem_support_sub he hP)
  rw [← add_sub_assoc, ← hbe]
  abel

/-- Classes of spheres are natural. -/
theorem map_sphereClass {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z))
    {S : OnePoint ℂ → Y} (hS : Continuous S) :
    (relativeHomology.map ℤ f (subset_univ ∅) (subset_univ ∅) (mapsTo_univ _ _) (mapsTo_empty _ _)
      2).hom (sphereClass S) = sphereClass (f ∘ S) := by
  rw [sphereClass_eq_relativeClass hS, sphereClass_eq_relativeClass (f.continuous.comp hS),
    map_relativeClass f (mapsTo_empty _ _) _ (by
      rw [sbdry_single_sub_const fun _ ht => sphereToSimplex_of_mem_triangleBoundary hS ht]
      simp), map_sub, push_single, push_single]
  rfl

/-- The sphere punctured at zero is contractible. -/
theorem contractibleSpace_compl_zero :
    ContractibleSpace ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) :=
  ((sphereInvHomeomorph.subtype (q := (· ∈ range ((↑) : ℂ → OnePoint ℂ))) fun x => by
    rw [← OnePoint.compl_infty, mem_compl_singleton_iff, mem_compl_singleton_iff, ← sphereInv_zero]
    exact sphereInvHomeomorph.injective.ne_iff.symm).trans
      OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.symm).contractibleSpace

/-- **The class of the sphere generates** its second homology. -/
theorem bijective_zsmul_sphereClass :
    Function.Bijective fun k : ℤ => k • sphereClass (id : OnePoint ℂ → OnePoint ℂ) := by
  let L : Set (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ)}ᶜ
  let j := (relativeHomology.map ℤ (ContinuousMap.id (OnePoint ℂ)) (subset_univ ∅)
    (subset_univ L) (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom
  have hj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).2 fun c hc => ?_
    obtain ⟨x, rfl⟩ := (relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ
      (subset_univ (∅ : Set (OnePoint ℂ))) 2).2 c
    have hn : relativeHomology.fromAbsolute ℤ (univ : Set (OnePoint ℂ)) ∅ (subset_univ _) 2 ≫
        relativeHomology.map ℤ (ContinuousMap.id (OnePoint ℂ)) (subset_univ ∅) (subset_univ L)
          (mapsTo_univ _ _) (mapsTo_empty _ _) 2 =
        relativeHomology.fromAbsolute ℤ (univ : Set (OnePoint ℂ)) L (subset_univ _) 2 := by
      rw [relativeHomology.fromAbsolute_naturality, restrictPair_id, singularChainMap_id,
        HomologicalComplex.homologyMap_id, Category.id_comp]
    have hx := (congrArg (fun f => f.hom x) hn).symm.trans hc
    obtain ⟨y, rfl⟩ := (relativeHomology.fromAbsolute_eq_zero_iff ℤ _ _ _ 2 x).1 hx
    have := contractibleSpace_compl_zero
    have : Subsingleton ((singularChainComplexB ℤ L).homology 2) :=
      subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
        two_ne_zero L
    rw [Subsingleton.elim y 0, map_zero, map_zero]
  have hgen : Function.Bijective fun k : ℤ => j (k • sphereClass id) := by
    have h := (homologyAlong.bijective_map ℤ (OnePoint.some : ℂ → OnePoint ℂ)
      OnePoint.isOpenEmbedding_coe 0 2).comp bijective_zsmul_discClass
    have h0 : j (sphereClass id) = discClass L fun z => (z : OnePoint ℂ) :=
      map_sphereClass_eq_discClass continuous_id (fun z hz h => one_pos.not_ge (by
        rwa [OnePoint.coe_injective h, norm_zero] at hz)) (OnePoint.infty_ne_coe 0)
    have h1 := map_discClass (⟨OnePoint.some, OnePoint.continuous_coe⟩ : C(ℂ, OnePoint ℂ))
      (L := {0}ᶜ) (L' := L) (fun z hz h => hz (OnePoint.coe_injective h)) (u := fun z => z)
      continuousOn_id fun z hz => ne_of_mem_sphere hz one_ne_zero
    refine (congrArg Function.Bijective (funext fun k : ℤ => ?_)).mp h
    rw [map_zsmul, h0]
    exact (map_zsmul _ k _).trans (congrArg (k • ·) h1)
  refine ⟨fun a b h => hgen.1 (congrArg j h), fun c => ?_⟩
  obtain ⟨k, hk⟩ := hgen.2 (j c)
  exact ⟨k, hj hk⟩

end SkeinCount
