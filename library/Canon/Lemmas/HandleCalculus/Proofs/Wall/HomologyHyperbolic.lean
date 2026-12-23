/-
The intersection form of the product of two spheres.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyCollapse
import Canon.Lemmas.Bordism.GluckCriterion.TwoTubes
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# The hyperbolic plane

The dual classes of the two factor spheres of `S² × S²` have square zero, meet once and span the
second homology.

## Main results

* `HandleCalculus.Wall.IsSphereTube.exists_coreClass`: the class of the core of one of two
  complementary tubes.
* `HandleCalculus.Wall.exists_hyperbolicBasis`: the form of `S² × S²` is hyperbolic.
-/

open Set Function Topology Metric Manifold AlgebraicTopology SingularHomology
open Manifold.CircleSurgery (toSphere southParam isLocalDiffeomorph_toSphere)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

variable {M : ClosedFour} {F G : SphereModel → M.carrier}

/-- When the complement of the core is another tube, the classes off the core are carried by the
core of that tube. -/
theorem classesOff_eq_range (hG : IsSphereTube M G) (h : (range G)ᶜ = sphereCore F) :
    classesOff (sphereCore F) = LinearMap.range (push₂ hG.coreMap) := by
  have hU : (sphereCore F)ᶜ = range G := by rw [← h, compl_compl]
  refine le_antisymm ?_ ?_
  · rw [classesOff, hU]
    rintro _ ⟨v, rfl⟩
    exact hG.push₂_range_mem_range_coreMap v
  · rintro _ ⟨v, rfl⟩
    have hmem : ∀ s, G (s, 0) ∈ (sphereCore F)ᶜ := fun s => hU ▸ mem_range_self _
    refine ⟨push₂ ⟨fun s => (⟨G (s, 0), hmem s⟩ : ↥(sphereCore F)ᶜ),
      hG.coreMap.continuous.subtype_mk hmem⟩ v, ?_⟩
    rw [push₂_comp]
    rfl

/-- **The class of the core of a tube whose complement is the core of another.**  It has square
zero, its orthogonal is its multiples, its functional is onto and it is carried by a generator. -/
theorem IsSphereTube.exists_coreClass (hF : IsSphereTube M F) (hG : IsSphereTube M G)
    (hc : (range G)ᶜ = sphereCore F) {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)}
    (hQ : IsHomologyIntersectionForm M.orientation Q) :
    ∃ γ : H₂ S2, Q (push₂ hG.coreMap γ) (push₂ hG.coreMap γ) = 0 ∧
      (∀ x, Q (push₂ hG.coreMap γ) x = 0 → ∃ n : ℤ, x = n • push₂ hG.coreMap γ) ∧
      (∃ x, Q (push₂ hG.coreMap γ) x = 1) ∧ ∀ x : H₂ S2, ∃ n : ℤ, x = n • γ := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  obtain ⟨a, -, haa, hmem, hsurj⟩ := hF.exists_dualClass hQ
  have hH : Subsingleton (integralH1 ↥(sphereCore F)ᶜ) := by
    have hU : (sphereCore F)ᶜ = range G := by rw [← hc, compl_compl]
    have : SimplyConnectedSpace R2 := SimplyConnectedSpace.ofContractible _
    have : SimplyConnectedSpace SphereModel := SimplyConnectedSpace.prod
    have : SimplyConnectedSpace ↥(sphereCore F)ᶜ :=
      (hG.isOpenEmbedding.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr hU.symm)).symm.toHomotopyEquiv.simplyConnectedSpace
    exact Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv
  obtain ⟨x₀, hx₀⟩ := hsurj hH 1
  obtain ⟨f⟩ := nonempty_singularHomology_sphere_linearEquiv
    (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (d := 2) two_ne_zero
  let ε : H₂ S2 ≃ₗ[ℤ] ℤ := f.trans ULift.moduleEquiv
  let g : C(S2, M.carrier) := hG.coreMap
  have hoff : classesOff (sphereCore F) = LinearMap.range (push₂ g) := classesOff_eq_range hG hc
  have hmul : ∀ (l : H₂ M.carrier →ₗ[ℤ] ℤ) (n : ℤ) y, l (n • y) = n * l y := fun l n y =>
    (map_zsmul l n y).trans (smul_eq_mul n _)
  have hgen : ∀ x : H₂ S2, x = ε x • ε.symm 1 := fun x => ε.injective (by simp)
  obtain ⟨v, hv⟩ : a ∈ LinearMap.range (push₂ g) := hoff ▸ (hmem a).2 haa
  -- the multiple is a unit
  have hk : ε v * Q (push₂ g (ε.symm 1)) x₀ = 1 := by
    have h1 : Q (push₂ g v) x₀ = 1 := (congrArg (Q · x₀) hv).trans hx₀
    rw [hgen v, map_zsmul, form_symm hQ, hmul, form_symm hQ] at h1
    exact h1
  have hγ : ∀ x : H₂ S2, ∃ n : ℤ, x = n • v := fun x => ⟨ε x * ε v, by
    refine ε.injective ?_
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hk with h' | h' <;> simp [h']⟩
  refine ⟨v, by rw [hv, haa], fun x hx => ?_, ⟨x₀, by rw [hv, hx₀]⟩, hγ⟩
  rw [hv] at hx
  obtain ⟨w, rfl⟩ : x ∈ LinearMap.range (push₂ g) := hoff ▸ (hmem x).2 hx
  obtain ⟨n, rfl⟩ := hγ w
  exact ⟨n, by rw [map_zsmul, hv]⟩

/-- **The form of `S² × S²` is hyperbolic.** -/
theorem exists_hyperbolicBasis {S : ClosedFour}
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯ S2 × S2)
    (hψ : S.orientation.Preserves ((sphereOrientation 2).prod (sphereOrientation 2)) ψ) :
    ∃ (Q : LinearMap.BilinForm ℤ (H₂ S.carrier)) (e f : H₂ S.carrier),
      IsHomologyIntersectionForm S.orientation Q ∧ Q e e = 0 ∧ Q f f = 0 ∧ Q e f = 1 ∧
        ∀ x, ∃ m n : ℤ, x = m • e + n • f := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  obtain ⟨Q, hQ, -⟩ := existsUnique_form S.orientation
  have h₁ := isTwoTubeModel_sphereProduct.map ψ.symm hψ.diffeomorph_symm
  have hsw : ((sphereOrientation 2).prod (sphereOrientation 2)).Preserves
      ((sphereOrientation 2).prod (sphereOrientation 2))
      (Diffeomorph.prodComm (𝓡 2) (𝓡 2) S2 S2 ∞) :=
    Manifold.Orientation.preserves_prod_swap_of_even _ _ (by simp; decide)
  have h₂ := (isTwoTubeModel_sphereProduct.map (Diffeomorph.prodComm (𝓡 2) (𝓡 2) S2 S2 ∞) hsw).map
    ψ.symm hψ.diffeomorph_symm
  -- the cores of one model and the classes off them
  have key : ∀ {F₁ F₂ : SphereModel → S.carrier},
      IsTwoTubeModel Prod.fst S.orientation F₁ F₂ → ∃ (a : H₂ S.carrier) (γ : H₂ S2),
        Q a a = 0 ∧ (∀ x, Q a x = 0 → ∃ n : ℤ, x = n • a) ∧ (∃ x, Q a x = 1) ∧
        (∀ x : H₂ S2, ∃ n : ℤ, x = n • γ) ∧
        ∃ c : C(S2, S.carrier), (∀ s, c s = F₂ (s, 0)) ∧ a = push₂ c γ := by
    intro F₁ F₂ h
    obtain ⟨γ, h1, h2, h3, h4⟩ :=
      IsSphereTube.exists_coreClass (F := F₁) ⟨h.smooth₁, h.injective₁, h.preserves₁⟩
        (G := F₂) ⟨h.smooth₂, h.injective₂, h.preserves₂⟩
        (h.compl₂.trans (congrArg (F₁ '' ·) (by ext; simp))) hQ
    exact ⟨_, γ, h1, h2, h3, h4, _, fun _ => rfl, rfl⟩
  obtain ⟨a, γ, haa, hker, ⟨x₀, hx₀⟩, hγ, c, hc, rfl⟩ := key h₁
  obtain ⟨b, δ, hbb, -, -, hδ, d, hd, rfl⟩ := key h₂
  -- the second projection tells the two classes apart
  let pr : C(S.carrier, S2) := ⟨fun x => (ψ x).2, continuous_snd.comp ψ.continuous⟩
  have hpa : push₂ pr (push₂ c γ) = 0 := by
    rw [push₂_comp]
    have : ContractibleSpace ↥({southParam 0} : Set S2) :=
      (Homeomorph.homeomorphOfUnique PUnit.{1} ↥({southParam 0} : Set S2)).symm.contractibleSpace
    exact LinearMap.congr_fun (push₂_eq_zero (D := {southParam 0}) fun s => by
      simp [pr, hc]) γ
  have hpb : push₂ pr (push₂ d δ) = δ := by
    rw [push₂_comp]
    refine (LinearMap.congr_fun (congrArg push₂ ?_) δ).trans (push₂_id δ)
    exact ContinuousMap.ext fun s => by simp [pr, hd]
  set u := Q (push₂ c γ) (push₂ d δ)
  obtain ⟨l, hl⟩ := hker (push₂ d δ - u • x₀) (by
    rw [map_sub, map_zsmul, hx₀]; simp [u])
  obtain ⟨t, ht⟩ := hδ (push₂ pr x₀)
  have hu : δ = (u * t) • δ := by
    have h := congrArg (push₂ pr) (sub_eq_iff_eq_add.1 hl)
    rw [hpb, map_add, map_zsmul, map_zsmul, hpa, ht, zsmul_zero, zero_add, smul_smul] at h
    exact h
  have hunit : u * t = 1 := by
    obtain ⟨f⟩ := nonempty_singularHomology_sphere_linearEquiv
      (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (d := 2) two_ne_zero
    let ε : H₂ S2 ≃ₗ[ℤ] ℤ := f.trans ULift.moduleEquiv
    obtain ⟨n, hn⟩ := hδ (ε.symm 1)
    have h1 := congrArg ε hu
    have h2 := congrArg ε hn
    rw [ε.apply_symm_apply, map_zsmul, smul_eq_mul] at h2
    rw [map_zsmul, smul_eq_mul] at h1
    have : ε δ ≠ 0 := fun h0 => by rw [h0, mul_zero] at h2; exact one_ne_zero h2
    exact (mul_eq_right₀ this).1 h1.symm
  have huu : u * u = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hunit with h | h <;> simp [h]
  refine ⟨Q, u • push₂ d δ, push₂ c γ, hQ, ?_, haa, ?_, fun x => ?_⟩
  · rw [map_zsmul, map_zsmul, LinearMap.smul_apply, hbb, smul_zero, smul_zero]
  · rw [form_symm hQ, map_zsmul, smul_eq_mul, huu]
  · obtain ⟨n, hn⟩ := hker (x - Q (push₂ c γ) x • (u • push₂ d δ)) (by
      rw [map_sub, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, huu, mul_one, sub_self])
    exact ⟨_, n, by rw [← hn]; abel⟩

end HandleCalculus.Wall
