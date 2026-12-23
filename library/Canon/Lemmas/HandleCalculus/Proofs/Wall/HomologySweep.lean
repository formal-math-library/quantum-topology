/-
The action on second homology of a diffeomorphism which sweeps a circle round.
-/
import Canon.Lemmas.HandleCalculus.Forms.TransvectionRecognition
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyCollapse
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyForms
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SphereSum

/-!
# Transvections from sweeps

A diffeomorphism of the surgered manifold `Z`, homotopic to the identity and fixed on the circle
tube, gives one of `M`.  On second homology it is the Eichler transvection of the dual class of
the sphere tube and of the sphere made of a null disc of the circle and its image.

## Main results

* `HandleCalculus.Wall.IsSphereTube.exists_dualClass_pairing`: the dual class pairs to one with a
  sphere through the core.
* `HandleCalculus.Wall.IsExchange.exists_transvection`: the action of a sweep.
-/

open Set Function Topology Metric AlgebraicTopology SingularHomology Manifold
open Manifold.CircleSurgery (circleVector norm_circleVector toSphere toPlane coe_toSphere
  toSphere_third_ne toSphere_toPlane toPlane_toSphere)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The coefficient module. -/
private abbrev Zc : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

/-- A hemisphere as a disc. -/
private theorem exists_capSection (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ s : C(R2, S2), (∀ v, 0 ≤ σ * (s v : EuclideanSpace ℝ (Fin 3)) 2) ∧
      (∀ p : S2, 0 ≤ σ * (p : EuclideanSpace ℝ (Fin 3)) 2 → s (capProj p) = p) ∧
      ∀ v, ‖v‖ = 1 → s v = toSphere v := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let w : R2 → R2 := fun v => (max 1 ‖v‖)⁻¹ • v
  let u : R2 → EuclideanSpace ℝ (Fin 3) := fun v =>
    !₂[w v 0, w v 1, σ * Real.sqrt (1 - ‖w v‖ ^ 2)]
  have hw : Continuous w :=
    ((continuous_const.max continuous_norm).inv₀ fun v =>
      (lt_max_of_lt_left one_pos).ne').smul continuous_id
  have hu : Continuous u := by unfold u; fun_prop
  have hw1 : ∀ v, ‖w v‖ ≤ 1 := fun v => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (le_max_of_le_left zero_le_one),
      inv_mul_le_iff₀ (lt_max_of_lt_left one_pos), mul_one]
    exact le_max_right _ _
  have hmem : ∀ v, u v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun v => by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h := EuclideanSpace.norm_sq_eq (w v)
    rw [Fin.sum_univ_two] at h
    simp [u] at h ⊢
    rw [← abs_mul, sq_abs, mul_pow, Real.sq_sqrt (by nlinarith [hw1 v, norm_nonneg (w v)]), sq σ,
      hσ2]
    linarith
  refine ⟨⟨fun v => ⟨u v, hmem v⟩, hu.subtype_mk hmem⟩, fun v => ?_, fun p hp => Subtype.ext ?_,
    fun v hv => Subtype.ext ?_⟩
  · simp [u, ← mul_assoc, hσ2, Real.sqrt_nonneg]
  · have hn := EuclideanSpace.norm_sq_eq (p : EuclideanSpace ℝ (Fin 3))
    rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at hn
    have hc : ‖capProj p‖ ^ 2 = 1 - (p : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [capProj] at hn ⊢
      linarith
    have hwp : w (capProj p) = capProj p := by
      have : ‖capProj p‖ ≤ 1 := by
        nlinarith [norm_nonneg (capProj p), sq_nonneg ((p : EuclideanSpace ℝ (Fin 3)) 2)]
      simp [w, max_eq_left this]
    ext i
    fin_cases i
    · simp [u, hwp]; simp [capProj]
    · simp [u, hwp]; simp [capProj]
    · simp only [u, hwp, hc, ContinuousMap.coe_mk, sub_sub_cancel]
      simp [Real.sqrt_sq_eq_abs]
      rcases hσ with rfl | rfl
      · rw [one_mul] at hp ⊢; exact abs_of_nonneg hp
      · rw [abs_of_nonpos (by linarith)]; ring
  · have hwv : w v = v := by simp [w, hv]
    simp only [ContinuousMap.coe_mk, coe_toSphere, hv]
    ext i
    fin_cases i <;> simp [u, hwv, hv] <;> ring

/-- A map into a contractible part of the compactified plane kills the glued classes. -/
private theorem push₂_glueCaps_eq_zero {a b : C(R2, OnePoint R2)}
    (h : ∀ v, ‖v‖ = 1 → a v = b v) {D : Set (OnePoint R2)} [ContractibleSpace D]
    (ha : ∀ v, a v ∈ D) (hb : ∀ v, b v ∈ D) (γ : H₂ S2) : push₂ (glueCaps a b h) γ = 0 :=
  LinearMap.congr_fun (push₂_eq_zero (D := D) fun p => by
    show (if _ then _ else _) ∈ D
    split_ifs
    exacts [ha _, hb _]) γ

/-- A fibre of a sphere tube and a disc which misses the origin make a generator of the second
homology of the compactified plane. -/
private theorem bijective_push₂_glueCaps {b : C(R2, OnePoint R2)}
    (hb : ∀ v, b v ≠ ((0 : R2) : OnePoint R2))
    (h : ∀ v, ‖v‖ = 1 → (⟨OnePoint.some, OnePoint.continuous_coe⟩ : C(R2, OnePoint R2)) v = b v) :
    Bijective (push₂ (glueCaps ⟨OnePoint.some, OnePoint.continuous_coe⟩ b h)) := by
  let a : C(R2, OnePoint R2) := ⟨OnePoint.some, OnePoint.continuous_coe⟩
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  let S : S2 := ⟨-EuclideanSpace.single 2 1, by simp⟩
  have hloc := Manifold.CircleSurgery.isLocalDiffeomorph_toSphere
  have hemb : IsEmbedding (toSphere : R2 → S2) :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hloc.contMDiff.continuous
      (LeftInverse.injective toPlane_toSphere) hloc.isOpenMap).isEmbedding
  have hrange : range (toSphere : R2 → S2) = {S}ᶜ := by
    ext p
    refine ⟨fun ⟨q, hq⟩ hp => toSphere_third_ne q (by rw [hq, hp]; simp [S]), fun hp => ?_⟩
    refine ⟨toPlane p, toSphere_toPlane fun h2 => hp (Subtype.ext ?_)⟩
    have hn := EuclideanSpace.norm_sq_eq (p : EuclideanSpace ℝ (Fin 3))
    rw [norm_eq_of_mem_sphere, Fin.sum_univ_three, h2] at hn
    simp at hn
    ext i
    fin_cases i <;>
      simp [S, h2] <;>
      nlinarith [sq_nonneg ((p : EuclideanSpace ℝ (Fin 3)) 0),
        sq_nonneg ((p : EuclideanSpace ℝ (Fin 3)) 1)]
  let K : OnePoint R2 ≃ₜ S2 := OnePoint.equivOfIsEmbeddingOfRangeEq S toSphere hemb hrange
  have hK : ∀ v : R2, K v = toSphere v :=
    OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe S toSphere hemb hrange
  obtain ⟨up, hup, hup', hup1⟩ := exists_capSection 1 (Or.inl rfl)
  obtain ⟨dn, hdn, hdn', hdn1⟩ := exists_capSection (-1) (Or.inr rfl)
  let a' : C(R2, OnePoint R2) := (K.symm : C(S2, OnePoint R2)).comp up
  let b' : C(R2, OnePoint R2) := (K.symm : C(S2, OnePoint R2)).comp dn
  have haa' : ∀ v, ‖v‖ = 1 → a v = a' v := fun v hv => by
    show (v : OnePoint R2) = K.symm (up v)
    rw [hup1 v hv, ← hK, K.symm_apply_apply]
  have hb'b : ∀ v, ‖v‖ = 1 → b' v = b v := fun v hv => by
    show K.symm (dn v) = b v
    rw [hdn1 v hv, ← hK, K.symm_apply_apply]
    exact h v hv
  have hab' : ∀ v, ‖v‖ = 1 → a' v = b' v := fun v hv => by
    show K.symm (up v) = K.symm (dn v)
    rw [hup1 v hv, hdn1 v hv]
  have : ContractibleSpace ↥({((0 : R2) : OnePoint R2)}ᶜ : Set (OnePoint R2)) :=
    exists_onePointHomology.2 _
  have : ContractibleSpace ↥({OnePoint.infty}ᶜ : Set (OnePoint R2)) := exists_onePointHomology.2 _
  have e : glueCaps a' b' hab' = (K.symm : C(S2, OnePoint R2)) := by
    ext1 p
    rcases le_total 0 ((p : EuclideanSpace ℝ (Fin 3)) 2) with hp | hp
    · rw [glueCaps_of_nonneg _ hp]
      exact congrArg K.symm (hup' p (by linarith))
    · rw [glueCaps_of_nonpos _ hp]
      exact congrArg K.symm (hdn' p (by linarith))
  have key : ∀ γ, push₂ (glueCaps a b h) γ =
      singularHomologyLinearEquivOfHomeomorph Zc 2 K.symm γ := fun γ => by
    have h1 := push₂_glueCaps_eq_zero haa' (D := {OnePoint.infty}ᶜ)
      (fun v => OnePoint.coe_ne_infty v)
      (fun v hv => by
        have hS : up v = S := by
          have := congrArg K (show K.symm (up v) = OnePoint.infty from hv)
          rwa [K.apply_symm_apply] at this
        have := hup v
        simp [hS, S] at this
        linarith) γ
    have h2 := push₂_glueCaps_eq_zero hb'b (D := {((0 : R2) : OnePoint R2)}ᶜ) (fun v hv => by
        have hN : dn v = toSphere 0 := by
          rw [← hK, ← K.apply_symm_apply (dn v)]
          exact congrArg K hv
        have := hdn v
        simp [hN, coe_toSphere] at this
        linarith) hb γ
    have h3 := push₂_glueCaps_add haa' hab' γ
    have h4 := push₂_glueCaps_add (fun v hv => (haa' v hv).trans (hab' v hv)) hb'b γ
    rw [h1, zero_add, e] at h3
    rw [h2, add_zero, ← h3] at h4
    exact h4.symm
  rw [show (push₂ (glueCaps a b h) : H₂ S2 → H₂ (OnePoint R2)) =
    singularHomologyLinearEquivOfHomeomorph Zc 2 K.symm from funext key]
  exact (singularHomologyLinearEquivOfHomeomorph Zc 2 K.symm).bijective

variable {Z M : ClosedFour} {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
  {h : Z.carrier → M.carrier}

/-- A fibre of a sphere tube. -/
def IsSphereTube.fibre (hF : IsSphereTube M F) (s : S2) : C(R2, M.carrier) :=
  ⟨fun v => F (s, v), hF.isOpenEmbedding.continuous.comp (Continuous.prodMk_right s)⟩

/-- **The dual class pairs to one** with a sphere made of a fibre disc and a disc off the core. -/
theorem IsSphereTube.exists_dualClass_pairing (hF : IsSphereTube M F)
    (hH : Subsingleton (integralH1 ↥(sphereCore F)ᶜ)) {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)}
    (hQ : IsHomologyIntersectionForm M.orientation Q) (s : S2) {b : C(R2, M.carrier)}
    (hb : ∀ v, b v ∉ sphereCore F) (hsb : ∀ v, ‖v‖ = 1 → hF.fibre s v = b v) {γ : H₂ S2}
    (hγ : ∀ x, ∃ n : ℤ, x = n • γ) :
    ∃ f, f ∈ LinearMap.range (push₂ hF.coreMap) ∧ Q f f = 0 ∧
      (∀ x, x ∈ classesOff (sphereCore F) ↔ Q f x = 0) ∧
      Q f (push₂ (glueCaps (hF.fibre s) b hsb) γ) = 1 := by
  obtain ⟨a, hcore, haa, hmem, hsurj⟩ := hF.exists_dualClass hQ
  obtain ⟨c, hc, hc'⟩ := hF.exists_collapseFibre
  obtain ⟨hker, -⟩ := hF.push₂_collapseFibre hc hc'
  let some' : C(R2, OnePoint R2) := ⟨OnePoint.some, OnePoint.continuous_coe⟩
  have hb' : ∀ v, c.comp b v ≠ ((0 : R2) : OnePoint R2) := fun v hv => by
    by_cases hr : b v ∈ range F
    · obtain ⟨q, hq⟩ := hr
      rw [ContinuousMap.comp_apply, ← hq, hc] at hv
      exact hb v (hq ▸ hF.mem_core_iff.2 (OnePoint.coe_injective hv))
    · rw [ContinuousMap.comp_apply, hc' _ hr] at hv
      exact OnePoint.infty_ne_coe _ hv
  have hsb' : ∀ v, ‖v‖ = 1 → some' v = c.comp b v := fun v hv =>
    (hc (s, v)).symm.trans (congrArg c (hsb v hv))
  set x₁ := push₂ (glueCaps (hF.fibre s) b hsb) γ with hx₁
  have hcx : push₂ c x₁ = push₂ (glueCaps some' (c.comp b) hsb') γ := by
    rw [hx₁, push₂_comp]
    refine LinearMap.congr_fun (congrArg push₂ (ContinuousMap.ext fun p => ?_)) γ
    show c (if _ then _ else _) = if _ then _ else _
    split_ifs
    exacts [hc (s, capProj p), rfl]
  obtain ⟨x₀, hx₀⟩ := hsurj hH 1
  obtain ⟨w, hw⟩ := (bijective_push₂_glueCaps hb' hsb').2 (push₂ c x₀)
  obtain ⟨n, rfl⟩ := hγ w
  have hu : n * Q a x₁ = 1 := by
    have : x₀ - n • x₁ ∈ classesOff (sphereCore F) := by
      rw [hker, map_sub, map_zsmul, hcx, ← hw, map_zsmul, sub_self]
    rw [hmem, map_sub, map_zsmul, hx₀, smul_eq_mul, sub_eq_zero] at this
    exact this.symm
  refine ⟨n • a, zsmul_mem hcore n, ?_, fun x => ?_, ?_⟩
  · rw [map_zsmul, map_zsmul, LinearMap.smul_apply, haa, smul_zero, smul_zero]
  · rw [hmem, map_zsmul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero]
    exact ⟨Or.inr, fun h => h.resolve_left fun h0 => by simp [h0] at hu⟩
  · rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, hu]

/-- **The action of a sweep is a transvection**: along the dual class of the sphere, by the class
of the sphere made of a null disc of the circle and of its image. -/
theorem IsExchange.exists_transvection (e : IsExchange Z M T F h)
    (hH : Subsingleton (integralH1 ↥(sphereCore F)ᶜ)) {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)}
    (hQ : IsHomologyIntersectionForm M.orientation Q)
    (Ψ : Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (hT : ∀ p, Ψ (T p) = T p)
    (hΨ : ContinuousMap.Homotopic (⟨Ψ, Ψ.continuous⟩ : C(Z.carrier, Z.carrier))
      (ContinuousMap.id Z.carrier))
    (φ : M.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ M.carrier) (hφ : M.orientation.Preserves M.orientation φ)
    (hφF : ∀ q, φ (F q) = F q) (hφh : ∀ z ∉ circleCore T, φ (h z) = h (Ψ z)) (s : S2)
    {D : C(R2, M.carrier)} {D₀ : R2 → Z.carrier} (hD₀ : ∀ v, D₀ v ∉ circleCore T)
    (hD : ∀ v, D v = h (D₀ v))
    (hDs : ∀ θ, D₀ (circleVector θ) = T ((s : EuclideanSpace ℝ (Fin 3)), θ)) {γ : H₂ S2}
    (hγ : ∀ x, ∃ n : ℤ, x = n • γ) :
    ∃ (f d : H₂ M.carrier) (k : ℤ) (hbd : ∀ v, ‖v‖ = 1 → D v =
        ((⟨φ, φ.continuous⟩ : C(M.carrier, M.carrier)).comp D) v),
      d = push₂ (glueCaps D ((⟨φ, φ.continuous⟩ : C(M.carrier, M.carrier)).comp D) hbd) γ ∧
      f ∈ LinearMap.range (push₂ e.sphereTube.coreMap) ∧ (∃ z, Q f z = 1) ∧ Q f f = 0 ∧
      (∀ x, x ∈ classesOff (sphereCore F) ↔ Q f x = 0) ∧ Q d f = 0 ∧ Q d d = 2 * k ∧
      ∀ y, push₂ (⟨φ, φ.continuous⟩ : C(M.carrier, M.carrier)) y =
        y + Q y f • d - Q y d • f - (k * Q y f) • f := by
  let Φ : C(M.carrier, M.carrier) := ⟨φ, φ.continuous⟩
  let A := e.sphereTube.fibre s
  have hcoreD : ∀ v, D v ∉ sphereCore F := fun v => hD v ▸ e.apply_notMem (hD₀ v)
  have hA : ∀ v, ‖v‖ = 1 → A v = D v := fun v hv => by
    obtain ⟨θ, rfl⟩ := exists_circleVector_eq hv
    rw [hD, hDs, e.map_tube _ (ne_zero_of_mem_unit_sphere s) θ,
      Manifold.CircleSurgery.retraction_coe, norm_eq_of_mem_sphere, one_smul]
    rfl
  have hbd : ∀ v, ‖v‖ = 1 → D v = Φ.comp D v := fun v hv => by
    rw [ContinuousMap.comp_apply, ← hA v hv]
    exact (hφF _).symm
  obtain ⟨f, hfc, hff, hfmem, hpair⟩ :=
    e.sphereTube.exists_dualClass_pairing hH hQ s hcoreD hA hγ
  set x₁ := push₂ (glueCaps A D hA) γ
  set d := push₂ (glueCaps D (Φ.comp D) hbd) γ
  have hdisp : push₂ Φ x₁ - x₁ = d := by
    rw [sub_eq_iff_eq_add, add_comm, push₂_glueCaps_add hA hbd γ, push₂_comp]
    refine LinearMap.congr_fun (congrArg push₂ (ContinuousMap.ext fun p => ?_)) γ
    show φ (if _ then _ else _) = if _ then _ else _
    split_ifs
    exacts [hφF _, rfl]
  have hcore : ∀ y, φ y ∈ sphereCore F → y ∈ sphereCore F := by
    rintro y ⟨q, hq, hqy⟩
    exact ⟨q, hq, φ.injective ((hφF q).trans hqy)⟩
  have hΨcore : ∀ z ∉ circleCore T, Ψ z ∉ circleCore T := by
    rintro z hz ⟨p, hp, hpz⟩
    exact hz ⟨p, hp, Ψ.injective ((hT p).trans hpz)⟩
  have hdf : Q d f = 0 := by
    rw [form_symm hQ, ← hfmem]
    have hmem : ∀ p, glueCaps D (Φ.comp D) hbd p ∈ (sphereCore F)ᶜ := fun p => by
      show (if _ then _ else _) ∈ _
      split_ifs
      exacts [hcoreD _, fun hc => hcoreD _ (hcore _ hc)]
    refine ⟨push₂ ⟨fun p => ⟨_, hmem p⟩, (ContinuousMap.continuous _).subtype_mk hmem⟩ γ, ?_⟩
    rw [push₂_comp]
    rfl
  -- the classes off the core move along the dual class
  obtain ⟨r, -, hr, v₀, hv₀, hkerr⟩ := e.exists_homology
  have hoff : ∀ y, Q y f = 0 → ∃ n : ℤ, push₂ Φ y = y + n • f := by
    intro y hy
    rw [form_symm hQ, ← hfmem] at hy
    obtain ⟨u, rfl⟩ := hy
    let φ' : C(↥(sphereCore F)ᶜ, ↥(sphereCore F)ᶜ) :=
      ⟨fun y => ⟨φ y, fun hc => y.2 (hcore _ hc)⟩, by fun_prop⟩
    have hcomm : r.comp φ' = (⟨Ψ, Ψ.continuous⟩ : C(Z.carrier, Z.carrier)).comp r := by
      ext ⟨y, hy⟩
      obtain ⟨z, hz, rfl⟩ := e.exists_apply_eq hy
      have hz' := hΨcore z hz
      show r ⟨φ (h z), _⟩ = Ψ (r ⟨h z, hy⟩)
      rw [hr z hy hz, ← hr (Ψ z) (e.apply_notMem hz') hz']
      exact congrArg r (Subtype.ext (hφh z hz))
    have hz : push₂ φ' u - u ∈ LinearMap.ker (push₂ r) := by
      rw [LinearMap.mem_ker, map_sub, push₂_comp, hcomm, ← push₂_comp, push₂_congr hΨ, push₂_id,
        sub_self]
    rw [hkerr] at hz
    obtain ⟨w, hw⟩ := hz
    obtain ⟨n, rfl⟩ := hγ w
    obtain ⟨g, hg⟩ := hfc
    obtain ⟨m, rfl⟩ := hγ g
    have hm : m * Q (push₂ e.sphereTube.coreMap γ) x₁ = 1 := by
      rw [← hg, map_zsmul, map_zsmul, LinearMap.smul_apply, smul_eq_mul] at hpair
      exact hpair
    refine ⟨n * m, ?_⟩
    have hpar : push₂ (inclOf (sphereCore F)ᶜ) (push₂ (e.sphereTube.parallel hv₀) (n • γ)) =
        push₂ e.sphereTube.coreMap (n • γ) := by
      rw [push₂_comp]
      refine LinearMap.congr_fun (push₂_congr ⟨⟨⟨fun q : unitInterval × S2 =>
        F (q.2, (1 - (q.1 : ℝ)) • v₀), e.sphereTube.isOpenEmbedding.continuous.comp (by fun_prop)⟩,
        fun q => ?_, fun q => ?_⟩⟩) _
      · simp only [Set.Icc.coe_zero, sub_zero, one_smul]
        rfl
      · simp [IsSphereTube.coreMap]
    have hmove : push₂ Φ (push₂ (inclOf (sphereCore F)ᶜ) u) =
        push₂ (inclOf (sphereCore F)ᶜ) (push₂ φ' u) := by
      rw [push₂_comp, push₂_comp]
      rfl
    rw [hmove, show push₂ φ' u = u + push₂ (e.sphereTube.parallel hv₀) (n • γ) by
      rw [hw]; abel, map_add, hpar, ← hg, map_zsmul, map_zsmul, smul_smul, mul_assoc]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hm with hm' | hm' <;> simp [hm']
  have hiso : ∀ y z, Q (push₂ Φ y) (push₂ Φ z) = Q y z := fun y z =>
    hQ.apply_map_diffeomorph hQ φ hφ y z
  let B : H₂ M.carrier →+ H₂ M.carrier →+ ℤ :=
    AddMonoidHom.mk' (fun y => (Q y).toAddMonoidHom) fun y z => by ext; simp
  obtain ⟨k, hsq, hform⟩ := eq_transvection_of_isometry B (form_symm hQ)
    (push₂ Φ).toAddMonoidHom hiso ((form_symm hQ _ _).trans hpair)
    (show Q (push₂ Φ x₁ - x₁) f = 0 by rw [hdisp]; exact hdf) hoff
  change Q (push₂ Φ x₁ - x₁) (push₂ Φ x₁ - x₁) = 2 * k at hsq
  rw [hdisp] at hsq
  refine ⟨f, d, k, hbd, rfl, hfc, ⟨x₁, hpair⟩, hff, hfmem, hdf, hsq, fun y => ?_⟩
  have h' := hform y
  rw [show (push₂ Φ).toAddMonoidHom x₁ - x₁ = d from hdisp] at h'
  exact h'

end HandleCalculus.Wall
