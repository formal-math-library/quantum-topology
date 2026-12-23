/-
The surgery on a small circle inside a sum with the product of two spheres.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyForms
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyHyperbolic
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SumMoves
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SweepClass
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Models

/-!
# The exchange at a small circle

In a sum with `S² × S²` a sphere factor of the summand is exchanged with a small circle of the
other one.  A parallel of the circle bounds a disc off it, and the class of the sphere and its
image under the interchange of the factors are a hyperbolic pair spanning the summand's part of
the second homology.

## Main results

* `HandleCalculus.Wall.exists_planeExchange`: the exchange, the disc and the pair.
-/

open Set Function Filter Topology Metric AlgebraicTopology SingularHomology Manifold BordismB
open Manifold.CircleSurgery (circleVector norm_circleVector sphereChart toSphere coe_toSphere
  flipSphere coe_flipSphere negCoord_apply poleMap poleMap_zero retraction_coe)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The orientation of the product of two spheres. -/
private abbrev oS : Manifold.Orientation ((𝓡 2).prod (𝓡 2)) (S2 × S2) :=
  (Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2)

/-- The point over which the tube of the removed sphere has its core. -/
private def coreLevel : S2 := flipSphere 2 (toSphere 0)

/-- The height of that point. -/
private theorem coreLevel_height : (coreLevel : EuclideanSpace ℝ (Fin 3)) 2 = -1 := by
  simp [coreLevel, coe_flipSphere, negCoord_apply, coe_toSphere]

/-- Two classes of square zero and unit pairing with some class, on the two axes of a hyperbolic
plane, pair to a unit and span it. -/
private theorem hyperbolicPair {V : Type*} [AddCommGroup V] {P : V →+ V →+ ℤ}
    {a b : V} (hab : P a b = 1) (hba : P b a = 1) (ha : P a a = 0) (hb : P b b = 0)
    (hspan : ∀ x, ∃ m n : ℤ, x = m • a + n • b) {u w x y : V} (hu : P u u = 0) (hw : P w w = 0)
    (hux : P u x = 1) (hwy : P w y = 1) (hne : ∀ c : ℤ, w ≠ c • u) :
    (P u w = 1 ∨ P u w = -1) ∧ ∀ z, ∃ m n : ℤ, z = m • u + n • w := by
  have hexp : ∀ m n p q : ℤ, P (m • a + n • b) (p • a + q • b) = m * q + n * p := fun m n p q => by
    simp [ha, hb, hab, hba, map_zsmul]
  have haxis : ∀ {v z : V}, P v v = 0 → P v z = 1 →
      ∃ m : ℤ, (m = 1 ∨ m = -1) ∧ (v = m • a ∨ v = m • b) := by
    intro v z hv hvz
    obtain ⟨m, n, rfl⟩ := hspan v
    obtain ⟨p, q, rfl⟩ := hspan z
    rw [hexp] at hv hvz
    rcases mul_eq_zero.1 (show m * n = 0 by linarith) with rfl | rfl
    · exact ⟨n, Int.eq_one_or_neg_one_of_mul_eq_one (v := p) (by simpa using hvz),
        Or.inr (by simp)⟩
    · exact ⟨m, Int.eq_one_or_neg_one_of_mul_eq_one (v := q) (by simpa using hvz),
        Or.inl (by simp)⟩
  obtain ⟨m, hm, hu'⟩ := haxis hu hux
  obtain ⟨n, hn, hw'⟩ := haxis hw hwy
  have hmm : m * m = 1 := by rcases hm with rfl | rfl <;> rfl
  have hnn : n * n = 1 := by rcases hn with rfl | rfl <;> rfl
  rcases hu' with rfl | rfl <;> rcases hw' with rfl | rfl
  · exact absurd (by rw [smul_smul, mul_assoc, hmm, mul_one]) (hne (n * m))
  · refine ⟨?_, fun z => ?_⟩
    · rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;> simp [hab]
    · obtain ⟨p, q, rfl⟩ := hspan z
      exact ⟨p * m, q * n, by simp only [smul_smul, mul_assoc, hmm, hnn, mul_one]⟩
  · refine ⟨?_, fun z => ?_⟩
    · rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;> simp [hba]
    · obtain ⟨p, q, rfl⟩ := hspan z
      exact ⟨q * m, p * n, by simp only [smul_smul, mul_assoc, hmm, hnn, mul_one, add_comm]⟩
  · exact absurd (by rw [smul_smul, mul_assoc, hmm, mul_one]) (hne (n * m))

variable {M N S : ClosedFour}

/-- **The exchange at a small circle** of a sum with `S² × S²`. -/
theorem exists_planeExchange [SimplyConnectedSpace M.carrier]
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯ S2 × S2) (hψ : S.orientation.Preserves oS ψ)
    (hs : IsInteriorSum S M N) {γ : H₂ S2} (hγ : ∀ x, ∃ n : ℤ, x = n • γ)
    {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)} (hQ : IsHomologyIntersectionForm M.orientation Q)
    {P : LinearMap.BilinForm ℤ (H₂ S.carrier)} (hP : IsHomologyIntersectionForm S.orientation P)
    {Q' : LinearMap.BilinForm ℤ (H₂ N.carrier)}
    (hQ' : IsHomologyIntersectionForm N.orientation Q') :
    ∃ (o : _root_.Orientation ℝ R4 (Fin (Module.finrank ℝ R4))) (i₁ : R4 → M.carrier)
      (i₂ : R4 → S.carrier) (j₁ : M.carrier → N.carrier) (j₂ : S.carrier → N.carrier)
      (hd : IsSumData o S M N i₁ i₂ j₁ j₂)
      (Φ : H₂ N.carrier ≃ₗ[ℤ] H₂ M.carrier × H₂ S.carrier)
      (T : CircleModel → M.carrier) (F : SphereModel → N.carrier) (h : M.carrier → N.carrier)
      (e : IsExchange M N T F h) (D : C(R2, M.carrier)) (u : H₂ S.carrier)
      (σ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ S.carrier),
      (∀ z z', Q' z z' = Q (Φ z).1 (Φ z').1 + P (Φ z).2 (Φ z').2) ∧
      (∀ a, Φ (push₂ (isNeck_of_sumData hd).glueLeft a) = (push₂ (inclCompl (i₁ 0)) a, 0)) ∧
      (∀ b, Φ (push₂ (isNeck_of_sumData hd).symm.glueLeft b) =
        (0, push₂ (inclCompl (i₂ 0)) b)) ∧
      (∀ v, D v ∉ circleCore T) ∧ (∀ θ, D (circleVector θ) = T (twistPole, θ)) ∧
      Φ (push₂ e.sphereTube.coreMap γ) = (0, u) ∧
      S.orientation.Preserves S.orientation σ ∧ P u u = 0 ∧
      (P u (push₂ (⟨σ, σ.continuous⟩ : C(S.carrier, S.carrier)) u) = 1 ∨
        P u (push₂ (⟨σ, σ.continuous⟩ : C(S.carrier, S.carrier)) u) = -1) ∧
      (∀ z, ∃ m n : ℤ,
        z = m • u + n • push₂ (⟨σ, σ.continuous⟩ : C(S.carrier, S.carrier)) u) := by
  have := BordismB.connectedSpace_sphereTwo
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace (S2 × S2) := SimplyConnectedSpace.prod
  have : SimplyConnectedSpace S.carrier := ψ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨FT, FP, h, hT, hF, hloc, hinj, him, htube, -, -, o, i₁, i₂, j₁, j₂, e, hd, hpole,
    hFP⟩ := hs.exists_surgeryMap_placed ψ
  have ex : IsExchange M N FT FP h :=
    ⟨⟨hT.1, hT.2.1, hT.2.2⟩, ⟨hF.1, hF.2.1, hF.2.2⟩, fun z hz => (hloc z hz).1,
      fun z hz => (hloc z hz).2, hinj, him, htube⟩
  have hn := isNeck_of_sumData hd
  obtain ⟨Φ, hΦ, hΦ₁, hΦ₂⟩ :=
    exists_sumData_formEquiv hd hQ hP hQ' (form_injective hQ) (form_injective hP)
  have hc2 : ((e (i₂ 0)).2 : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
    rw [hpole]
    have h0 := CircleSurgery.toSphere_toPlane (v := (poleMap 0).2)
      (CircleSurgery.modelMap_mem (z := 0) (CircleSurgery.axisCoord_ne_zero (by simp))).1
    rw [poleMap_zero.2] at h0
    rw [← h0, coe_toSphere]
    simp
  -- the core avoids the centre of the sum
  let g : C(S2, S.carrier) := ⟨fun s => e.symm (s, coreLevel), by fun_prop⟩
  have hg : ∀ s, g s ∈ ({i₂ 0}ᶜ : Set S.carrier) := fun s hs' => by
    have h1 := congrArg (fun y => ((e y).2 : EuclideanSpace ℝ (Fin 3)) 2) (mem_singleton_iff.1 hs')
    simp [g, hc2, coreLevel_height] at h1
    norm_num at h1
  let g' : C(S2, ↥({i₂ 0}ᶜ : Set S.carrier)) := ⟨fun s => ⟨g s, hg s⟩, by fun_prop⟩
  have hcore : ex.sphereTube.coreMap = hn.symm.glueLeft.comp g' := ContinuousMap.ext fun s =>
    hFP (s, 0)
  let u : H₂ S.carrier := push₂ g γ
  have hu : Φ (push₂ ex.sphereTube.coreMap γ) = (0, u) := by
    rw [hcore, ← push₂_comp, hΦ₂]
    exact congrArg (Prod.mk 0) (push₂_comp _ _ γ)
  have hH := ex.subsingleton_homologyOne_compl
  obtain ⟨a, ⟨a', ha'⟩, haa, -, hsurj⟩ := ex.sphereTube.exists_dualClass hQ'
  obtain ⟨z, hz⟩ := hsurj hH 1
  obtain ⟨c, rfl⟩ := hγ a'
  rw [map_zsmul] at ha'
  subst ha'
  rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul] at hz
  have hcz : c = 1 ∨ c = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hz
  have huu : P u u = 0 := by
    have h1 : Q' (push₂ ex.sphereTube.coreMap γ) (push₂ ex.sphereTube.coreMap γ) = 0 := by
      rcases hcz with rfl | rfl <;> simpa using haa
    rw [hΦ, hu] at h1
    simpa using h1
  have hux : P u (c • (Φ z).2) = 1 := by
    rw [hΦ, hu] at hz
    rw [map_zsmul, smul_eq_mul]
    simpa using hz
  -- the interchange of the factors
  obtain ⟨oE, hoE, he⟩ : ∃ oE : Manifold.Orientation ((𝓡 2).prod (𝓡 2)) (S2 × S2),
      (oE = oS ∨ oE = -oS) ∧ S.orientation.Preserves oE e := by
    have : ConnectedSpace S.carrier := connectedSpace_of_sphereProduct ψ
    rcases Manifold.Orientation.preservesAt_or_neg S.orientation oS
      ((e.isLocalDiffeomorph (i₂ 0)).mfderivToContinuousLinearEquiv (by simp)).bijective
      with h' | h'
    · exact ⟨oS, Or.inl rfl,
        Manifold.Orientation.preserves_of_connected e.isLocalDiffeomorph h'⟩
    · exact ⟨-oS, Or.inr rfl,
        Manifold.Orientation.preserves_of_connected e.isLocalDiffeomorph h'⟩
  have hsw : oE.Preserves oE (Diffeomorph.prodComm (𝓡 2) (𝓡 2) S2 S2 ∞) := by
    have h0 : oS.Preserves oS (Diffeomorph.prodComm (𝓡 2) (𝓡 2) S2 S2 ∞) :=
      Manifold.Orientation.preserves_prod_swap_of_even _ _ (by simp; decide)
    rcases hoE with rfl | rfl
    exacts [h0, Manifold.Orientation.preserves_neg_neg_iff.2 h0]
  let σ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ S.carrier :=
    (e.trans (Diffeomorph.prodComm (𝓡 2) (𝓡 2) S2 S2 ∞)).trans e.symm
  have hσ : S.orientation.Preserves S.orientation σ := fun x =>
    ((he.diffeomorph_trans hsw).diffeomorph_trans he.diffeomorph_symm) x
  let w := push₂ (⟨σ, σ.continuous⟩ : C(S.carrier, S.carrier)) u
  have hiso := hP.apply_map_diffeomorph hP σ hσ
  have hww : P w w = 0 := (hiso u u).trans huu
  have hwy : P w (push₂ (⟨σ, σ.continuous⟩ : C(S.carrier, S.carrier)) (c • (Φ z).2)) = 1 :=
    (hiso _ _).trans hux
  let pr : C(S.carrier, S2) := ⟨fun y => (e y).2, continuous_snd.comp e.continuous⟩
  have hpu : push₂ pr u = 0 := by
    show push₂ pr (push₂ g γ) = 0
    rw [push₂_comp]
    have : ContractibleSpace ↥({coreLevel} : Set S2) :=
      (Homeomorph.homeomorphOfUnique PUnit.{1} ↥({coreLevel} : Set S2)).symm.contractibleSpace
    exact LinearMap.congr_fun (push₂_eq_zero (D := {coreLevel}) fun s => by simp [pr, g]) γ
  have hpw : push₂ pr w = γ := by
    show push₂ pr (push₂ _ (push₂ g γ)) = γ
    rw [push₂_comp, push₂_comp]
    refine (LinearMap.congr_fun (congrArg push₂ ?_) γ).trans (push₂_id γ)
    exact ContinuousMap.ext fun s => by simp [pr, g, σ]
  have hne : ∀ m : ℤ, w ≠ m • u := fun m hm => by
    have hγ0 : γ = 0 := by
      rw [← hpw, hm, map_zsmul, hpu]
      exact zsmul_zero m
    have : push₂ ex.sphereTube.coreMap γ = 0 := by rw [hγ0, map_zero]
    rw [this] at hz
    simp at hz
  obtain ⟨P', a₁, b₁, hP', ha, hb, hab, hspan⟩ := exists_hyperbolicBasis ψ hψ
  obtain rfl : P' = P := (existsUnique_form S.orientation).unique hP' hP
  let B : H₂ S.carrier →+ H₂ S.carrier →+ ℤ :=
    AddMonoidHom.mk' (fun y => (P' y).toAddMonoidHom) fun y z => by ext; simp
  obtain ⟨hpair, hgen⟩ := hyperbolicPair (P := B) hab ((form_symm hP _ _).trans hab) ha hb hspan
    huu hww hux hwy hne
  -- the disc
  obtain ⟨ρ, hρ⟩ := ex.exists_complementHomeomorph
  let s₀ : S2 := ⟨twistPole, by simp [twistPole]⟩
  let k : R2 → R2 := fun v => (max 1 ‖v‖)⁻¹ • v
  have hk : Continuous k :=
    ((continuous_const.max continuous_norm).inv₀ fun v =>
      (lt_max_of_lt_left one_pos).ne').smul continuous_id
  have hk1 : ∀ v, ‖k v‖ ≤ 1 := fun v => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (le_max_of_le_left zero_le_one),
      inv_mul_le_iff₀ (lt_max_of_lt_left one_pos), mul_one]
    exact le_max_right _ _
  have hup : ∀ v, 0 ≤ (toSphere (k v) : EuclideanSpace ℝ (Fin 3)) 2 := fun v => by
    simp only [coe_toSphere]
    have := hk1 v
    simp
    refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
    nlinarith [norm_nonneg (k v)]
  have htoS : Continuous fun v => (toSphere (k v) : S2) := by
    refine continuous_induced_rng.2 ?_
    show Continuous fun v => (toSphere (k v) : EuclideanSpace ℝ (Fin 3))
    simp only [coe_toSphere]
    refine ((continuous_const.add (hk.norm.pow 2)).inv₀ fun v =>
      (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖k v‖)).ne').smul ?_
    fun_prop
  let d : C(R2, S.carrier) := ⟨fun v => e.symm (s₀, toSphere (k v)),
    e.symm.continuous.comp (continuous_const.prodMk htoS)⟩
  have hd0 : ∀ v, d v ∈ ({i₂ 0}ᶜ : Set S.carrier) := fun v hv => by
    have h1 := congrArg (fun y => ((e y).1 : EuclideanSpace ℝ (Fin 3)) 0) (mem_singleton_iff.1 hv)
    simp [d, hpole, poleMap_zero.1, s₀, twistPole] at h1
  have hdc : ∀ v, j₂ (d v) ∈ (sphereCore FP)ᶜ := by
    rintro v ⟨⟨s, q⟩, rfl : q = 0, hq⟩
    rw [hFP] at hq
    have h1 := congrArg (fun y => ((e y).2 : EuclideanSpace ℝ (Fin 3)) 2)
      (hd.injOn₂ (hg s) (hd0 v) hq)
    simp only [g, d, ContinuousMap.coe_mk, e.apply_symm_apply] at h1
    have h2 := hup v
    rw [← h1] at h2
    exact absurd (h2.trans_eq coreLevel_height) (by norm_num)
  let d' : C(R2, ↥(sphereCore FP)ᶜ) :=
    ⟨fun v => ⟨j₂ (d v), hdc v⟩, (hn.symm.glueLeft.continuous.comp
      (d.continuous.subtype_mk hd0)).subtype_mk _⟩
  let D : C(R2, M.carrier) := (inclOf (circleCore FT)ᶜ).comp
    ((ρ.symm : C(↥(sphereCore FP)ᶜ, ↥(circleCore FT)ᶜ)).comp d')
  refine ⟨o, i₁, i₂, j₁, j₂, hd, Φ, FT, FP, h, ex, D, u, σ, hΦ, hΦ₁, hΦ₂,
    fun v => (ρ.symm (d' v)).2, fun θ => ?_, hu, hσ, huu, hpair, hgen⟩
  have hnc : FT (twistPole, θ) ∉ circleCore FT := fun hc =>
    ne_zero_of_mem_unit_sphere s₀ (ex.circleTube.mem_core_iff.1 hc)
  refine congrArg Subtype.val (show ρ.symm (d' (circleVector θ)) = ⟨_, hnc⟩ from
    ρ.symm_apply_eq.2 (Subtype.ext ?_))
  rw [hρ]
  show j₂ (d (circleVector θ)) = h (FT (twistPole, θ))
  rw [show (twistPole, θ) = (((s₀ : S2) : EuclideanSpace ℝ (Fin 3)), θ) from rfl,
    ex.map_tube _ (ne_zero_of_mem_unit_sphere s₀) θ, retraction_coe, norm_eq_of_mem_sphere,
    one_smul, hFP]
  refine congrArg j₂ (congrArg (fun y => e.symm (s₀, y)) (Subtype.ext ?_))
  have hk' : k (circleVector θ) = circleVector θ := by simp [k, norm_circleVector]
  ext i
  rw [hk', coe_flipSphere, negCoord_apply, coe_toSphere]
  fin_cases i <;> simp [norm_circleVector]

end HandleCalculus.Wall
