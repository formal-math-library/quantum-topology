/-
Two surgeries on spheres with the same classes off them.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.CharacteristicSphere
import Canon.Lemmas.HandleCalculus.Proofs.Wall.ExchangeSum
import Canon.Lemmas.HandleCalculus.Proofs.Wall.OrbitRealisation

/-!
# Spheres with the same classes off them

Two manifolds of even form which share a surgery on a circle are, after one stabilisation, the
surgeries on two spheres with the same classes off them: both spheres are characteristic and
isotropic, so a diffeomorphism carries the class of one to that of the other.

## Main results

* `HandleCalculus.Wall.exists_spherePair`: the pair of spheres.
-/

open Set Function Filter Topology Metric AlgebraicTopology SingularHomology Manifold
open Kirby (ProjectivePlane)
open BordismB (IsStabilisation)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {Z M N : ClosedFour}

/-- The cores of two sphere tubes do not fill the manifold. -/
theorem exists_notMem_cores {F F' : SphereModel → M.carrier} (hF : IsSphereTube M F)
    (hF' : IsSphereTube M F') : ∃ p, p ∉ sphereCore F ∧ p ∉ sphereCore F' := by
  by_contra! hall
  let s₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hv₀ : v₀ ≠ 0 := by simp [v₀]
  have hmem : F (s₀, v₀) ∈ sphereCore F' := hall _ fun h => hv₀ (hF.mem_core_iff.1 h)
  obtain ⟨q, hq, hqe⟩ := hmem
  have hopen : IsOpen (F' ⁻¹' (sphereCore F)ᶜ) :=
    hF.isClosed_core.isOpen_compl.preimage hF'.isLocalDiffeomorph.contMDiff.continuous
  have hmem' : q ∈ F' ⁻¹' (sphereCore F)ᶜ := fun h => hv₀ (hF.mem_core_iff.1 (hqe ▸ h))
  obtain ⟨u, w, -, hw, hqu, hqw, huw⟩ := isOpen_prod_iff.1 hopen q.1 q.2 hmem'
  obtain ⟨δ, hδ, hδw⟩ := Metric.isOpen_iff.1 hw q.2 hqw
  let v : EuclideanSpace ℝ (Fin 2) := (δ / 2) • v₀
  have hv : v ≠ 0 := smul_ne_zero (by positivity) hv₀
  have h0 : q.2 = 0 := hq
  have hvw : v ∈ w := hδw (by
    rw [h0, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    simp [v₀]
    linarith)
  exact hv (hF'.mem_core_iff.1 (hall _ (huw (mk_mem_prod hqu hvw))) :
    ((q.1, v) : SphereModel).2 = 0)

/-- **One sphere made ready**: its class is isotropic, primitive and characteristic, and in the
sum with `S² × S²` it is exchanged with the sum of the source. -/
theorem exists_stableSphere [SimplyConnectedSpace Z.carrier] [SimplyConnectedSpace M.carrier]
    (hZ : HasEvenForm Z) {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
    {h : Z.carrier → M.carrier} (e : IsExchange Z M T F h) {S : ClosedFour}
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯ S2 × S2)
    (hψ : S.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2)) ψ)
    {γ : H₂ S2} (hγ : ∀ x, ∃ n : ℤ, x = n • γ)
    (hsph : ∀ y, ∃ g : C(S2, M.carrier), push₂ g γ = y)
    {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)} (hQ : IsHomologyIntersectionForm M.orientation Q)
    {Q' : LinearMap.BilinForm ℤ (H₂ N.carrier)}
    (hQ' : IsHomologyIntersectionForm N.orientation Q') {q : H₂ M.carrier} (hq : Odd (Q q q))
    {o : _root_.Orientation ℝ R4 (Fin (Module.finrank ℝ R4))} {i₁ : R4 → M.carrier}
    {i₂ : R4 → S.carrier} {j₁ : M.carrier → N.carrier} {j₂ : S.carrier → N.carrier}
    (hd : BordismB.IsSumData o S M N i₁ i₂ j₁ j₂)
    (Φ : H₂ N.carrier ≃ₗ[ℤ] H₂ M.carrier × H₂ S.carrier)
    (hΦ : ∀ a, Φ (push₂ (isNeck_of_sumData hd).glueLeft a) = (push₂ (inclCompl (i₁ 0)) a, 0))
    (hi : i₁ 0 ∉ sphereCore F) :
    ∃ (f : H₂ M.carrier) (Z₁ : ClosedFour) (F₁ : SphereModel → N.carrier),
      Q f f = 0 ∧ (∃ z, Q f z = 1) ∧ (∀ y, Even (Q y y - Q f y)) ∧
      IsStabilisation 1 Z Z₁ ∧ SimplyConnectedSpace Z₁.carrier ∧ HasEvenForm Z₁ ∧
      (∃ T₁ h₁, IsExchange Z₁ N T₁ F₁ h₁) ∧
      ∀ x, x ∈ classesOff (sphereCore F₁) ↔ Q' (Φ.symm (f, 0)) x = 0 := by
  obtain ⟨Z₁, r, T₁, h₁, hZ₁, hr, hcentre, e₁⟩ := e.exists_sum hd hi
  have hsum : BordismB.IsSphereProductSum Z Z₁ := ⟨S, ψ, hψ, hZ₁⟩
  have := simplyConnectedSpace_sphereProductSum hsum
  have hH := e.subsingleton_homologyOne_compl
  obtain ⟨a, ⟨a', ha⟩, haa, hoff, hsurj⟩ := e.sphereTube.exists_dualClass hQ
  obtain ⟨z, hz⟩ := hsurj hH 1
  obtain ⟨c, rfl⟩ := hγ a'
  rw [map_zsmul] at ha
  subst ha
  set f := push₂ e.sphereTube.coreMap γ with hf
  rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul] at hz
  have hc : c = 1 ∨ c = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hz
  have hff : Q f f = 0 := by rcases hc with rfl | rfl <;> simpa using haa
  have hfz : Q f (c • z) = 1 := by rw [map_zsmul, smul_eq_mul, hz]
  have hoff' : ∀ x, x ∈ classesOff (sphereCore F) ↔ Q f x = 0 := fun x => by
    rw [hoff, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    rcases hc with rfl | rfl <;> simp
  have hperp : ∀ y, Q f y = 0 → Even (Q y y) := fun y hy =>
    e.even_of_mem_classesOff hZ hγ hsph hQ ((hoff' y).2 hy)
  have hdec : ∀ y, ∃ m, Q y y = Q f y * Q f y * Q (c • z) (c • z) + 2 * m := fun y => by
    obtain ⟨b, hb⟩ := hperp (y - Q f y • (c • z)) (by
      rw [map_sub, map_zsmul, hfz, smul_eq_mul, mul_one, sub_self])
    refine ⟨b + Q f y * Q y (c • z) - Q f y * Q f y * Q (c • z) (c • z), ?_⟩
    simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hb ⊢
    rw [form_symm hQ z y] at hb
    linarith
  have hzz : Odd (Q (c • z) (c • z)) := by
    refine (Int.even_or_odd _).resolve_left fun heven => (Int.not_even_iff_odd.2 hq) ?_
    obtain ⟨m, hm⟩ := hdec q
    rw [hm]
    exact (heven.mul_left _).add ⟨m, two_mul m⟩
  have hchar : ∀ y, Even (Q y y - Q f y) := fun y => by
    obtain ⟨m, hm⟩ := hdec y
    obtain ⟨l, hl⟩ := hzz
    obtain ⟨p, hp⟩ : Even (Q f y * (Q f y - 1)) := Int.even_mul_pred_self _
    exact ⟨Q f y * Q f y * l + m + p, by rw [hm, hl]; linarith⟩
  refine ⟨f, Z₁, _, hff, ⟨_, hfz⟩, hchar, ⟨Z, BordismB.Equiv.refl Z, hsum⟩, inferInstance,
    hZ.sphereProductSum hsum, ⟨T₁, h₁, e₁⟩, fun x => ?_⟩
  -- the class of the sphere in the sum
  let g : C(S2, ↥({i₁ 0}ᶜ : Set M.carrier)) :=
    ⟨fun s => ⟨F (s, 0), fun he => hcentre (s, 0) ((congrArg (fun v => F (s, v))
      (squash_zero r)).trans he)⟩,
      (e.sphereTube.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hcore : e₁.sphereTube.coreMap = (isNeck_of_sumData hd).glueLeft.comp g :=
    ContinuousMap.ext fun s => congrArg j₁ (congrArg (fun v => F (s, v)) (squash_zero r))
  have hf₁ : push₂ e₁.sphereTube.coreMap γ = Φ.symm (f, 0) := Φ.injective (by
    rw [Φ.apply_symm_apply, hcore, ← push₂_comp, hΦ]
    exact congrArg (fun v => (v, (0 : H₂ S.carrier))) (push₂_comp _ _ γ))
  obtain ⟨a₁, ⟨b₁, hb₁⟩, -, hoff₁, hsurj₁⟩ := e₁.sphereTube.exists_dualClass hQ'
  obtain ⟨z₁, hz₁⟩ := hsurj₁ e₁.subsingleton_homologyOne_compl 1
  obtain ⟨c₁, rfl⟩ := hγ b₁
  rw [map_zsmul, hf₁] at hb₁
  subst hb₁
  rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul] at hz₁
  rw [hoff₁, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hz₁ with rfl | rfl <;> simp

/-- **A pair of spheres with the same classes off them.**  Two simply connected manifolds of even
form which are surgered on circles to one manifold with a plane summand and spherical classes
are, after one stabilisation, a pair of spheres. -/
theorem exists_spherePair {Z' M₀ S₀ : ClosedFour} [SimplyConnectedSpace Z.carrier]
    [SimplyConnectedSpace Z'.carrier] [SimplyConnectedSpace M.carrier]
    [SimplyConnectedSpace M₀.carrier] (hZ : HasEvenForm Z) (hZ' : HasEvenForm Z')
    {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier} {h : Z.carrier → M.carrier}
    (e : IsExchange Z M T F h) {T' : CircleModel → Z'.carrier} {F' : SphereModel → M.carrier}
    {h' : Z'.carrier → M.carrier} (e' : IsExchange Z' M T' F' h')
    (hs₀ : BordismB.IsInteriorSum S₀ M₀ M) {o₀ : Manifold.Orientation (𝓡 4) ProjectivePlane}
    (ψ₀ : S₀.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ ProjectivePlane) (hψ₀ : S₀.orientation.Preserves o₀ ψ₀)
    (hS₀ : HasDiagForm S₀ 1 0 ∨ HasDiagForm S₀ 0 1) {γ : H₂ S2}
    (hγ : ∀ x, ∃ n : ℤ, x = n • γ) (hsph : ∀ y, ∃ g : C(S2, M.carrier), push₂ g γ = y) :
    ∃ (Z₁ Z₁' N : ClosedFour) (F₁ F₁' : SphereModel → N.carrier),
      IsStabilisation 1 Z Z₁ ∧ IsStabilisation 1 Z' Z₁' ∧ IsSpherePair Z₁ Z₁' N F₁ F₁' := by
  obtain ⟨x, hx⟩ := exists_isInteriorPoint M
  obtain ⟨N, hN⟩ := BordismB.exists_isSphereProductSum M hx
  have hNs := simplyConnectedSpace_sphereProductSum hN
  obtain ⟨S, ψ, hψ, hs⟩ := hN
  obtain ⟨Q, hQ, -⟩ := existsUnique_form M.orientation
  obtain ⟨Q', hQ', -⟩ := existsUnique_form N.orientation
  obtain ⟨q, ε, hε, hqq, -⟩ := exists_planeReflection hs₀ ψ₀ hψ₀ hS₀ hQ
  have hq : Odd (Q q q) := by rw [hqq]; rcases hε with rfl | rfl <;> decide
  obtain ⟨o, i₁, i₂, j₁, j₂, hd, Φ, hΦ, horbit⟩ :=
    exists_orbitDiffeomorph ψ hψ hs hs₀ ψ₀ hψ₀ hS₀ hγ hsph hQ hQ'
  -- the centre of the sum is moved off the spheres
  obtain ⟨p, hpF, hpF'⟩ := exists_notMem_cores e.sphereTube e'.sphereTube
  obtain ⟨τ, hτ, hτp, -⟩ := exists_movePoint p (i₁ 0)
  have hoffc : ∀ {G : SphereModel → M.carrier}, p ∉ sphereCore G → i₁ 0 ∉ sphereCore (τ ∘ G) := by
    rintro G hp ⟨q, hq, he⟩
    exact hp ⟨q, hq, τ.injective (he.trans hτp.symm)⟩
  have hid : ∀ W : ClosedFour, W.orientation.Preserves W.orientation
      (Diffeomorph.refl (𝓡∂ 4) W.carrier ∞) := fun W y => W.orientation.preservesAt_id y
  obtain ⟨f, Z₁, F₁, hff, hfz, hfc, hst, hsc, hev, ⟨T₁, h₁, e₁⟩, hcl⟩ :=
    exists_stableSphere hZ (e.map _ (hid Z) τ hτ) ψ hψ hγ hsph hQ hQ' hq hd Φ hΦ (hoffc hpF)
  obtain ⟨f', Z₁', F₁', hff', hfz', hfc', hst', hsc', hev', ⟨T₁', h₁', e₁'⟩, hcl'⟩ :=
    exists_stableSphere hZ' (e'.map _ (hid Z') τ hτ) ψ hψ hγ hsph hQ hQ' hq hd Φ hΦ (hoffc hpF')
  obtain ⟨φ, hφ, hφf⟩ := horbit f f' hff hff' hfz hfz' hfc hfc'
  have hiso := hQ'.apply_map_diffeomorph hQ' φ hφ
  refine ⟨Z₁, Z₁', N, φ ∘ F₁, F₁', hst, hst', hNs, ⟨hsc, hev⟩, ⟨hsc', hev'⟩,
    ⟨_, _, e₁.map _ (hid Z₁) φ hφ⟩, ⟨T₁', h₁', e₁'⟩, ?_⟩
  have hcore : sphereCore (φ ∘ F₁) = φ.toHomeomorph '' sphereCore F₁ := by
    rw [sphereCore, sphereCore, image_comp]
    rfl
  rw [hcore, classesOff_image]
  ext y
  rw [Submodule.mem_map, hcl', ← hφf]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hiso _ x).trans ((hcl x).1 hx)
  · intro hy
    have hinv : push₂ (⟨φ, φ.continuous⟩ : C(N.carrier, N.carrier))
        (push₂ (⟨φ.symm, φ.symm.continuous⟩ : C(N.carrier, N.carrier)) y) = y := by
      rw [push₂_comp]
      exact (LinearMap.congr_fun (congrArg push₂ (ContinuousMap.ext fun p =>
        φ.apply_symm_apply p)) y).trans (push₂_id y)
    refine ⟨push₂ (⟨φ.symm, φ.symm.continuous⟩ : C(N.carrier, N.carrier)) y, (hcl _).2 ?_, hinv⟩
    refine (hiso _ _).symm.trans ?_
    exact (congrArg (Q' _) hinv).trans hy

end HandleCalculus.Wall
