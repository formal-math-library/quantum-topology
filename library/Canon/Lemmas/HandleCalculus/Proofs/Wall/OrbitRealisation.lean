/-
Characteristic isotropic classes correspond under diffeomorphisms after one stabilisation.
-/
import Canon.Lemmas.HandleCalculus.Forms.IsotropicOrbit
import Canon.Lemmas.HandleCalculus.Proofs.Wall.PlaneFlip
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SmallExchange
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SweepTransvection

/-!
# The realised orbit

Let the simply connected manifold `M` have a plane summand and spherical classes.  In `N`, its
sum with `S² × S²`, the transvections along both classes of the new summand and the reflection
in the class of the plane are induced by diffeomorphisms, so any two primitive characteristic
isotropic classes of `M` correspond under a diffeomorphism of `N`.

## Main results

* `HandleCalculus.Wall.exists_orbitDiffeomorph`: the correspondence.
-/

open Set Function Manifold AlgebraicTopology SingularHomology
open Kirby (ProjectivePlane)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The two-sphere. -/
private abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {V : Type*} [AddCommGroup V]

/-- A biadditive map as a bilinear form over the integers. -/
def intBilin (Q : V →+ V →+ ℤ) : LinearMap.BilinForm ℤ V :=
  (AddMonoidHom.mk' (fun x => (Q x).toIntLinearMap) fun x y => by ext z; simp).toIntLinearMap

/-- A symmetric biadditive map gives a symmetric bilinear form. -/
theorem intBilin_isSymm {Q : V →+ V →+ ℤ} (h : ∀ x y, Q x y = Q y x) : (intBilin Q).IsSymm :=
  ⟨h⟩

/-- Half of a vector which pairs evenly with everything under a unimodular form. -/
theorem exists_half {Q : V →+ V →+ ℤ} (hQ : Bijective fun x => Q x) {d : V}
    (hd : ∀ y, Even (Q d y)) : ∃ e, d = (2 : ℤ) • e := by
  let g : V →+ ℤ := AddMonoidHom.mk' (fun y => Q d y / 2) fun a b => by
    rw [map_add]
    exact Int.add_ediv_of_dvd_left (even_iff_two_dvd.1 (hd a))
  obtain ⟨e, he⟩ := hQ.2 g
  refine ⟨e, hQ.1 (AddMonoidHom.ext fun y => ?_)⟩
  show Q d y = Q ((2 : ℤ) • e) y
  rw [map_zsmul, AddMonoidHom.zsmul_apply, show Q e y = g y from DFunLike.congr_fun he y,
    smul_eq_mul]
  exact (Int.mul_ediv_cancel' (even_iff_two_dvd.1 (hd y))).symm

variable {M₀ M N S S₀ : ClosedFour}

/-- **The realised orbit.** -/
theorem exists_orbitDiffeomorph [SimplyConnectedSpace M₀.carrier] [SimplyConnectedSpace M.carrier]
    [SimplyConnectedSpace N.carrier]
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯ S2 × S2)
    (hψ : S.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2)) ψ)
    (hs : BordismB.IsInteriorSum S M N) (hs₀ : BordismB.IsInteriorSum S₀ M₀ M)
    {o₀ : Manifold.Orientation (𝓡 4) ProjectivePlane}
    (ψ₀ : S₀.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡 4⟯ ProjectivePlane) (hψ₀ : S₀.orientation.Preserves o₀ ψ₀)
    (hS₀ : HasDiagForm S₀ 1 0 ∨ HasDiagForm S₀ 0 1) {γ : H₂ S2}
    (hγ : ∀ x, ∃ n : ℤ, x = n • γ) (hsph : ∀ y, ∃ g : C(S2, M.carrier), push₂ g γ = y)
    {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)} (hQ : IsHomologyIntersectionForm M.orientation Q)
    {Q' : LinearMap.BilinForm ℤ (H₂ N.carrier)}
    (hQ' : IsHomologyIntersectionForm N.orientation Q') :
    ∃ (o : _root_.Orientation ℝ R4 (Fin (Module.finrank ℝ R4))) (i₁ : R4 → M.carrier)
      (i₂ : R4 → S.carrier) (j₁ : M.carrier → N.carrier) (j₂ : S.carrier → N.carrier)
      (hd : BordismB.IsSumData o S M N i₁ i₂ j₁ j₂)
      (Φ : H₂ N.carrier ≃ₗ[ℤ] H₂ M.carrier × H₂ S.carrier),
      (∀ a, Φ (push₂ (isNeck_of_sumData hd).glueLeft a) = (push₂ (inclCompl (i₁ 0)) a, 0)) ∧
      ∀ f f', Q f f = 0 → Q f' f' = 0 → (∃ z, Q f z = 1) → (∃ z, Q f' z = 1) →
        (∀ y, Even (Q y y - Q f y)) → (∀ y, Even (Q y y - Q f' y)) →
        ∃ φ : N.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ N.carrier, N.orientation.Preserves N.orientation φ ∧
          push₂ (⟨φ, φ.continuous⟩ : C(N.carrier, N.carrier)) (Φ.symm (f, 0)) = Φ.symm (f', 0) := by
  have := BordismB.connectedSpace_sphereTwo
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace (S2 × S2) := SimplyConnectedSpace.prod
  have : SimplyConnectedSpace S.carrier := ψ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨P, hP, -⟩ := existsUnique_form S.orientation
  obtain ⟨o, i₁, i₂, j₁, j₂, hd, Φ, T, F, h, e, D, u, sw, hΦ, hΦ₁, hΦ₂, hD, hDb, hcore, hsw,
    huu, hpair, hgen⟩ := exists_planeExchange ψ hψ hs hγ hQ hP hQ'
  refine ⟨o, i₁, i₂, j₁, j₂, hd, Φ, hΦ₁, fun f f' hf hf' ⟨z, hz⟩ ⟨z', hz'⟩ hc hc' => ?_⟩
  obtain ⟨q, ε, hε, hqq, ρ, hρ, hρq⟩ := exists_planeReflection hs₀ ψ₀ hψ₀ hS₀ hQ
  have hεodd : Odd ε := by rcases hε with rfl | rfl <;> decide
  -- the form, the pair and the classes of the sum
  let B' := intBilin (V := H₂ N.carrier)
    (AddMonoidHom.mk' (fun y => (Q' y).toAddMonoidHom) fun a b => by ext; simp)
  have hB : ∀ a b, B' a b = Q (Φ a).1 (Φ b).1 + P (Φ a).2 (Φ b).2 := fun a b => hΦ a b
  let w₀ := push₂ (⟨sw, sw.continuous⟩ : C(S.carrier, S.carrier)) u
  obtain ⟨s, hs', hsw'⟩ : ∃ s : ℤ, s * s = 1 ∧ P u (s • w₀) = 1 := by
    rcases hpair with h1 | h1
    · exact ⟨1, rfl, by rw [map_zsmul, h1]; rfl⟩
    · exact ⟨-1, rfl, by rw [map_zsmul, h1]; rfl⟩
  have hww : P w₀ w₀ = 0 := (hP.apply_map_diffeomorph hP sw hsw u u).trans huu
  set u₀ := Φ.symm (0, u) with hu₀
  set w := Φ.symm (0, s • w₀) with hw
  have hΦu : Φ u₀ = (0, u) := Φ.apply_symm_apply _
  have hΦw : Φ w = (0, s • w₀) := Φ.apply_symm_apply _
  have hBu : B' u₀ u₀ = 0 := by simp [hB, hΦu, huu]
  have hBw : B' w w = 0 := by
    rw [hB, hΦw]
    simp [hww]
  have hBuw : B' u₀ w = 1 := by
    rw [hB, hΦu, hΦw]
    simpa using hsw'
  have hsymm := intBilin_isSymm (V := H₂ N.carrier)
    (Q := AddMonoidHom.mk' (fun y => (Q' y).toAddMonoidHom) fun a b => by ext; simp)
    fun a b => form_symm hQ' a b
  have hperp : ∀ x, B' x u₀ = 0 → B' x w = 0 → (Φ x).2 = 0 := by
    intro x hxu hxw
    rw [hB, hΦu] at hxu
    rw [hB, hΦw] at hxw
    simp only [map_zero, zero_add] at hxu hxw
    have hxw' : P (Φ x).2 w₀ = 0 := by
      rw [map_zsmul, smul_eq_mul] at hxw
      rcases mul_eq_zero.1 hxw with h0 | h0
      · rw [h0] at hs'
        simp at hs'
      · exact h0
    refine form_injective hP (LinearMap.ext fun y => ?_)
    obtain ⟨m, n, rfl⟩ := hgen y
    rw [map_zero, LinearMap.zero_apply, map_add, map_zsmul, map_zsmul, hxu, hxw']
    simp
  -- the maps induced by diffeomorphisms
  let G' : (H₂ N.carrier →+ H₂ N.carrier) → Prop := fun g =>
    ∃ φ : N.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ N.carrier, N.orientation.Preserves N.orientation φ ∧
      ∀ y, push₂ (⟨φ, φ.continuous⟩ : C(N.carrier, N.carrier)) y = g y
  have hcore' : push₂ e.sphereTube.coreMap γ = u₀ := Φ.injective (by rw [hcore, hΦu])
  have hH := e.subsingleton_homologyOne_compl
  obtain ⟨a, ⟨a', ha⟩, -, hoff, hsurj⟩ := e.sphereTube.exists_dualClass hQ'
  obtain ⟨c, rfl⟩ := hγ a'
  rw [map_zsmul, hcore'] at ha
  subst ha
  obtain ⟨za, hza⟩ := hsurj hH 1
  rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul] at hza
  have hoff' : ∀ x, x ∈ classesOff (sphereCore F) ↔ Q' u₀ x = 0 := fun x => by
    rw [hoff, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hza with rfl | rfl <;> simp
  set q₀ := Φ.symm (q, 0) with hq₀
  have hΦq : Φ q₀ = (q, 0) := Φ.apply_symm_apply _
  have hqq₀ : B' q₀ q₀ = ε := by simp [hB, hΦq, hqq]
  have hqu : B' q₀ u₀ = 0 := by simp [hB, hΦq, hΦu]
  have hGu : ∀ x k, B' x u₀ = 0 → B' x w = 0 → B' x x = 2 * k →
      G' (eichlerMap B' u₀ x k).toAddMonoidHom := by
    intro x k hxu _ hxx
    obtain ⟨φ, hφ, hφy⟩ := e.exists_eichler hH hD hDb hγ hsph hQ' (f := u₀) (z := w) (q := q₀)
      ⟨γ, hcore'⟩ hBuw hoff' ((form_symm hQ' _ _).trans hqu)
      (show Odd (B' q₀ q₀) by rw [hqq₀]; exact hεodd) ((form_symm hQ' _ _).trans hxu) hxx
    refine ⟨φ, hφ, fun y => (hφy y).trans ?_⟩
    show _ = eichlerMap B' u₀ x k y
    rw [eichlerMap_apply]
    show y + (Q' y u₀ • x - Q' y x • u₀) - (k * Q' y u₀) • u₀ =
      y + Q' y u₀ • x - Q' y x • u₀ - (k * Q' y u₀) • u₀
    abel
  have hG : ∀ a b, G' a → G' b → G' (a.comp b) := by
    rintro a b ⟨φ, hφ, hφa⟩ ⟨χ, hχ, hχb⟩
    refine ⟨χ.trans φ, fun x => (hχ.diffeomorph_trans hφ) x, fun y => ?_⟩
    rw [show (⟨χ.trans φ, (χ.trans φ).continuous⟩ : C(N.carrier, N.carrier)) =
      (⟨φ, φ.continuous⟩ : C(N.carrier, N.carrier)).comp ⟨χ, χ.continuous⟩ from rfl,
      ← push₂_comp, hχb, hφa]
    rfl
  obtain ⟨sN, hsN, hsNz⟩ := exists_rightDiffeo hd Φ hΦ₁ hΦ₂ sw hsw
  let sM : C(N.carrier, N.carrier) := ⟨sN, sN.continuous⟩
  have hsu : push₂ sM u₀ = s • w := Φ.injective (by
    rw [hsNz, hΦu, map_zsmul, hΦw]
    refine Prod.ext (zsmul_zero s).symm ?_
    show w₀ = s • s • w₀
    rw [← mul_zsmul, hs', one_zsmul])
  have hsfix : ∀ x, (Φ x).2 = 0 → push₂ sM x = x := fun x hx => Φ.injective (by
    rw [hsNz, hx, map_zero]
    exact Prod.ext rfl hx.symm)
  have hGw : ∀ x k, B' x u₀ = 0 → B' x w = 0 → B' x x = 2 * k →
      G' (eichlerMap B' w x k).toAddMonoidHom := by
    intro x k hxu hxw hxx
    obtain ⟨φ, hφ, hφy⟩ := hGu (s • x) k (by simp [hxu]) (by simp [hxw])
      (by simp [hxx, ← mul_assoc, hs'])
    refine ⟨(sN.symm.trans φ).trans sN,
      fun y => ((hsN.diffeomorph_symm.diffeomorph_trans hφ).diffeomorph_trans hsN) y, fun y => ?_⟩
    rw [show (⟨(sN.symm.trans φ).trans sN, ((sN.symm.trans φ).trans sN).continuous⟩ :
      C(N.carrier, N.carrier)) = sM.comp ((⟨φ, φ.continuous⟩ : C(N.carrier, N.carrier)).comp
        ⟨sN.symm, sN.symm.continuous⟩) from rfl, ← push₂_comp, ← push₂_comp, hφy]
    set y' := push₂ (⟨sN.symm, sN.symm.continuous⟩ : C(N.carrier, N.carrier)) y
    have hy : push₂ sM y' = y := by
      rw [push₂_comp]
      exact (LinearMap.congr_fun (congrArg push₂ (ContinuousMap.ext fun p =>
        sN.apply_symm_apply p)) y).trans (push₂_id y)
    have hiso : ∀ a b, B' (push₂ sM a) (push₂ sM b) = B' a b := fun a b =>
      hQ'.apply_map_diffeomorph hQ' sN hsN a b
    have hsx : push₂ sM x = x := hsfix x (hperp x hxu hxw)
    have h1 : B' y' u₀ = s * B' y w := by rw [← hiso, hy, hsu, map_zsmul]; rfl
    have h2 : B' y' (s • x) = s * B' y x := by
      rw [map_zsmul, smul_eq_mul, ← hiso y' x, hy, hsx]
    show push₂ sM (eichlerMap B' u₀ (s • x) k y') = eichlerMap B' w x k y
    rw [eichlerMap_apply, eichlerMap_apply, h1, h2]
    simp only [map_sub, map_add, map_zsmul, hy, hsu, hsx]
    simp only [← mul_zsmul]
    rw [show s * B' y w * s = B' y w by linear_combination B' y w * hs',
      show s * B' y x * s = B' y x by linear_combination B' y x * hs',
      show k * (s * B' y w) * s = k * B' y w by linear_combination k * B' y w * hs']
  obtain ⟨ρN, hρN, hρz⟩ := exists_leftDiffeo hd Φ hΦ₁ hΦ₂ ρ hρ
  have hGq : G' (reflectMap B' q₀ ε).toAddMonoidHom := by
    refine ⟨ρN, hρN, fun y => Φ.injective ?_⟩
    show Φ _ = Φ (reflectMap B' q₀ ε y)
    have hy : B' y q₀ = Q (Φ y).1 q := by simp [hB, hΦq]
    rw [reflectMap_apply, hρz, map_sub, map_zsmul, hΦq, hy, hρq]
    refine Prod.ext rfl (eq_sub_of_add_eq ?_)
    exact add_eq_left.2 (zsmul_zero _)
  -- half of the difference
  obtain ⟨d, hd'⟩ : ∃ d, f' - f = (2 : ℤ) • d := by
    refine exists_half (Q := AddMonoidHom.mk' (fun y => (Q y).toAddMonoidHom) fun a b => by
      ext; simp) ⟨fun a b hab => ?_, fun g => ?_⟩ fun y => ?_
    · exact form_injective hQ (LinearMap.ext fun y => DFunLike.congr_fun hab y)
    · obtain ⟨x, hx⟩ := (form_bijective (Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace
        ULift.moduleEquiv) hQ).2
          { toFun := g
            map_add' := map_add g
            map_smul' := fun n y =>
              (congrArg g (Int.cast_smul_eq_zsmul ℤ n y)).trans (map_zsmul g n y) }
      exact ⟨x, AddMonoidHom.ext fun y => LinearMap.congr_fun hx y⟩
    · show Even (Q (f' - f) y)
      rw [map_sub, LinearMap.sub_apply]
      have h := (hc y).sub (hc' y)
      rwa [sub_sub_sub_cancel_left] at h
  have hzero : ∀ m, B' (Φ.symm (m, 0)) u₀ = 0 ∧ B' (Φ.symm (m, 0)) w = 0 := fun m => by
    simp [hB, hΦu, hΦw]
  obtain ⟨g, ⟨φ, hφ, hφg⟩, hg⟩ := exists_generated_apply_eq (B := B')
    (G := fun g => G' g.toAddMonoidHom) hsymm hBu hBw hBuw (fun a b ha hb => hG _ _ ha hb)
    hGu hGw hε hqq₀ hqu (hzero q).2 hGq
    (f := Φ.symm (f, 0)) (f' := Φ.symm (f', 0)) (e := Φ.symm (d, 0))
    (z := Φ.symm (z, 0)) (z' := Φ.symm (z', 0)) (by simp [hB, hf]) (by simp [hB, hf'])
    (hzero f).1 (hzero f).2 (hzero f').1 (hzero f').2
    (by
      rw [hB, Φ.apply_symm_apply, hΦq]
      obtain ⟨m, hm⟩ := hc q
      obtain ⟨n, hn⟩ := hεodd
      rw [hqq] at hm
      exact ⟨n - m, by simp; linarith⟩)
    (Φ.injective (by
      rw [map_add, map_zsmul, Φ.apply_symm_apply, Φ.apply_symm_apply, Φ.apply_symm_apply]
      exact Prod.ext (eq_add_of_sub_eq' hd') (by
        show (0 : H₂ S.carrier) = 0 + (2 : ℤ) • 0
        rw [zsmul_zero, add_zero])))
    (by simp [hB, hz]) (by simp [hB, hz'])
  exact ⟨φ, hφ, (hφg _).trans hg⟩

end HandleCalculus.Wall
