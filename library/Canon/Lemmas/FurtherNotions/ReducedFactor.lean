/-
Reduction of a space of a product of two groups by the first of them.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.CartanForm
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.MomentDeriv
import Canon.Lemmas.FurtherNotions.ReducedEquivariance

/-!
# Reduction by one of two factors

A quasi-Hamiltonian space of `G × G'` with moment map `(Φ₁, Φ₂)` reduces at a regular value `f` of
`Φ₁` to a quasi-Hamiltonian orbifold of `G'` with moment map `Φ₂`. Its two-form is in general
neither closed nor non-degenerate. Elements of `G'` carry chart to chart by smooth maps that
preserve the form. As no chart is mapped to itself, the conditions on the form are read along a lift
to the level set: the generating field of `η` at a point is a vector that lifts to the generating
field of some `(ξ, η)`.

## Main results

* `FurtherNotions.ReducedAtlas.forall_eq_zero_iff_of_level`: the kernel of the form on a level set.
* `FurtherNotions.ReducedAtlas.exists_isReducedAtlas_factor`: the atlas and the three conditions.
-/

open Set Function Module
open scoped Manifold ContDiff

universe u v w w'

noncomputable section

namespace FurtherNotions.ReducedAtlas

open LieGroup

section Linear

variable {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  {B : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] ℝ} {A : 𝔤 ≃ₗ[ℝ] 𝔤} {T : Type*} [AddCommGroup T] [Module ℝ T]
  {s : T →ₗ[ℝ] T →ₗ[ℝ] ℝ} {a : T →ₗ[ℝ] 𝔤} {v : 𝔤 →ₗ[ℝ] T}

/-- A vector orthogonal to `ker a` is an orbit direction up to the kernel of `s`. -/
theorem exists_forall_sub_eq_zero (hp : ∀ x, B x x = 0 → x = 0)
    (hA : ∀ x y, B (A x) (A y) = B x y) (hs : s.IsAlt)
    (hm : ∀ ξ w, s (v ξ) w = 2⁻¹ * B ξ (a w + A (a w))) (hv : ∀ ξ, a (v ξ) = A.symm ξ - ξ)
    {u : T} (hu : ∀ w, a w = 0 → s u w = 0) : ∃ ξ, ∀ w, s (u - v ξ) w = 0 := by
  obtain ⟨y, hy⟩ : ∃ y, ∀ w, s u w = B y (a w) := by
    obtain ⟨f, hf⟩ : s u ∈ LinearMap.range a.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact fun w hw => hu w hw
    obtain ⟨y, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B)
      (Subspace.dual_finrank_eq (K := ℝ) (V := 𝔤)).symm).1
        ((injective_iff_map_eq_zero B).2 fun x hx => hp x (by simp [hx])) f
    exact ⟨y, fun w => (DFunLike.congr_fun hf w).symm⟩
  obtain ⟨ξ, hξ⟩ := QuasiHamiltonian.exists_eq_add_symm_apply (A := A) hp hA (y := (2 : ℝ) • y)
    fun ζ hζ => by
      have h1 : A.symm ζ = -ζ := by rw [LinearEquiv.symm_apply_eq, map_neg, hζ, neg_neg]
      have h2 := hs.neg u (v ζ)
      rw [QuasiHamiltonian.moment_eq_zero hA hm hζ, hy, hv, h1, neg_eq_zero] at h2
      simp only [map_sub, map_neg, map_smul, LinearMap.smul_apply, smul_eq_mul] at h2 ⊢
      linarith
  refine ⟨ξ, fun w => ?_⟩
  have h := congrArg (fun z => B z (a w)) hξ
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
  rw [map_sub, LinearMap.sub_apply, hy, hm, map_add, QuasiHamiltonian.isometry_apply_right hA]
  linarith

omit [FiniteDimensional ℝ 𝔤] in
/-- Complementary directions: an injective family transverse to the orbit directions of a subspace
spans `ker a` with them when the dimensions add up. -/
theorem exists_eq_add_of_finrank_eq [FiniteDimensional ℝ T] [FiniteDimensional ℝ 𝔤] {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (ha : Surjective a) (hi : Injective v)
    {Z : Submodule ℝ 𝔤} (hZ : ∀ ξ ∈ Z, a (v ξ) = 0) {D : V →ₗ[ℝ] T} (hD : ∀ x, a (D x) = 0)
    (ht : ∀ x, ∀ ξ ∈ Z, D x = v ξ → x = 0)
    (hd : finrank ℝ T = finrank ℝ 𝔤 + finrank ℝ Z + finrank ℝ V) {u : T} (hu : a u = 0) :
    ∃ x, ∃ ξ ∈ Z, u = D x + v ξ := by
  let L : V × Z →ₗ[ℝ] LinearMap.ker a :=
    (D.coprod (v ∘ₗ Z.subtype)).codRestrict _ fun x => by
      rw [LinearMap.mem_ker, LinearMap.coprod_apply, map_add, hD, zero_add]
      exact hZ _ x.2.2
  have hL : Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, ξ, hξ⟩ h
    have h1 : D x + v ξ = 0 := congrArg Subtype.val h
    have hx : x = 0 := ht x (-ξ) (Z.neg_mem hξ)
      ((eq_neg_of_add_eq_zero_left h1).trans (map_neg v ξ).symm)
    rw [hx, map_zero, zero_add] at h1
    exact Prod.ext hx (Subtype.ext (hi (h1.trans (map_zero v).symm)))
  have h2 := LinearMap.finrank_range_add_finrank_ker a
  rw [LinearMap.range_eq_top.2 ha, finrank_top] at h2
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
    (by rw [finrank_prod]; omega)).1 hL
  obtain ⟨⟨x, ξ⟩, hx⟩ := hs ⟨u, hu⟩
  exact ⟨x, ξ, ξ.2, (congrArg Subtype.val hx).symm⟩

omit [FiniteDimensional ℝ 𝔤] in
/-- The kernel of `s` on a complement of the orbit directions in a level set of the first of two
moment maps, for a space of a product of groups. -/
theorem forall_eq_zero_iff_of_level [FiniteDimensional ℝ T] [FiniteDimensional ℝ 𝔤] {𝔥 : Type*}
    [AddCommGroup 𝔥] [Module ℝ 𝔥] {B' : 𝔥 →ₗ[ℝ] 𝔥 →ₗ[ℝ] ℝ} {A' : 𝔥 ≃ₗ[ℝ] 𝔥} {a' : T →ₗ[ℝ] 𝔥}
    {v : 𝔤 × 𝔥 →ₗ[ℝ] T} {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {D : V →ₗ[ℝ] T} (hp : ∀ x, B x x = 0 → x = 0) (hA : ∀ x y, B (A x) (A y) = B x y)
    (hA' : ∀ x y, B' (A' x) (A' y) = B' x y) (hs : s.IsAlt)
    (hm : ∀ ξ w, s (v ξ) w = 2⁻¹ * (B ξ.1 (a w + A (a w)) + B' ξ.2 (a' w + A' (a' w))))
    (hv : ∀ ξ, a (v ξ) = A.symm ξ.1 - ξ.1)
    (hk : ∀ u, (∀ w, s u w = 0) → ∃ ξ : 𝔤 × 𝔥, A ξ.1 = -ξ.1 ∧ A' ξ.2 = -ξ.2 ∧ v ξ = u)
    (ha : Surjective a) (hi : ∀ ξ, v (ξ, 0) = 0 → ξ = 0) (hD : ∀ x, a (D x) = 0)
    (ht : ∀ x ξ, A ξ = ξ → D x = v (ξ, 0) → x = 0)
    (hd : finrank ℝ T = finrank ℝ 𝔤 + finrank ℝ (LinearMap.ker (A.toLinearMap - LinearMap.id)) +
      finrank ℝ V) (x : V) : (∀ y, s (D x) (D y) = 0) ↔
        ∃ ξ : 𝔤 × 𝔥, A ξ.1 = ξ.1 ∧ A' ξ.2 = -ξ.2 ∧ v ξ = D x := by
  have hZ : ∀ ξ, ξ ∈ LinearMap.ker (A.toLinearMap - LinearMap.id) ↔ A ξ = ξ := fun ξ => by
    simp [sub_eq_zero]
  have hm₁ : ∀ ξ w, s ((v ∘ₗ LinearMap.inl ℝ 𝔤 𝔥) ξ) w = 2⁻¹ * B ξ (a w + A (a w)) := fun ξ w => by
    rw [LinearMap.comp_apply, hm]
    simp
  have hlevel : ∀ ξ : 𝔤 × 𝔥, ∀ y, s (v ξ) (D y) = 2⁻¹ * B' ξ.2 (a' (D y) + A' (a' (D y))) :=
    fun ξ y => by simp [hm, hD]
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨ξ, hξ⟩ := exists_forall_sub_eq_zero (v := v ∘ₗ LinearMap.inl ℝ 𝔤 𝔥) (u := D x) hp hA hs
      hm₁ (fun ξ => hv (ξ, 0)) fun w hw => by
        obtain ⟨y, ζ, -, rfl⟩ := exists_eq_add_of_finrank_eq (v := v ∘ₗ LinearMap.inl ℝ 𝔤 𝔥) ha
          ((injective_iff_map_eq_zero _).2 hi)
          (fun ζ hζ => (hv (ζ, 0)).trans (by
            rw [sub_eq_zero, LinearEquiv.symm_apply_eq]; exact ((hZ ζ).1 hζ).symm)) hD
          (fun y ζ hζ => ht y ζ ((hZ ζ).1 hζ)) hd hw
        rw [map_add, hx, zero_add, ← hs.neg]
        exact neg_eq_zero.2 ((hlevel _ x).trans (by simp))
    obtain ⟨κ, hκ, hκ', hκv⟩ := hk _ hξ
    have h1 : v (κ + (ξ, 0)) = D x := by
      rw [map_add, hκv]
      exact sub_add_cancel _ _
    refine ⟨κ + (ξ, 0), ?_, by simpa using hκ', h1⟩
    have h2 := hv (κ + (ξ, 0))
    rw [h1, hD] at h2
    exact (A.symm_apply_eq.1 (sub_eq_zero.1 h2.symm)).symm
  · rintro ⟨ξ, -, hξ, hξv⟩ y
    have h1 : A'.symm ξ.2 = -ξ.2 := by rw [LinearEquiv.symm_apply_eq, map_neg, hξ, neg_neg]
    rw [← hξv, hlevel, map_add, QuasiHamiltonian.isometry_apply_right hA', h1]
    simp

end Linear

section Factor

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' G' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
  {F K : Type w} {N : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [TopologicalSpace N] [ChartedSpace K N]
  {L : Type w'} {W : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace W] [ChartedSpace L W]
  (m : OrthogonalStructure I G) (m' : OrthogonalStructure I' G')
  {σ : (x : N) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : N → G × G'} {f : G}

/-- Along a level set of the first component of the moment map the differential of the two-form is
the Cartan three-form of the second factor. -/
theorem extDeriv_pullback_level [IsManifold J ∞ N] [IsManifold 𝓘(ℝ, L) ∞ W]
    (hσ : Manifold.IsSmoothForm J σ)
    (hΦ : ContMDiff J (I.prod I') ∞ Φ)
    (hd : Manifold.extDeriv J σ = -Manifold.pullback J (I.prod I') Φ (m.prod m').cartanThreeForm)
    {h : W → N} (hh : ContMDiff 𝓘(ℝ, L) J ∞ h) (hf : ∀ w, (Φ (h w)).1 = f) :
    Manifold.extDeriv 𝓘(ℝ, L) (Manifold.pullback 𝓘(ℝ, L) J h σ) =
      -Manifold.pullback 𝓘(ℝ, L) I' (fun w => (Φ (h w)).2) m'.cartanThreeForm := by
  have h1 : Φ ∘ h = fun w => (f, (Φ (h w)).2) := funext fun w => Prod.ext (hf w) rfl
  have h2 : ContMDiff 𝓘(ℝ, L) I' ∞ fun w => (Φ (h w)).2 := contMDiff_snd.comp (hΦ.comp hh)
  have h3 : Manifold.pullback 𝓘(ℝ, L) I (fun _ : W => f) m.cartanThreeForm = 0 := by
    funext w
    ext v
    rw [Manifold.pullback_apply]
    exact (m.cartanThreeForm f).map_coord_zero 0 (by rw [mfderiv_const]; rfl)
  have h4 := pullback_cartanThreeForm_prodMk m m' (J := 𝓘(ℝ, L)) (f := fun _ : W => f)
    mdifferentiable_const (h2.mdifferentiable (by simp))
  rw [h3, zero_add, ← h1, Manifold.pullback_comp_form (hΦ.mdifferentiable (by simp))
    (hh.mdifferentiable (by simp))] at h4
  rw [Manifold.extDeriv_pullback hσ hh, hd, ← h4]
  rfl

variable [FiniteDimensional ℝ F] [J.Boundaryless] [T2Space N] [IsManifold J ∞ N] [T2Space G]
  [CompactSpace G] [MulAction (G × G') N]

/-- **Reduction by one factor.** A space of `G × G'` with all the properties of a quasi-Hamiltonian
space except perhaps minimal degeneracy has a reduced atlas at every regular value of the first
component of the moment map. The second factor acts on the reduced space, near every point by a
smooth map to a chart, and preserves the induced forms. In terms of a lift of each chart, the forms
and the second component of the moment map have the same properties for `G'`; with minimal
degeneracy, they have that as well. -/
theorem exists_isReducedAtlas_factor (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (hs : ContMDiffSMul (I.prod I') J ∞ (G × G') N) (hσ : Manifold.IsSmoothForm J σ)
    (hΦ : ContMDiff J (I.prod I') ∞ Φ) (hΦs : ∀ (g : G × G') (x : N), Φ (g • x) = g * Φ x * g⁻¹)
    (hinv : ∀ g : G × G', Manifold.pullback J J (fun x : N => g • x) σ = σ)
    (hd : Manifold.extDeriv J σ = -Manifold.pullback J (I.prod I') Φ (m.prod m').cartanThreeForm)
    (hmom : ∀ (ξ : GroupLieAlgebra (I.prod I') (G × G')) (x : N) (v : TangentSpace J x),
      σ x ![generatingVectorField (I.prod I') J ξ x, v] = 1 / 2 * (m.prod m').form
        (show E × E' from Manifold.pullback J (I.prod I') Φ
          (leftMaurerCartan (I.prod I') + rightMaurerCartan (I.prod I')) x ![v]) ξ)
    (hreg : Manifold.IsRegularValueOn J I (fun x => (Φ x).1) f univ) :
    letI : MulAction G N := MulAction.compHom N (MonoidHom.inl G G')
    ∃ (n : ℕ) (𝒜 : Set (TopologicalOrbifold.Chart n (reducedSpace (fun x => (Φ x).1) f)))
      (τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ),
      IsReducedAtlas J (fun x => (Φ x).1) f σ τ ∧
      (∀ (c d : 𝒜) (l : G') (w : c.1.cover) (z z' : {x : N // (Φ x).1 = f}),
        Quotient.mk _ z = c.1.proj w → z'.1 = ((1, l) : G × G') • z.1 →
        Quotient.mk _ z' ∈ d.1.domain →
        ∃ V : Set (G' × c.1.cover), IsOpen V ∧ (l, w) ∈ V ∧ ∃ a : G' × c.1.cover → d.1.cover,
          ContMDiffOn (I'.prod (𝓡 n)) (𝓡 n) ∞ a V ∧
          (∀ q ∈ V, ∀ z z' : {x : N // (Φ x).1 = f}, Quotient.mk _ z = c.1.proj q.2 →
            z'.1 = ((1, q.1) : G × G') • z.1 → Quotient.mk _ z' = d.1.proj (a q)) ∧
          ∀ q ∈ V, Manifold.pullback (𝓡 n) (𝓡 n) (fun v => a (q.1, v)) (τ d) q.2 = τ c q.2) ∧
      ∀ c : 𝒜, ∃ h : c.1.cover → {x : N // (Φ x).1 = f},
        ContMDiff (𝓡 n) J ∞ (fun w => (h w).1) ∧ (∀ w, Quotient.mk _ (h w) = c.1.proj w) ∧
        Manifold.extDeriv (𝓡 n) (τ c) =
          -Manifold.pullback (𝓡 n) I' (fun w => (Φ (h w).1).2) m'.cartanThreeForm ∧
        (∀ w (u v : TangentSpace (𝓡 n) w) (ξ : E × E'),
          mfderiv (𝓡 n) J (fun w => (h w).1) w u =
            generatingVectorField (I.prod I') J (G := G × G') ξ (h w).1 →
          τ c w ![u, v] = 1 / 2 * m'.form (show E' from Manifold.pullback (𝓡 n) I'
            (fun w => (Φ (h w).1).2) (leftMaurerCartan I' + rightMaurerCartan I') w ![v]) ξ.2) ∧
        ((∀ x (v : TangentSpace J x), (∀ w, σ x ![v, w] = 0) → ∃ ξ : E × E',
            adjointRep (I.prod I') (Φ x) ξ = -ξ ∧
              generatingVectorField (I.prod I') J (G := G × G') ξ x = v) →
          ∀ w (v : TangentSpace (𝓡 n) w), (∀ u, τ c w ![v, u] = 0) ↔
            ∃ ξ : E × E', adjointRep I f ξ.1 = ξ.1 ∧ adjointRep I' (Φ (h w).1).2 ξ.2 = -ξ.2 ∧
              generatingVectorField (I.prod I') J (G := G × G') ξ (h w).1 =
                mfderiv (𝓡 n) J (fun w => (h w).1) w v) := by
  let act : MulAction G N := MulAction.compHom N (MonoidHom.inl G G')
  let _ : SMul G N := act.toSMul
  have hinl : ContMDiff I (I.prod I') ∞ (MonoidHom.inl G G') :=
    contMDiff_id.prodMk contMDiff_const
  have hs' : ContMDiffSMul I J ∞ G N :=
    ⟨hs.contMDiff_smul.comp ((hinl.comp contMDiff_fst).prodMk contMDiff_snd)⟩
  have hΦ₁ : ContMDiff J I ∞ fun x => (Φ x).1 := contMDiff_fst.comp hΦ
  have hΦ₂ : ContMDiff J I' ∞ fun x => (Φ x).2 := contMDiff_snd.comp hΦ
  let a₁ (x : N) : F →ₗ[ℝ] E := momentDeriv I J (fun x => (Φ x).1) x
  let a₂ (x : N) : F →ₗ[ℝ] E' := momentDeriv I' J (fun x => (Φ x).2) x
  let V (x : N) : E × E' →ₗ[ℝ] F := infinitesimalAt (G := G × G') (I.prod I') J x
  have hV : ∀ (x : N) (ξ : E), infinitesimalAt (G := G) I J x ξ = V x (ξ, 0) := fun x ξ =>
    (generatingVectorField_compHom (I' := I.prod I') (MonoidHom.inl G G')
      (hinl.mdifferentiableAt (by simp)) ξ x).trans (congrArg (V x) (DFunLike.congr_fun
        ((hasMFDerivAt_id (1 : G)).prodMk (hasMFDerivAt_const (1 : G') 1)).mfderiv ξ))
  let S (x : N) : F →ₗ[ℝ] F →ₗ[ℝ] ℝ := (σ x).toBilin
  have hmom' : ∀ (x : N) (ξ : E × E') (v : F), S x (V x ξ) v =
      2⁻¹ * (m.bilin ξ.1 (a₁ x v + adjointEquiv I (Φ x).1 (a₁ x v)) +
        m'.bilin ξ.2 (a₂ x v + adjointEquiv I' (Φ x).2 (a₂ x v))) := fun x ξ v => by
    have h1 : momentDeriv (I.prod I') J Φ x v = (a₁ x v, a₂ x v) :=
      momentDeriv_prodMk (hΦ₁.mdifferentiableAt (by simp)) (hΦ₂.mdifferentiableAt (by simp)) v
    have h2 := (hmom ξ x v).trans (congrArg (fun X : E × E' => 1 / 2 * (m.prod m').bilin X ξ)
      (pullback_leftMaurerCartan_add_right Φ x v))
    rw [h1, adjointEquiv_prod, OrthogonalStructure.bilin_prod, m.bilin_comm, m'.bilin_comm,
      one_div] at h2
    exact h2
  have ha₁ : ∀ (x : N) (ξ : E × E'), a₁ x (V x ξ) = (adjointEquiv I (Φ x).1).symm ξ.1 - ξ.1 :=
    fun x ξ => by
    have h1 : momentDeriv (I.prod I') J Φ x (V x ξ) = (a₁ x (V x ξ), a₂ x (V x ξ)) :=
      momentDeriv_prodMk (hΦ₁.mdifferentiableAt (by simp)) (hΦ₂.mdifferentiableAt (by simp)) _
    have h2 := h1.symm.trans (momentDeriv_infinitesimalAt (hΦ.mdifferentiableAt (by simp))
      (fun g => hΦs g x) ξ)
    exact (congrArg Prod.fst h2).trans
      (congrArg (fun z : E × E' => (z - ξ).1) (adjointEquiv_prod (Φ x)⁻¹ ξ))
  have hmom₁ : ∀ (x : N) (ξ : E) (v : TangentSpace J x),
      (σ x).toBilin (infinitesimalAt (G := G) I J x ξ) v = 2⁻¹ * m.bilin ξ
        (momentDeriv I J (fun x => (Φ x).1) x v +
          adjointEquiv I (Φ x).1 (momentDeriv I J (fun x => (Φ x).1) x v)) := fun x ξ v => by
    rw [hV]
    refine (hmom' x _ v).trans ?_
    rw [map_zero, LinearMap.zero_apply, add_zero]
    rfl
  obtain ⟨n, 𝒜, τ, hA, hdim⟩ := exists_isReducedAtlas_of_moment m hm hσ (fun g => hinv (g, 1)) hΦ₁
    (fun g x => congrArg Prod.fst (hΦs (g, 1) x)) hmom₁ hreg
  refine ⟨n, 𝒜, τ, hA, fun c d l w z z' hz hl hz' => ?_, fun c => ?_⟩
  · let act' : MulAction G' N := MulAction.compHom N (MonoidHom.inr G G')
    let _ : SMul G' N := act'.toSMul
    have hinr : ContMDiff I' (I.prod I') ∞ (MonoidHom.inr G G') :=
      contMDiff_const.prodMk contMDiff_id
    have hs'' : ContMDiffSMul I' J ∞ G' N :=
      ⟨hs.contMDiff_smul.comp ((hinr.comp contMDiff_fst).prodMk contMDiff_snd)⟩
    have hcomm : SMulCommClass G G' N := ⟨fun g g' x => by
      show (g, (1 : G')) • ((1 : G), g') • x = ((1 : G), g') • (g, (1 : G')) • x
      rw [smul_smul, smul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, mul_one, one_mul, mul_one]⟩
    have hΦ' : ∀ (g' : G') (x : N), (Φ (g' • x)).1 = (Φ x).1 := fun g' x =>
      (congrArg Prod.fst (hΦs (1, g') x)).trans (by simp)
    obtain ⟨V, hV, hwV, a, ha, hav⟩ :=
      exists_contMDiffOn_smul (I := I') hA hΦ' c.2 d.2 hz hl hz'
    refine ⟨V, hV, hwV, a, ha, hav, fun q hq => ?_⟩
    have hi : ContMDiff (𝓡 n) (I'.prod (𝓡 n)) ∞ fun v : c.1.cover => (q.1, v) :=
      contMDiff_const.prodMk contMDiff_id
    exact pullback_eq_of_symmetry hA hσ (fun g => hinv (g, 1)) hΦ₁
      (fun g x => congrArg Prod.fst (hΦs (g, 1) x)) (fun x hx => (hreg x trivial hx).2)
      (fun x hx => injective_infinitesimalAt_of_moment m hm (hΦ₁.mdifferentiableAt (by simp))
        (fun g => congrArg Prod.fst (hΦs (g, 1) x)) (hmom₁ x) (hreg x trivial hx).2)
      (fun x _ ξ v hv => by rw [hmom₁, hv, map_zero, add_zero, map_zero, mul_zero])
      (ContMDiffSMul.contMDiff_const_smul (I := I') q.1) (hinv (1, q.1))
      (fun x hx => (hΦ' q.1 x).trans hx) c.2 d.2 (hV.preimage hi.continuous)
      (ha.comp hi.contMDiffOn fun v hv => hv) (fun v hv => hav (q.1, v) hv) hq
  obtain ⟨h, hh, hπ, -⟩ := hA.exists_lift c c.2
  have hτ := hA.eq_pullback c h hh hπ
  have hh' : MDifferentiable (𝓡 n) J fun w => (h w).1 := hh.mdifferentiable (by simp)
  let D (w : c.1.cover) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] F :=
    (mfderiv (𝓡 n) J (fun w => (h w).1) w : EuclideanSpace ℝ (Fin n) →L[ℝ] F).toLinearMap
  have hDτ : ∀ w u v, τ c w ![u, v] = S (h w).1 (D w u) (D w v) := fun w u v => by
    rw [hτ, Manifold.pullback_apply]
    exact congrArg (σ (h w).1) (funext fun i => by fin_cases i <;> rfl)
  have hD : ∀ w u, a₁ (h w).1 (D w u) = 0 := fun w u => by
    refine (momentDeriv_comp (hΦ₁.mdifferentiableAt (by simp)) (hh' w) u).symm.trans ?_
    rw [show (fun x => (Φ x).1) ∘ (fun w => (h w).1) = fun _ => f from funext fun w => (h w).2]
    exact momentDeriv_const f w u
  have hD₂ : ∀ w u, a₂ (h w).1 (D w u) = momentDeriv I' (𝓡 n) (fun w => (Φ (h w).1).2) w u :=
    fun w u => (momentDeriv_comp (hΦ₂.mdifferentiableAt (by simp)) (hh' w) u).symm
  have hB : ∀ w u (ξ : E × E'), S (h w).1 (V (h w).1 ξ) (D w u) = 2⁻¹ * m'.bilin ξ.2
      (a₂ (h w).1 (D w u) + adjointEquiv I' (Φ (h w).1).2 (a₂ (h w).1 (D w u))) := fun w u ξ => by
    rw [hmom', hD, map_zero, add_zero, map_zero, zero_add]
  refine ⟨h, hh, hπ, ?_, fun w u v ξ hu => ?_, fun hker w v => ?_⟩
  · rw [hτ]
    exact extDeriv_pullback_level m m' hσ hΦ hd hh fun w => (h w).2
  · have hu' : D w u = V (h w).1 ξ := hu
    rw [hDτ, hu']
    refine (hB w v ξ).trans ((congrArg (fun X : E' =>
      2⁻¹ * m'.bilin ξ.2 (X + adjointEquiv I' (Φ (h w).1).2 X)) (hD₂ w v)).trans ?_)
    rw [one_div, m'.bilin_comm]
    exact congrArg (fun X : E' => 2⁻¹ * m'.bilin X ξ.2)
      (pullback_leftMaurerCartan_add_right (fun w => (Φ (h w).1).2) w v).symm
  · have hA₁ : adjointEquiv I (Φ (h w).1).1 = adjointEquiv I f := congrArg (adjointEquiv I) (h w).2
    have hinj := injective_infinitesimalAt_of_moment (ν := σ) m hm
      (hΦ₁.mdifferentiableAt (x := (h w).1) (by simp))
      (fun g => congrArg Prod.fst (hΦs (g, 1) (h w).1)) (hmom₁ (h w).1) (hreg _ trivial (h w).2).2
    refine Iff.trans ?_ ((forall_eq_zero_iff_of_level (B := m.bilin) (A := adjointEquiv I f)
      (B' := m'.bilin) (A' := adjointEquiv I' (Φ (h w).1).2) (a := a₁ (h w).1) (a' := a₂ (h w).1)
      (s := S (h w).1) (v := V (h w).1) (D := D w) (m.bilin_eq_zero hm) (m.bilin_adjointEquiv f)
      (m'.bilin_adjointEquiv _) (σ (h w).1).isAlt_toBilin (fun ξ t => ?_) (fun ξ => ?_)
      (fun t ht => ?_) ((bijective_mfderiv_inv_mul _).2.comp (hreg _ trivial (h w).2).2)
      (fun ξ hξ => ?_) (hD w) (fun x ξ hξ hx => ?_) ?_ v).trans ?_)
    · exact ⟨fun H y => (hDτ w v y).symm.trans (H y), fun H y => (hDτ w v y).trans (H y)⟩
    · have h1 := hmom' (h w).1 ξ t
      rw [hA₁] at h1
      exact h1
    · have h1 := ha₁ (h w).1 ξ
      rw [hA₁] at h1
      exact h1
    · obtain ⟨ξ, hξ, hξt⟩ := hker (h w).1 t ht
      have h1 : adjointEquiv (I.prod I') (Φ (h w).1) ξ = -ξ := hξ
      rw [adjointEquiv_prod, hA₁] at h1
      exact ⟨ξ, congrArg Prod.fst h1, congrArg Prod.snd h1, hξt⟩
    · exact hinj ((hV _ ξ).trans (hξ.trans (map_zero _).symm))
    · exact eq_zero_of_mfderiv_eq_generatingVectorField
        (fun g x => congrArg Prod.fst (hΦs (g, 1) x)) hA c.2 hh hπ hξ (hx.trans (hV _ ξ).symm)
    · rw [finrank_euclideanSpace_fin]
      exact hdim ⟨(h w).1, (h w).2⟩
    · exact Iff.rfl

end Factor

end FurtherNotions.ReducedAtlas

end
