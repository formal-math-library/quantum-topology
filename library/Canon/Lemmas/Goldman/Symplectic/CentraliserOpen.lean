/-
Representations of a group in a compact Lie group whose centraliser is the centre.
-/
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.Lie.FaithfulRepresentation
import Canon.Lemmas.Lie.RepresentationDifferential
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Representations with centraliser equal to the centre

Let `G` be a compact Lie group, connected or not.  The representations of a group `π` in `G` with
centraliser equal to the centre form an open set invariant under conjugation, on whose invariant
subsets `G ⧸ Z(G)` acts freely and properly; a vector of the Lie algebra fixed by the adjoint
action of the values of such a representation is fixed by all of `Ad G`, and these vectors are
the Lie algebra of the centre.

The openness comes from the linear representation `g ↦ Ad (ι g)` of `G` on the span of the image
of a faithful representation `ι`: its kernel is the centre, and no element other than `1` has all
powers near `1`.

## Main results

* `Goldman.isOpen_centralLocus_of_compact`: openness.
* `Goldman.actsFreelyProperlyModCenter_of_subset_centralLocus`: the action.
* `LieGroup.forall_chartAd_eq_iff_exp_mem_center`: the Lie algebra of the centre.
* `Goldman.forall_chartAd_apply_eq_iff_of_mem_centralLocus`: the infinitesimal centraliser.
-/

open Filter Function NormedSpace Set Topology LieGroup.ChartCalculus
open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

/-- An element of a real normed algebra with all powers within `1/2` of `1` is `1`. -/
theorem eq_one_of_forall_norm_pow_sub_one_lt_half {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {u : A} (h : ∀ k : ℕ, ‖u ^ k - 1‖ < 1 / 2) : u = 1 := by
  have hgrow : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖u - 1‖ ≤ ‖u ^ 2 ^ k - 1‖ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      set a := u ^ 2 ^ k - 1 with ha
      have hsq : (2 : ℝ) • a = u ^ 2 ^ (k + 1) - 1 - a * a := by
        rw [two_smul, pow_succ 2 k, pow_mul, pow_two]
        simp only [ha, sub_mul, mul_sub, one_mul, mul_one]
        abel
      have h1 : ‖(2 : ℝ) • a‖ ≤ ‖u ^ 2 ^ (k + 1) - 1‖ + ‖a‖ * ‖a‖ :=
        hsq ▸ (norm_sub_le _ _).trans (by gcongr; exact norm_mul_le a a)
      rw [norm_smul, Real.norm_two] at h1
      have h2 : ‖a‖ * ‖a‖ ≤ 1 / 2 * ‖a‖ :=
        mul_le_mul_of_nonneg_right (h (2 ^ k)).le (norm_nonneg a)
      rw [pow_succ]
      nlinarith [norm_nonneg a]
  by_contra hne
  have hpos : 0 < ‖u - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk⟩ :=
    pow_unbounded_of_one_lt (1 / 2 / ‖u - 1‖) (by norm_num : (1 : ℝ) < 3 / 2)
  rw [div_lt_iff₀ hpos] at hk
  linarith [hgrow k, h (2 ^ k)]

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G]

variable (E G) in
omit [FiniteDimensional ℝ E] in
include E in
/-- A compact Lie group has a continuous linear representation whose kernel is its centre. -/
theorem exists_rep_ker_eq_center :
    ∃ (d : ℕ) (ρ : G →* (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))),
      Continuous ρ ∧ ∀ k, ρ k = 1 ↔ k ∈ Subgroup.center G := by
  obtain ⟨n, ι, hι, hinj, -⟩ := exists_injective_unitary_representation E G
  have : FiniteDimensional ℝ (Matrix (Fin n) (Fin n) ℂ) := Module.Finite.trans ℂ _
  set S := Submodule.span ℝ (range ι)
  let c : G → Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    fun g => ContinuousLinearMap.mulLeftRight ℝ _ (ι g) (ι g⁻¹)
  have hc : ∀ g h : G, c g (ι h) = ι (g * h * g⁻¹) := fun g h => by simp [c]
  have hS : ∀ g, ∀ x ∈ S, c g x ∈ S := fun g x hx => by
    have h : S ≤ S.comap (c g).toLinearMap := Submodule.span_le.2 <| by
      rintro _ ⟨h, rfl⟩
      show c g (ι h) ∈ S
      rw [hc]
      exact Submodule.subset_span ⟨_, rfl⟩
    exact h hx
  let r : G → S →L[ℝ] S := fun g => ((c g).comp S.subtypeL).codRestrict S fun x => hS g x x.2
  let e : S ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ S)) := toEuclidean
  let ρ : G →* (EuclideanSpace ℝ (Fin (Module.finrank ℝ S)) →L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ S))) :=
    { toFun := fun g => (e.toContinuousLinearMap.comp (r g)).comp e.symm.toContinuousLinearMap
      map_one' := by
        ext1 x
        show e (r 1 (e.symm x)) = x
        rw [show r 1 (e.symm x) = e.symm x from Subtype.ext (by simp [r, c]), e.apply_symm_apply]
      map_mul' := fun g h => by
        ext1 x
        show e (r (g * h) (e.symm x)) = e (r g (e.symm (e (r h (e.symm x)))))
        rw [e.symm_apply_apply]
        refine congrArg e (Subtype.ext ?_)
        show c (g * h) (e.symm x).1 = c g (c h (e.symm x).1)
        simp [c, mul_assoc] }
  have hρ : ∀ g, ρ g = 1 ↔ ∀ x : S, r g x = x := fun g => by
    refine ⟨fun h x => e.injective ?_, fun h => ContinuousLinearMap.ext fun x => ?_⟩
    · have hx : e (r g (e.symm (e x))) = e x := by
        show ρ g (e x) = e x
        rw [h]
        rfl
      rwa [e.symm_apply_apply] at hx
    · show e (r g (e.symm x)) = x
      rw [h, e.apply_symm_apply]
  refine ⟨_, ρ, continuous_clm_apply.2 fun x => e.continuous.comp
    (continuous_induced_rng.2 ?_), fun k => (hρ k).trans ?_⟩
  · have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    show Continuous fun g => c g (e.symm x).1
    simp only [c, ContinuousLinearMap.mulLeftRight_apply]
    exact (hι.mul continuous_const).mul (hι.comp continuous_inv)
  · refine ⟨fun h => Subgroup.mem_center_iff.2 fun g => ?_, fun hk => ?_⟩
    · have hg : ι g ∈ S := Submodule.subset_span ⟨g, rfl⟩
      have he : c k (ι g) = ι g := congrArg Subtype.val (h ⟨ι g, hg⟩)
      rw [hc] at he
      exact (mul_inv_eq_iff_eq_mul.1 (hinj he)).symm
    · have hcom : S ≤ LinearMap.eqLocus (c k).toLinearMap LinearMap.id := Submodule.span_le.2 <| by
        rintro _ ⟨h, rfl⟩
        show c k (ι h) = ι h
        rw [hc, ← Subgroup.mem_center_iff.1 hk h, mul_inv_cancel_right]
      intro x
      refine Subtype.ext ?_
      show c k x.1 = x.1
      exact hcom x.2

/-- **The Lie algebra of the centre**: read in a faithful representation, the vectors fixed by
all of `Ad G` are those whose exponentials lie in the centre. -/
theorem forall_chartAd_eq_iff_exp_mem_center {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] {ι : G →* A} (hι : Continuous ι) (hinj : Injective ι) (X : E) :
    (∀ g : G, chartAd 𝓘(ℝ, E) g X = X) ↔
      ∀ t : ℝ, ∃ z ∈ Subgroup.center G, ι z = exp (t • repDeriv (E := E) ι X) := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  set Y := repDeriv (E := E) ι X
  have key : ∀ g : G, chartAd 𝓘(ℝ, E) g X = X ↔ Commute (ι g) Y := fun g => by
    rw [← (repDeriv_injective (E := E) hι hinj).eq_iff, repDeriv_chartAd hι]
    constructor <;> intro h
    · have e := congrArg (· * ι g) h
      simp only [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at e
      exact e
    · rw [h.eq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  refine ⟨fun hX t => ?_, fun hX g => (key g).2 ?_⟩
  · have hY : Y ∈ Gauge.lieAlgebra (MonoidHom.mrange ι) :=
      (range_repDeriv (E := E) hι hinj).subset ⟨X, rfl⟩
    obtain ⟨z, hz⟩ := hY t
    refine ⟨z, Subgroup.mem_center_iff.2 fun g => hinj ?_, hz⟩
    rw [map_mul, map_mul, hz]
    exact (((key g).1 (hX g)).smul_right t).exp_right.eq
  · have h1 : HasDerivAt (fun t : ℝ => exp (t • Y)) Y 0 := by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ)
    refine (h1.const_mul (ι g)).unique
      ((h1.mul_const (ι g)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    obtain ⟨z, hz, he⟩ := hX t
    show ι g * exp (t • Y) = exp (t • Y) * ι g
    rw [← he, ← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz g]

/-- In a compact Lie group a vector fixed by a set with central centraliser is fixed by all of
`Ad G`. -/
theorem chartAd_eq_self_of_centraliser_subset_center {s : Set G}
    (hs : ∀ h : G, (∀ k ∈ s, h * k = k * h) → h ∈ Subgroup.center G) {X : E}
    (hX : ∀ k ∈ s, chartAd 𝓘(ℝ, E) k X = X) (g : G) : chartAd 𝓘(ℝ, E) g X = X := by
  obtain ⟨n, ι, hι, hinj, -⟩ := exists_injective_unitary_representation E G
  have : FiniteDimensional ℝ (Matrix (Fin n) (Fin n) ℂ) := Module.Finite.trans ℂ _
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℝ _
  refine (forall_chartAd_eq_iff_exp_mem_center (E := E) hι hinj X).2 (fun t => ?_) g
  set Y := repDeriv (E := E) ι X
  have hY : Y ∈ Gauge.lieAlgebra (MonoidHom.mrange ι) :=
    (range_repDeriv (E := E) hι hinj).subset ⟨X, rfl⟩
  obtain ⟨z, hz⟩ := hY t
  refine ⟨z, hs z fun k hk => hinj ?_, hz⟩
  have hc : Commute (ι k) Y := by
    have e := congrArg (repDeriv (E := E) ι) (hX k hk)
    rw [repDeriv_chartAd hι] at e
    have e' := congrArg (· * ι k) e
    simp only [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at e'
    exact e'
  rw [map_mul, map_mul, hz]
  exact ((hc.smul_right t).exp_right).eq.symm

end LieGroup

namespace Goldman

section Algebra

variable {G : Type*} [Group G] {π : Type*} [Group π]

/-- The central locus is invariant under conjugation. -/
theorem conjHom_mem_centralLocus (k : G) {φ : π →* G} (hφ : φ ∈ centralLocus π G) :
    (MulAut.conj k).toMonoidHom.comp φ ∈ centralLocus π G := by
  intro h hh
  have h' : k⁻¹ * h * k ∈ Subgroup.center G := hφ _ <| MonoidHom.ext fun γ => by
    have e := DFunLike.congr_fun hh γ
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at e ⊢
    calc k⁻¹ * h * k * φ γ * (k⁻¹ * h * k)⁻¹
        = k⁻¹ * (h * (k * φ γ * k⁻¹) * h⁻¹) * k := by simp [mul_assoc]
      _ = φ γ := by rw [e]; simp [mul_assoc]
  simpa [mul_assoc] using Subgroup.Normal.conj_mem inferInstance _ h' k

/-- The group modulo its centre acts freely and properly on a set of representations with
central centraliser invariant under conjugation, if the group is compact and Hausdorff. -/
theorem actsFreelyProperlyModCenter_of_subset_centralLocus [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {U : Set (π →* G)}
    (hU : U ⊆ centralLocus π G)
    (hconj : ∀ k : G, ∀ φ ∈ U, (MulAut.conj k).toMonoidHom.comp φ ∈ U) :
    ActsFreelyProperlyModCenter U := by
  let _ := homTopology π G
  have hmem : ∀ (q : G ⧸ Subgroup.center G), ∀ φ ∈ U, conjModCenter q φ ∈ U := fun q φ hφ => by
    induction q using Quotient.inductionOn' with | _ k => ?_
    exact hconj k φ hφ
  refine ⟨hmem, fun k φ hφ hk => hU hφ k hk, ?_⟩
  have hc : Continuous fun x : (G ⧸ Subgroup.center G) × U =>
      ((⟨conjModCenter x.1 x.2.1, hmem x.1 x.2.1 x.2.2⟩, x.2) : U × U) := by
    refine (Continuous.subtype_mk ?_ _).prodMk continuous_snd
    refine (QuotientGroup.isOpenQuotientMap_mk.prodMap
      IsOpenQuotientMap.id).isQuotientMap.continuous_iff.2 ?_
    refine continuous_induced_rng.2 (continuous_pi fun γ => ?_)
    exact (continuous_fst.mul ((continuous_apply γ).comp ((continuous_induced_dom
      (f := fun φ : π →* G => (φ : π → G))).comp (continuous_subtype_val.comp
        continuous_snd)))).mul continuous_fst.inv
  have : T2Space (π →* G) :=
    IsEmbedding.t2Space ⟨⟨rfl⟩, DFunLike.coe_injective (F := π →* G)⟩
  exact isProperMap_of_comp_of_t2 hc continuous_snd isProperMap_snd_of_compactSpace

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G]

omit [FiniteDimensional ℝ E] in
include E in
/-- **Openness**: in a compact Lie group, connected or not, the representations with centraliser
equal to the centre form an open set. -/
theorem isOpen_centralLocus_of_compact (π : Type*) [Group π] :
    IsOpen[homTopology π G] (centralLocus π G) := by
  obtain ⟨d, ρ, hρ, hker⟩ := LieGroup.exists_rep_ker_eq_center E G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let _ := homTopology π G
  have hev : ∀ γ : π, Continuous fun φ : π →* G => φ γ := fun γ =>
    (continuous_apply γ).comp continuous_induced_dom
  set K : Set G := {k | 1 / 2 ≤ ‖ρ k - 1‖}
  have hK : IsCompact K :=
    (isClosed_le continuous_const (hρ.sub continuous_const).norm).isCompact
  set C : Set ((π →* G) × G) := {x | ∀ γ, x.2 * x.1 γ = x.1 γ * x.2}
  have hC : IsClosed C := by
    simp only [C, Set.ofPred_forall]
    exact isClosed_iInter fun γ => isClosed_eq (continuous_snd.mul ((hev γ).comp continuous_fst))
      (((hev γ).comp continuous_fst).mul continuous_snd)
  have hfix : ∀ (φ : π →* G) (h : G),
      (MulAut.conj h).toMonoidHom.comp φ = φ ↔ ∀ γ, h * φ γ = φ γ * h := fun φ h => by
    simp [MonoidHom.ext_iff, mul_inv_eq_iff_eq_mul]
  refine isOpen_iff_mem_nhds.2 fun φ hφ => ?_
  obtain ⟨u, v, hu, -, hφu, hKv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := φ)) hK
    hC.isOpen_compl (by
      rintro ⟨ψ, k⟩ ⟨hψ, hk⟩ hmem
      cases Set.mem_singleton_iff.1 hψ
      have h1 : ρ k = 1 := (hker k).2 (hφ k ((hfix _ k).2 hmem))
      have hk' : (1 / 2 : ℝ) ≤ ‖ρ k - 1‖ := hk
      rw [h1] at hk'
      rw [sub_self, norm_zero] at hk'
      norm_num at hk')
  refine mem_of_superset (hu.mem_nhds (hφu rfl)) fun ψ hψ k hk => (hker k).1 ?_
  refine eq_one_of_forall_norm_pow_sub_one_lt_half fun j => ?_
  rw [← map_pow]
  by_contra hj
  exact huv (Set.mk_mem_prod hψ (hKv (not_lt.1 hj)))
    fun γ => ((show Commute k (ψ γ) from (hfix ψ k).1 hk γ).pow_left j).eq

/-- **The infinitesimal centraliser** of a representation with centraliser equal to the centre is
the space of the vectors fixed by all of `Ad G`. -/
theorem forall_chartAd_apply_eq_iff_of_mem_centralLocus {π : Type*} [Group π] {φ : π →* G}
    (hφ : φ ∈ centralLocus π G) (X : E) :
    (∀ γ, chartAd 𝓘(ℝ, E) (φ γ) X = X) ↔ ∀ g : G, chartAd 𝓘(ℝ, E) g X = X :=
  ⟨fun h => LieGroup.chartAd_eq_self_of_centraliser_subset_center (s := range φ)
    (fun k hk => hφ k <| MonoidHom.ext fun γ => mul_inv_eq_iff_eq_mul.2 (hk _ ⟨γ, rfl⟩))
    (by rintro _ ⟨γ, rfl⟩; exact h γ), fun h γ => h _⟩

end Goldman
