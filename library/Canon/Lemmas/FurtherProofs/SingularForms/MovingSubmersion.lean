/-
Isotopies along paths of submersions.
-/
import Canon.Lemmas.Manifold.GrayStability.Flow
import Canon.Lemmas.Manifold.LevelFamily
import Canon.Lemmas.Manifold.RegularLevelTube.Fields

/-!
# Isotopies along paths of submersions

Let `H t` be a path of functions on a closed manifold which are submersions at the points of a
closed set `K`.  Near `K` there is a field `V t` along which `H t` is constant in `t`.  Its flow is
an isotopy that carries `H 0` to `H 1` near `K`, and it keeps every point at which the path is
constant.

## Main results

* `Manifold.exists_field_mfderiv_path_eq_zero`: the field.
* `Manifold.exists_isotopy_of_path`: the isotopy of a path.
* `Manifold.exists_isotopy_comp_eq`: the isotopy between two functions which agree on a set.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Manifold

section Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The points at which the differentials of `j` smooth functions are jointly onto form an open
set. -/
theorem isOpen_setOf_mfderiv_surjective {j : ℕ} {f : Fin j → M → ℝ}
    (hf : ∀ l, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f l)) :
    IsOpen {x | ∀ w : Fin j → ℝ, ∃ v : TangentSpace I x,
      ∀ l, mfderiv I 𝓘(ℝ, ℝ) (f l) x v = w l} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨U, hU, hZ⟩ := exists_local_fields_mfderiv_eq_single hf hx
  choose Z hZ' hZ using hZ
  filter_upwards [hU] with y hy w
  refine ⟨∑ i, w i • Z i y, fun l => ?_⟩
  have h (i : Fin j) : mfderiv I 𝓘(ℝ, ℝ) (f l) y (w i • Z i y) =
      (w i * (Pi.single i 1 : Fin j → ℝ) l : ℝ) := by
    rw [map_smul, hZ i y hy l]
    rfl
  have h' : ∑ i, w i * (Pi.single i 1 : Fin j → ℝ) l = w l := by simp [Pi.single_apply]
  rw [map_sum]
  exact (Finset.sum_congr rfl fun i _ => h i).trans h'

variable [T2Space M] [SigmaCompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ F] in
/-- The differential of a path of functions. -/
theorem mfderiv_path_apply {G : ℝ × M → F} (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) ∞ G)
    (p : ℝ × M) (c : ℝ) (u : E) :
    (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) G p ((c, u) : ℝ × E) : F) =
      c • deriv (fun s => G (s, p.2)) p.1 +
        (by exact mfderiv I 𝓘(ℝ, F) (fun y => G (p.1, y)) p.2 u : F) := by
  refine (mfderiv_prod_eq_add_apply (hG.mdifferentiable (by simp) p)).trans ?_
  have h : fderiv ℝ (fun s => G (s, p.2)) p.1 c = c • deriv (fun s => G (s, p.2)) p.1 :=
    fderiv_eq_smul_deriv c
  rw [← h, mfderiv_eq_fderiv]
  rfl

/-- A path of functions `G t` which are submersions at the points of a compact set is constant near
this set along a field, which vanishes where the path is constant. -/
theorem exists_field_mfderiv_path_eq_zero {G : ℝ × M → F}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) ∞ G) {K O : Set M} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) (hs : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1,
      Surjective (mfderiv I 𝓘(ℝ, F) (fun y => G (t, y)) x)) :
    ∃ V : ℝ → M → E, ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
        (fun p : ℝ × M => (⟨p.2, V p.1 p.2⟩ : TangentBundle I M)) ∧
      (∀ t x, x ∉ O ∨ deriv (fun s => G (s, x)) t = 0 → V t x = 0) ∧
      ∃ U, IsOpen U ∧ K ⊆ U ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U,
        mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) G (t, x) ((1 : ℝ), V t x) = 0 := by
  set b := Module.finBasis ℝ F
  set k := Module.finrank ℝ F
  let ℓ : Fin k → F →L[ℝ] ℝ := fun l => LinearMap.toContinuousLinearMap (b.coord l)
  let f : Fin (k + 1) → ℝ × M → ℝ := Fin.cons Prod.fst fun l p => ℓ l (G p)
  have hf (l) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (f l) := by
    refine Fin.cases ?_ (fun l => ?_) l
    · exact contMDiff_fst
    · exact (ℓ l).contMDiff.comp hG
  -- the differentials are jointly onto near the compact set
  have hd (l) (p : ℝ × M) (v : ℝ × E) :
      (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (f l.succ) p v : ℝ) =
        ℓ l (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) G p v) := by
    have h := mfderiv_comp p ((ℓ l).mdifferentiableAt (x := G p)) (hG.mdifferentiable (by simp) p)
    rw [(ℓ l).mfderiv_eq] at h
    exact DFunLike.congr_fun h v
  have hd0 (p : ℝ × M) (v : ℝ × E) :
      (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (f 0) p v : ℝ) = v.1 := by
    have h := mfderiv_fst (I := 𝓘(ℝ, ℝ)) (I' := I) (x := p)
    exact DFunLike.congr_fun h v
  have hR : Icc (0 : ℝ) 1 ×ˢ K ⊆ {p | ∀ w : Fin (k + 1) → ℝ,
      ∃ v : TangentSpace (𝓘(ℝ, ℝ).prod I) p,
        ∀ l, mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (f l) p v = w l} := fun p hp w => by
    obtain ⟨u, hu⟩ : ∃ u : E, (mfderiv I 𝓘(ℝ, F) (fun y => G (p.1, y)) p.2 u : F) =
        b.equivFun.symm (fun l => w l.succ) - w 0 • deriv (fun s => G (s, p.2)) p.1 :=
      hs p.2 hp.2 p.1 hp.1 _
    refine ⟨((w 0, u) : ℝ × E), fun l => ?_⟩
    refine Fin.cases ?_ (fun l => ?_) l
    · exact hd0 p (w 0, u)
    · refine (hd l p (w 0, u)).trans ?_
      rw [mfderiv_path_apply hG p, hu]
      simp [ℓ, Finsupp.single_apply]
      rfl
  obtain ⟨A, B, -, hB, hA, hKB, hAB⟩ :=
    generalized_tube_lemma isCompact_Icc hK (isOpen_setOf_mfderiv_surjective hf) hR
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK (hB.inter hO) (subset_inter hKB hKO)
  obtain ⟨L', hL', hLL', hLO'⟩ := exists_compact_between hL (hB.inter hO) hLO
  obtain ⟨ρ, hρ1, hρ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞)) hL.isClosed hLL'
  -- the dual fields
  choose X hX hXf using exists_fields_mfderiv_eq_single hf (isClosed_Icc.prod hL.isClosed)
    fun p (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ L) w => hAB ⟨hA hp.1, (hLO hp.2).1⟩ w
  let c : Fin k → ℝ × M → ℝ := fun l p =>
    mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (f l.succ) p ((1 : ℝ), (0 : E))
  have hc (l) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (c l) :=
    contMDiffOn_univ.1 (contMDiffOn_mfderiv_apply_field (hf l.succ) contMDiff_timeField.contMDiffOn)
  have hc0 (l) (p : ℝ × M) : c l p = ℓ l (deriv (fun s => G (s, p.2)) p.1) :=
    (hd l p (1, 0)).trans (congrArg (ℓ l) ((mfderiv_path_apply hG p 1 0).trans
      ((congrArg₂ (· + ·) (one_smul ℝ _) (map_zero _)).trans (add_zero _))))
  let Y : (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) p := fun p =>
    ∑ l, (-(ρ p.2 * c l p)) • X l.succ p
  have hY : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      fun p => (⟨p, Y p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M)) :=
    ContMDiff.sum_section fun l _ =>
      ((ρ.contMDiff.comp contMDiff_snd).mul (hc l)).neg.smul_section (hX l.succ)
  refine ⟨fun t x => (Y (t, x) : ℝ × E).2,
    contMDiff_snd.comp (contMDiff_equivTangentBundleProd.comp hY), fun t x hx => ?_,
    interior L, isOpen_interior, hKL, fun t ht x hx => ?_⟩
  · have h (l) : ρ x * c l (t, x) = 0 := by
      rcases hx with hx | hx
      · rw [hρ0 x fun h => hx (hLO' h).2, zero_mul]
      · rw [hc0, hx, map_zero, mul_zero]
    have h0 : Y (t, x) = 0 := Finset.sum_eq_zero fun l _ => by
      rw [show ρ (t, x).2 * c l (t, x) = 0 from h l, neg_zero, zero_smul]
    exact congrArg Prod.snd h0
  · have hp : (t, x) ∈ Icc (0 : ℝ) 1 ×ˢ L := ⟨ht, interior_subset hx⟩
    have hYf (i : Fin (k + 1)) :
        (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (f i) (t, x) (Y (t, x)) : ℝ) =
          ∑ l : Fin k, -c l (t, x) * (Pi.single l.succ 1 : Fin (k + 1) → ℝ) i := by
      refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
      rw [map_smul, hXf l.succ _ hp i, hρ1.self_of_nhdsSet x hp.2, one_mul]
      rfl
    suffices h : ∀ y : ℝ × E, (∀ i : Fin (k + 1),
        (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (f i) (t, x) y : ℝ) =
          ∑ l : Fin k, -c l (t, x) * (Pi.single l.succ 1 : Fin (k + 1) → ℝ) i) →
        (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) G (t, x) ((1, y.2) : ℝ × E) : F) = 0 from
      h (Y (t, x)) hYf
    intro y hy
    have h0 : ∑ l : Fin k, -c l (t, x) * (Pi.single l.succ 1 : Fin (k + 1) → ℝ) 0 = 0 := by simp
    have hy1 : y.1 = 0 := (hd0 (t, x) y).symm.trans ((hy 0).trans h0)
    refine b.ext_elem fun l => ?_
    have h1 : ∑ i : Fin k, -c i (t, x) * (Pi.single i.succ 1 : Fin (k + 1) → ℝ) l.succ =
        -c l (t, x) := by
      simp [Pi.single_apply]
    refine (hd l (t, x) (1, y.2)).symm.trans ?_
    rw [show (1, y.2) = (1, 0) + y from Prod.ext (by simp [hy1]) (by simp)]
    refine (map_add _ _ _).trans ?_
    refine (congrArg (c l (t, x) + ·) ((hy l.succ).trans h1)).trans ((add_neg_cancel _).trans ?_)
    exact (DFunLike.congr_fun (map_zero b.repr) l).symm

end Field

section Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- A point at which a field which depends on the time vanishes at all times does not move. -/
theorem eq_of_forall_velocity_eq_zero {V : ℝ → M → E}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).tangent) ∞
      fun p : ℝ × M => (⟨p.2, V p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) M)) {γ : ℝ → M} {a b t₀ : ℝ}
    (hγ : ∀ s ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V s (γ s)))) (ht₀ : t₀ ∈ Ioo a b) (h0 : ∀ t, V t (γ t₀) = 0)
    {t : ℝ} (ht : t ∈ Ioo a b) : γ t = γ t₀ := by
  let W : (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) p := fun p => ((1 : ℝ), V p.1 p.2)
  have hW : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).tangent ∞
      (fun p => (⟨p, W p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ℝ × M))) := by
    have h0 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).tangent) ∞
        fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    exact (contMDiff_equivTangentBundleProd_symm.comp ((h0.comp contMDiff_fst).prodMk hV) :)
  have h (δ : ℝ → M) (hδ : ∀ s ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) δ s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V s (δ s)))) :
      IsMIntegralCurveOn (fun s => (s, δ s)) W (Ioo a b) := fun s hs => by
    have := (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) s).prodMk (hδ s hs)
    refine (this.congr_mfderiv ?_).hasMFDerivWithinAt
    refine ContinuousLinearMap.ext fun c : ℝ => ?_
    exact Prod.ext (mul_one c).symm rfl
  have := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ht₀ (hW.of_le (by simp)) (h γ hγ)
    (h (fun _ => γ t₀) fun s hs => (hasMFDerivAt_const _ _).congr_mfderiv (by
      rw [h0]
      exact (ContinuousLinearMap.ext fun c : ℝ => (smul_zero c).symm))) rfl ht
  exact congrArg Prod.snd this

variable [FiniteDimensional ℝ E] [CompactSpace M] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Isotopies follow paths of submersions.**  Let `H t` be a path of functions which are
submersions at the points of the closed set `K`, and constant on the part of `S` near `K`.  An
isotopy which keeps the points of `S` carries `H 0` to `H 1` near `K`. -/
theorem exists_isotopy_of_path {H : ℝ × M → F}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ H) {K S : Set M} (hK : IsClosed K)
    (hKS : K ⊆ S)
    (hc : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ S → ∀ t ∈ Icc (0 : ℝ) 1, H (t, y) = H (0, y))
    (hs : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1,
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (fun y => H (t, y)) x)) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ ∧
      (∀ t, ∀ x ∈ S, ψ t x = x) ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, H (1, ψ 1 y) = H (0, y) := by
  have hσ (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let G : ℝ × M → F := fun p => H (Real.smoothTransition p.1, p.2)
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ G :=
    hH.comp (((Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)
  obtain ⟨V, hV, hV0, U, hU, hKU, hVU⟩ := exists_field_mfderiv_path_eq_zero hG hK.isCompact
    isOpen_interior (fun x hx => mem_interior_iff_mem_nhds.2 (hc x hx))
    fun x hx t _ => hs x hx _ (hσ t)
  have hVS (x) (hx : x ∈ S) (t) : V t x = 0 := by
    refine hV0 t x (or_iff_not_imp_left.2 fun h => ?_)
    have h := interior_subset (not_not.1 h) hx
    rw [show (fun s => G (s, x)) = fun _ => H (0, x) from funext fun s => h _ (hσ s), deriv_const]
  obtain ⟨φ, hφ, hφ0, hφV, ψ, hψ, hψφ⟩ := GrayTrick.exists_flow hV fun t ht x => by
    have h : (fun s => G (s, x)) =ᶠ[𝓝 t] fun _ => G (t, x) := by
      rcases not_and_or.1 ht with ht | ht
      · filter_upwards [Iio_mem_nhds (not_le.1 ht)] with s hs
        simp only [G, Real.smoothTransition.zero_of_nonpos (le_of_lt hs),
          Real.smoothTransition.zero_of_nonpos (not_le.1 ht).le]
      · filter_upwards [Ioi_mem_nhds (not_le.1 ht)] with s hs
        simp only [G, Real.smoothTransition.one_of_one_le (le_of_lt hs),
          Real.smoothTransition.one_of_one_le (not_le.1 ht).le]
    exact hV0 t x (.inr (h.deriv_eq.trans (deriv_const _ _)))
  have hφS (x) (hx : x ∈ S) (t) (ht : t ∈ Icc (0 : ℝ) 1) : φ t x = x := by
    have h := eq_of_forall_velocity_eq_zero hV (γ := fun s => φ s x) (fun s hs => hφV s hs x)
      (t₀ := 0) (by norm_num) (fun t => by rw [hφ0, hVS x hx]) (t := t)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [hφ0] at h
  refine ⟨ψ, hψ, fun t x hx => (hψφ t x).trans (hφS x hx _ (hσ t)), fun x hx => ?_⟩
  have hev : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, φ t y ∈ U :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      (hφ.continuous.comp continuous_swap).continuousAt.eventually_mem
        (hU.mem_nhds (show φ t x ∈ U from (hφS x (hKS hx) t ht).symm ▸ hKU hx))
  filter_upwards [hev] with y hy
  have hd (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun s => G (s, φ s y)) 0 t := by
    have h1 := (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).prodMk
      (hφV t ⟨by linarith [ht.1], by linarith [ht.2]⟩ y)
    have h2 := (hG.mdifferentiable (by simp) (t, φ t y)).hasMFDerivAt.comp t h1
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun s => G (s, φ s y)) t (0 : ℝ →L[ℝ] F) := by
      refine h2.congr_mfderiv (ContinuousLinearMap.ext fun c : ℝ => ?_)
      have h : ((c, c • V t (φ t y)) : ℝ × E) = c • ((1 : ℝ), V t (φ t y)) :=
        Prod.ext (mul_one c).symm rfl
      refine (congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) G (t, φ t y)) h).trans ?_
      refine (map_smul _ _ _).trans ?_
      exact (congrArg (c • ·) (hVU t ht _ (hy t ht))).trans (smul_zero c)
    have h4 : HasFDerivAt (fun s => G (s, φ s y)) (0 : ℝ →L[ℝ] F) t := h3.hasFDerivAt
    exact h4.hasDerivAt
  have h := constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  simpa [G, hψφ, hφ0] using h

/-- **Functions which agree on a set, with a segment of submersions between them, are isotopic.**
Let `f` and `g` agree on the part of `S` near the closed subset `K`, and let all the functions of
the segment from `f` to `g` be submersions at the points of `K`.  An isotopy which keeps the points
of `S` carries `f` to `g` near `K`. -/
theorem exists_isotopy_comp_eq {f g : M → F} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g) {K S : Set M} (hK : IsClosed K) (hKS : K ⊆ S)
    (hfg : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ S → f y = g y)
    (hs : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1,
      Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (fun y => (1 - s) • f y + s • g y) x)) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ ∧
      (∀ t, ∀ x ∈ S, ψ t x = x) ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, g (ψ 1 y) = f y := by
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞
      fun p : ℝ × M => (1 - p.1) • f p.2 + p.1 • g p.2 :=
    ((contMDiff_const.sub contMDiff_fst).smul (hf.comp contMDiff_snd)).add
      (contMDiff_fst.smul (hg.comp contMDiff_snd))
  obtain ⟨ψ, hψ, hψS, hψK⟩ := exists_isotopy_of_path hH hK hKS (fun x hx => (hfg x hx).mono
    fun y hy hyS t _ => by simp [hy hyS, ← add_smul]) hs
  exact ⟨ψ, hψ, hψS, fun x hx => (hψK x hx).mono fun y hy => by simpa using hy⟩

end Isotopy

end Manifold
