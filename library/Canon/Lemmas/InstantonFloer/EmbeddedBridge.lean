/-
Small meridian circles at a point where a sphere crosses a curve once.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.Homotopy.Contractible

/-!
# Embedded bridges

Let a closed set `K` of a real vector space be a curve `γ` near the point `γ 0`, and let a sphere
meet `K` only at that point, transversely to the curve.  Then every small circle about the curve
is null-homotopic in the complement of `K`: it can be pushed onto the sphere, where the point of
`K` is missing, and a sphere without a point is contractible.  In particular every homomorphism
on the fundamental group of the complement kills these circles, so no representation can send
them to elements of order two.  This is the reason for which the instanton homology of a web with
an embedded bridge has no generators.

## Main results

* `InstantonFloer.EmbeddedBridge.eventually_segment_notMem`: the straight homotopy between a
  small circle on a transverse surface and a small circle in a plane avoids `K`.
* `InstantonFloer.EmbeddedBridge.eventually_nullhomotopic_circle`: the small circles of every
  plane transverse to the curve are null-homotopic in the complement of `K`.
* `InstantonFloer.EmbeddedBridge.eventually_map_fundamentalGroup_eq_one`: they give the neutral
  element of the fundamental group of the complement.
-/

open Filter Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer

namespace EmbeddedBridge

section Segment

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : P → E} {L : P →L[ℝ] E} {K : Set E} {γ : ℝ → E} {τ : E}

/-- Near a point where a curve crosses the differentiable map `g` transversely, the straight
segments from the small sphere `g (r • u)` to the small sphere of a plane sheared along the
curve do not meet the curve. -/
theorem eventually_segment_notMem (hg : HasFDerivAt g L 0) (hγ : HasDerivAt γ τ 0)
    (hγ0 : γ 0 = g 0)
    (hK : ∀ ε > 0, ∀ᶠ y in 𝓝 (g 0), y ∈ K → ∃ t : ℝ, |t| < ε ∧ γ t = y)
    (hind : Function.Injective (L.coprod (ContinuousLinearMap.toSpanSingleton ℝ τ)))
    (a : P →L[ℝ] ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u : P, ‖u‖ = 1 → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • g (r • u) + s • (g 0 + r • (L u + a u • τ)) ∉ K := by
  obtain ⟨C, hC, hanti⟩ := LinearMap.exists_antilipschitzWith
    (L.coprod (ContinuousLinearMap.toSpanSingleton ℝ τ) : P × ℝ →ₗ[ℝ] E)
    (LinearMap.ker_eq_bot.2 hind)
  have hC' : (0 : ℝ) < C := NNReal.coe_pos.2 hC
  set ε : ℝ := (2 * C * (2 + ‖a‖))⁻¹ with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hδt⟩ := Metric.eventually_nhds_iff.1 (hγ.isLittleO.def hε)
  obtain ⟨η, hη, hηy⟩ := Metric.eventually_nhds_iff.1 (hK δ hδ)
  obtain ⟨ρ, hρ, hρu⟩ := Metric.eventually_nhds_iff.1 (hg.isLittleO.def hε)
  set B : ℝ := ε + (‖L‖ + ‖a‖ * ‖τ‖) + 1 with hBdef
  have hB : 0 < B := by positivity
  filter_upwards [Ioo_mem_nhdsGT (lt_min hρ (div_pos hη hB))] with r hr u hu s hs hmem
  obtain ⟨hr0, hr1⟩ := hr
  rw [lt_min_iff] at hr1
  set o : E := g (r • u) - g 0 - r • L u with hodef
  have ho : ‖o‖ ≤ ε * r := by
    have h := hρu (y := r • u) (by
      rw [dist_zero_right, norm_smul, hu, mul_one, Real.norm_of_nonneg hr0.le]
      exact hr1.1)
    simpa [hodef, norm_smul, hu, abs_of_pos hr0] using h
  have hau : |a u| ≤ ‖a‖ := by simpa [hu] using a.le_opNorm u
  have hs1 : |1 - s| ≤ 1 := abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hsabs : |s| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], hs.2⟩
  set z : E := (1 - s) • g (r • u) + s • (g 0 + r • (L u + a u • τ)) with hzdef
  have hz : z - g 0 = r • L u + (s * r * a u) • τ + (1 - s) • o := by
    rw [hzdef, hodef]
    module
  have hzd : dist z (g 0) < η := by
    rw [dist_eq_norm, hz]
    calc ‖r • L u + (s * r * a u) • τ + (1 - s) • o‖
        ≤ ‖r • L u‖ + ‖(s * r * a u) • τ‖ + ‖(1 - s) • o‖ := norm_add₃_le
      _ ≤ r * ‖L‖ + r * (‖a‖ * ‖τ‖) + ε * r := by
          gcongr
          · rw [norm_smul, Real.norm_of_nonneg hr0.le]
            gcongr
            simpa [hu] using L.le_opNorm u
          · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr0]
            calc |s| * r * |a u| * ‖τ‖ ≤ 1 * r * ‖a‖ * ‖τ‖ := by gcongr
              _ = r * (‖a‖ * ‖τ‖) := by ring
          · rw [norm_smul, Real.norm_eq_abs]
            exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans ho
      _ < η := by
          have : r * B < η := by rw [← lt_div_iff₀ hB]; exact hr1.2
          rw [hBdef] at this
          nlinarith
  obtain ⟨t, ht, htz⟩ := hηy hzd hmem
  have htτ : ‖γ t - γ 0 - t • τ‖ ≤ ε * |t| := by
    have h := hδt (y := t) (by rwa [Real.dist_eq, sub_zero])
    simpa [Real.norm_eq_abs] using h
  set q : P × ℝ := (r • u, s * r * a u - t) with hqdef
  have hq : ‖(L.coprod (ContinuousLinearMap.toSpanSingleton ℝ τ)) q‖ ≤ ε * |t| + ε * r := by
    have heq : (L.coprod (ContinuousLinearMap.toSpanSingleton ℝ τ)) q
        = (γ t - γ 0 - t • τ) - (1 - s) • o := by
      simp only [hqdef, ContinuousLinearMap.coprod_apply, map_smul,
        ContinuousLinearMap.toSpanSingleton_apply, htz, hγ0, hz, sub_smul]
      module
    rw [heq]
    refine (norm_sub_le _ _).trans (add_le_add htτ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans ho
  have hqC : ‖q‖ ≤ C * ‖(L.coprod (ContinuousLinearMap.toSpanSingleton ℝ τ)) q‖ := by
    simpa using hanti.le_mul_norm (map_zero _) q
  have hm1 : r ≤ ‖q‖ := by
    refine le_trans ?_ (norm_fst_le q)
    rw [hqdef, norm_smul, hu, mul_one, Real.norm_of_nonneg hr0.le]
  have hm2 : |s * r * a u - t| ≤ ‖q‖ := norm_snd_le q
  have ht' : |t| ≤ ‖q‖ * (1 + ‖a‖) := by
    have h3 : |s * r * a u| ≤ r * ‖a‖ := by
      rw [abs_mul, abs_mul, abs_of_pos hr0]
      calc |s| * r * |a u| ≤ 1 * r * ‖a‖ := by gcongr
        _ = r * ‖a‖ := by ring
    calc |t| = |s * r * a u - (s * r * a u - t)| := by rw [sub_sub_cancel]
      _ ≤ |s * r * a u| + |s * r * a u - t| := abs_sub _ _
      _ ≤ r * ‖a‖ + ‖q‖ := add_le_add h3 hm2
      _ ≤ ‖q‖ * ‖a‖ + ‖q‖ := by gcongr
      _ = ‖q‖ * (1 + ‖a‖) := by ring
  have hkey : ‖q‖ ≤ C * (ε * (‖q‖ * (2 + ‖a‖))) := by
    refine hqC.trans (mul_le_mul_of_nonneg_left (hq.trans ?_) hC'.le)
    nlinarith
  have hhalf : C * (ε * (‖q‖ * (2 + ‖a‖))) = ‖q‖ / 2 := by
    rw [hεdef]
    field_simp
  linarith

end Segment

section Circle

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : P → E} {L : P →L[ℝ] E} {K : Set E} {γ : ℝ → E} {τ : E}

/-- If the punctured plane maps null-homotopically into the complement of `K` by a map `g` that
crosses the curve transversely at the puncture, then so do the small spheres of the tangent
plane sheared along the curve. -/
theorem eventually_nullhomotopic_of_puncture (hg : HasFDerivAt g L 0) (hγ : HasDerivAt γ τ 0)
    (hγ0 : γ 0 = g 0)
    (hK : ∀ ε > 0, ∀ᶠ y in 𝓝 (g 0), y ∈ K → ∃ t : ℝ, |t| < ε ∧ γ t = y)
    (hind : Function.Injective (L.coprod (ContinuousLinearMap.toSpanSingleton ℝ τ)))
    (a : P →L[ℝ] ℝ) (hgc : Continuous g) (q : C({u : P // u ≠ 0}, (Kᶜ : Set E)))
    (hq : ∀ u, (q u : E) = g u) (hqn : q.Nullhomotopic) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c : C(sphere (0 : P) 1, (Kᶜ : Set E)),
      (∀ u, (c u : E) = g 0 + r • (L u + a u • τ)) → c.Nullhomotopic := by
  filter_upwards [eventually_segment_notMem hg hγ hγ0 hK hind a, self_mem_nhdsWithin]
    with r hr (hr0 : 0 < r) c hc
  have hne : ∀ u : sphere (0 : P) 1, r • (u : P) ≠ 0 := fun u =>
    smul_ne_zero hr0.ne' (ne_zero_of_mem_unit_sphere u)
  let ι : C(sphere (0 : P) 1, {u : P // u ≠ 0}) := ⟨fun u => ⟨r • (u : P), hne u⟩, by fun_prop⟩
  have H : (q.comp ι).Homotopic c :=
    ⟨{ toFun := fun p => ⟨(1 - (p.1 : ℝ)) • g (r • (p.2 : P))
          + (p.1 : ℝ) • (g 0 + r • (L (p.2 : P) + a (p.2 : P) • τ)),
          hr _ (norm_eq_of_mem_sphere p.2) _ p.1.2⟩
       continuous_toFun := by fun_prop
       map_zero_left := fun u => Subtype.ext (by simp [ι, hq])
       map_one_left := fun u => Subtype.ext (by simp [hc]) }⟩
  obtain ⟨y, hy⟩ := hqn.comp_left ι
  exact ⟨y, H.symm.trans hy⟩

end Circle

section Sphere

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The complement of a point of a sphere is contractible. -/
theorem contractibleSpace_sphere_compl_singleton
    (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ContractibleSpace ({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  refine Homeomorph.contractibleSpace (Y := EuclideanSpace ℝ (Fin n))
    ((Homeomorph.setCongr (stereographic'_source p).symm).trans
      ((stereographic' n p).toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic'_target p)).trans (Homeomorph.Set.univ _))))

variable {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → E}
  {p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} {K : Set E} {γ : ℝ → E} {τ : E}

/-- If a sphere meets `K` only at the point `f p`, where `K` is the curve `γ` crossing the sphere
transversely, then the small spheres of every hyperplane transverse to the curve are
null-homotopic in the complement of `K`. -/
theorem eventually_nullhomotopic_circle (hE : Module.finrank ℝ E = n + 1) (hf : Continuous f)
    (hfd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) f p) (hfK : ∀ x, f x ∈ K → x = p)
    (hγ : HasDerivAt γ τ 0) (hγ0 : γ 0 = f p)
    (hK : ∀ ε > 0, ∀ᶠ y in 𝓝 (f p), y ∈ K → ∃ t : ℝ, |t| < ε ∧ γ t = y)
    (htrans : Function.Injective
      (((mfderiv (𝓡 n) 𝓘(ℝ, E) f p : EuclideanSpace ℝ (Fin n) →L[ℝ] E)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ τ)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
    (hA : Function.Injective (A.coprod (ContinuousLinearMap.toSpanSingleton ℝ τ))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (Kᶜ : Set E)),
      (∀ u, (c u : E) = f p + r • A u) → c.Nullhomotopic := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] E := mfderiv (𝓡 n) 𝓘(ℝ, E) f p with hL
  set Φ := L.coprod (ContinuousLinearMap.toSpanSingleton ℝ τ) with hΦ
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × ℝ) = Module.finrank ℝ E := by
    simp [hE]
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ.toLinearMap) hdim).1 htrans
  let e : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective Φ.toLinearMap ⟨htrans, hsurj⟩).toContinuousLinearEquiv
  let Mlin := (ContinuousLinearMap.fst ℝ _ ℝ).comp (e.symm.toContinuousLinearMap.comp A)
  let a : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp (e.symm.toContinuousLinearMap.comp A)
  have hAe : ∀ u, A u = L (Mlin u) + a u • τ := fun u => by
    show A u = Φ (e.symm (A u))
    exact (e.apply_symm_apply (A u)).symm
  have hM : Function.Injective Mlin := by
    refine (injective_iff_map_eq_zero Mlin).2 fun u hu => ?_
    have h : A.coprod (ContinuousLinearMap.toSpanSingleton ℝ τ) (u, -a u) = 0 := by
      simp [hAe u, hu]
    exact congrArg Prod.fst (hA (h.trans (map_zero _).symm))
  let σ := (chartAt (EuclideanSpace ℝ (Fin n)) p).symm
  have hσsrc : σ.source = univ := stereographic'_target (-p)
  have hσc : Continuous σ := by
    rw [← continuousOn_univ, ← hσsrc]
    exact σ.continuousOn
  have hσinj : Function.Injective σ := injOn_univ.1 (hσsrc ▸ σ.injOn)
  have hp0 : chartAt (EuclideanSpace ℝ (Fin n)) p p = 0 := by
    change stereographic' n (-p) p = 0
    have h := stereographic_apply_neg (-p)
    rw [neg_neg] at h
    simp only [stereographic', OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    erw [h]
    exact (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
      (ne_zero_of_mem_unit_sphere (-p))).repr.map_zero
  have hσ0 : σ 0 = p := by
    rw [← hp0]
    exact OpenPartialHomeomorph.left_inv _ (mem_chart_source _ p)
  have hg : HasFDerivAt (f ∘ σ) L 0 := by
    have h := hfd.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps] at h
    rw [hp0] at h
    exact hasFDerivWithinAt_univ.1 h
  have hgM : HasFDerivAt (f ∘ σ ∘ Mlin) (L.comp Mlin) 0 := by
    have hg' : HasFDerivAt (f ∘ σ) L (Mlin 0) := by rwa [map_zero]
    exact hg'.comp 0 Mlin.hasFDerivAt
  have hg0 : (f ∘ σ ∘ Mlin) 0 = f p := by simp [hσ0]
  have hind : Function.Injective
      ((L.comp Mlin).coprod (ContinuousLinearMap.toSpanSingleton ℝ τ)) := fun x y hxy => by
    have h : (Mlin x.1, x.2) = (Mlin y.1, y.2) := htrans hxy
    exact Prod.ext (hM (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  have hne : ∀ u : {u : EuclideanSpace ℝ (Fin n) // u ≠ 0}, σ (Mlin u) ≠ p := fun u h =>
    u.2 (hM (by rw [map_zero]; exact hσinj (h.trans hσ0.symm)))
  have hnm : ∀ x : ({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)),
      f x ∈ Kᶜ := fun x h => x.2 (hfK _ h)
  have := contractibleSpace_sphere_compl_singleton p
  let F : C(({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)), (Kᶜ : Set E)) :=
    ⟨fun x => ⟨f x, hnm x⟩, by fun_prop⟩
  let j : C({u : EuclideanSpace ℝ (Fin n) // u ≠ 0},
      ({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))) :=
    ⟨fun u => ⟨σ (Mlin u), hne u⟩, by fun_prop⟩
  have hqn : (F.comp j).Nullhomotopic :=
    (((id_nullhomotopic _).comp_right F).comp_left j)
  filter_upwards [eventually_nullhomotopic_of_puncture hgM hγ (hγ0.trans hg0.symm)
    (by rwa [hg0]) hind a (by fun_prop) (F.comp j) (fun _ => rfl) hqn] with r hr c hc
  refine hr c fun u => ?_
  rw [hc u, hg0, hAe]
  rfl

end Sphere

section FundamentalGroup

open CategoryTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A null-homotopic map induces the trivial map of fundamental groups. -/
theorem fundamentalGroup_map_eq_one {c : C(X, Y)} (hc : c.Nullhomotopic) (x : X)
    (l : FundamentalGroup X x) : FundamentalGroup.map c x l = 1 := by
  obtain ⟨y, ⟨H⟩⟩ := hc
  have h := (FundamentalGroupoidFunctor.homotopicMapsNatIso H).naturality l
  have hconst : (FundamentalGroupoid.map (ContinuousMap.const X y)).map l = 𝟙 _ := by
    induction l using Path.Homotopic.Quotient.ind with
    | mk γ =>
      change Path.Homotopic.Quotient.mk (γ.map (ContinuousMap.const X y).continuous)
        = Path.Homotopic.Quotient.mk (Path.refl y)
      congr 1
  rw [hconst, Category.comp_id] at h
  exact (cancel_mono ((FundamentalGroupoidFunctor.homotopicMapsNatIso H).app
    (FundamentalGroupoid.mk x))).1 (h.trans (Category.id_comp _).symm)

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → E}
  {p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} {K : Set E} {γ : ℝ → E} {τ : E}

/-- At an embedded bridge every homomorphism on the fundamental group of the complement of `K`
kills the small meridians: none can send them to an element of order two. -/
theorem eventually_map_fundamentalGroup_eq_one (hE : Module.finrank ℝ E = n + 1)
    (hf : Continuous f) (hfd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) f p)
    (hfK : ∀ x, f x ∈ K → x = p) (hγ : HasDerivAt γ τ 0) (hγ0 : γ 0 = f p)
    (hK : ∀ ε > 0, ∀ᶠ y in 𝓝 (f p), y ∈ K → ∃ t : ℝ, |t| < ε ∧ γ t = y)
    (htrans : Function.Injective
      (((mfderiv (𝓡 n) 𝓘(ℝ, E) f p : EuclideanSpace ℝ (Fin n) →L[ℝ] E)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ τ)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] E)
    (hA : Function.Injective (A.coprod (ContinuousLinearMap.toSpanSingleton ℝ τ))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (Kᶜ : Set E)),
      (∀ u, (c u : E) = f p + r • A u) → ∀ {G : Type*} [Group G] x
        (ρ : FundamentalGroup (Kᶜ : Set E) (c x) →* G) l,
        ρ (FundamentalGroup.map c x l) = 1 := by
  filter_upwards [eventually_nullhomotopic_circle hE hf hfd hfK hγ hγ0 hK htrans A hA]
    with r hr c hc G _ x ρ l
  rw [fundamentalGroup_map_eq_one (hr c hc) x l, map_one]

end FundamentalGroup

end EmbeddedBridge

end InstantonFloer
