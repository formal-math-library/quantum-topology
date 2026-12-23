import Canon.Bridge.Proofs.Manifold3.SeifertThree.Pants
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Lemmas.FurtherProofs.GraphManifold.Legs
import Canon.Lemmas.Surface.ClosedTypes.FoldedSphere
import Canon.Lemmas.Surface.DiscTheorem

/-!
# Circle bundles over the sphere without two or three discs

An oriented 3-manifold that is a circle bundle over the sphere off two or three discs is a product
there: by the disc theorem the discs can be moved to standard ones, and a circle bundle with
orientable total space is trivial over an annulus and over a pair of pants.

## Main results

* `exists_annulusProduct`: over the sphere off two discs it is a torus times the interval.
* `exists_pantsProduct`: over the sphere off three discs it is the pair of pants times the circle.
-/

universe u

open Topology Manifold3 Metric Set unitInterval Function MarkedSurface
open scoped Manifold OnePoint

namespace FurtherProofs.GraphManifold

/-- The circle that bounds an embedded disc is determined by the open disc. -/
theorem image_sphere_eq {X : Type*} [TopologicalSpace X] [T2Space X] {f : ℂ → X}
    (hf : Continuous f) (hfi : Injective f) :
    f '' sphere 0 1 = closure (f '' ball 0 1) \ f '' ball 0 1 := by
  have h : closure (f '' ball 0 1) = f '' closedBall 0 1 := by
    refine (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image hf).isClosed).antisymm ?_
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact image_closure_subset_closure_image hf
  rw [h, ← image_sdiff hfi, closedBall_sdiff_ball]

/-- Disjoint discs of the sphere can be moved to any other disjoint discs. -/
theorem exists_homeomorph_discs {n : ℕ} {D E : Fin n → ℂ → OnePoint ℂ}
    (hD : ∀ i, IsOpenEmbedding (D i)) (hE : ∀ i, IsOpenEmbedding (E i))
    (hdD : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    (hdE : Pairwise fun i j => Disjoint (E i '' closedBall 0 1) (E j '' closedBall 0 1)) :
    ∃ h : OnePoint ℂ ≃ₜ OnePoint ℂ, (∀ i, h '' (D i '' ball 0 1) = E i '' ball 0 1) ∧
      ∀ i, h '' (D i '' sphere 0 1) = E i '' sphere 0 1 := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hb (F : ℂ → OnePoint ℂ) : (F ∘ e) '' ball 0 1 = F '' ball 0 1 := by
    rw [image_comp, e.image_ball, map_zero]
  have hc (F : ℂ → OnePoint ℂ) : (F ∘ e) '' closedBall 0 1 = F '' closedBall 0 1 := by
    rw [image_comp, e.image_closedBall, map_zero]
  obtain ⟨h, hh, -⟩ := Surface.exists_homeomorph_discs Surface.FoldedSphere.isPlanarAt_onePoint
    (D := fun i => D i ∘ e) (D' := fun i => E i ∘ e)
    (fun i => (hD i).comp e.toHomeomorph.isOpenEmbedding)
    (fun i => (hE i).comp e.toHomeomorph.isOpenEmbedding) (by simpa only [hc] using hdD)
    (by simpa only [hc] using hdE) (P := ∅) (P' := ∅) (by simp) (by simp) rfl
  simp only [hb] at hh
  refine ⟨h, hh, fun i => ?_⟩
  rw [image_sphere_eq (hD i).continuous (hD i).injective, image_sdiff h.injective,
    h.image_closure, hh, image_sphere_eq (hE i).continuous (hE i).injective]

/-- The outside of a disc about `0`, with the point at infinity. -/
noncomputable def outerDisc (z : ℂ) : OnePoint ℂ := sphereInv ((z / 2 : ℂ) : OnePoint ℂ)

/-- The disc of radius `1 / 4` about the point `c` of the plane. -/
noncomputable def roundDisc (c z : ℂ) : OnePoint ℂ := ((c + z / 4 : ℂ) : OnePoint ℂ)

theorem coe_mem_outerDisc {w : ℂ} {s : Set ℂ} :
    (w : OnePoint ℂ) ∈ outerDisc '' s ↔ w ≠ 0 ∧ 2 / w ∈ s := by
  constructor
  · rintro ⟨z, hz, h⟩
    have hz0 : z / 2 ≠ 0 := fun h0 => OnePoint.infty_ne_coe w <| by
      rw [← h, ← sphereInv_zero, ← h0]
      rfl
    obtain rfl : (z / 2)⁻¹ = w := OnePoint.coe_injective ((sphereInv_coe hz0).symm.trans h)
    exact ⟨inv_ne_zero hz0, by simpa [div_mul_cancel₀] using hz⟩
  · rintro ⟨hw, h⟩
    refine ⟨_, h, (sphereInv_coe (by simpa using hw)).trans ?_⟩
    congr 1
    field_simp

theorem coe_mem_roundDisc {c w : ℂ} {s : Set ℂ} :
    (w : OnePoint ℂ) ∈ roundDisc c '' s ↔ 4 * (w - c) ∈ s := by
  constructor
  · rintro ⟨z, hz, h⟩
    obtain rfl : c + z / 4 = w := OnePoint.coe_injective h
    rwa [add_sub_cancel_left, mul_div_cancel₀ _ (by norm_num)]
  · exact fun h => ⟨_, h, by rw [roundDisc]; congr 1; ring⟩

/-- Three discs of the sphere whose complement is the annulus with one hole. -/
noncomputable def standardDisc : Fin 3 → ℂ → OnePoint ℂ :=
  ![outerDisc, roundDisc 0, roundDisc (3 / 4 : ℝ)]

theorem isOpenEmbedding_standardDisc (i : Fin 3) : IsOpenEmbedding (standardDisc i) := by
  have h (c : ℂ) : IsOpenEmbedding (roundDisc c) :=
    OnePoint.isOpenEmbedding_coe.comp (((Homeomorph.mulRight₀ (4⁻¹ : ℂ) (by norm_num)).trans
      (Homeomorph.addLeft c)).isOpenEmbedding)
  fin_cases i
  · exact sphereInv.isOpenEmbedding.comp (OnePoint.isOpenEmbedding_coe.comp
      (Homeomorph.mulRight₀ (2⁻¹ : ℂ) (by norm_num)).isOpenEmbedding)
  · exact h 0
  · exact h _

theorem disjoint_standardDisc : Pairwise fun i j =>
    Disjoint (standardDisc i '' closedBall 0 1) (standardDisc j '' closedBall 0 1) := by
  have hr {c z : ℂ} (hz : z ∈ closedBall 0 1) : ‖c + z / 4 - c‖ ≤ 1 / 4 := by
    rw [add_sub_cancel_left, norm_div, Complex.norm_ofNat]
    linarith [mem_closedBall_zero_iff.1 hz]
  have h0 {c : ℂ} (hc : ‖c‖ ≤ 1) :
      Disjoint (outerDisc '' closedBall 0 1) (roundDisc c '' closedBall 0 1) := by
    rw [disjoint_right]
    rintro _ ⟨z, hz, rfl⟩ h
    obtain ⟨hw, h⟩ := coe_mem_outerDisc.1 h
    rw [mem_closedBall_zero_iff, norm_div, div_le_one (norm_pos_iff.2 hw), Complex.norm_ofNat] at h
    linarith [hr (c := c) hz, norm_sub_norm_le (c + z / 4) c]
  have hc : ‖((3 / 4 : ℝ) : ℂ)‖ = 3 / 4 := by
    rw [Complex.norm_real]
    norm_num
  have h1 : Disjoint (roundDisc 0 '' closedBall 0 1) (roundDisc (3 / 4 : ℝ) '' closedBall 0 1) := by
    rw [disjoint_right]
    rintro _ ⟨z, hz, rfl⟩ h
    have h := coe_mem_roundDisc.1 h
    rw [sub_zero, mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat] at h
    linarith [hr (c := (3 / 4 : ℝ)) hz, norm_sub_norm_le ((3 / 4 : ℝ) : ℂ) ((3 / 4 : ℝ) + z / 4),
      norm_sub_rev ((3 / 4 : ℝ) : ℂ) ((3 / 4 : ℝ) + z / 4)]
  have h2 := h0 (c := (3 / 4 : ℝ)) (by rw [hc]; norm_num)
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij | exact h1 | exact h1.symm | exact h2 | exact h2.symm
    | exact h0 (by simp) | exact (h0 (by simp)).symm

theorem coe_mem_outerDisc_ball {w : ℂ} : (w : OnePoint ℂ) ∈ outerDisc '' ball 0 1 ↔ 2 < ‖w‖ := by
  rw [coe_mem_outerDisc, mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
  constructor
  · rintro ⟨hw, h⟩
    rwa [div_lt_one (norm_pos_iff.2 hw)] at h
  · intro h
    have hw : 0 < ‖w‖ := two_pos.trans h
    exact ⟨norm_pos_iff.1 hw, (div_lt_one hw).2 h⟩

theorem coe_mem_roundDisc_ball {c w : ℂ} :
    (w : OnePoint ℂ) ∈ roundDisc c '' ball 0 1 ↔ ‖w - c‖ < 1 / 4 := by
  rw [coe_mem_roundDisc, mem_ball_zero_iff, norm_mul, Complex.norm_ofNat, lt_div_iff₀' four_pos]

theorem infty_mem_outerDisc_ball : ∞ ∈ outerDisc '' ball 0 1 :=
  ⟨0, mem_ball_self one_pos, by simp [outerDisc, sphereInv_zero]⟩

/-- The complement of the three discs. -/
theorem compl_standardDisc : (⋃ i, standardDisc i '' ball 0 1)ᶜ = (↑) '' holedAnnulus 1 := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    refine ⟨fun h => (h (mem_iUnion.2 ⟨0, infty_mem_outerDisc_ball⟩)).elim, ?_⟩
    rintro ⟨w, -, hw⟩
    exact absurd hw (OnePoint.coe_ne_infty w)
  | coe w =>
    rw [OnePoint.coe_injective.mem_set_image, mem_holedAnnulus_one, mem_compl_iff, mem_iUnion,
      not_exists, Fin.forall_fin_succ, Fin.forall_fin_two, ← not_lt, ← not_lt, ← not_lt,
      ← coe_mem_outerDisc_ball, ← coe_mem_roundDisc_ball, ← sub_zero w, ← coe_mem_roundDisc_ball,
      sub_zero]
    rfl

theorem coe_boundaryCircle (i : Fin 3) (u : Circle) :
    ((boundaryCircle 1 i u : ℂ) : OnePoint ℂ) = standardDisc i (u⁻¹ : Circle) := by
  fin_cases i
  · refine ((sphereInv_coe (by simp)).trans ?_).symm
    simp [boundaryCircle, Circle.coe_inv, inv_div, div_inv_eq_mul]
  · refine congrArg ((↑) : ℂ → OnePoint ℂ) (?_ : ((1 / 4 : ℝ) : ℂ) * (u⁻¹ : Circle) = 0 + _ / 4)
    push_cast
    ring
  · refine congrArg ((↑) : ℂ → OnePoint ℂ)
      (?_ : holeCentre 1 0 + ((1 / (4 * (1 : ℕ)) : ℝ) : ℂ) * (u⁻¹ : Circle) = (3 / 4 : ℝ) + _ / 4)
    rw [holeCentre_one]
    push_cast
    ring

theorem range_boundaryCircle (i : Fin 3) :
    (range fun u => ((boundaryCircle 1 i u : ℂ) : OnePoint ℂ)) = standardDisc i '' sphere 0 1 := by
  have h : range ((↑) : Circle → ℂ) = sphere 0 1 := Subtype.range_coe
  rw [funext (coe_boundaryCircle i), ← h, ← range_comp]
  exact (Equiv.inv Circle).surjective.range_comp (standardDisc i ∘ _)

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y]

/-- If a circle bundle over the sphere off some discs is trivial off standard discs, it is a product
off the given ones. -/
theorem exists_product {n : ℕ} {q : Y → OnePoint ℂ} {D E : Fin n → ℂ → OnePoint ℂ}
    (hD : ∀ i, IsOpenEmbedding (D i)) (hE : ∀ i, IsOpenEmbedding (E i))
    (hdD : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    (hdE : Pairwise fun i j => Disjoint (E i '' closedBall 0 1) (E j '' closedBall 0 1))
    (hloc : ∀ x, (∀ i, x ∉ D i '' ball 0 1) → IsCircleBundleAt q x) {X : Type*}
    [TopologicalSpace X] [CompactSpace X] {γ : X → ℂ} (hγ : Continuous γ) (hγi : Injective γ)
    (hγE : (⋃ i, E i '' ball 0 1)ᶜ = (↑) '' range γ)
    (htriv : ∀ f : ℂ → OnePoint ℂ, Injective f → (∀ z ∈ range γ, ∃ A ∈ 𝓝 z,
      ∃ (Φ : Y × ℂ → Circle) (Ψ : ℂ × Circle → Y), IsTrivialPullback q f A Φ Ψ) →
        ∃ (Φ : Y × ℂ → Circle) (Ψ : ℂ × Circle → Y), IsTrivialPullback q f (range γ) Φ Ψ) :
    ∃ (j : X × Circle → Y) (ψ : X → OnePoint ℂ), IsClosedEmbedding j ∧ IsClosedEmbedding ψ ∧
      (∀ x v, q (j (x, v)) = ψ x) ∧ (∀ A : Set X, j '' A ×ˢ univ = q ⁻¹' (ψ '' A)) ∧
      range ψ = (⋃ i, D i '' ball 0 1)ᶜ ∧
      ∀ i (A : Set X), (↑) '' (γ '' A) = E i '' sphere 0 1 → ψ '' A = D i '' sphere 0 1 := by
  obtain ⟨h, hb, hs⟩ := exists_homeomorph_discs hD hE hdD hdE
  let f (z : ℂ) : OnePoint ℂ := h.symm z
  have hf : Continuous f := h.symm.continuous.comp OnePoint.continuous_coe
  have hfi : Injective f := h.symm.injective.comp OnePoint.coe_injective
  have hfγ (A : Set X) : f ∘ γ '' A = h.symm '' ((↑) '' (γ '' A)) := by
    rw [← image_comp, ← image_comp]
    rfl
  have hψ : range (f ∘ γ) = (⋃ i, D i '' ball 0 1)ᶜ := by
    rw [← image_univ, hfγ, image_univ, ← hγE, image_compl_eq h.symm.bijective, image_iUnion]
    simp only [← hb]
    exact congrArg compl (iUnion_congr fun i => h.toEquiv.symm_image_image _)
  obtain ⟨Φ, Ψ, hΦ⟩ := htriv f hfi <| by
    rintro _ ⟨x, rfl⟩
    obtain ⟨A, hA, Φ, Ψ, h⟩ := hloc (f (γ x)) fun i hi =>
      hψ.subset (mem_range_self x) (mem_iUnion.2 ⟨i, hi⟩)
    exact ⟨_, hf.continuousAt.preimage_mem_nhds hA, _, _, h.comp hf⟩
  have hq (x : X) (v : Circle) : q (Ψ (γ x, v)) = f (γ x) := hΦ.proj_param _ (mem_range_self x) v
  have hc : Continuous fun x : X × Circle => Ψ (γ x.1, x.2) := hΦ.continuousOn_param.comp_continuous
    ((hγ.comp continuous_fst).prodMk continuous_snd) fun x => ⟨mem_range_self _, trivial⟩
  refine ⟨fun x => Ψ (γ x.1, x.2), f ∘ γ, hc.isClosedEmbedding ?_,
    (hf.comp hγ).isClosedEmbedding (hfi.comp hγi), hq, fun A => ?_, hψ, fun i A hA => ?_⟩
  · rintro ⟨x, v⟩ ⟨x', v'⟩ hx
    obtain rfl : x = x' := hγi (hfi (by simpa [hq] using congrArg q hx))
    have hv := congrArg (fun y => Φ (y, γ x)) hx
    simp only [hΦ.coord_param _ (mem_range_self x)] at hv
    rw [hv]
  · ext y
    constructor
    · rintro ⟨⟨x, v⟩, ⟨hx, -⟩, rfl⟩
      exact ⟨x, hx, (hq x v).symm⟩
    · rintro ⟨x, hx, hy⟩
      exact ⟨(x, Φ (y, γ x)), ⟨hx, trivial⟩, hΦ.param_coord y _ (mem_range_self x) hy.symm⟩
  · rw [hfγ, hA, ← hs]
    exact h.toEquiv.symm_image_image _

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y]

/-- An oriented 3-manifold that is a circle bundle over the sphere off two discs is a torus times
the interval there. -/
theorem exists_annulusProduct (o : Manifold.Orientation (𝓡 3) Y) {q : Y → OnePoint ℂ}
    {D : Fin 2 → ℂ → OnePoint ℂ} (hD : ∀ i, IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    (hloc : ∀ x, (∀ i, x ∉ D i '' ball 0 1) → IsCircleBundleAt q x) :
    ∃ C : (Circle × Circle) × I → Y, IsClosedEmbedding C ∧
      range C = q ⁻¹' (⋃ i, D i '' ball 0 1)ᶜ ∧
      (range fun x => C (x, 0)) = q ⁻¹' (D 1 '' sphere 0 1) ∧
      (range fun x => C (x, 1)) = q ⁻¹' (D 0 '' sphere 0 1) := by
  let γ (x : Circle × I) : ℂ := (((1 + 7 * x.2) / 4 : ℝ) : ℂ) * x.1
  have hγ : Continuous γ := by fun_prop
  have hn (x : Circle × I) : ‖γ x‖ = (1 + 7 * x.2) / 4 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg]
    linarith [x.2.2.1]
  have hγi : Injective γ := by
    rintro ⟨u, t⟩ ⟨u', t'⟩ h
    obtain rfl : t = t' := Subtype.ext <| by
      have := congrArg norm h
      rw [hn, hn] at this
      linarith
    refine Prod.ext (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ?_) h)) rfl
    linarith [t.2.1]
  have hγE : (⋃ i : Fin 2, standardDisc i.castSucc '' ball 0 1)ᶜ = (↑) '' range γ := by
    ext x
    induction x using OnePoint.rec with
    | infty =>
      refine ⟨fun h => (h (mem_iUnion.2 ⟨0, infty_mem_outerDisc_ball⟩)).elim, ?_⟩
      rintro ⟨w, -, hw⟩
      exact absurd hw (OnePoint.coe_ne_infty w)
    | coe w =>
      have h : w ∈ range γ ↔ ‖w‖ ≤ 2 ∧ 1 / 4 ≤ ‖w‖ := by
        constructor
        · rintro ⟨x, rfl⟩
          rw [hn]
          constructor <;> linarith [x.2.2.1, x.2.2.2]
        · rintro ⟨h2, h4⟩
          refine ⟨(Circle.exp w.arg, ⟨(4 * ‖w‖ - 1) / 7, by linarith, by linarith⟩),
            Eq.trans ?_ (Complex.norm_mul_exp_arg_mul_I w)⟩
          refine congrArg (fun r : ℝ => (r : ℂ) * Complex.exp (w.arg * Complex.I)) ?_
          ring
      rw [OnePoint.coe_injective.mem_set_image, h, mem_compl_iff, mem_iUnion, not_exists,
        Fin.forall_fin_two, ← not_lt, ← not_lt, ← coe_mem_outerDisc_ball, ← sub_zero w,
        ← coe_mem_roundDisc_ball, sub_zero]
      rfl
  obtain ⟨j, ψ, hj, hψ, hq, hjA, hr, hs⟩ := exists_product hD
    (fun i => isOpenEmbedding_standardDisc i.castSucc) hdisj
    (fun i j hij => disjoint_standardDisc (Fin.castSucc_injective 2 |>.ne hij)) hloc hγ hγi hγE
    fun f hf h => exists_isTrivialPullback_annulus o hγ hγi hf.injOn h
  have hA (t : I) : (range fun x : Circle × Circle => j ((x.1, t), x.2)) =
      q ⁻¹' (ψ '' range fun u => (u, t)) := by
    rw [← hjA]
    ext
    simp
  let e : (Circle × Circle) × I → (Circle × I) × Circle := fun x => ((x.1.1, x.2), x.1.2)
  have he : Continuous e := by fun_prop
  refine ⟨j ∘ e, (hj.continuous.comp he).isClosedEmbedding (hj.injective.comp ?_), ?_, ?_, ?_⟩
  · rintro ⟨⟨u, v⟩, t⟩ ⟨⟨u', v'⟩, t'⟩ h
    simp_all [e]
  · rw [← hr, ← image_univ (f := ψ), ← hjA, univ_prod_univ, image_univ]
    refine Surjective.range_comp (fun x => ⟨((x.1.1, x.2), x.1.2), rfl⟩) j
  · refine (hA 0).trans (congrArg _ (hs 1 _ ?_))
    refine Eq.trans ?_ (range_boundaryCircle 1)
    rw [← range_comp, ← range_comp, ← (Equiv.inv Circle).surjective.range_comp]
    exact congrArg range (funext fun u => congrArg
      (fun r : ℝ => ((r * (u⁻¹ : Circle) : ℂ) : OnePoint ℂ))
      (by norm_num : (1 + 7 * ((0 : I) : ℝ)) / 4 = 1 / 4))
  · refine (hA 1).trans (congrArg _ (hs 0 _ ?_))
    refine Eq.trans ?_ (range_boundaryCircle 0)
    rw [← range_comp, ← range_comp]
    exact congrArg range (funext fun u => congrArg (fun r : ℝ => ((r * u : ℂ) : OnePoint ℂ))
      (by norm_num : (1 + 7 * ((1 : I) : ℝ)) / 4 = 2))

/-- An oriented 3-manifold that is a circle bundle over the sphere off three discs is the pair of
pants times the circle there. -/
theorem exists_pantsProduct (o : Manifold.Orientation (𝓡 3) Y) {q : Y → OnePoint ℂ}
    {D : Fin 3 → ℂ → OnePoint ℂ} (hD : ∀ i, IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    (hloc : ∀ x, (∀ i, x ∉ D i '' ball 0 1) → IsCircleBundleAt q x) :
    ∃ (j : holedAnnulus 1 × Circle → Y) (ψ : holedAnnulus 1 → OnePoint ℂ), IsClosedEmbedding j ∧
      IsClosedEmbedding ψ ∧ (∀ x v, q (j (x, v)) = ψ x) ∧ range j = q ⁻¹' range ψ ∧
      range ψ = (⋃ i, D i '' ball 0 1)ᶜ ∧
      ∀ i, (range fun u => ψ (boundaryCircle 1 i u)) = D i '' sphere 0 1 := by
  have : CompactSpace (holedAnnulus 1) := isCompact_iff_compactSpace.1 isCompact_holedAnnulus_one
  obtain ⟨j, ψ, hj, hψ, hq, hjA, hr, hs⟩ := exists_product hD isOpenEmbedding_standardDisc hdisj
    disjoint_standardDisc hloc continuous_subtype_val Subtype.val_injective
    (by rw [Subtype.range_coe, compl_standardDisc]) fun f hf h => by
      rw [Subtype.range_coe] at h ⊢
      exact exists_isTrivialPullback_pants o hf.injOn h
  refine ⟨j, ψ, hj, hψ, hq, ?_, hr, fun i => ?_⟩
  · simpa using hjA univ
  · rw [← hs i (range (boundaryCircle 1 i)), ← range_comp]
    · rfl
    · rw [← range_boundaryCircle, ← range_comp, ← range_comp]
      rfl

end FurtherProofs.GraphManifold
