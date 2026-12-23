/-
Positivity of the multiplicities of holomorphic disks at a point near which the structures are
the complex structure of the symmetric product.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.HeegaardFloer.Degree
import Canon.Lemmas.HeegaardFloer.StandardDisk
import Canon.Lemmas.SymmetricProduct.RootSum
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# Holomorphic disks meet the divisors of the marked points positively

Let `w` be a point of a Riemann surface and `J` a path of almost complex structures on a
symmetric product of the surface which is the complex structure at every tuple that contains
`w`, as a nearly symmetric path is at the marked points.  Near a tuple that contains `w` once,
the coordinate of the entry near `w` is a holomorphic function on the symmetric product: a sum
over the roots of the polynomial of the tuple.  So a transverse crossing of the divisor of `w`
by a holomorphic disk has positive sign, and the multiplicity of the disk at `w` is not
negative.

## Main results

* `HeegaardFloer.MultiplicityPositive.eq_one_of_isTransverseCrossing`: the sign of a crossing.
* `HeegaardFloer.MultiplicityPositive.nonneg_of_hasMultiplicity`: the multiplicity is not
  negative.
-/

open Set Metric Complex Filter

open scoped Manifold ContDiff Topology

noncomputable section

namespace HeegaardFloer

namespace MultiplicityPositive

/-- The strip coordinate of a point of the open disk lies between `0` and `1`. -/
theorem stripCoordinate_mem_Icc {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    stripCoordinate z ∈ Icc (0 : ℝ) 1 := by
  have hden : 1 - I * z ≠ 0 := by
    intro h
    have h1 : ‖I * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, norm_I, one_mul] at h1
    exact (mem_ball_zero_iff.1 hz).ne h1
  have him : 0 ≤ (I * (1 + I * z) / (1 - I * z)).im := by
    have hlt : z.re * z.re + z.im * z.im < 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.1 hz) two_ne_zero
    have h : (I * (1 + I * z) / (1 - I * z)).im =
        (1 - (z.re * z.re + z.im * z.im)) / normSq (1 - I * z) := by
      rw [div_im]
      simp
      ring
    rw [h]
    exact div_nonneg (by linarith) (normSq_nonneg _)
  rw [stripCoordinate]
  exact ⟨div_nonneg (arg_nonneg_iff.2 him) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (arg_le_pi _)⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {w : S}

/-- Near an unordered tuple that contains `w` exactly once, a holomorphic function on the
symmetric product gives the coordinate of the entry near `w`. -/
theorem exists_analyticAt_entry {p₀ : Fin d → S} {k₀ : Fin d} (hk₀ : p₀ k₀ = w)
    (huniq : ∀ k, p₀ k = w → k = k₀) :
    ∃ (F : (Fin d → ℂ) → ℂ) (U : Set S) (W : Set (SymmetricProductSpace S d)),
      IsOpen U ∧ w ∈ U ∧ IsOpen W ∧ SymmetricProductSpace.mk p₀ ∈ W ∧
      AnalyticAt ℂ F (chartAt (Fin d → ℂ) (SymmetricProductSpace.mk p₀)
        (SymmetricProductSpace.mk p₀)) ∧
      ∀ p : Fin d → S, SymmetricProductSpace.mk p ∈ W → ∀ k, p k ∈ U →
        F (chartAt (Fin d → ℂ) (SymmetricProductSpace.mk p₀) (SymmetricProductSpace.mk p)) =
          chartAt ℂ w (p k) := by
  classical
  set x₀ := SymmetricProductSpace.mk p₀
  obtain ⟨hφ, hsrc⟩ := Classical.choose_spec
    (SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source x₀)
  set φ := Classical.choose
    (SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source x₀)
  have hp₀ : ∀ k, p₀ k ∈ φ.source := fun k =>
    hsrc _ (SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩)
  set R : Set S := {x | ∃ k, k ≠ k₀ ∧ p₀ k = x} with hR
  have hRfin : R.Finite := (Set.finite_range p₀).subset fun x ⟨k, _, hk⟩ => ⟨k, hk⟩
  obtain ⟨U₀, V₀, hU₀, hV₀, hwU₀, hRV₀, hdisj⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := w)) hRfin.isCompact
    (Set.disjoint_singleton_left.2 fun ⟨k, hk, hkw⟩ => hk (huniq k hkw))
  set U := U₀ ∩ (φ.source ∩ (chartAt ℂ w).source) with hU
  set V := V₀ ∩ φ.source with hV
  have hUo : IsOpen U := hU₀.inter (φ.open_source.inter (chartAt ℂ w).open_source)
  have hVo : IsOpen V := hV₀.inter φ.open_source
  have hUV : ∀ x ∈ U, x ∉ V := fun x hx hx' => disjoint_left.1 hdisj hx.1 hx'.1
  have hwU : w ∈ U := ⟨hwU₀ rfl, hk₀ ▸ hp₀ k₀, mem_chart_source ℂ w⟩
  set A := φ.target ∩ φ.symm ⁻¹' U with hA
  set B := φ.target ∩ φ.symm ⁻¹' V with hB
  have hAo : IsOpen A := φ.isOpen_inter_preimage_symm hUo
  have hBo : IsOpen B := φ.isOpen_inter_preimage_symm hVo
  set g : ℂ → ℂ := fun z => if z ∈ A then chartAt ℂ w (φ.symm z) else 0 with hg
  have hgd : DifferentiableOn ℂ g (A ∪ B) := by
    have hd : DifferentiableOn ℂ (chartAt ℂ w ∘ φ.symm) (φ.symm ≫ₕ chartAt ℂ w).source := by
      have hcomp := (contDiffGroupoid ω 𝓘(ℂ)).compatible_of_mem_maximalAtlas hφ
        (IsManifold.chart_mem_maximalAtlas w)
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hcomp
      have h1 := hcomp.1
      simp [contDiffPregroupoid, Function.comp_def] at h1
      exact h1.differentiableOn (by simp)
    rintro z (hz | hz)
    · have hmem : z ∈ (φ.symm ≫ₕ chartAt ℂ w).source := ⟨hz.1, hz.2.2.2⟩
      refine (DifferentiableAt.congr_of_eventuallyEq
        (hd.differentiableAt ((φ.symm ≫ₕ chartAt ℂ w).open_source.mem_nhds hmem)) ?_)
          |>.differentiableWithinAt
      filter_upwards [hAo.mem_nhds hz] with z' hz'
      simp [hg, hz']
    · refine ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hBo.mem_nhds hz] with z' hz'
      exact if_neg fun h : z' ∈ A => hUV _ h.2 hz'.2
  set box : Set (Fin d → S) := Set.univ.pi fun k => if k = k₀ then U else V with hbox
  have hboxo : IsOpen box := isOpen_set_pi Set.finite_univ fun k _ => by
    split_ifs
    exacts [hUo, hVo]
  refine ⟨fun e => ((SymmetricProductSpace.monicPolynomial e).roots.map g).sum, U,
    SymmetricProductSpace.mk '' box, hUo, hwU, SymmetricProductSpace.isOpenMap_mk _ hboxo,
    ⟨p₀, fun k _ => ?_, rfl⟩, ?_, ?_⟩
  · change p₀ k ∈ if k = k₀ then U else V
    split_ifs with hk
    · exact hk ▸ hk₀ ▸ hwU
    · exact ⟨hRV₀ ⟨k, hk, rfl⟩, hp₀ k⟩
  · refine SymmetricProductSpace.analyticAt_sum_roots (hAo.union hBo) hgd fun z hz => ?_
    change z ∈ (SymmetricProductSpace.monicPolynomial
      (SymmetricProductSpace.coefficients φ x₀)).roots at hz
    rw [SymmetricProductSpace.roots_monicPolynomial_coefficients] at hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hx
    by_cases hk : k = k₀
    · refine Or.inl ⟨φ.map_source (hp₀ k), ?_⟩
      rw [mem_preimage, φ.left_inv (hp₀ k), hk, hk₀]
      exact hwU
    · refine Or.inr ⟨φ.map_source (hp₀ k), ?_⟩
      rw [mem_preimage, φ.left_inv (hp₀ k)]
      exact ⟨hRV₀ ⟨k, hk, rfl⟩, hp₀ k⟩
  · rintro p ⟨p', hp', hpp'⟩ k hkU
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p' p).1 hpp'
    have hmem : ∀ j, (p' j ∈ U ↔ j = k₀) ∧ p' j ∈ φ.source := by
      intro j
      have hj : p' j ∈ if j = k₀ then U else V := hp' j trivial
      split_ifs at hj with hjk
      · exact ⟨iff_of_true hj hjk, hj.2.1⟩
      · exact ⟨iff_of_false (fun h => hUV _ h hj) hjk, hj.2⟩
    have hσk : σ k = k₀ := (hmem (σ k)).1.1 hkU
    change ((SymmetricProductSpace.monicPolynomial
      (SymmetricProductSpace.coefficients φ (SymmetricProductSpace.mk (p' ∘ σ)))).roots.map g).sum
        = _
    rw [← hpp', SymmetricProductSpace.roots_monicPolynomial_coefficients,
      SymmetricProductSpace.points_mk, Multiset.map_map, Multiset.map_coe, Multiset.sum_coe,
      List.map_ofFn, List.sum_ofFn, Function.comp_apply, hσk]
    rw [Finset.sum_eq_single k₀]
    · have h : φ (p' k₀) ∈ A := ⟨φ.map_source (hmem k₀).2, by
        rw [mem_preimage, φ.left_inv (hmem k₀).2]
        exact (hmem k₀).1.2 rfl⟩
      simp [hg, h, φ.left_inv (hmem k₀).2]
    · intro j _ hj
      have h : φ (p' j) ∉ A := fun h => hj ((hmem j).1.1 (by
        have := h.2
        rwa [mem_preimage, φ.left_inv (hmem j).2] at this))
      simp [hg, h]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- At a crossing of the divisor of `w` where the structures are the complex structure, a
holomorphic disk crosses positively. -/
theorem eq_one_of_isTransverseCrossing (hh : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace S d,
      w ∈ SymmetricProductSpace.points x → ∀ v : Fin d → ℂ, J s x v = I • v)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) {ε : ℤ}
    (h : IsTransverseCrossing SymmetricProductSpace.mk w u z₀ ε) : ε = 1 := by
  obtain ⟨hone, r, L, hr₀, hrc, hev, hL, hε, hdet⟩ := h
  obtain ⟨p₀, hp₀⟩ := SymmetricProductSpace.mk_surjective (diskExtension u z₀)
  obtain ⟨k₀, hk₀, huniq⟩ := hone p₀ hp₀
  obtain ⟨F, U, W, hU, hwU, hW, hxW, hF, hFU⟩ := exists_analyticAt_entry hk₀ huniq
  rw [hp₀] at hxW hF hFU
  set x₀ := diskExtension u z₀ with hx₀
  have hnhds : ball (0 : ℂ) 1 ∈ 𝓝 z₀ := isOpen_ball.mem_nhds hz₀
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z₀ :=
    ((hh.1 z₀ hz₀).contMDiffAt hnhds).mdifferentiableAt (by simp)
  set M : ℂ →L[ℝ] Fin d → ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z₀ with hM
  have hd : HasFDerivAt _ M z₀ := StandardDisk.hasFDerivAt_chartAt_comp hmd hM
  have heq : (fun z => chartAt ℂ w (r z)) =ᶠ[𝓝 z₀]
      fun z => F (chartAt (Fin d → ℂ) x₀ (diskExtension u z)) := by
    filter_upwards [hev, hrc.eventually (hU.mem_nhds (hr₀.symm ▸ hwU)),
      hmd.continuousAt.eventually (hW.mem_nhds hxW)] with z ⟨p, hp, k, hk⟩ hzU hzW
    rw [← hp] at hzW ⊢
    rw [← hk] at hzU ⊢
    exact (hFU p hzW k hzU).symm
  have hcomp : HasFDerivAt (fun z => chartAt ℂ w (r z))
      (((fderiv ℂ F (chartAt (Fin d → ℂ) x₀ x₀)).restrictScalars ℝ).comp M) z₀ :=
    ((hF.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp z₀ hd).congr_of_eventuallyEq heq
  rw [hL.unique hcomp] at hdet
  have hMI : M Complex.I = Complex.I • M 1 :=
    (hh.2 z₀ hz₀).trans (hJ _ (stripCoordinate_mem_Icc hz₀) _
      (show w ∈ SymmetricProductSpace.points x₀ from
        hp₀ ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k₀, hk₀⟩) _)
  set N := ((fderiv ℂ F (chartAt (Fin d → ℂ) x₀ x₀)).restrictScalars ℝ).comp M
  have hNI : N Complex.I = Complex.I * N 1 := by
    change fderiv ℂ F _ (M Complex.I) = Complex.I * fderiv ℂ F _ (M 1)
    rw [hMI, map_smul, smul_eq_mul]
  have h0 : ModelDisk.clmAnti N = 0 := by
    rw [ModelDisk.clmAnti, hNI, ← mul_assoc, I_mul_I]
    ring
  rcases hε with rfl | rfl
  · rfl
  · exfalso
    rw [ModelDisk.clm_det, h0, map_zero, sub_zero] at hdet
    push_cast at hdet
    linarith [normSq_nonneg (ModelDisk.clmHol N)]

/-- The multiplicity of a holomorphic disk at a point where the structures are the complex
structure is not negative. -/
theorem nonneg_of_hasMultiplicity (hh : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace S d,
      w ∈ SymmetricProductSpace.points x → ∀ v : Fin d → ℂ, J s x v = I • v) {n : ℤ}
    (h : HasMultiplicity SymmetricProductSpace.mk w u n) : 0 ≤ n := by
  obtain ⟨Z, ε, -, hcr, rfl⟩ := h
  refine Finset.sum_nonneg fun z₀ hz₀ => ?_
  rw [eq_one_of_isTransverseCrossing hh hJ (mem_ball_zero_iff.2 (hcr z₀ hz₀).1) (hcr z₀ hz₀).2]
  exact zero_le_one

end MultiplicityPositive

end HeegaardFloer
