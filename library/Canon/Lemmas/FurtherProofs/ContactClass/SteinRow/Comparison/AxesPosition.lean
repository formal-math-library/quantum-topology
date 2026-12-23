/-
General position of topological circles on a surface relative to a closed set and near points.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FloerAnalysis.SURG.AxesVelocity
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.CrossWindow
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.CirclePosition

/-!
# General position near finitely many points

Disjoint topological circles on a surface are carried to smooth ones in general position by an
isotopy that fixes a closed set and does not move anything near finitely many points at which they
are the axes of charts.  A smooth circle across a line of a band is a graph there.

## Main results

* `FurtherProofs.ContactClass.im_conj_velocity_ne_zero_of_axes`: the axes of a chart cross.
* `FurtherProofs.ContactClass.exists_transverse_circles_near`: the isotopy.
* `FurtherProofs.ContactClass.exists_graph_of_crossing`: the graph.
-/

open Set Filter Function Topology FloerAnalysis HeegaardFloer
open Isotopy (IsBand)
open scoped Manifold ContDiff Real ComplexConjugate unitInterval

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Circles that are the two axes of a chart cross transversally.** -/
theorem im_conj_velocity_ne_zero_of_axes {a b : Circle → S}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b)
    {φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) S ℂ ∞} {p : S} (hp : p ∈ φ.source)
    (hA : ∀ᶠ x in 𝓝 p, x ∈ range a → (φ x).im = (φ p).im)
    (hB : ∀ᶠ x in 𝓝 p, x ∈ range b → (φ x).re = (φ p).re) {u v : Circle} (hu : a u = p)
    (hv : b v = p) : (conj (velocity a u) * velocity b v).im ≠ 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p := ⟨_, rfl⟩
  have hLi : Injective L := by
    have h := (φ.isLocalDiffeomorphAt _ _ _ hp).mfderivToContinuousLinearEquiv_coe (by simp)
    rw [hL, ← h]
    exact ((φ.isLocalDiffeomorphAt _ _ _ hp).mfderivToContinuousLinearEquiv (by simp)).injective
  have key : ∀ {c : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c → ∀ {w : Circle},
      c w = p → velocity c w ≠ 0 ∧
        HasDerivAt (fun θ : ℝ => φ (c (w * Circle.exp θ))) (L (velocity c w)) 0 ∧
        Tendsto (fun θ : ℝ => c (w * Circle.exp θ)) (𝓝 0) (𝓝 p) := by
    rintro c hc w hw
    have h0 := FloerAnalysis.MOV.mdifferentiableAt_angle hc.contMDiff w 0
    have hw0 : c (w * Circle.exp 0) = p := by rw [Circle.exp_zero, mul_one, hw]
    refine ⟨(HeegaardFloer.SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      (ι := id) (a := c) Topology.IsEmbedding.id contMDiff_id (fun x => by
        rw [mfderiv_id]; exact injective_id) (fun _ => rfl) hc).2 w, ?_, ?_⟩
    · obtain ⟨A, hA⟩ : ∃ A : ℝ →L[ℝ] ℂ,
        A = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => c (w * Circle.exp θ)) 0 := ⟨_, rfl⟩
      have h1 : HasFDerivAt (fun θ : ℝ => φ (c (w * Circle.exp θ))) (L.comp A) 0 := by
        have h2 := (φ.mdifferentiableAt (by simp) (hw0 ▸ hp)).hasMFDerivAt.comp 0 h0.hasMFDerivAt
        rw [hw0, ← hA, ← hL] at h2
        exact h2.hasFDerivAt
      rw [FloerAnalysis.MOV.velocity_eq_mfderiv h0, ← hA]
      exact h1.hasDerivAt
    · have h1 := h0.continuousAt
      rwa [ContinuousAt, hw0] at h1
  obtain ⟨ha0, ha1, ha2⟩ := key ha hu
  obtain ⟨hb0, hb1, hb2⟩ := key hb hv
  have hAi : (L (velocity a u)).im = 0 := by
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 ha1).unique
      ((hasDerivAt_const (0 : ℝ) (φ p).im).congr_of_eventuallyEq ?_)
    filter_upwards [ha2.eventually hA] with θ hθ
    exact hθ (mem_range_self _)
  have hBr : (L (velocity b v)).re = 0 := by
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hb1).unique
      ((hasDerivAt_const (0 : ℝ) (φ p).re).congr_of_eventuallyEq ?_)
    filter_upwards [hb2.eventually hB] with θ hθ
    exact hθ (mem_range_self _)
  intro him
  obtain ⟨r, hr⟩ := Surgery.exists_eq_smul_of_im_eq_zero hb0 him
  refine ha0 (hLi ?_)
  rw [map_zero]
  refine Complex.ext ?_ hAi
  rw [hr, map_smul, Complex.smul_re, hBr, smul_zero, Complex.zero_re]

/-- **General position relative to a closed set and near finitely many points.**  The circles `a i`
meet `K` at most in points of `P`, near which they are the first axis of a chart and the circles
`b j` that pass there the second.  Nothing moves near these points. -/
theorem exists_transverse_circles_near [CompactSpace S] {n m : ℕ}
    {a : Fin n → Circle → S} (ha : ∀ i, IsEmbedding (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j))) {b : Fin m → Circle → S}
    (hb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j)) {K P : Set S} (hK : IsClosed K)
    (hP : P.Finite) (hKP : K ∩ (⋃ i, range (a i)) ⊆ P)
    (hφ : ∀ p ∈ P, ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) S ℂ ∞, p ∈ φ.source ∧
      (∀ᶠ y in 𝓝 p, y ∈ (⋃ i, range (a i)) ↔ (φ y).im = 0) ∧
      ∀ j, p ∈ range (b j) → ∀ᶠ y in 𝓝 p, y ∈ range (b j) → (φ y).re = (φ p).re) :
    ∃ (e : I → S ≃ₜ S) (c : Fin n → Circle → S), Continuous (fun p : I × S => e p.1 p.2) ∧
      (∀ x, e 0 x = x) ∧ (∀ t, ∀ x ∈ K, e t x = x) ∧ (∀ p ∈ P, ∀ᶠ x in 𝓝 p, ∀ t, e t x = x) ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) ∧
      (∀ i, range (c i) = e 1 '' range (a i)) ∧
      ∀ i j u v, c i u = b j v → (conj (velocity (c i) u) * velocity (b j) v).im ≠ 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨T, c, hT, hT0, hTK, hTP, hc, hcr⟩ := exists_isotopy_smooth_circles_rel ha had hK hP hKP
    fun p hp => by
      obtain ⟨φ, hpφ, h1, -⟩ := hφ p hp
      exact ⟨φ, hpφ, h1⟩
  have hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)) := fun i j hij => by
    simp only [hcr]
    exact (disjoint_image_iff (T 1).injective).2 (had hij)
  have hmem : ∀ {x i}, (∀ s, T s x = x) → x ∈ range (c i) → x ∈ ⋃ i, range (a i) := by
    intro x i hx hxc
    obtain ⟨y, hy, hyx⟩ := (hcr i).subset hxc
    exact mem_iUnion.2 ⟨i, (T 1).injective (hyx.trans (hx 1).symm) ▸ hy⟩
  -- near the points there are no other crossings
  have hE : P ⊆ interior {x | (∀ s, T s x = x) ∧
      ∀ i j, x ∈ range (c i) → x ∈ range (b j) → x ∈ P} := fun p hp => by
    obtain ⟨φ, hpφ, h1, h2⟩ := hφ p hp
    refine mem_interior_iff_mem_nhds.2 ?_
    have h3 : ∀ j, ∀ᶠ y in 𝓝 p, y ∈ range (b j) → (φ y).re = (φ p).re := fun j => by
      by_cases hj : p ∈ range (b j)
      · exact h2 j hj
      · filter_upwards [(isCompact_range (hb j).contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
          hj] with y hy hy'
        exact absurd hy' hy
    have h4 : ∀ᶠ y in 𝓝 p, y ∈ (⋃ i, range (a i)) → (φ y).im = (φ p).im := by
      by_cases hpA : p ∈ ⋃ i, range (a i)
      · rw [h1.self_of_nhds.1 hpA]
        exact h1.mono fun y hy => hy.1
      · filter_upwards [(isClosed_iUnion_of_finite fun i =>
          (isCompact_range (ha i).continuous).isClosed).isOpen_compl.mem_nhds hpA] with y hy hy'
        exact absurd hy' hy
    filter_upwards [hTP p hp, h4, eventually_all.2 h3, φ.open_source.mem_nhds hpφ]
      with y hy hyA hyb hyφ
    refine ⟨hy, fun i j hi hj => ?_⟩
    rwa [φ.toPartialEquiv.injOn hyφ hpφ (Complex.ext (hyb j hj) (hyA (hmem hy hi)))]
  obtain ⟨v, hv, hPv, hvE⟩ := normal_exists_closure_subset hP.isClosed isOpen_interior hE
  have hKc : ∀ {x i}, x ∈ K → x ∈ range (c i) → x ∈ P := fun hx hxc =>
    hKP ⟨hx, hmem (fun s => hTK s _ hx) hxc⟩
  have hswap : ∀ v w : ℂ, (conj v * w).im ≠ 0 → (conj w * v).im ≠ 0 := fun v w h h' => h (by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h' ⊢
    linarith)
  obtain ⟨L, -, hLK, Φ, hΦ⟩ := Sutured.exists_transversalIsotopy_off hb hc hcd
    (hK.union (isClosed_closure (s := v))) fun j i w u e hx => by
      have hp : b j w ∈ P := hx.elim (fun hx => hKc hx ⟨u, e.symm⟩) fun hx =>
        (interior_subset (hvE hx)).2 i j ⟨u, e.symm⟩ ⟨w, rfl⟩
      obtain ⟨φ, hpφ, h1, h2⟩ := hφ _ hp
      refine hswap _ _ (im_conj_velocity_ne_zero_of_axes (hc i) (hb j) hpφ ?_
        (h2 j ⟨w, rfl⟩) e.symm rfl)
      have hpA : (φ (b j w)).im = 0 :=
        h1.self_of_nhds.1 (hmem (fun s => (hTP _ hp).self_of_nhds s) ⟨u, e.symm⟩)
      filter_upwards [h1, hTP _ hp] with y hy hyT hyc
      rw [hpA]
      exact hy.1 (hmem hyT hyc)
  have hK' : ∀ {x}, x ∈ K ∪ closure v → x ∈ Lᶜ := fun hx hL => disjoint_left.1 hLK hL hx
  refine ⟨fun t => (T t).trans (Φ.map t).toHomeomorph, fun i => Φ.map 1 ∘ c i, ?_, fun x => ?_,
    fun t x hx => ?_, fun p hp => ?_, fun i => (hc i).diffeomorph_comp (Φ.map 1), fun i => ?_,
    fun i j u v e => hswap _ _ (hΦ j i v u e.symm)⟩
  · exact Φ.contMDiff_map.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk hT)
  · show Φ.map ((0 : I) : ℝ) (T 0 x) = x
    rw [hT0, Set.Icc.coe_zero, Φ.map_zero]
  · exact (congrArg _ (hTK t x hx)).trans (Φ.map_eq_self t x (hK' (.inl hx)))
  · filter_upwards [hv.mem_nhds (hPv hp), hTP p hp] with x hx hxT t
    exact (congrArg _ (hxT t)).trans (Φ.map_eq_self t x (hK' (.inr (subset_closure hx))))
  · show _ = (fun x => Φ.map ((1 : I) : ℝ) (T 1 x)) '' range (a i)
    rw [Set.Icc.coe_one, range_comp, hcr, image_image]

/-- **A circle across a line of a band is a graph over the other coordinate.** -/
theorem exists_graph_of_crossing {G : ℝ × ℝ → S} (hG : IsBand G) {a b : Circle → S}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b) {s₀ : ℝ}
    (hbG : ∀ᶠ q in 𝓝 (s₀, (0 : ℝ)), G q ∈ range b → q.2 = 0) {u v : Circle}
    (hu : a u = G (s₀, 0)) (hv : b v = G (s₀, 0))
    (hne : (conj (velocity a u) * velocity b v).im ≠ 0) :
    ∃ (f : ℝ → ℝ) (r : ℝ), 0 < r ∧ f 0 = s₀ ∧ ContDiffOn ℝ ∞ f (Metric.ball 0 r) ∧
      ∀ᶠ q in 𝓝 (s₀, (0 : ℝ)), G q ∈ range a ↔ q.1 = f q.2 := by
  obtain ⟨τ, rfl⟩ := Circle.exp_surjective u
  have h0 : |((s₀, (0 : ℝ)) : ℝ × ℝ).2| < 1 := by simp
  -- the circle in the band
  obtain ⟨Ψ, hΨ, hΨG⟩ := hG.isLocalDiffeomorphAt _ h0
  set α : ℝ → S := fun x => a (Circle.exp x) with hα
  have hαs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ α := ha.contMDiff.comp contMDiff_circleExp
  have hατ : α τ = Ψ (s₀, 0) := hu.trans (hΨG hΨ)
  have hsrc : α τ ∈ Ψ.target := hατ ▸ Ψ.map_source hΨ
  set Q : ℝ → ℝ × ℝ := fun x => Ψ.symm (α x) with hQ
  have hN : α ⁻¹' Ψ.target ∈ 𝓝 τ := hαs.continuous.continuousAt (Ψ.open_target.mem_nhds hsrc)
  have hQs : ∀ x ∈ α ⁻¹' Ψ.target, ContDiffAt ℝ ∞ Q x := fun x hx =>
    (((Ψ.symm.contMDiffOn).contMDiffAt (Ψ.open_target.mem_nhds hx)).comp x (hαs x)).contDiffAt
  have hGQ : ∀ x ∈ α ⁻¹' Ψ.target, G (Q x) = α x := fun x hx =>
    (hΨG (Ψ.map_target hx)).trans (Ψ.right_inv hx)
  have hQτ : Q τ = (s₀, 0) := by
    show Ψ.symm (α τ) = _
    rw [hατ]
    exact Ψ.left_inv hΨ
  have hd := ((hQs τ (mem_of_mem_nhds hN)).differentiableAt (by simp)).hasDerivAt
  -- it leaves the line
  have hd2 : (deriv Q τ).2 ≠ 0 := fun h2 => by
    obtain ⟨R, y, w, hR, hRy, hRev, -, hw⟩ := exists_band_velocity hG hb h0 hv
    have hw2 : w.2 = 0 := (hasFDerivAt_snd.comp_hasDerivAt y hR).unique
      ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [hRev, hR.continuousAt.eventually (hRy.symm ▸ hbG)] with z hz hz'
        exact hz' hz))
    have hva : velocity a (Circle.exp τ) = Isotopy.bandDeriv G (s₀, 0) (deriv Q τ) := hQτ ▸
      hG.velocity_eq (hαs.of_le (by simp)) hd (by
        filter_upwards [hN] with x hx
        exact (hGQ x hx).symm)
    obtain ⟨e, he⟩ : ∃ e : ℂ, e = Isotopy.bandDeriv G (s₀, 0) ((1 : ℝ), (0 : ℝ)) := ⟨_, rfl⟩
    have hline : ∀ w : ℝ × ℝ, w.2 = 0 → Isotopy.bandDeriv G (s₀, 0) w = (w.1 : ℂ) * e :=
      fun w hw => by
        rw [he, ← Complex.real_smul, ← map_smul]
        exact congrArg _ (Prod.ext (by simp) (by simp [hw]))
    refine hne ?_
    rw [hva, hw, hline _ h2, hline _ hw2]
    simp only [map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  -- the graph
  let E := Complex.equivRealProdCLM
  obtain ⟨f, r, hr, T, hT, hTN, hf0, hf, hTf, hfT⟩ := exists_graph_im (α := fun x => E.symm (Q x))
    hN (fun x hx => E.symm.contDiff.contDiffAt.comp x (hQs x hx)) (by simp [E, hQτ]) (by
      have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := Q τ)).comp_hasDerivAt τ hd
      have e : (fun x => (E.symm (Q x)).im) = fun x => (Q x).2 := by
        funext x
        simp [E]
      rw [e]
      exact h.deriv ▸ hd2)
  refine ⟨f, r, hr, by simpa [E, hQτ] using hf0, hf, ?_⟩
  -- near the point there are no other points of the circle
  have hO : ∀ᶠ x in 𝓝 (G (s₀, 0)), ∀ w, a w = x → w ∈ Circle.exp '' T := by
    have h1 : Circle.exp '' T ∈ 𝓝 (Circle.exp τ) :=
      isLocalHomeomorph_circleExp.isOpenMap.image_mem_nhds hT
    rw [ha.isEmbedding.nhds_eq_comap, hu] at h1
    obtain ⟨O, hO, hOT⟩ := h1
    filter_upwards [hO] with x hx w hw
    exact hOT (by rwa [mem_preimage, hw])
  filter_upwards [Ψ.open_source.mem_nhds hΨ, hG.contMDiff.continuous.continuousAt hO,
    continuous_snd.continuousAt (Metric.ball_mem_nhds (0 : ℝ) hr)] with q hq hqO hqr
  have hΨq : Ψ.symm (G q) = q := by
    rw [hΨG hq]
    exact Ψ.left_inv hq
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨φ, hφ, rfl⟩ := hqO w hw
    have e : Q φ = q := by rw [hQ, ← hΨq, ← hw]
    simpa [E, e] using hTf φ hφ
  · intro h
    obtain ⟨φ, hφ, hφq⟩ := hfT q.2 hqr
    have e : Q φ = q := by
      have h1 := congrArg E hφq
      rw [E.apply_symm_apply] at h1
      rw [h1]
      exact Prod.ext (by simp [E, h]) (by simp [E])
    exact ⟨Circle.exp φ, by rw [← e]; exact (hGQ φ (hTN hφ)).symm⟩

end FurtherProofs.ContactClass

end
