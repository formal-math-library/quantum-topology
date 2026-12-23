/-
Walls which are continued in other orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Crossing
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FlatSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Crossing

/-!
# Walls which are continued

A part of a wall is found in another four-orbifold, where it is a part of a hypersurface.  Then the
bundle can be changed off this part, so that the hypersurface is a wall.

## Main result

* `FurtherProofs.Orbifold.Wall.exists_continuation`
-/

open scoped Manifold Quaternion
open Set Manifold

namespace FurtherProofs.Orbifold

/-- Metrics which stay straight if the cylinder becomes longer do so too if they are nearer to the
given one. -/
private theorem isStraight_single_mul_line {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : ∀ c > (0 : ℝ), IsStraight ((1 + (c - 1) • Matrix.single 0 0 1) * A)) {c : ℝ} (hc : 0 < c)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsStraight ((1 + (c - 1) • Matrix.single 0 0 1) * ((1 - t) • 1 + t • A)) := fun s hs => by
  have hS : (Matrix.single 0 0 1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) * Matrix.single 0 0 1 =
      Matrix.single 0 0 1 := by simp
  set S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.single 0 0 1
  rcases (mul_le_one₀ hs.2 ht.1 ht.2).eq_or_lt with h1 | h1
  · have h2 : s = 1 := le_antisymm hs.2 (h1 ▸ mul_le_of_le_one_right hs.1 ht.2)
    subst h2
    rw [one_mul] at h1
    subst h1
    simpa using (hA c hc).det_pos
  · have hu := sub_pos.2 h1
    set d := ((1 - s) + s * (1 - t) * c) / (1 - s * t) with hd
    have hd0 : 0 < d := by
      refine div_pos ?_ hu
      have h2 := mul_nonneg hs.1 (sub_nonneg.2 ht.2)
      rcases hs.2.eq_or_lt with rfl | h3
      · have h4 : 0 < 1 - t := by linarith
        simpa using mul_pos h4 hc
      · exact add_pos_of_pos_of_nonneg (sub_pos.2 h3) (mul_nonneg h2 hc.le)
    have h2 : (1 - s) • 1 + s • ((1 + (c - 1) • S) * ((1 - t) • 1 + t • A)) =
        (1 + (d - 1) • S) *
          ((1 - s * t) • 1 + (s * t) • ((1 + (c / d - 1) • S) * A)) := by
      have h3 : (1 + (d - 1) • S) * (1 + (c / d - 1) • S) = 1 + (c - 1) • S := by
        have h4 : (d - 1) + (c / d - 1) + (d - 1) * (c / d - 1) = c - 1 := by
          field_simp
          ring
        simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, hS, ← h4]
        module
      have h4 : (1 - s * t) • (1 + (d - 1) • S) =
          (1 - s * t) • 1 + (s * (1 - t) * (c - 1)) • S := by
        rw [smul_add, smul_smul, hd]
        congr 2
        field_simp
        ring
      rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, mul_add, mul_smul_comm, mul_one,
        mul_smul_comm, ← mul_assoc, h3, h4]
      module
    rw [h2, Matrix.det_mul]
    refine mul_pos ?_ (hA _ (div_pos hc hd0) _ ⟨mul_nonneg hs.1 ht.1, h1.le⟩)
    have h3 := (hA d hd0).det_pos
    have h4 := (hA 1 one_pos).det_pos
    rw [Matrix.det_mul] at h3
    rw [sub_self, zero_smul, add_zero, one_mul] at h4
    exact pos_of_mul_pos_left h3 h4.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {M' : Type*}
  [TopologicalSpace M'] [T2Space M'] [OrbifoldSpace I M'] {T' : MetricFrame I M' 4} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {F : QuaternionBundle T} {F' : QuaternionBundle T'} {N L : SliceDatum J} {r : ℝ}

omit [J.Boundaryless] in
/-- The metric near a wall is carried to another orbifold. -/
private theorem Wall.exists_stretch (k : Wall F N r) {i : OpenPartialHomeomorph M M'}
    (hi : T.IsIdentification T' i) {K : Set M} (hK : IsCompact K) (hKt : K ⊆ k.map.target)
    (hKi : K ⊆ i.source) : ∃ A : T'.Stretch, ∀ x ∈ K, A.toFun (i x) = k.metric.toFun x := by
  obtain ⟨φ, hφ, h0, h1, h01⟩ := exists_isSmoothFunction_zero_one_nhds I
    (k.map.open_target.inter i.open_source).isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.2 (subset_inter hKt hKi))
  have hφs : tsupport φ ⊆ k.map.target ∩ i.source := fun y hy => by_contra fun h' =>
    notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 h0 y h') hy
  have hφi : tsupport φ ⊆ i.source := hφs.trans inter_subset_right
  have hφc : IsCompact (tsupport φ) := k.isCompact_core.of_isClosed_subset (isClosed_tsupport φ)
    ((hφs.trans inter_subset_left).trans k.target_subset)
  obtain ⟨G, hG⟩ := MetricFrame.Stretch.exists_blended (G := k.metric) hφ
    fun x => k.isStraight x _ (h01 x)
  obtain ⟨A, hA, -⟩ := hi.exists_stretch G
    (hφc.image_of_continuousOn (i.continuousOn.mono hφi)).isClosed
    (image_subset_iff.2 fun x hx => i.map_source (hφi hx)) fun x _ hx => by
      rw [hG, image_eq_zero_of_notMem_tsupport fun h => hx (mem_image_of_mem i h), sub_zero,
        one_smul, zero_smul, add_zero]
  refine ⟨A, fun x hx => ?_⟩
  rw [hA x (hKi hx), hG, h1.self_of_nhdsSet x hx, sub_self, zero_smul, one_smul, zero_add]

/-- **Walls are continued.**  Near the hypersurface `c (0, y)` a bundle is isomorphic to the
cylinder over `L`.  Over the part `κ` this hypersurface is found in a wall in another four-orbifold.
Then the bundle can be changed near the hypersurface, off the closed part `C` of this part, so that
the hypersurface is a wall. -/
theorem Wall.exists_continuation (k : Wall F N r) (hr : -4 < r) {i : OpenPartialHomeomorph M M'}
    (hi : F.toMetricBundle.IsIdentification F'.toMetricBundle i)
    {c : OpenPartialHomeomorph (ℝ × L.Slice) M'} (hc : c.source = Ioo (-(r + 4)) (r + 4) ×ˢ univ)
    (hT : L.frame.cylinder.IsPositive T' c) {n : ℝ × L.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hn : ∀ x p q, n x (p * q) = n x p * n x q)
    (hF : L.bundle.cylinder.IsCovered F'.toMetricBundle c n) {f : M' → ℝ} (hf : Continuous f)
    (hfc : ∀ p ∈ c.source, f (c p) = p.1) (hft : ∀ x, |f x| < r + 4 → x ∈ c.target)
    {κ : OpenPartialHomeomorph N.Slice L.Slice} (hκ : ∀ p ∈ k.map.source, p.2 ∈ κ.source →
      k.map p ∈ i.source ∧ i (k.map p) = c (p.1, κ p.2))
    {C : Set L.Slice} (hC : IsClosed C) (hCκ : C ⊆ κ.target) :
    ∃ (S₁ : MetricFrame J L.Slice 3) (B₁ : QuaternionBundle S₁)
      (U : L.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (T₁ : MetricFrame I M' 4) (F₁ : QuaternionBundle T₁)
      (V : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (D : Set M') (hD : IsOpen D)
      (v : Wall F₁ { L with frame := S₁, bundle := B₁, term := 0 } r),
      (∀ x p q, U x (p * q) = U x p * U x q) ∧ L.bundle.IsCovered B₁.toMetricBundle (.refl _) U ∧
      T₁.IsPositive T' (.refl M') ∧ (∀ x p q, V x (p * q) = V x p * V x q) ∧
      F'.IsCovered F₁.toMetricBundle (.refl M') V ∧
      F'.toMetricBundle.IsIdentification F₁.toMetricBundle (.ofSet D hD) ∧
      (∀ x ∈ D, V x = .refl ℝ ℍ[ℝ]) ∧ {x | (r + 4) / 2 ≤ |f x|} ⊆ D ∧
      c '' (univ ×ˢ C ∩ c.source) ⊆ D ∧ (∀ x ∈ v.core, |f x| < (r + 4) / 2) ∧
      ∃ a > 0, (∀ x, v.place x = a * f x) ∧ ∀ p, v.map p = c (a⁻¹ * p.1, p.2) := by
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ, 0 < δ ∧ δ < r + 4 := exists_between (by linarith)
  -- the metric near the part of the hypersurface
  obtain ⟨W₀, hW₀, hCW₀, hW₀κ⟩ := normal_exists_closure_subset hC κ.open_target hCκ
  have hY : IsCompact (κ.symm '' closure W₀) :=
    isClosed_closure.isCompact.image_of_continuousOn (κ.continuousOn_symm.mono hW₀κ)
  have hYκ : κ.symm '' closure W₀ ⊆ κ.source :=
    image_subset_iff.2 fun y hy => κ.map_target (hW₀κ hy)
  have hk {p : ℝ × N.Slice} (hp : p.1 ∈ Icc (-δ) δ) : p ∈ k.map.source := by
    rw [k.source_eq]
    exact ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, mem_univ _⟩
  obtain ⟨A, hA⟩ := k.exists_stretch hi.toIsIdentification
    ((isCompact_Icc.prod hY).image_of_continuousOn (k.map.continuousOn.mono fun p hp => hk hp.1))
    (image_subset_iff.2 fun p hp => k.map.map_source (hk hp.1))
    (image_subset_iff.2 fun p hp => (hκ p (hk hp.1) (hYκ hp.2)).1)
  -- the smaller cylinder
  have hO : IsOpen (Ioo (-δ) δ ×ˢ (univ : Set L.Slice)) := isOpen_Ioo.prod isOpen_univ
  set c' := c.restrOpen _ hO
  have hc' : c'.source = Ioo (-δ) δ ×ˢ univ := inter_eq_right.2 fun p hp => by
    rw [hc]
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  set κ' := (κ.symm.restrOpen W₀ hW₀).symm
  have hκ' {y : N.Slice} (hy : y ∈ κ'.source) : y ∈ κ.source ∧ κ y ∈ W₀ := hy
  have hq : IsOpen (Ioo (-δ) δ ×ˢ κ'.source) := isOpen_Ioo.prod κ'.open_source
  set q := k.map.restrOpen _ hq
  have hqA {p : ℝ × N.Slice} (hp : p ∈ q.source) :
      A.toFun (i (k.map p)) = k.metric.toFun (k.map p) :=
    hA _ ⟨p, ⟨Ioo_subset_Icc_self hp.2.1, κ p.2, subset_closure (hκ' hp.2.2).2,
      κ.left_inv (hκ' hp.2.2).1⟩, rfl⟩
  have hP : N.bundle.cylinder.toMetricBundle.IsIdentification (F'.stretch A).toMetricBundle
      (((OpenPartialHomeomorph.refl ℝ).prod κ').trans c') := by
    refine (k.isIdentification.trans ((hi.restrOpen q.open_target).stretch (G := A)
      (G' := k.metric) fun x hx => ?_)).of_eqOnSource ⟨ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩,
        fun p hp => ?_⟩
    · have h := hqA (q.map_target hx.2)
      rwa [show k.map (q.symm x) = x from q.right_inv hx.2] at h
    · have h : p ∈ q.source := ⟨hk (Ioo_subset_Icc_self hp.2.2.1), hp.2.2.1, hp.1.2⟩
      exact ⟨h.1, (hκ p h.1 (hκ' h.2.2).1).1, q.map_source h⟩
    · have h : q.symm (k.map p) ∈ q.source := q.map_target hp.2.2
      rw [show q.symm (k.map p) = p from k.map.left_inv hp.1] at h
      exact ⟨⟨mem_univ _, h.2.2⟩, by rw [hc']; exact ⟨h.2.1, mem_univ _⟩⟩
    · exact (hκ p (hk (Ioo_subset_Icc_self hp.2.2.1)) (hκ' hp.1.2).1).2.symm
  -- the bundle over the hypersurface
  obtain ⟨S₁, B₁, U, n₁, W, hW, hCW, hS₁, hU, hB₁, hn₁, hF₁, hnW, hA₁⟩ :=
    QuaternionBundle.exists_bundle_of_crossing (κ := Unit) hδ hc' (hT.restrOpen hO) hn
      (.of_forall fun p hp => ⟨n, .rfl, c, hp.1, .rfl, hF⟩) Subsingleton.pairwise (fun _ => hP) hC
      fun y hy => mem_iUnion.2 ⟨(), hCκ hy, hCW₀ hy⟩
  have hA₁' : B₁.cylinder.toMetricBundle.IsIdentification (F'.stretch A).toMetricBundle
      (c'.restrOpen (univ ×ˢ (W ∩ κ'.target)) (isOpen_univ.prod (hW.inter κ'.open_target))) :=
    (hA₁.restrOpen (isOpen_univ.prod κ'.open_target)).of_eqOnSource
      ⟨ext fun p => ⟨fun hp => ⟨⟨hp.1, mem_univ _, hp.2.2.1⟩, mem_univ _, hp.2.2.2⟩, fun hp =>
        ⟨hp.1.1, mem_univ _, hp.1.2.2, hp.2.2⟩⟩, fun _ _ => rfl⟩
  -- the hypersurface becomes a wall
  have hT₁ := hS₁.cylinder_refl.trans (hT.restrOpen hO)
  rw [OpenPartialHomeomorph.refl_trans] at hT₁
  have hft' (x : M') (hx : |f x| < δ) : x ∈ c'.target := by
    have h := hft x (hx.trans hδr)
    have h' := hfc _ (c.map_target h)
    rw [c.right_inv h] at h'
    exact ⟨h, h' ▸ abs_lt.1 hx, mem_univ _⟩
  have hs (p : ℝ × L.Slice) (hp : p ∈ c'.source) (hpW : p.2 ∈ W ∩ κ'.target) (b : ℝ) (hb : 0 < b)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : IsStraight
        ((1 + (b - 1) • Matrix.single 0 0 1) * ((1 - t) • 1 + t • A.toFun (c' p))) := by
    have h : (p.1, κ.symm p.2) ∈ q.source :=
      ⟨hk (Ioo_subset_Icc_self hp.2.1), hp.2.1, κ'.map_target hpW.2⟩
    have h' := (hκ _ h.1 (hκ' h.2.2).1).2
    rw [κ.right_inv hpW.2.1] at h'
    rw [show c' p = _ from h'.symm, hqA h]
    exact isStraight_single_mul_line (fun a ha => k.isStraight_mul ha (k.map.map_source h.1)) hb ht
  obtain ⟨T₁, F₁, V, D, hD, v, h1, h2, h3, h4, h5, h6, h7, h8, a, ha, h9, h10⟩ :=
    exists_wall_of_crossing (N := { L with frame := S₁, bundle := B₁, term := 0 }) (r := r) hδ hc'
      hT₁ hn₁ hF₁ hf (fun p hp => hfc p hp.1) hft' hC (hW.inter κ'.open_target)
      (fun y hy => ⟨hCW hy, hCκ hy, hCW₀ hy⟩) (fun p hp => hnW p hp.1) hA₁' hs hr
  refine ⟨S₁, B₁, U, T₁, F₁, V, D, hD, v, hU, hB₁, h1, h2, h3, h4, h5, fun x hx => h6 ?_, ?_,
    fun x hx => (h8 x hx).trans (by linarith), a, ha, h9, h10⟩
  · exact le_trans (by linarith) (show (r + 4) / 2 ≤ |f x| from hx)
  · rintro _ ⟨p, hp, rfl⟩
    by_cases h : |p.1| < δ
    · exact h7 ⟨p, ⟨hp.1, hp.2, abs_lt.1 h, mem_univ _⟩, rfl⟩
    · refine h6 (show δ / 2 ≤ |f (c p)| from ?_)
      rw [hfc p hp.2]
      linarith

end FurtherProofs.Orbifold
