/-
Walls which cross others.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Metrics
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PrescribedFibres
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.CarriedBack
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Restretch
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Stretched

/-!
# Walls which cross others

A bundle over a four-orbifold is isomorphic to a cylinder near a closed three-orbifold, and over a
part of it the bundle with another metric is already this cylinder.  Then the bundle can be changed
off a closed part of that part, so that the three-orbifold is a wall.

## Main result

* `FurtherProofs.Orbifold.exists_wall_of_crossing`.
-/

open scoped Manifold Quaternion
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {N : SliceDatum J}
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : T.Stretch} {δ r : ℝ} {f : M → ℝ}
  {c : OpenPartialHomeomorph (ℝ × N.Slice) M} {C W : Set N.Slice}

/-- Near the hypersurface `c (0, y)` the bundle is the cylinder with the metric `K`. -/
private theorem exists_wall_of_stretch_cylinder (hδ : 0 < δ) (hc : c.source = Ioo (-δ) δ ×ˢ univ)
    {K : N.frame.cylinder.Stretch}
    (hF : (N.bundle.cylinder.stretch K).toMetricBundle.IsIdentification F.toMetricBundle c)
    (hs : ∀ p ∈ c.source, ∀ k > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, IsStraight
      ((1 + (k - 1) • Matrix.single 0 0 1) * ((1 - t) • 1 + t • (K.toFun p)⁻¹)))
    (hf : Continuous f) (hfc : ∀ p ∈ c.source, f (c p) = p.1) (hft : ∀ x, |f x| < δ → x ∈ c.target)
    (hr : -4 < r) : ∃ w : Wall F N r, (∀ x ∈ w.core, |f x| < δ / 2) ∧
      ∃ k > 0, (∀ x, w.place x = k * f x) ∧ ∀ p, w.map p = c (k⁻¹ * p.1, p.2) := by
  have hfs {x : M} (hx : x ∈ c.target) : f x = (c.symm x).1 := by
    rw [← hfc _ (c.map_target hx), c.right_inv hx]
  -- the metric of the cylinder is taken back near the hypersurface
  obtain ⟨ψ, hψ, h0, h1, h01⟩ := exists_isSmoothFunction_zero_one_nhds (𝓘(ℝ, ℝ).prod J)
    (isClosed_le continuous_const continuous_fst.abs :
      IsClosed {p : ℝ × N.Slice | 3 / 4 * δ ≤ |p.1|})
    (isClosed_le continuous_fst.abs continuous_const : IsClosed {p : ℝ × N.Slice | |p.1| ≤ δ / 2})
    (disjoint_left.2 fun p hp hp' => by
      have h1 : 3 / 4 * δ ≤ |p.1| := hp
      have h2 : |p.1| ≤ δ / 2 := hp'
      linarith)
  have h0' {p : ℝ × N.Slice} (hp : 3 / 4 * δ ≤ |p.1|) : ψ p = 0 := h0.self_of_nhdsSet p hp
  have hK (p : ℝ × N.Slice) : (K.relative 1).toFun p = (K.toFun p)⁻¹ := one_mul _
  obtain ⟨L, hL⟩ := MetricFrame.Stretch.exists_blended (G := K.relative 1) hψ fun p => by
    rw [hK]
    by_cases hp : p ∈ c.source
    · simpa using (hs p hp 1 one_pos (ψ p) (h01 p)).det_pos
    · rw [h0' (le_of_not_gt fun h => hp (hc ▸ ⟨abs_lt.1 (by linarith), mem_univ _⟩))]
      simp
  obtain ⟨A, hA, -⟩ := hF.toIsIdentification.exists_stretch L
    (isClosed_le hf.abs continuous_const : IsClosed {x | |f x| ≤ 3 / 4 * δ})
    (fun x hx => hft x (lt_of_le_of_lt hx (by linarith))) fun p hp hp' => by
      have h1 : ¬|f (c p)| ≤ 3 / 4 * δ := hp'
      rw [hfc p hp, not_le] at h1
      rw [hL, h0' h1.le]
      simp
  -- the smaller neighbourhood
  have hO : IsOpen (Ioo (-(δ / 2)) (δ / 2) ×ˢ (univ : Set N.Slice)) := isOpen_Ioo.prod isOpen_univ
  have hcO : (c.restrOpen _ hO).source = Ioo (-(δ / 2)) (δ / 2) ×ˢ univ :=
    inter_eq_right.2 fun p hp => by
      rw [hc]
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  have hAK {p : ℝ × N.Slice} (hp : p ∈ (c.restrOpen _ hO).source) :
      A.toFun (c p) = (K.toFun p)⁻¹ := by
    rw [hA p hp.1, hL, hK, h1.self_of_nhdsSet p (abs_lt.2 hp.2.1).le, sub_self, zero_smul, one_smul,
      zero_add]
  have h2 := ((hF.restrOpen hO).symm.restretch_of_mul_eq_one (G' := A) fun x hx => by
    have h3 := hAK ((c.restrOpen _ hO).map_target hx)
    rw [show c ((c.restrOpen _ hO).symm x) = x from c.right_inv hx.1] at h3
    rw [h3]
    exact Matrix.nonsing_inv_mul _ (K.det_pos _).ne'.isUnit).symm
  obtain ⟨w, hw, hw', hm⟩ := exists_wall_of_stretch (half_pos hδ) hcO h2 (fun p hp k hk t ht => by
    convert hs p hp.1 k hk t ht using 4
    exact hAK hp) hf (fun p hp => hfc p hp.1) (fun x hx => by
      have h3 := hft x (by linarith)
      refine ⟨h3, abs_lt.1 ?_, mem_univ _⟩
      rwa [← hfs h3]) hr
  refine ⟨w, fun x hx => by linarith [hw' x hx], 8 * (r + 4) / (δ / 2), ?_, hw, fun p => ?_⟩
  · exact div_pos (by linarith) (half_pos hδ)
  · rw [inv_div]
    exact hm p

/-- The metric of the cylinder moves to the given one near the part `C`. -/
private theorem exists_stretch_cylinder (hδ : 0 < δ) (hc : c.source = Ioo (-δ) δ ×ˢ univ)
    (hf : Continuous f) (hfc : ∀ p ∈ c.source, f (c p) = p.1) (hC : IsClosed C) (hW : IsOpen W)
    (hCW : C ⊆ W) (hA : N.frame.cylinder.IsIdentification (T.stretch A)
      (c.restrOpen (univ ×ˢ W) (isOpen_univ.prod hW)))
    (hs : ∀ p ∈ c.source, p.2 ∈ W → ∀ t ∈ Icc (0 : ℝ) 1,
      0 < ((1 - t) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + t • A.toFun (c p)).det) :
    ∃ (φ : M → ℝ) (K : N.frame.cylinder.Stretch) (D : Set M), IsOpen D ∧ (∀ x, φ x ∈ Icc 0 1) ∧
      (∀ p ∈ c.source, p.2 ∉ W → φ (c p) = 0) ∧ (∀ x ∈ D, φ x = 1) ∧
      c '' Icc (-(7 / 8 * δ)) (7 / 8 * δ) ×ˢ C ⊆ D ∧
      ∀ p ∈ c.source, (K.toFun p)⁻¹ = (1 - φ (c p)) • 1 + φ (c p) • A.toFun (c p) := by
  set j := c.restrOpen (univ ×ˢ W) (isOpen_univ.prod hW)
  have hI : Icc (-(7 / 8 * δ)) (7 / 8 * δ) ×ˢ C ⊆ j.source := fun p hp => by
    refine ⟨?_, mem_univ _, hCW hp.2⟩
    rw [hc]
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  have hZ : IsCompact (c '' Icc (-(7 / 8 * δ)) (7 / 8 * δ) ×ˢ C) :=
    (isCompact_Icc.prod hC.isCompact).image_of_continuousOn (c.continuousOn.mono fun p hp =>
      (hI hp).1)
  have hZd : Disjoint (j.targetᶜ ∪ {x | 15 / 16 * δ ≤ |f x|})
      (c '' Icc (-(7 / 8 * δ)) (7 / 8 * δ) ×ˢ C) := disjoint_right.2 fun x ⟨p, hp, hx⟩ hx' => by
    subst hx
    obtain hx' | (hx' : 15 / 16 * δ ≤ |f (c p)|) := hx'
    · exact hx' (j.map_source (hI hp))
    · rw [hfc p (hI hp).1] at hx'
      linarith [abs_le.2 hp.1]
  obtain ⟨φ, hφ, h0, h1, h01⟩ := exists_isSmoothFunction_zero_one_nhds I
    (j.open_target.isClosed_compl.union (isClosed_le continuous_const hf.abs)) hZ.isClosed hZd
  obtain ⟨D, hD, hZD, hD1⟩ := eventually_nhdsSet_iff_exists.1 h1
  have hφs : tsupport φ ⊆ j.target ∩ {x | |f x| < 15 / 16 * δ} := fun x hx => by
    by_contra h
    refine notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 h0 x ?_) hx
    exact or_iff_not_imp_left.2 fun h2 => show 15 / 16 * δ ≤ |f x| from
      not_lt.1 fun h3 => h ⟨not_not.1 h2, h3⟩
  have hφ0 {x : M} (hx : x ∉ j.target) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (hφs h).1
  have hjW {p : ℝ × N.Slice} (hp : p ∈ c.source) (hp' : p.2 ∉ W) : c p ∉ j.target := fun h => by
    have h2 := (j.map_target h).2.2
    rw [show j.symm (c p) = p from c.left_inv hp] at h2
    exact hp' h2
  obtain ⟨B, hB⟩ := MetricFrame.Stretch.exists_blended (G := A) hφ fun x => by
    by_cases hx : x ∈ j.target
    · have h2 := hs _ (j.map_target hx).1 (j.map_target hx).2.2 (φ x) (h01 x)
      rwa [show c (j.symm x) = x from j.right_inv hx] at h2
    · rw [hφ0 hx]
      simp
  -- the metric of the cylinder
  have hI' : IsClosed (Icc (-(15 / 16 * δ)) (15 / 16 * δ) ×ˢ univ ∩ c ⁻¹' tsupport φ) := by
    refine (c.continuousOn.mono fun p hp => ?_).preimage_isClosed_of_isClosed
      (isClosed_Icc.prod isClosed_univ) (isClosed_tsupport φ)
    rw [hc]
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  set Z := Icc (-(15 / 16 * δ)) (15 / 16 * δ) ×ˢ univ ∩ c ⁻¹' tsupport φ
  have hZ0 {p : ℝ × N.Slice} (hp : p ∈ c.source) (hp' : p ∉ Z) : φ (c p) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hp' ⟨⟨abs_le.1 (hfc p hp ▸ (hφs h).2.le),
      mem_univ _⟩, h⟩
  have hZj : Z ⊆ j.source := fun p hp => by
    have h2 : p ∈ c.source := by
      rw [hc]
      exact ⟨⟨by linarith [hp.1.1.1], by linarith [hp.1.1.2]⟩, mem_univ _⟩
    exact ⟨h2, not_not.1 fun h => hjW h2 (fun h3 => h ⟨mem_univ _, h3⟩) (hφs hp.2).1⟩
  obtain ⟨K, hK, hK'⟩ := hA.exists_stretch_source ⟨B.inv.toFun, B.inv.det_pos, B.inv.contMDiffOn⟩
    (C := Z) hI' hZj fun p hp hp' => by
      show (B.toFun (c p))⁻¹ = 1
      rw [hB, hZ0 hp.1 hp']
      simp
  refine ⟨φ, K, D, hD, h01, fun p hp hp' => hφ0 (hjW hp hp'), hD1, hZD, fun p hp => ?_⟩
  by_cases hp' : p ∈ Z
  · rw [hK p (hZj hp'), ← hB]
    exact Matrix.nonsing_inv_nonsing_inv _ (B.det_pos _).ne'.isUnit
  · rw [hK' p hp', hZ0 hp hp']
    simp

/-- **A wall which crosses others.**  Near the hypersurface `c (0, y)` a bundle is given up to the
isometries `n` of the fibres.  Over the part `W` it is the cylinder with the metric `A`.  Then the
bundle can be changed near the hypersurface, off the closed part `C` of `W`, so that the
hypersurface is a wall. -/
theorem exists_wall_of_crossing (hδ : 0 < δ) (hc : c.source = Ioo (-δ) δ ×ˢ univ)
    (hT : N.frame.cylinder.IsPositive T c) {n : ℝ × N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hn : ∀ x p q, n x (p * q) = n x p * n x q)
    (hF : N.bundle.cylinder.IsCovered F.toMetricBundle c n) (hf : Continuous f)
    (hfc : ∀ p ∈ c.source, f (c p) = p.1) (hft : ∀ x, |f x| < δ → x ∈ c.target) (hC : IsClosed C)
    (hW : IsOpen W) (hCW : C ⊆ W) (hnW : ∀ p, p.2 ∈ W → n p = .refl ℝ ℍ[ℝ])
    (hA : N.bundle.cylinder.toMetricBundle.IsIdentification (F.stretch A).toMetricBundle
      (c.restrOpen (univ ×ˢ W) (isOpen_univ.prod hW)))
    (hs : ∀ p ∈ c.source, p.2 ∈ W → ∀ k > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, IsStraight
      ((1 + (k - 1) • Matrix.single 0 0 1) * ((1 - t) • 1 + t • A.toFun (c p)))) (hr : -4 < r) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (D : Set M)
      (hD : IsOpen D) (w : Wall F₁ N r), T₁.IsPositive T (.refl M) ∧
        (∀ x p q, V x (p * q) = V x p * V x q) ∧ F.IsCovered F₁.toMetricBundle (.refl M) V ∧
        F.toMetricBundle.IsIdentification F₁.toMetricBundle (.ofSet D hD) ∧
        (∀ x ∈ D, V x = .refl ℝ ℍ[ℝ]) ∧ {x | δ / 2 ≤ |f x|} ⊆ D ∧ c '' (univ ×ˢ C ∩ c.source) ⊆ D ∧
        (∀ x ∈ w.core, |f x| < δ / 2) ∧ ∃ k > 0, (∀ x, w.place x = k * f x) ∧
          ∀ p, w.map p = c (k⁻¹ * p.1, p.2) := by
  obtain ⟨φ, K, D₀, hD₀, h01, hφ0, hφ1, hCD, hK⟩ := exists_stretch_cylinder hδ hc hf hfc hC hW hCW
    hA.toIsIdentification fun p hp hp' t ht => by
      simpa using (hs p hp hp' 1 one_pos t ht).det_pos
  have hDW {p : ℝ × N.Slice} (hp : p ∈ c.source) (hp' : c p ∈ D₀) : p.2 ∈ W :=
    not_not.1 fun h => zero_ne_one ((hφ0 p hp h).symm.trans (hφ1 _ hp'))
  have hstr (p : ℝ × N.Slice) (hp : p ∈ c.source) (k : ℝ) (hk : 0 < k) (t : ℝ) (ht : t ∈ Icc 0 1) :
      IsStraight ((1 + (k - 1) • Matrix.single 0 0 1) * ((1 - t) • 1 + t • (K.toFun p)⁻¹)) := by
    rw [hK p hp]
    by_cases hp' : p.2 ∈ W
    · convert hs p hp hp' k hk (t * φ (c p)) ⟨mul_nonneg ht.1 (h01 _).1,
        mul_le_one₀ ht.2 (h01 _).1 (h01 _).2⟩ using 2
      module
    · rw [hφ0 p hp hp', sub_zero, one_smul, zero_smul, add_zero, ← add_smul, sub_add_cancel,
        one_smul, mul_one, Matrix.single_eq_single_vecMulVec_single, ← Matrix.smul_vecMulVec]
      exact isStraight_one_add_vecMulVec (by simp [hk])
  -- the cylinder with the metric `K` is the given bundle over `D₀`
  have h1 : (N.bundle.cylinder.stretch K).toMetricBundle.IsIdentification F.toMetricBundle
      (c.trans (.ofSet D₀ hD₀)) := by
    refine ((hA.trans ((F.stretch A).toMetricBundle.isIdentification_ofSet
      hD₀)).restretch_of_mul_eq_one (G' := K) fun p hp => ?_).of_eqOnSource ⟨?_, fun _ _ => rfl⟩
    · have h2 : A.toFun (c p) = (K.toFun p)⁻¹ := by
        rw [hK p hp.1.1, hφ1 (c p) hp.2, sub_self, zero_smul, one_smul, zero_add]
      exact (congrArg _ h2).trans (Matrix.mul_nonsing_inv _ (K.det_pos p).ne'.isUnit)
    · exact ext fun p => ⟨fun hp => ⟨⟨hp.1, mem_univ _, hDW hp.1 hp.2⟩, hp.2⟩,
        fun hp => ⟨hp.1.1, hp.2⟩⟩
  have hfa : Continuous fun x => |f x| := hf.abs
  have hO : IsOpen (Ioo (-(15 / 32 * δ)) (15 / 32 * δ) ×ˢ (univ : Set N.Slice)) :=
    isOpen_Ioo.prod isOpen_univ
  have hD : IsOpen (D₀ ∪ {x | 15 / 32 * δ < |f x|}) := hD₀.union (isOpen_lt continuous_const hfa)
  have hjD {p : ℝ × N.Slice} (hp : p ∈ (c.restrOpen _ hO).source)
      (hp' : c p ∈ D₀ ∪ {x | 15 / 32 * δ < |f x|}) : c p ∈ D₀ := hp'.resolve_right fun h => by
    have h2 : 15 / 32 * δ < |f (c p)| := h
    rw [hfc p hp.1] at h2
    exact h2.not_gt (abs_lt.2 hp.2.1)
  have hfs {x : M} (hx : x ∈ c.target) : f x = (c.symm x).1 := by
    rw [← hfc _ (c.map_target hx), c.right_inv hx]
  obtain ⟨T₁, F₁, V, s, hs', h2, h3, h4, h5, -, h6, h7, h8⟩ :=
    QuaternionBundle.exists_isIdentification_restrOpen_of_trans (F' := N.bundle.cylinder.stretch K)
      (F := F) ((hT.stretch K).restrOpen hO) hn (fun p hp => by
        obtain ⟨e, W, he⟩ := hF p hp.1
        exact ⟨_, W, he.toIsLift.restrOpen hO hp.2, fun k l y hy => he.isCovered k l y hy.1,
          fun hy => he.apply_eq hy.1⟩) hD ((h1.restrOpen hO).of_eqOnSource
            ⟨ext fun p => ⟨fun hp => ⟨⟨hp.1.1, hjD hp.1 hp.2⟩, hp.1.2⟩,
              fun hp => ⟨⟨hp.1.1, hp.2⟩, .inl hp.1.2⟩⟩, fun _ _ => rfl⟩)
      (fun p hp hp' => hnW p (hDW hp.1 (hjD hp hp')))
      (isClosed_le hfa continuous_const : IsClosed {x | |f x| ≤ 7 / 16 * δ}) fun x hx => by
        have h2 : |f x| ≤ 7 / 16 * δ := hx
        have h3 := hft x (by linarith)
        refine ⟨h3, abs_lt.1 ?_, mem_univ _⟩
        rw [← hfs h3]
        linarith
  have hO₁ : IsOpen (Ioo (-(7 / 16 * δ)) (7 / 16 * δ) ×ˢ (univ : Set N.Slice)) :=
    isOpen_Ioo.prod isOpen_univ
  have hj {p : ℝ × N.Slice} (hp : p ∈ (c.restrOpen _ hO₁).source) :
      p ∈ ((c.restrOpen _ hO).restrOpen s hs').source := by
    have h1 : |f (c p)| ≤ 7 / 16 * δ := by
      rw [hfc p hp.1]
      exact (abs_lt.2 hp.2.1).le
    have h2 := OpenPartialHomeomorph.map_target _ (h6 h1)
    rwa [show ((c.restrOpen _ hO).restrOpen s hs').symm (c p) = p from c.left_inv hp.1] at h2
  obtain ⟨w, hw, k, hk, hwk, hm⟩ := exists_wall_of_stretch_cylinder (c := c.restrOpen _ hO₁)
    (by linarith) (inter_eq_right.2 fun p hp => by
      rw [hc]
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩)
    ((h7.restrOpen hO₁).of_eqOnSource
      ⟨ext fun p => ⟨fun hp => ⟨hj hp, hp.2⟩, fun hp => ⟨hp.1.1.1, hp.2⟩⟩, fun _ _ => rfl⟩)
    (fun p hp => hstr p hp.1) hf (fun p hp => hfc p hp.1) (fun x hx => by
      have h1 := hft x (by linarith)
      refine ⟨h1, abs_lt.1 ?_, mem_univ _⟩
      rwa [← hfs h1]) hr
  refine ⟨T₁, F₁, V, _, hD, w, h2, h3, h4, h8, h5, fun x hx => .inr ?_, ?_, fun x hx => ?_, k, hk,
    hwk, hm⟩
  · have h1 : δ / 2 ≤ |f x| := hx
    show 15 / 32 * δ < |f x|
    linarith
  · rintro _ ⟨p, hp, rfl⟩
    by_cases h1 : |p.1| ≤ 7 / 8 * δ
    · exact .inl (hCD ⟨p, ⟨abs_le.1 h1, hp.1.2⟩, rfl⟩)
    · refine .inr (show 15 / 32 * δ < |f (c p)| from ?_)
      rw [hfc p hp.2]
      linarith
  · linarith [hw x hx]

end FurtherProofs.Orbifold
