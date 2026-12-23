/-
Automorphisms over joined orbifolds which are gauge transformations of both parts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.MatchedPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.JoinedAutomorphisms

/-!
# Gauge transformations of the parts and signs on the necks

An automorphism of a bundle over an orbifold which consists of two others may be a gauge
transformation of both parts.  On each neck these two differ by a sign.  All signs occur.  The
automorphism is a gauge transformation of the whole orbifold if the signs are those of locally
constant functions on the parts.

## Main definition

* `FurtherProofs.Orbifold.HasNeckSigns F' F'' a a' c U ζ`: the signs `ζ` of the automorphism `U`.

## Main results

* `FurtherProofs.Orbifold.IsJoin.exists_hasNeckSigns`: automorphisms have signs.
* `FurtherProofs.Orbifold.IsJoin.exists_hasNeckSigns_eq`: all signs occur.
* `FurtherProofs.Orbifold.IsJoin.mem_innerAutomorphisms_iff`: **gauge transformations**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] [I₁.Boundaryless] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I₂ R] [I₂.Boundaryless] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {a : OpenPartialHomeomorph L M}
  {a' : OpenPartialHomeomorph R M} {c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Slice) M}

/-- On the neck `c` the automorphism `U` is given by a section, which is `g` before the middle and
`ζ g'` after it. -/
def HasNeckSign {K : SliceDatum J} (a : L → M) (a' : R → M)
    (c : OpenPartialHomeomorph (ℝ × K.Slice) M) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (g : L → ℍ[ℝ])
    (g' : R → ℍ[ℝ]) (ζ : ℤˣ) : Prop :=
  ∃ n : ℝ × K.Slice → ℍ[ℝ], ∃ δ > 0, ∀ t, |t| < δ → ∀ y,
    K.bundle.cylinder.IsSmoothAt n (t, y) ∧ ‖n (t, y)‖ = 1 ∧
      (∀ q, U (c (t, y)) q = n (t, y) * q * (n (t, y))⁻¹) ∧
        (∀ x, a x = c (t, y) → n (t, y) = g x) ∧ ∀ x, a' x = c (t, y) → n (t, y) = ζ • g' x

/-- The automorphism `U` is a gauge transformation of both parts.  These differ by the signs `ζ` on
the necks. -/
def HasNeckSigns (F' : QuaternionBundle T') (F'' : QuaternionBundle T'') (a : L → M) (a' : R → M)
    (c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Slice) M) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (ζ : η → ℤˣ) : Prop :=
  ∃ g ∈ F'.gaugeGroup, ∃ g' ∈ F''.gaugeGroup, (∀ x q, U (a x) q = g x * q * (g x)⁻¹) ∧
    (∀ x q, U (a' x) q = g' x * q * (g' x)⁻¹) ∧ ∀ k, HasNeckSign a a' (c k) U g g' (ζ k)

private theorem units_smul_conj (ζ : ℤˣ) (p q : ℍ[ℝ]) : ζ • p * q * (ζ • p)⁻¹ = p * q * p⁻¹ := by
  rcases Int.units_eq_one_or ζ with rfl | rfl <;> simp [inv_neg]

private theorem norm_units_smul (ζ : ℤˣ) (q : ℍ[ℝ]) : ‖ζ • q‖ = ‖q‖ := by
  rcases Int.units_eq_one_or ζ with rfl | rfl <;> simp

private theorem eq_of_units_smul_eq {ζ ξ : ℤˣ} {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (h : ζ • q = ξ • q) :
    ζ = ξ := by
  have h1 : q + q ≠ 0 := fun h1 => by
    rw [← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero, ← norm_eq_zero, hq] at h1
    exact one_ne_zero h1
  rcases Int.units_eq_one_or ζ with rfl | rfl <;> rcases Int.units_eq_one_or ξ with rfl | rfl <;>
    simp_all [eq_neg_iff_add_eq_zero, neg_eq_iff_add_eq_zero]

omit [I.Boundaryless] in
private theorem isSmoothAt_units_smul {f : M → ℍ[ℝ]} {x : M} (hf : F.IsSmoothAt f x) (ζ : ℤˣ) :
    F.IsSmoothAt (fun y => ζ • f y) x := by
  have h1 := hf.smul (φ := fun _ => ((ζ : ℤ) : ℝ)) contMDiffAt_const
  convert h1 using 2 with y
  rcases Int.units_eq_one_or ζ with rfl | rfl <;> simp

private theorem symm_apply {L : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {p : ℍ[ℝ]} (hp : ‖p‖ = 1)
    (hL : ∀ q, L q = p * q * p⁻¹) (q : ℍ[ℝ]) : L.symm q = p⁻¹ * q * p := by
  have h0 : p ≠ 0 := norm_ne_zero_iff.1 (by simp [hp])
  rw [L.symm_apply_eq, hL]
  simp [mul_assoc, h0]

private theorem inv_mul_apply {U V : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {p r : ℍ[ℝ]} (hp : ‖p‖ = 1)
    (hU : ∀ q, U q = p * q * p⁻¹) (hV : ∀ q, V q = r * q * r⁻¹) (q : ℍ[ℝ]) :
    (U⁻¹ * V) q = p⁻¹ * r * q * (p⁻¹ * r)⁻¹ := by
  refine (symm_apply hp hU (V q)).trans ?_
  rw [hV, mul_inv_rev, inv_inv]
  simp only [mul_assoc]

omit [J.Boundaryless] in
/-- The signs of quotients. -/
theorem HasNeckSigns.inv_mul {U V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {ζ ξ : η → ℤˣ} {a : L → M} {a' : R → M}
    (hU : HasNeckSigns F' F'' a a' c U ζ) (hV : HasNeckSigns F' F'' a a' c V ξ) :
    HasNeckSigns F' F'' a a' c (U⁻¹ * V) (ζ⁻¹ * ξ) := by
  obtain ⟨g, hg, g', hg', h1, h2, h3⟩ := hU
  obtain ⟨p, hp, p', hp', h4, h5, h6⟩ := hV
  refine ⟨_, mul_mem (QuaternionBundle.inv_mem_gaugeGroup hg) hp, _,
    mul_mem (QuaternionBundle.inv_mem_gaugeGroup hg') hp', fun x => inv_mul_apply (hg.2 x) (h1 x)
      (h4 x), fun x => inv_mul_apply (hg'.2 x) (h2 x) (h5 x), fun k => ?_⟩
  obtain ⟨n, δ, hδ, h7⟩ := h3 k
  obtain ⟨m, δ', hδ', h8⟩ := h6 k
  refine ⟨fun p => (n p)⁻¹ * m p, min δ δ', lt_min hδ hδ', fun t ht y => ?_⟩
  obtain ⟨ht, ht'⟩ := lt_min_iff.1 ht
  obtain ⟨h9, h10, h11, h12, h13⟩ := h7 t ht y
  obtain ⟨h14, h15, h16, h17, h18⟩ := h8 t ht' y
  refine ⟨QuaternionBundle.isSmoothAt_mul (QuaternionBundle.isSmoothAt_inv h9
    (norm_ne_zero_iff.1 (by simp [h10]))) h14, by simp [h10, h15], inv_mul_apply h10 h11 h16,
      fun x hx => congrArg₂ (fun q r => q⁻¹ * r) (h12 x hx) (h17 x hx), fun x hx => ?_⟩
  show (n (t, y))⁻¹ * m (t, y) = ((ζ k)⁻¹ * ξ k) • ((g' x)⁻¹ * p' x)
  rw [h13 x hx, h18 x hx, Int.units_inv_eq_self]
  rcases Int.units_eq_one_or (ζ k) with h | h <;> rcases Int.units_eq_one_or (ξ k) with h' | h' <;>
    simp [h, h', inv_neg]

omit [I.Boundaryless] [J.Boundaryless] in
/-- Locally constant signs are constant on connected ends. -/
private theorem exists_forall_eq {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) {k : κ}
    [ConnectedSpace (N k).Slice] {σ : M → ℤˣ} (hσ : IsLocallyConstant σ) :
    ∃ s, ∀ t, 0 < ε k * t → ∀ y, σ ((W.endAt k).map (t, y)) = s := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty (N k).Slice)
  have h1 : IsPreconnected ((W.endAt k).map '' {p | 0 < ε k * p.1}) := by
    have h2 : {p : ℝ × (N k).Slice | 0 < ε k * p.1} = {t | 0 < ε k * t} ×ˢ univ := by
      ext p
      simp
    refine IsPreconnected.image ?_ _ ((W.endAt k).map.continuousOn.mono fun p hp =>
      ((W.endAt k).mem_source_map p).2 hp)
    rw [h2]
    exact (convex_halfSpace_gt (IsLinearMap.isLinearMap_smul (ε k)) 0).isPreconnected.prod
      isPreconnected_univ
  exact ⟨σ ((W.endAt k).map (ε k, y₀)), fun t ht y => hσ.apply_eq_of_isPreconnected h1 ⟨_, ht, rfl⟩
    ⟨(ε k, y₀), one_pos.trans_eq (W.sign_mul_self k).symm, rfl⟩⟩

omit [I.Boundaryless] in
/-- On one side of a neck the section differs by a sign from that of the part which lies there. -/
private theorem exists_side {K : SliceDatum J} [ConnectedSpace K.Slice]
    {c : OpenPartialHomeomorph (ℝ × K.Slice) M}
    (hc : K.bundle.cylinder.AgreesAlong F.toMetricBundle c)
    (ha : F'.AgreesAlong F.toMetricBundle a) {g : L → ℍ[ℝ]} (hg : g ∈ F'.gaugeGroup)
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hgU : ∀ x q, U (a x) q = g x * q * (g x)⁻¹) {S : Set ℝ}
    (hS : Convex ℝ S) {n : ℝ × K.Slice → ℍ[ℝ]} (hn : ∀ t ∈ S, ∀ y, (t, y) ∈ c.source ∧
      c (t, y) ∈ a.target ∧ K.bundle.cylinder.IsSmoothAt n (t, y) ∧ ‖n (t, y)‖ = 1 ∧
        ∀ q, U (c (t, y)) q = n (t, y) * q * (n (t, y))⁻¹) :
    ∃ ζ : ℤˣ, ∀ t ∈ S, ∀ y, n (t, y) = ζ • g (a.symm (c (t, y))) := by
  have h1 := (hc.trans ha.symm).isCovered
  obtain ⟨ζ, hζ⟩ := QuaternionBundle.exists_units_smul_eq (F := K.bundle.cylinder) (u := n)
    (v := g ∘ (c.trans a.symm)) (S := S ×ˢ univ) (hS.isPreconnected.prod isPreconnected_univ)
    (fun p hp => ⟨(hn p.1 hp.1 p.2).2.2.1, (hn p.1 hp.1 p.2).2.2.2.1⟩)
    (fun p hp => ⟨(h1.isSmoothAt_comp_iff ⟨(hn p.1 hp.1 p.2).1, (hn p.1 hp.1 p.2).2.1⟩).2
      (hg.1.isSmoothAt _), hg.2 _⟩) fun p hp q => by
        obtain ⟨-, h2, -, -, h3⟩ := hn p.1 hp.1 p.2
        refine (h3 q).symm.trans (Eq.trans ?_ (hgU _ q))
        show U _ q = U (a (a.symm (c p))) q
        rw [a.right_inv h2]
  exact ⟨ζ, fun t ht y => hζ (t, y) ⟨ht, trivial⟩⟩

namespace IsJoin

variable (h : IsJoin F W' W'' a a' c)
include h

/-- **Automorphisms which are gauge transformations of both parts** have signs. -/
theorem exists_hasNeckSigns [∀ k, ConnectedSpace (K k).Slice] {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : U ∈ F.automorphisms) (hU' : (fun x => U (a x)) ∈ F'.innerAutomorphisms)
    (hU'' : (fun x => U (a' x)) ∈ F''.innerAutomorphisms) :
    ∃ ζ, HasNeckSigns F' F'' a a' c U ζ := by
  obtain ⟨g, hg, hgU⟩ := hU'
  obtain ⟨g', hg', hgU'⟩ := hU''
  suffices h1 : ∀ k, ∃ ζ, HasNeckSign a a' (c k) U g g' ζ by
    choose ζ hζ using h1
    exact ⟨ζ, g, hg, g', hg', hgU, hgU', hζ⟩
  intro k
  obtain ⟨u, hu, hu', -, v, δ, hδ, h1⟩ := h.exists_hasSlice hU k
  -- the slice is a gauge transformation
  obtain ⟨w, hw, hwu⟩ : u ∈ (K k).bundle.innerAutomorphisms := by
    have h2 : u / 1 ∈ (K k).bundle.innerAutomorphisms :=
      hu'.div_mem (QuaternionBundle.Ends.hasSlice_one ⟨g, hg, hgU⟩ _)
    rwa [div_one] at h2
  have h2 (t : ℝ) (ht : |t| < δ) (y : (K k).Slice) :
      ((K k).bundle.cylinder.IsSmoothAt (fun p => v p * w p.2) (t, y) ∧ ‖v (t, y) * w y‖ = 1) ∧
        ∀ q, U (c k (t, y)) q = v (t, y) * w y * q * (v (t, y) * w y)⁻¹ := by
    obtain ⟨-, h4, h5, h6⟩ := h1 t ht y
    refine ⟨⟨QuaternionBundle.isSmoothAt_mul h4 (hw.1.comp_snd.isSmoothAt _), ?_⟩, fun q => ?_⟩
    · rw [norm_mul, h5, hw.2, one_mul]
    · rw [h6, hwu, mul_inv_rev]
      simp only [mul_assoc]
  obtain ⟨δ', hδ', h3⟩ := h.exists_mem_target_iff k
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hδ hδ')
  obtain ⟨hrδ, hr'⟩ := lt_min_iff.1 hr'
  have h4 (t : ℝ) (ht : |t| < r) (y : (K k).Slice) := h2 t (ht.trans hrδ) y
  obtain ⟨ζ, hζ⟩ := exists_side (S := Ioo (-r) 0) (h.agreesAlong_neck k) h.agreesAlong_left hg hgU
    (convex_Ioo _ _) fun t ht y => by
      have h5 : |t| < r := abs_lt.2 ⟨ht.1, ht.2.trans hr⟩
      exact ⟨(h1 t (h5.trans hrδ) y).1, (h3 t (h5.trans hr') y).1.2 ht.2, (h4 t h5 y).1.1,
        (h4 t h5 y).1.2, (h4 t h5 y).2⟩
  obtain ⟨ξ, hξ⟩ := exists_side (S := Ioo 0 r) (h.agreesAlong_neck k) h.agreesAlong_right hg' hgU'
    (convex_Ioo _ _) fun t ht y => by
      have h5 : |t| < r := abs_lt.2 ⟨(neg_lt_zero.2 hr).trans ht.1, ht.2⟩
      exact ⟨(h1 t (h5.trans hrδ) y).1, (h3 t (h5.trans hr') y).2.2 ht.1, (h4 t h5 y).1.1,
        (h4 t h5 y).1.2, (h4 t h5 y).2⟩
  refine ⟨ζ * ξ, fun p => ζ • (v p * w p.2), r, hr, fun t ht y => ⟨isSmoothAt_units_smul
    (h4 t ht y).1.1 ζ, (norm_units_smul ζ _).trans (h4 t ht y).1.2, fun q =>
      ((h4 t ht y).2 q).trans (units_smul_conj ζ _ q).symm, fun x hx => ?_, fun x hx => ?_⟩⟩
  · have hxa : x ∈ a.source := h.source_left ▸ mem_univ x
    have h5 := hζ t ⟨(abs_lt.1 ht).1, (h3 t (ht.trans hr') y).1.1 (hx ▸ a.map_source hxa)⟩ y
    rw [← hx, a.left_inv hxa] at h5
    refine (congrArg (ζ • ·) h5).trans ?_
    rw [smul_smul, Int.units_mul_self, one_smul]
  · have hxa : x ∈ a'.source := h.source_right ▸ mem_univ x
    have h5 := hξ t ⟨(h3 t (ht.trans hr') y).2.1 (hx ▸ a'.map_source hxa), (abs_lt.1 ht).2⟩ y
    rw [← hx, a'.left_inv hxa] at h5
    exact (congrArg (ζ • ·) h5).trans (smul_smul _ _ _)

/-- **All signs occur.** -/
theorem exists_hasNeckSigns_eq {ζ : η → ℤˣ} (hζ : W'.AreJumps W'' fun k _ => ζ k • 1) :
    ∃ U ∈ F.automorphisms, HasNeckSigns F' F'' a a' c U ζ := by
  obtain ⟨g, hg, g', hg', v, v', r, hv, hv', h1, h2, h3⟩ := hζ
  have h3 (k : η) (y : (K k).Slice) : v (.inl k) y = ζ k • v' (.inl k) y :=
    (h3 k y).trans (by rw [smul_mul_assoc, one_mul])
  have h1 (k : η) (t : ℝ) (ht : t > r) (y : (K k).Slice) :
      g ((W'.endAt (.inl k)).map (t, y)) = v (.inl k) y :=
    h1 (.inl k) t y (ht.trans_eq (one_mul t).symm)
  have h2 (k : η) (t : ℝ) (ht : t > r) (y : (K k).Slice) :
      g' ((W''.endAt (.inl k)).map (-t, y)) = v' (.inl k) y :=
    h2 (.inl k) (-t) y (ht.trans_eq ((neg_mul_neg 1 t).trans (one_mul t)).symm)
  obtain ⟨A, hA, hAg⟩ := F'.exists_mem_innerAutomorphisms hg
  obtain ⟨A', hA', hAg'⟩ := F''.exists_mem_innerAutomorphisms hg'
  choose B hB hBv using fun k => (K k).bundle.exists_mem_innerAutomorphisms (hv (.inl k))
  obtain ⟨U, hU, hl, hr, h0⟩ := h.exists_mem_automorphisms (F'.innerAutomorphisms_le hA)
    (F''.innerAutomorphisms_le hA') (fun k => (K k).bundle.innerAutomorphisms_le (hB k))
    (fun k => ⟨r, fun t ht y => LinearIsometryEquiv.ext fun q => by rw [hAg, hBv, h1 k t ht]⟩)
    fun k => ⟨r, fun t ht y => LinearIsometryEquiv.ext fun q => by
      rw [hAg', hBv, h2 k t ht, h3, units_smul_conj]⟩
  refine ⟨U, hU, g, hg, g', hg', fun x q => by rw [hl, hAg], fun x q => by rw [hr, hAg'],
    fun k => ?_⟩
  obtain ⟨δ, hδ, h4⟩ := h.exists_eq_map_left k r
  obtain ⟨δ', hδ', h5⟩ := h.exists_eq_map_right k r
  obtain ⟨δ'', hδ'', h6⟩ := h0 k
  refine ⟨fun p => v (.inl k) p.2, min δ (min δ' δ''), lt_min hδ (lt_min hδ' hδ''),
    fun t ht y => ?_⟩
  obtain ⟨ht, ht', ht''⟩ : |t| < δ ∧ |t| < δ' ∧ |t| < δ'' := by simpa using ht
  refine ⟨(hv (.inl k)).1.comp_snd.isSmoothAt _, (hv (.inl k)).2 y, fun q => by
    rw [h6 t ht'', hBv], fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := h4 t ht y x hx
    exact (h1 k s hs y).symm
  · obtain ⟨s, hs, rfl⟩ := h5 t ht' y x hx
    rw [h2 k s hs]
    exact h3 k y

/-- **Gauge transformations** have the signs of locally constant functions on the parts. -/
theorem mem_innerAutomorphisms_iff [∀ k, ConnectedSpace (K k).Slice] {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {ζ : η → ℤˣ} (hU : HasNeckSigns F' F'' a a' c U ζ) :
    U ∈ F.innerAutomorphisms ↔ ζ ∈ W'.neckSigns W'' := by
  obtain ⟨g, hg, g', hg', h1, h2, h3⟩ := hU
  have hl (x : L) : x ∈ a.source := h.source_left ▸ mem_univ x
  have hr (x : R) : x ∈ a'.source := h.source_right ▸ mem_univ x
  have hK (k : η) : ConnectedSpace (Sum.elim K N (.inl k)).Slice :=
    inferInstanceAs (ConnectedSpace (K k).Slice)
  have hK' (k : η) : ConnectedSpace (Sum.elim K N' (.inl k)).Slice :=
    inferInstanceAs (ConnectedSpace (K k).Slice)
  constructor
  · rintro ⟨φ, hφ, hφU⟩
    obtain ⟨σ, hσ, hσg⟩ := QuaternionBundle.exists_isLocallyConstant_smul_eq (F := F')
      (u := φ ∘ a) (fun x => ⟨(h.agreesAlong_left.isCovered.isSmoothAt_comp_iff (hl x)).2
        (hφ.1.isSmoothAt _), hφ.2 _⟩) (fun x => ⟨hg.1.isSmoothAt x, hg.2 x⟩)
          fun x q => (hφU _ q).symm.trans (h1 x q)
    obtain ⟨τ, hτ, hτg⟩ := QuaternionBundle.exists_isLocallyConstant_smul_eq (F := F'')
      (u := φ ∘ a') (fun x => ⟨(h.agreesAlong_right.isCovered.isSmoothAt_comp_iff (hr x)).2
        (hφ.1.isSmoothAt _), hφ.2 _⟩) (fun x => ⟨hg'.1.isSmoothAt x, hg'.2 x⟩)
          fun x q => (hφU _ q).symm.trans (h2 x q)
    refine ⟨σ, hσ, τ, hτ, fun k t y ht => ?_⟩
    obtain ⟨s, hs⟩ := exists_forall_eq W' (k := .inl k) hσ
    obtain ⟨s', hs'⟩ := exists_forall_eq W'' (k := .inl k) hτ
    obtain ⟨n, δ, hδ, h4⟩ := h3 k
    obtain ⟨_, -, -, -, _, δ', hδ', h5⟩ := h.exists_hasSlice (one_mem _) k
    obtain ⟨r, hr0, hr'⟩ := exists_between (lt_min hδ hδ')
    obtain ⟨hrδ, hr'⟩ := lt_min_iff.1 hr'
    obtain ⟨ξ, hξ⟩ := QuaternionBundle.exists_units_smul_eq (F := (K k).bundle.cylinder)
      (u := φ ∘ c k) (v := n) (S := Ioo (-r) r ×ˢ univ)
      ((convex_Ioo _ _).isPreconnected.prod isPreconnected_univ)
      (fun p hp => ⟨((h.agreesAlong_neck k).isCovered.isSmoothAt_comp_iff
        (h5 p.1 ((abs_lt.2 hp.1).trans hr') p.2).1).2 (hφ.1.isSmoothAt _), hφ.2 _⟩)
      (fun p hp => ⟨(h4 p.1 ((abs_lt.2 hp.1).trans hrδ) p.2).1,
        (h4 p.1 ((abs_lt.2 hp.1).trans hrδ) p.2).2.1⟩)
      fun p hp q => (hφU _ q).symm.trans ((h4 p.1 ((abs_lt.2 hp.1).trans hrδ) p.2).2.2.1 q)
    have hs (t : ℝ) (ht : 0 < t) := hs t (ht.trans_eq (one_mul t).symm)
    have hs' (t : ℝ) (ht : 0 < t) :=
      hs' (-t) (ht.trans_eq ((neg_mul_neg 1 t).trans (one_mul t)).symm)
    have h6 : s = ξ := by
      obtain ⟨δ₁, hδ₁, h6⟩ := h.exists_neck_eq_left k 0
      obtain ⟨b, hb, hb'⟩ := exists_between (lt_min hr0 hδ₁)
      obtain ⟨hbr, hb'⟩ := lt_min_iff.1 hb'
      obtain ⟨b', hb0, h7⟩ := h6 (-b) (neg_lt_neg hb') (neg_lt_zero.2 hb)
      refine eq_of_units_smul_eq (hg.2 ((W'.endAt (.inl k)).map (b', y))) ?_
      rw [← hs b' hb0 y, ← hσg]
      have h8 := hξ (-b, y) ⟨⟨neg_lt_neg hbr, (neg_lt_zero.2 hb).trans hr0⟩, trivial⟩
      rw [(h4 (-b) (by rw [abs_neg, abs_of_pos hb]; exact hbr.trans hrδ) y).2.2.2.1 _
        (h7 y).symm] at h8
      exact (congrArg φ (h7 y)).symm.trans h8
    have h7 : s' = ξ * ζ k := by
      obtain ⟨δ₁, hδ₁, h7⟩ := h.exists_neck_eq_right k 0
      obtain ⟨b, hb, hb'⟩ := exists_between (lt_min hr0 hδ₁)
      obtain ⟨hbr, hb'⟩ := lt_min_iff.1 hb'
      obtain ⟨b', hb0, h7⟩ := h7 b hb hb'
      refine eq_of_units_smul_eq (hg'.2 ((W''.endAt (.inl k)).map (-b', y))) ?_
      rw [← hs' b' hb0 y, ← hτg]
      have h8 := hξ (b, y) ⟨⟨(neg_lt_zero.2 hr0).trans hb, hbr⟩, trivial⟩
      rw [(h4 b (by rw [abs_of_pos hb]; exact hbr.trans hrδ) y).2.2.2.2 _ (h7 y).symm,
        smul_smul] at h8
      exact (congrArg φ (h7 y)).symm.trans h8
    refine Eq.trans ?_ (congrArg₂ (· * ·) (hs t ht y) (hs' t ht y)).symm
    rw [h6, h7, ← mul_assoc, Int.units_mul_self, one_mul]
  · rintro ⟨σ, hσ, τ, hτ, hζ⟩
    choose s hs using fun k => exists_forall_eq W' (k := .inl k) hσ
    choose s' hs' using fun k => exists_forall_eq W'' (k := .inl k) hτ
    have hs (k : η) (t : ℝ) (ht : 0 < t) := hs k t (ht.trans_eq (one_mul t).symm)
    have hs' (k : η) (t : ℝ) (ht : 0 < t) :=
      hs' k (-t) (ht.trans_eq ((neg_mul_neg 1 t).trans (one_mul t)).symm)
    have hs'' (k : η) : ζ k = s k * s' k := by
      obtain ⟨y⟩ := (inferInstance : Nonempty (K k).Slice)
      exact (hζ k 1 y one_pos).trans (congrArg₂ (· * ·) (hs k 1 one_pos y) (hs' k 1 one_pos y))
    choose n δ hδ h4 using h3
    obtain ⟨φ, hφl, hφr, hφ0⟩ := h.exists_eq (fun x => σ x • g x) (fun x => τ x • g' x)
      fun k y => s k • n k (0, y)
    have h5 (k : η) : ∃ r > 0, ∀ t, |t| < r → ∀ y, φ (c k (t, y)) = s k • n k (t, y) := by
      obtain ⟨δ₁, hδ₁, h5⟩ := h.exists_neck_eq_left k 0
      obtain ⟨δ₂, hδ₂, h6⟩ := h.exists_neck_eq_right k 0
      refine ⟨min (δ k) (min δ₁ δ₂), lt_min (hδ k) (lt_min hδ₁ hδ₂), fun t ht y => ?_⟩
      obtain ⟨ht, ht1, ht2⟩ : |t| < δ k ∧ |t| < δ₁ ∧ |t| < δ₂ := by simpa using ht
      rcases lt_trichotomy t 0 with h0 | rfl | h0
      · obtain ⟨b, hb, h7⟩ := h5 t (abs_lt.1 ht1).1 h0
        rw [h7, hφl, hs k b hb y, (h4 k t ht y).2.2.2.1 _ (h7 y).symm]
      · exact hφ0 k y
      · obtain ⟨b, hb, h7⟩ := h6 t h0 (abs_lt.1 ht2).2
        rw [h7, hφr, hs' k b hb y, (h4 k t ht y).2.2.2.2 _ (h7 y).symm, smul_smul, hs'',
          ← mul_assoc, Int.units_mul_self, one_mul]
    have h6 (x : M) : F.IsSmoothAt φ x ∧ ‖φ x‖ = 1 ∧ ∀ q, U x q = φ x * q * (φ x)⁻¹ := by
      obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨k, y, rfl⟩ := h.exists_eq_or x
      · refine ⟨(h.agreesAlong_left.isCovered.isSmoothAt_comp_iff (hl w)).1 ?_, ?_, fun q => ?_⟩
        · rw [(funext hφl : φ ∘ a = _)]
          exact (sign_smul_mem_gaugeGroup hσ hg).1.isSmoothAt w
        · rw [hφl, norm_units_smul, hg.2]
        · rw [hφl, units_smul_conj, h1]
      · refine ⟨(h.agreesAlong_right.isCovered.isSmoothAt_comp_iff (hr w)).1 ?_, ?_, fun q => ?_⟩
        · rw [(funext hφr : φ ∘ a' = _)]
          exact (sign_smul_mem_gaugeGroup hτ hg').1.isSmoothAt w
        · rw [hφr, norm_units_smul, hg'.2]
        · rw [hφr, units_smul_conj, h2]
      · obtain ⟨r, hr, h6⟩ := h5 k
        obtain ⟨h7, h8, h9, -⟩ := h4 k 0 (abs_zero.trans_lt (hδ k)) y
        rw [hφ0]
        refine ⟨((h.agreesAlong_neck k).isCovered.isSmoothAt_comp_iff (h.mem_source_neck k y)).1
          ((isSmoothAt_units_smul h7 (s k)).congr_of_eventuallyEq ?_), ?_, fun q => ?_⟩
        · filter_upwards [(isOpen_lt continuous_fst.abs continuous_const).mem_nhds
            (show |(0, y).1| < r by simpa using hr)] with p hp
          exact h6 p.1 hp p.2
        · rw [norm_units_smul, h8]
        · rw [units_smul_conj, h9]
    exact ⟨φ, ⟨MetricBundle.isSmooth_iff.2 fun x => (h6 x).1, fun x => (h6 x).2.1⟩,
      fun x => (h6 x).2.2⟩

end IsJoin

end FurtherProofs.Orbifold
