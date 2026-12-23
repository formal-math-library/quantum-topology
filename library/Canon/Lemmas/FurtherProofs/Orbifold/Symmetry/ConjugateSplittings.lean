/-
Splittings of bundles of quaternion algebras which are inner near the same points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.HalfTurn
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ConjugationMap
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.DoublePoints
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.LocallyInner
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Splitting

/-!
# Conjugate splittings

Let two splittings of a bundle of quaternion algebras differ by gauge transformations.  At each
point they are conjugations with anticommuting imaginary units `a`, `b` and `a'`, `b'`, for which
`a' a` and `b' b` are values of smooth sections.  So one automorphism carries `a` to `a'` and `b` to
`b'` at each point: near each point it is one of four automorphisms, followed by the conjugation
with a section which is a sum over the frames.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsSplitting.isUnitPair`: the units at a point.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplitting.exists_mul_eq_of_mem_innerOver`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsSplitting.exists_mul_eq`: conjugate splittings.
-/

open scoped Manifold Quaternion Topology
open Set

namespace FurtherProofs.Orbifold

open PropertyP

/-- A unit quaternion whose conjugation has order two is imaginary. -/
private theorem mul_self_eq_neg_one {U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : U * U = 1) (h1 : U ≠ 1) {p : ℍ[ℝ]}
    (hp : ‖p‖ = 1) (hU : ∀ q, U q = p * q * p⁻¹) : p * p = -1 := by
  refine (eq_or_eq_neg_of_forall_conj (r := 1) (by simp [hp]) norm_one
    fun q => ?_).resolve_left fun h2 => h1 (LinearIsometryEquiv.ext fun q => ?_)
  · have h2 : U (U q) = q := DFunLike.congr_fun h q
    rw [hU, hU] at h2
    simpa [mul_assoc] using h2
  · obtain rfl | rfl := mul_self_eq_one_iff.1 h2 <;> simp [hU]

/-- The sum over a frame of quaternions is real. -/
private theorem exists_sum_eq {e : Fin 2 → ℍ[ℝ]} (he : IsUnitPair e) (t : ℍ[ℝ]) :
    ∃ r : ℝ, t - e 0 * t * e 0 - e 1 * t * e 1 - e 0 * e 1 * t * (e 0 * e 1) = (r : ℍ[ℝ]) := by
  set X := t - e 0 * t * e 0 - e 1 * t * e 1 - e 0 * e 1 * t * (e 0 * e 1) with hX
  have e1 (k) (Y : ℍ[ℝ]) : e k * (e k * Y) = -Y := by rw [← mul_assoc, he.mul_self, neg_one_mul]
  have e2 (Y : ℍ[ℝ]) : e 1 * (e 0 * Y) = -(e 0 * (e 1 * Y)) := by
    rw [← mul_assoc, ← mul_assoc, he.anticommute, neg_mul, neg_neg]
  have e3 : e 1 * e 0 = -(e 0 * e 1) := by rw [he.anticommute, neg_neg]
  have h0 (k) : X * e k = e k * X := by
    fin_cases k
    · simp [hX, mul_sub, sub_mul, mul_assoc, e1, he.mul_self, e3]
      abel
    · simp [hX, mul_sub, sub_mul, mul_assoc, e1, e2, he.mul_self]
      abel
  have h1 : X.im = 0 := he.eq_zero_of_commute (by simp) fun k => by
    have h2 := h0 k
    rw [← Quaternion.re_add_im X, add_mul, mul_add, Quaternion.coe_commutes] at h2
    exact add_left_cancel h2
  exact ⟨X.re, by rw [← add_zero (X.re : ℍ[ℝ]), ← h1, Quaternion.re_add_im]⟩

/-- The conjugation which carries the units `e` to `d` is the conjugation with `c`, followed by that
with a sum over the frames. -/
private theorem conj_eq {e d : Fin 2 → ℍ[ℝ]} (he : IsUnitPair e) {u c s : ℍ[ℝ]} (hu : u ≠ 0)
    (hd : ∀ k, d k * u = u * e k) (hc : c ≠ 0) (hs : s ≠ 0)
    (h : s * c = c - d 0 * c * e 0 - d 1 * c * e 1 - d 0 * d 1 * c * (e 0 * e 1)) (q : ℍ[ℝ]) :
    u * q * u⁻¹ = s * (c * q * c⁻¹) * s⁻¹ := by
  obtain ⟨r, hr⟩ := exists_sum_eq he (u⁻¹ * c)
  have h1 (k) : d k = u * e k * u⁻¹ := by rw [← hd, mul_inv_cancel_right₀ hu]
  have h2 : s * c = u * (r : ℍ[ℝ]) := by
    rw [h, ← hr, h1, h1]
    simp only [mul_sub, mul_assoc, inv_mul_cancel_left₀ hu, mul_inv_cancel_left₀ hu]
  have hr0 : (r : ℍ[ℝ]) ≠ 0 := fun hr => mul_ne_zero hs hc (by rw [h2, hr, mul_zero])
  calc u * q * u⁻¹ = u * (r : ℍ[ℝ]) * q * (u * (r : ℍ[ℝ]))⁻¹ := by
        rw [mul_assoc u (r : ℍ[ℝ]), Quaternion.coe_commutes, mul_inv_rev]
        simp only [mul_assoc, mul_inv_cancel_left₀ hr0]
    _ = _ := by
        rw [← h2, mul_inv_rev]
        simp only [mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n}
  {F : QuaternionBundle T} {A B A' B' : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

namespace QuaternionBundle

/-- **At each point of a splitting** the unit quaternions anticommute. -/
theorem IsSplitting.isUnitPair (h : F.IsSplitting A B) {x : M} {e : Fin 2 → ℍ[ℝ]}
    (he : ∀ k, ‖e k‖ = 1) (hA : ∀ q, A x q = e 0 * q * (e 0)⁻¹)
    (hB : ∀ q, B x q = e 1 * q * (e 1)⁻¹) : IsUnitPair e := by
  have h0 := mul_self_eq_neg_one (congrFun h.mul_self_left x) (h.ne_left x) (he 0) hA
  have h1 := mul_self_eq_neg_one (congrFun h.mul_self_right x) (h.ne_right x) (he 1) hB
  refine ⟨fun k => by fin_cases k; exacts [h0, h1], (eq_or_eq_neg_of_forall_conj
    (by simp [he]) (by simp [he]) fun q => ?_).resolve_left fun h2 => h.ne x ?_⟩
  · have h2 : A x (B x q) = B x (A x q) := DFunLike.congr_fun (congrFun h.mul_comm x) q
    rw [hA, hB, hA, hB] at h2
    simpa [mul_assoc] using h2
  · have h3 : (e 0 - e 1) * (e 0 + e 1) = 0 := by
      rw [sub_mul, mul_add, mul_add, h0, h1, h2]
      abel
    refine LinearIsometryEquiv.ext fun q => ?_
    obtain h3 | h3 := mul_eq_zero.1 h3
    · rw [hA, hB, sub_eq_zero.1 h3]
    · simp [hA, hB, eq_neg_of_add_eq_zero_left h3]

/-- The automorphism at a point: near it one of four automorphisms, followed by a conjugation. -/
private theorem IsSplitting.exists_conj_eq_at (h : F.IsSplitting A B) (h' : F.IsSplitting A' B')
    {x : M} {v w z : ℍ[ℝ]} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hAA : ∀ q, A' x (A x q) = v * q * v⁻¹)
    (hBB : ∀ q, B' x (B x q) = w * q * w⁻¹) (hz : z = -(A' x w * v)) :
    ∃ g : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], g * A x = A' x * g ∧ g * B x = B' x * g ∧
      (1 - v - w - z ≠ 0 → ∀ q, g q = (1 - v - w - z) * q * (1 - v - w - z)⁻¹) ∧
      (1 - v + w + z ≠ 0 → ∀ q, g q = (1 - v + w + z) * A x q * (1 - v + w + z)⁻¹) ∧
      (1 + v - w + z ≠ 0 → ∀ q, g q = (1 + v - w + z) * B x q * (1 + v - w + z)⁻¹) ∧
      (1 + v + w - z ≠ 0 → ∀ q, g q = (1 + v + w - z) * A x (B x q) * (1 + v + w - z)⁻¹) := by
  obtain ⟨_, hA⟩ := h.mem_left
  obtain ⟨_, hB⟩ := h.mem_right
  have h0 {U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ p q, U (p * q) = U p * U q) (hUU : U * U = 1)
      (hU1 : U ≠ 1) : ∃ a : ℍ[ℝ], ‖a‖ = 1 ∧ ∀ q, U q = a * q * a⁻¹ := by
    obtain ⟨e, he, hUe⟩ := InstantonKnot.exists_isUnitPair_of_involution hU
      (fun q => DFunLike.congr_fun hUU q) (by
        by_contra! h
        exact hU1 (LinearIsometryEquiv.ext h))
    exact ⟨e 0, he.norm_eq_one 0, hUe⟩
  obtain ⟨a, ha, hAa⟩ := h0 (hA.map_mul x) (congrFun h.mul_self_left x) (h.ne_left x)
  obtain ⟨b, hb, hBb⟩ := h0 (hB.map_mul x) (congrFun h.mul_self_right x) (h.ne_right x)
  have he := h.isUnitPair (e := ![a, b]) (fun k => by fin_cases k <;> simp [ha, hb]) hAa hBb
  have hA' (q : ℍ[ℝ]) : A' x q = -(v * a) * q * (-(v * a))⁻¹ := by
    have h1 : A x (A x q) = q := DFunLike.congr_fun (congrFun h.mul_self_left x) q
    rw [← h1, hAA, h1, hAa]
    simp [mul_assoc]
  have hB' (q : ℍ[ℝ]) : B' x q = -(w * b) * q * (-(w * b))⁻¹ := by
    have h1 : B x (B x q) = q := DFunLike.congr_fun (congrFun h.mul_self_right x) q
    rw [← h1, hBB, h1, hBb]
    simp [mul_assoc]
  have hd := h'.isUnitPair (e := ![-(v * a), -(w * b)])
    (fun k => by fin_cases k <;> simp [ha, hb, hv, hw]) hA' hB'
  obtain ⟨u, hu, hud⟩ := hd.exists_conj_eq he
  obtain ⟨g, hg⟩ := exists_forall_eq_mul_mul_inv hu
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by simp [hu])
  have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (by simp [ha])
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by simp [hb])
  have haa : a * a = -1 := he.mul_self 0
  have hbb : b * b = -1 := he.mul_self 1
  have hba : b * a = -(a * b) := (neg_eq_iff_eq_neg.2 he.anticommute).symm
  have hp0 : -(v * a) * u = u * a := hud 0
  have hr0 : -(w * b) * u = u * b := hud 1
  have hva : v = -(v * a) * a := by rw [neg_mul, mul_assoc, haa, mul_neg, mul_one, neg_neg]
  have hwb : w = -(w * b) * b := by rw [neg_mul, mul_assoc, hbb, mul_neg, mul_one, neg_neg]
  rw [hA'] at hz
  have hp1 : -(v * a) ≠ 0 := norm_ne_zero_iff.1 (by simp [ha, hv])
  have key := fun c s => conj_eq he hu0 hud (c := c) (s := s)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at key
  generalize -(v * a) = p at *
  generalize -(w * b) = r at *
  subst hva hwb
  have hz' : z = p * r * (a * b) := by
    rw [hz]
    simp [mul_assoc, hp1, hba]
  have a1 (y : ℍ[ℝ]) : a * (a * y) = -y := by rw [← mul_assoc, haa, neg_one_mul]
  have ba (y : ℍ[ℝ]) : b * (a * y) = -(a * (b * y)) := by
    rw [← mul_assoc, hba, neg_mul, mul_assoc]
  refine ⟨g, LinearIsometryEquiv.ext fun q => ?_, LinearIsometryEquiv.ext fun q => ?_,
    fun hs q => ?_, fun hs q => ?_, fun hs q => ?_, fun hs q => ?_⟩
  · show g (A x q) = A' x (g q)
    rw [hg, hg, hAa, hA']
    trans u * a * q * (u * a)⁻¹
    · simp [mul_assoc]
    · simp [← hp0, mul_assoc]
  · show g (B x q) = B' x (g q)
    rw [hg, hg, hBb, hB']
    trans u * b * q * (u * b)⁻¹
    · simp [mul_assoc]
    · simp [← hr0, mul_assoc]
  · rw [hg, key 1 _ one_ne_zero hs (by simp [hz', mul_assoc])]
    simp
  · rw [hg, key a _ ha0 hs (by
      simp [hz', mul_assoc, haa, a1, hba, sub_mul, add_mul]
      abel), hAa]
  · rw [hg, key b _ hb0 hs (by
      simp [hz', mul_assoc, hbb, hba, ba, sub_mul, add_mul]
      abel), hBb]
  · rw [hg, key (a * b) _ (mul_ne_zero ha0 hb0) hs (by
      simp [hz', mul_assoc, haa, hbb, a1, hba, ba, sub_mul, add_mul]
      abel), hBb, hAa]
    simp [mul_assoc]

/-- **Splittings which differ by gauge transformations** are conjugate. -/
theorem IsSplitting.exists_mul_eq_of_mem_innerOver (h : F.IsSplitting A B)
    (h' : F.IsSplitting A' B') (hA : A' * A ∈ F.innerOver univ) (hB : B' * B ∈ F.innerOver univ) :
    ∃ g ∈ F.automorphisms, g * A = A' * g ∧ g * B = B' * g := by
  obtain ⟨-, v, hv⟩ := hA
  obtain ⟨-, w, hw⟩ := hB
  let z (x : M) : ℍ[ℝ] := -(A' x (w x) * v x)
  have hsmul {f : M → ℍ[ℝ]} {x : M} (hf : F.IsSmoothAt f x) (c : ℝ) :
      F.IsSmoothAt (fun y => c • f y) x :=
    MetricBundle.IsSmoothAt.smul (φ := fun _ => c) contMDiffAt_const hf
  have hz (x : M) : F.IsSmoothAt z x := by
    obtain ⟨c, hc⟩ := inv_mem h'.mem_left
    have h1 : F.IsSmoothAt (fun y => A' y (w y)) x := hc.isSmoothAt_comp trivial (hw x trivial).1
    simpa using hsmul (isSmoothAt_mul h1 (hv x trivial).1) (-1)
  choose g hgA hgB h1 h2 h3 h4 using fun x => h.exists_conj_eq_at h' (hv x trivial).2.1
    (hw x trivial).2.1 (hv x trivial).2.2 (hw x trivial).2.2 (z := z x) rfl
  refine ⟨g, exists_isBundleMap_of_trans_conj
    (MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive fun x => ?_, funext hgA, funext hgB⟩
  have key {C : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hC : C ∈ F.automorphisms) {s : M → ℍ[ℝ]} {α β γ : ℝ}
      (hs : ∀ y, s y = 1 + α • v y + β • w y + γ • z y)
      (hg : ∀ y, s y ≠ 0 → ∀ q, g y q = s y * C y q * (s y)⁻¹) (h0 : s x ≠ 0) :
      ∃ (O : Set M) (hO : IsOpen O) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
        (b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (s : M → ℍ[ℝ]), x ∈ O ∧
          F.IsBundleMap F (.ofSet O hO) U (fun _ => 1) b ∧
            ∀ᶠ y in 𝓝 x, F.IsSmoothAt s y ∧ s y ≠ 0 ∧ ∀ q, g y q = s y * U y q * (s y)⁻¹ := by
    obtain ⟨b, hb⟩ := hC
    have hsy (y : M) : F.IsSmoothAt s y := by
      rw [funext hs]
      exact (((isSmooth_one.isSmoothAt y).add (hsmul (hv y trivial).1 α)).add
        (hsmul (hw y trivial).1 β)).add (hsmul (hz y) γ)
    refine ⟨univ, isOpen_univ, C, b, s, trivial, ?_, ?_⟩
    · rwa [OpenPartialHomeomorph.ofSet_univ_eq_refl]
    · filter_upwards [(hsy x).continuousAt_norm.eventually_ne (norm_ne_zero_iff.2 h0)] with y hy
      exact ⟨hsy y, norm_ne_zero_iff.1 hy, hg y (norm_ne_zero_iff.1 hy)⟩
  by_contra h0
  have k1 : 1 - v x - w x - z x = 0 := by_contra fun h5 => h0
    (key (one_mem _) (α := -1) (β := -1) (γ := -1) (fun y => by simp [sub_eq_add_neg]) h1 h5)
  have k2 : 1 - v x + w x + z x = 0 := by_contra fun h5 => h0
    (key h.mem_left (α := -1) (β := 1) (γ := 1) (fun y => by simp [sub_eq_add_neg]) h2 h5)
  have k3 : 1 + v x - w x + z x = 0 := by_contra fun h5 => h0
    (key h.mem_right (α := 1) (β := -1) (γ := 1) (fun y => by simp [sub_eq_add_neg]) h3 h5)
  have k4 : 1 + v x + w x - z x = 0 := by_contra fun h5 => h0
    (key (mul_mem h.mem_left h.mem_right) (α := 1) (β := 1) (γ := -1)
      (fun y => by simp [sub_eq_add_neg]) h4 h5)
  have k5 : (1 : ℍ[ℝ]) + 1 + 1 + 1 = (1 - v x - w x - z x) + (1 - v x + w x + z x) +
    (1 + v x - w x + z x) + (1 + v x + w x - z x) := by abel
  rw [k1, k2, k3, k4] at k5
  have k6 := congrArg (fun q : ℍ[ℝ] => q.re) k5
  simp only [Quaternion.re_add, Quaternion.re_one, Quaternion.re_zero] at k6
  linarith

/-- **Splittings are conjugate** if their automorphisms are inner near the same points. -/
theorem IsSplitting.exists_mul_eq [SimplyConnectedSpace M] (hM : IsLocallyDouble I M)
    (h : F.IsSplitting A B) (h' : F.IsSplitting A' B')
    (hA : ∀ x, (∃ O ∈ 𝓝 x, A ∈ F.innerOver O) ↔ ∃ O ∈ 𝓝 x, A' ∈ F.innerOver O)
    (hB : ∀ x, (∃ O ∈ 𝓝 x, B ∈ F.innerOver O) ↔ ∃ O ∈ 𝓝 x, B' ∈ F.innerOver O) :
    ∃ g ∈ F.automorphisms, g * A = A' * g ∧ g * B = B' * g := by
  have : SimplyConnectedSpace (univ : Set M) :=
    (Homeomorph.Set.univ M).toHomotopyEquiv.simplyConnectedSpace
  have key {U V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ F.automorphisms) (hV : V ∈ F.automorphisms)
      (hUV : ∀ x, (∃ O ∈ 𝓝 x, U ∈ F.innerOver O) ↔ ∃ O ∈ 𝓝 x, V ∈ F.innerOver O) :
      V * U ∈ F.innerOver univ := by
    refine mem_innerOver_of_forall isOpen_univ (mul_mem hV hU) fun x _ => ?_
    by_cases hx : ∃ O ∈ 𝓝 x, U ∈ F.innerOver O
    · obtain ⟨O, hO, -, v, hv⟩ := (hUV x).1 hx
      obtain ⟨P, hP, -, u, hu⟩ := hx
      exact ⟨O ∩ P, Filter.inter_mem hO hP, mul_mem ⟨hV, v, fun y hy => hv y hy.1⟩
        ⟨hU, u, fun y hy => hu y hy.2⟩⟩
    · exact exists_mul_mem_innerOver hM hV hU (mt (hUV x).2 hx) hx
  exact h.exists_mul_eq_of_mem_innerOver h' (key h.mem_left h'.mem_left hA)
    (key h.mem_right h'.mem_right hB)

end QuaternionBundle

end FurtherProofs.Orbifold
