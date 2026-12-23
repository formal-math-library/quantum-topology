/-
Functions on closed surfaces whose values are square roots of `-1` are conjugate off a disc.
-/
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.IsolatedFibre
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Defect
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TorusGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.UnitExtension

/-!
# Conjugate complex structures over a surface

Left multiplication by a quaternion `a` with `a * a = -1` is a complex structure of the quaternions.
Two smooth families of such quaternions over a closed connected surface are conjugate off any given
open set, by a function that is homotopic to `1`: a family is conjugate to a constant off one of its
fibres, there is a finite fibre, and its points can be moved.

## Main results

* `FurtherProofs.PropertyP.exists_conj_of_path`: the ends of a path of families are conjugate.
* `FurtherProofs.PropertyP.exists_conj_const`: a family is conjugate to a constant off finitely
  many points of a given open set.
* `FurtherProofs.PropertyP.exists_conj_off`: two families are conjugate off a given open set.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

section Roots

variable {a b : ℍ[ℝ]} (ha : a * a = -1)

include ha in
/-- Two square roots of `-1` are intertwined by a quaternion. -/
theorem semiconjBy_one_sub_mul (hb : b * b = -1) : SemiconjBy (1 - a * b) b a := by
  rw [SemiconjBy, mul_sub, sub_mul, ← mul_assoc, ha, mul_assoc a, hb]
  noncomm_ring

include ha in
/-- The intertwining quaternion vanishes only for opposite roots. -/
theorem one_sub_mul_ne_zero (h : b ≠ -a) : 1 - a * b ≠ 0 := fun h0 => h <| by
  have h1 : a * (a * b) = a * 1 := by rw [← sub_eq_zero.1 h0]
  rw [← mul_assoc, ha, mul_one, neg_mul, one_mul] at h1
  rw [← h1, neg_neg]

include ha in
/-- A square root of `-1` is not its own opposite. -/
theorem ne_neg_self_of_mul_self : a ≠ -a := fun h => by
  have h1 : (2 : ℝ) • a = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero, ← h]
  simp [(smul_eq_zero.1 h1).resolve_left two_ne_zero] at ha

/-- The imaginary part of a quaternion is a multiple of a square root of `-1`. -/
theorem exists_im_eq_smul {y : ℍ[ℝ]} (hy : y.im ≠ 0) :
    ∃ p : ℍ[ℝ], p * p = -1 ∧ y.im = ‖y.im‖ • p ∧ y.re • (1 : ℍ[ℝ]) + ‖y.im‖ • p = y := by
  have h1 : y.im = ‖y.im‖ • ‖y.im‖⁻¹ • y.im := (smul_inv_smul₀ (norm_ne_zero_iff.2 hy) _).symm
  refine ⟨_, normalize_mul_self rfl hy, h1, ?_⟩
  rw [← h1, Algebra.smul_def, mul_one]
  exact Quaternion.re_add_im y

/-- A smooth curve misses a square root of `-1`. -/
theorem exists_mul_self_ne {f : ℝ → ℍ[ℝ]} (hf : ContDiff ℝ 1 f) :
    ∃ p : ℍ[ℝ], p * p = -1 ∧ ∀ t, f t ≠ p := by
  have h1 : ContDiff ℝ 1 fun q : (ℝ × ℝ) × ℝ => q.1.1 • (1 : ℍ[ℝ]) + q.1.2 • f q.2 := by fun_prop
  have h2 : finrank ℝ ((ℝ × ℝ) × ℝ) < finrank ℝ ℍ[ℝ] := by
    rw [finrank_prod, finrank_prod, finrank_self, Quaternion.finrank_eq_four]
    omega
  obtain ⟨y, hy, hy'⟩ := (h1.dense_compl_range_of_finrank_lt_finrank h2).inter_open_nonempty
    {y | y.im ≠ 0} (isOpen_ne_fun Quaternion.continuous_im continuous_const)
    ⟨⟨0, 1, 0, 0⟩, fun h => one_ne_zero (congrArg (fun q : ℍ[ℝ] => q.imI) h)⟩
  obtain ⟨p, hp, -, h3⟩ := exists_im_eq_smul hy
  exact ⟨p, hp, fun t ht => hy' ⟨((y.re, ‖y.im‖), t), by simp only [ht, h3]⟩⟩

end Roots

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [CompactSpace X]

/-- **The ends of a path** of functions with values in the square roots of `-1` are conjugate. -/
theorem exists_conj_of_path {v : ℝ × X → ℍ[ℝ]}
    (hv : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv1 : ∀ p, v p * v p = -1) (s t : ℝ) :
    ∃ u : X → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u ∧
      ∀ x, u x ≠ 0 ∧ SemiconjBy (u x) (v (s, x)) (v (t, x)) := by
  have hslice : ∀ t, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => v (t, x) := fun t =>
    hv.comp (contMDiff_const.prodMk contMDiff_id)
  refine PreconnectedSpace.induction₂' (fun s t => ∃ u : X → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u ∧
    ∀ x, u x ≠ 0 ∧ SemiconjBy (u x) (v (s, x)) (v (t, x))) (fun s => ?_) ⟨?_⟩ s t
  · have h1 : ∀ᶠ t in 𝓝 s, ∀ x ∈ (univ : Set X), v (t, x) ≠ -v (s, x) :=
      isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
        (isOpen_ne_fun hv.continuous ((hslice s).continuous.comp continuous_snd).neg).mem_nhds
          (ne_neg_self_of_mul_self (hv1 (s, x)))
    have h2 : ∀ s t, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => 1 - v (s, x) * v (t, x) := fun s t x =>
      contMDiffAt_const.sub (contMDiffAt_mul (hslice s x) (hslice t x))
    filter_upwards [h1] with t ht
    exact ⟨⟨_, h2 t s, fun x => ⟨one_sub_mul_ne_zero (hv1 _) fun h => ht x trivial
        (by rw [h, neg_neg]), semiconjBy_one_sub_mul (hv1 _) (hv1 _)⟩⟩,
      _, h2 s t, fun x => ⟨one_sub_mul_ne_zero (hv1 _) (ht x trivial),
        semiconjBy_one_sub_mul (hv1 _) (hv1 _)⟩⟩
  · rintro r s t ⟨u, hu, hu1⟩ ⟨w, hw, hw1⟩
    exact ⟨fun x => w x * u x, fun x => contMDiffAt_mul (hw x) (hu x), fun x =>
      ⟨mul_ne_zero (hw1 x).1 (hu1 x).1, (hw1 x).2.mul_left (hu1 x).2⟩⟩

variable [IsManifold I ∞ X] [I.Boundaryless]

/-- A function on a closed surface with values in the square roots of `-1` has a finite fibre, over
a root which is not a given one. -/
theorem exists_finite_fibre (hE : finrank ℝ E = 2) {v : X → ℍ[ℝ]}
    (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) {q : ℍ[ℝ]} (hq : q * q = -1) :
    ∃ p : ℍ[ℝ], p * p = -1 ∧ p ≠ q ∧ {x | v x = p}.Finite := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have hf : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun q : (ℝ × ℝ) × X => q.1.1 • (1 : ℍ[ℝ]) + q.1.2 • v q.2 :=
    ((contDiff_fst.contMDiff.comp contMDiff_fst).smul contMDiff_const).add
      ((contDiff_snd.contMDiff.comp contMDiff_fst).smul (hv.comp contMDiff_snd))
  obtain ⟨y, hy, h⟩ := exists_isolated_fibre (I := 𝓘(ℝ, ℝ × ℝ).prod I) (F := ℍ[ℝ])
    (by rw [finrank_prod, finrank_prod, finrank_self, hE, Quaternion.finrank_eq_four]) isOpen_univ
    (fun x _ => hf x) (V := {y | y.im ≠ ‖y.im‖ • q}) (isOpen_ne_fun Quaternion.continuous_im
      (Quaternion.continuous_im.norm.smul continuous_const)) ⟨-q, fun h => by
        have h1 : (1 + ‖(-q).im‖) • q.im = 0 := by
          rw [add_smul, one_smul, ← Quaternion.im_smul, ← h, Quaternion.im_idem, Quaternion.im_neg,
            add_neg_cancel]
        rw [smul_eq_zero] at h1
        have h2 := Quaternion.re_add_im q
        rw [h1.resolve_left (by positivity), add_zero] at h2
        rw [← h2, ← Quaternion.coe_mul, ← Quaternion.coe_one, ← Quaternion.coe_neg,
          Quaternion.coe_inj] at hq
        nlinarith⟩
  obtain ⟨p, hp, h1, h2⟩ := exists_im_eq_smul fun h0 : y.im = 0 => hy (by simp [h0])
  refine ⟨p, hp, fun h => hy (h ▸ h1), (isClosed_singleton.preimage hv.continuous).isCompact.finite
    (isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx => ?_)⟩
  have h3 : ∀ {x}, v x = p → y.re • (1 : ℍ[ℝ]) + ‖y.im‖ • v x = y := fun hx => hx ▸ h2
  have hc : Continuous fun x : X => ((y.re, ‖y.im‖), x) := by fun_prop
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1
    (hc.continuousAt.eventually (h ((y.re, ‖y.im‖), x) trivial (h3 hx)))
  exact ⟨N, hNo, eq_singleton_iff_unique_mem.2 ⟨⟨hxN, hx⟩, fun z hz =>
    congrArg Prod.snd (hN z hz.1 (h3 hz.2))⟩⟩

variable [T2Space X] [ConnectedSpace X] {D : Set X}

/-- **A function with values in the square roots of `-1`** on a closed connected surface is
conjugate to a constant off finitely many points of a given open set. -/
theorem exists_conj_const (hE : finrank ℝ E = 2) {v : X → ℍ[ℝ]} (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v)
    (hv1 : ∀ x, v x * v x = -1) (hD : IsOpen D) (hne : D.Nonempty) {q : ℍ[ℝ]} (hq : q * q = -1) :
    ∃ (Z : Set X) (u : X → ℍ[ℝ]), Z.Finite ∧ Z ⊆ D ∧
      ∀ x ∉ Z, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧ u x ≠ 0 ∧ SemiconjBy (u x) q (v x) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨p, hp, hpq, hZ⟩ := exists_finite_fibre hE hv hq
  have : Finite {x | v x = p} := hZ
  have : Infinite D := (infinite_of_isOpen (I := I) hD hne).to_subtype
  let g : {x | v x = p} ↪ D := ((Finite.equivFin _).toEmbedding.trans Fin.valEmbedding).trans
    (Infinite.natEmbedding D)
  obtain ⟨φ, hφ, -, hφi⟩ := Manifold.exists_diffeomorph_forall_apply_eq (I := I) (by omega)
    (fun _ => BoundarylessManifold.isInteriorPoint) (x := fun z : {x | v x = p} => (g z : X))
    (y := fun z => (z : X)) (Subtype.val_injective.comp g.injective) Subtype.val_injective
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := hφi.exists_family
  obtain ⟨w, hw, hw1⟩ := exists_conj_of_path (v := fun p => v (Ψ p.1 p.2)) (hv.comp hΨ)
    (fun p => hv1 _) 1 0
  simp only [hΨ0, hΨ1] at hw1
  have hp' : -p * -p = -1 := by rw [neg_mul_neg, hp]
  refine ⟨{x | v (φ x) = p}, fun x => w x * (1 - v (φ x) * -p) * (1 - -p * q),
    hZ.preimage φ.injective.injOn, fun x hx => ?_, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · exact (φ.injective (hφ ⟨φ x, hx⟩) : (g ⟨φ x, hx⟩ : X) = x) ▸ (g _).2
  · exact contMDiffAt_mul (contMDiffAt_mul (hw x) (contMDiffAt_const.sub
      (contMDiffAt_mul ((hv.comp φ.contMDiff) x) contMDiffAt_const))) contMDiffAt_const
  · exact mul_ne_zero (mul_ne_zero (hw1 x).1 (one_sub_mul_ne_zero (hv1 _) fun h =>
      hx (neg_injective h).symm)) (one_sub_mul_ne_zero hp' fun h => hpq (by rw [h, neg_neg]))
  · exact ((hw1 x).2.mul_left (semiconjBy_one_sub_mul (hv1 _) hp')).mul_left
      (semiconjBy_one_sub_mul hp' hq)

/-- **Two functions with values in the square roots of `-1`** on a closed connected surface are
conjugate off any given open set, by a function which is homotopic to `1`. -/
theorem exists_conj_off (hE : finrank ℝ E = 2) {v w : X → ℍ[ℝ]} (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v)
    (hv1 : ∀ x, v x * v x = -1) (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w) (hw1 : ∀ x, w x * w x = -1)
    (hD : IsOpen D) (hne : D.Nonempty) :
    ∃ Φ : ℝ × X → ℍ[ℝ], ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ Φ ∧ (∀ p, Φ p ≠ 0) ∧
      (∀ x, Φ (0, x) = 1) ∧ ∀ x ∉ D, SemiconjBy (Φ (1, x)) (v x) (w x) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H X
  obtain ⟨Z, r, hZ, hZD, hr⟩ := exists_conj_const hE hv hv1 hD hne (hv1 hne.some)
  obtain ⟨Z', r', hZ', hZD', hr'⟩ := exists_conj_const hE hw hw1 hD hne (hv1 hne.some)
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) I
    (hZ.union hZ').isClosed hD.isClosed_compl
    (disjoint_compl_right_iff_subset.2 (union_subset hZD hZD'))
  have hχc : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ := χ.contMDiff
  -- the product with the cut-off function
  let u : X → ℍ[ℝ] := fun x => χ x • (r' x * (r x)⁻¹)
  have hu : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u := fun x => by
    by_cases hx : x ∈ Z ∪ Z'
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet hx)] with z hz
      simp only [u, hz, zero_smul]
    · rw [mem_union, not_or] at hx
      exact (hχc x).smul (contMDiffAt_mul (hr' x hx.2).1
        (contMDiffAt_inv (hr x hx.1).1 (hr x hx.1).2.1))
  -- the homotopy, up to a multiple of a constant
  let Φ : ℝ × X → ℍ[ℝ] := fun p => (1 - p.1) • (1 : ℍ[ℝ]) + p.1 • u p.2
  let b : ℝ × X → ℝ := fun p => p.1 * ((1 - p.1) ^ 2 + (1 - χ p.2))
  have hΦ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ Φ :=
    ((contMDiff_const.sub contMDiff_fst).smul contMDiff_const).add
      (contMDiff_fst.smul (hu.comp contMDiff_snd))
  have hb : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ b := contMDiff_fst.mul
    (((contMDiff_const.sub contMDiff_fst).pow 2).add (contMDiff_const.sub (hχc.comp contMDiff_snd)))
  obtain ⟨c, hc⟩ := (Manifold.dense_compl_image_of_contMDiffOn (I := 𝓘(ℝ).prod I) (F := ℍ[ℝ])
    (f := fun p => -((b p)⁻¹ • Φ p)) (isOpen_ne_fun hb.continuous continuous_const)
    (fun p hp => ((((hb p).inv₀ hp).smul (hΦ p)).neg.of_le (by simp)).contMDiffWithinAt) (by
      rw [finrank_prod, finrank_self, hE, Quaternion.finrank_eq_four]; omega)).nonempty
  refine ⟨fun p => Φ p + b p • c, hΦ.add (hb.smul contMDiff_const), fun p hp => ?_,
    fun x => by simp [Φ, b], fun x hx => ?_⟩
  · replace hp : Φ p + b p • c = 0 := hp
    by_cases h : b p = 0
    · rw [h, zero_smul, add_zero] at hp
      rcases mul_eq_zero.1 h with h0 | h0
      · simp [Φ, h0] at hp
      · have h1 := (hχ p.2).2
        have h2 : p.1 = 1 := by nlinarith [sq_nonneg (1 - p.1)]
        have h3 : χ p.2 = 1 := by nlinarith [sq_nonneg (1 - p.1)]
        have h4 : p.2 ∉ Z ∪ Z' := fun h => by
          rw [hχ0.self_of_nhdsSet _ h] at h3
          exact zero_ne_one h3
        rw [mem_union, not_or] at h4
        simp [Φ, u, h2, h3, (hr _ h4.1).2.1, (hr' _ h4.2).2.1] at hp
    · refine hc ⟨p, h, ?_⟩
      show -((b p)⁻¹ • Φ p) = c
      rw [eq_neg_of_add_eq_zero_left hp, smul_neg, neg_neg, inv_smul_smul₀ h]
  · have h1 : χ x = 1 := hχ1.self_of_nhdsSet _ hx
    show SemiconjBy (Φ (1, x) + b (1, x) • c) _ _
    rw [show Φ (1, x) + b (1, x) • c = r' x * (r x)⁻¹ by simp [Φ, b, u, h1]]
    exact (hr' x fun h => hx (hZD' h)).2.2.mul_left (hr x fun h => hx (hZD h)).2.2.inv_symm_left₀

end FurtherProofs.PropertyP
