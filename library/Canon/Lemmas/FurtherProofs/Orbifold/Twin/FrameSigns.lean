/-
Signs of closed curves for two systems of unit frames of one bundle.
-/
import Canon.Lemmas.GaugeAnalysis.Irreducible.Frames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.UnitHolonomies
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.CoverSigns

/-!
# Signs for unit frames

Over two frames of a bundle of quaternion algebras the rotation between them has two unit
quaternions.  So two systems of unit frames give a double cover, and the monodromies of a frame
along a closed curve for the two systems differ by the sign of the curve.

## Main results

* `FurtherProofs.Orbifold.exists_isSign_of_unitFrames`: the signs.
* `FurtherProofs.Orbifold.exists_isSign_of_isBundleMap`: the signs of a map of bundles.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set
open InstantonWeb (imQuaternion)
open FurtherProofs.InstantonKnot (MetricFrame exists_conj_of_map_mul formMap)
open FurtherProofs.InstantonKnot.QuaternionBundle (UnitFrames)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The quaternions `1, i, j, k`. -/
private def unit : Fin 4 → ℍ[ℝ] := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

/-- Products of two components of a quaternion are linear in its conjugation. -/
private theorem inner_mul_inner (q u w : ℍ[ℝ]) :
    ⟪q, u⟫ * ⟪q, w⟫ = (∑ i, ⟪q * unit i * star q * u, w * unit i⟫) / 4 := by
  simp [unit, Fin.sum_univ_four, Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

private theorem conj_conj {p : ℍ[ℝ]} (hp : ‖p‖ = 1) (u : ℍ[ℝ]) :
    p * (star p * u * p) * star p = u := by
  have h := (FarTopology.Excision.ParallelFrame.unit_mul_star hp).1
  simp only [mul_assoc, h, mul_one]
  rw [← mul_assoc, h, one_mul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {R : Set M} {n : ℕ} {T : MetricFrame (𝓡 3) M n}
  {F : InstantonKnot.QuaternionBundle T} {κ κ' : Type*} (G : UnitFrames F κ) (G' : UnitFrames F κ')

/-- The change from one frame to another. -/
private def change (k : κ) (k' : κ') (x : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  (G.turn k x).symm.trans (G'.turn k' x)

private theorem change_lift {i j : κ} {i' j' : κ'} {x : M} (hi : x ∈ G.dom i) (hj : x ∈ G.dom j)
    (hi' : x ∈ G'.dom i') (hj' : x ∈ G'.dom j') (u : ℍ[ℝ]) :
    change G G' j j' x (G.lift i j x * u * star (G.lift i j x)) =
      G'.lift i' j' x * change G G' i i' x u * star (G'.lift i' j' x) := by
  obtain ⟨w, rfl⟩ := (G.turn i x).surjective u
  simp only [change, LinearIsometryEquiv.trans_apply]
  rw [← G.turn_eq w hi hj, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply, G'.turn_eq w hi' hj']

/-- The changes are continuous. -/
private theorem continuousOn_change (k : κ) (k' : κ') (u : ℍ[ℝ]) :
    ContinuousOn (fun x => change G G' k k' x u) (G.dom k ∩ G'.dom k') := fun x hx => by
  let b := stdOrthonormalBasis ℝ ℍ[ℝ]
  have h1 (y : M) : change G G' k k' y u =
      ∑ l, ⟪(G'.turn k' y).symm (b l), (G.turn k y).symm u⟫ • b l := by
    conv_lhs => rw [← b.sum_repr (change G G' k k' y u)]
    refine Finset.sum_congr rfl fun l _ => congrArg (· • b l) ?_
    rw [b.repr_apply_apply, ← (G'.turn k' y).symm.inner_map_map]
    simp [change]
  simp only [h1]
  refine ContinuousAt.continuousWithinAt
    (tendsto_finsetSum _ fun l _ => Filter.Tendsto.smul_const ?_ _)
  have h2 := G.isSmoothAt_turn_symm u hx.1
  have h3 := G'.isSmoothAt_turn_symm (b l) hx.2
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  have h4 := (h3.add h2).continuousAt_norm
  exact (((h4.mul h4).sub (h3.continuousAt_norm.mul h3.continuousAt_norm)).sub
    (h2.continuousAt_norm.mul h2.continuousAt_norm)).div_const 2

/-- Unit quaternions over the changes, which are determined up to one sign at each point. -/
private theorem exists_unit : ∃ Q : κ → κ' → M → ℍ[ℝ],
    (∀ {k k' x}, x ∈ G.dom k → x ∈ G'.dom k' → ‖Q k k' x‖ = 1 ∧
      ∀ u, change G G' k k' x u = Q k k' x * u * star (Q k k' x)) ∧
    ∀ {j k j' k' x}, x ∈ G.dom j → x ∈ G.dom k → x ∈ G'.dom j' → x ∈ G'.dom k' →
      Q k k' x = G'.lift j' k' x * Q j j' x * star (G.lift j k x) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨0, fun {k} => isEmptyElim k, fun {k} => isEmptyElim k⟩
  rcases isEmpty_or_nonempty κ' with hκ' | hκ'
  · exact ⟨0, fun {_ k} => isEmptyElim k, fun {_ _ k} => isEmptyElim k⟩
  have h0 (x : M) (hx : (∃ k, x ∈ G.dom k) ∧ ∃ k', x ∈ G'.dom k') : ∃ i i', ∃ q : ℍ[ℝ],
      x ∈ G.dom i ∧ x ∈ G'.dom i' ∧ ‖q‖ = 1 ∧ ∀ u, change G G' i i' x u = q * u * star q := by
    obtain ⟨⟨i, hi⟩, i', hi'⟩ := hx
    have hmul (u v : ℍ[ℝ]) : (G.turn i x).symm (u * v) =
        (G.turn i x).symm u * (G.turn i x).symm v :=
      (G.turn i x).injective (by simp [G.turn_mul])
    obtain ⟨q, -, h⟩ := exists_conj_of_map_mul (P := ℝ) isOpen_univ convex_univ
      (τ := fun _ => change G G' i i' x) (fun _ u v => by simp [change, hmul, G'.turn_mul])
        fun _ => contDiffOn_const
    have h1 := h 0 (mem_univ 0)
    exact ⟨i, i', q 0, hi, hi', h1.1, fun u => by
      rw [h1.2, Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, h1.1]
      simp⟩
  choose! i i' p hi hi' hp hSp using h0
  refine ⟨fun k k' x => G'.lift (i' x) k' x * p x * star (G.lift (i x) k x),
    fun {k k' x} hk hk' => ?_, fun {j k j' k' x} hj hk hj' hk' => ?_⟩
  · have hx : (∃ k, x ∈ G.dom k) ∧ ∃ k', x ∈ G'.dom k' := ⟨⟨k, hk⟩, k', hk'⟩
    have h1 := G.norm_lift (hi x hx) hk
    refine ⟨by rw [norm_mul, norm_mul, norm_star, G'.norm_lift (hi' x hx) hk', h1, hp x hx,
      mul_one, mul_one], fun u => ?_⟩
    have h2 := change_lift G G' (hi x hx) hk (hi' x hx) hk'
      (star (G.lift (i x) k x) * u * G.lift (i x) k x)
    rw [conj_conj h1, hSp x hx] at h2
    rw [h2]
    simp only [star_mul, star_star, mul_assoc]
  · have hx : (∃ k, x ∈ G.dom k) ∧ ∃ k', x ∈ G'.dom k' := ⟨⟨k, hk⟩, k', hk'⟩
    beta_reduce
    rw [← G.lift_mul_lift (hi x hx) hj hk, ← G'.lift_mul_lift (hi' x hx) hj' hk']
    simp only [star_mul, mul_assoc]

/-- **The signs of two systems of unit frames.** -/
theorem exists_isSign_of_unitFrames (hR : ∀ x ∈ R, (∃ k, x ∈ G.dom k) ∧ ∃ k', x ∈ G'.dom k') :
    ∃ χ : (ℝ → M) → ℝ, IsSign R χ ∧ ∀ (c : ℝ → M) (V : ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (m m' : ℍ[ℝ]),
      Continuous c → range c ⊆ R → c (2 * Real.pi) = c 0 → G.IsMonodromy c V m →
        G'.IsMonodromy c V m' → m' = χ c • m := by
  obtain ⟨Q, hQ, hQ'⟩ := exists_unit G G'
  have h1 (a b : (κ × κ') × ℍ[ℝ]) : ContinuousOn (fun x => ⟪Q a.1.1 a.1.2 x, a.2⟫ *
      ⟪Q b.1.1 b.1.2 x, b.2⟫) (G.dom a.1.1 ∩ G'.dom a.1.2 ∩ (G.dom b.1.1 ∩ G'.dom b.1.2)) := by
    have h2 : ContinuousOn (G.lift a.1.1 b.1.1)
        (G.dom a.1.1 ∩ G'.dom a.1.2 ∩ (G.dom b.1.1 ∩ G'.dom b.1.2)) :=
      (G.continuousOn_lift _ _).mono fun x hx => ⟨hx.1.1, hx.2.1⟩
    have h3 : ContinuousOn (G'.lift a.1.2 b.1.2)
        (G.dom a.1.1 ∩ G'.dom a.1.2 ∩ (G.dom b.1.1 ∩ G'.dom b.1.2)) :=
      (G'.continuousOn_lift _ _).mono fun x hx => ⟨hx.1.2, hx.2.2⟩
    have h4 (u : ℍ[ℝ]) : ContinuousOn (fun x => ⟪change G G' a.1.1 a.1.2 x u * a.2,
        star (G'.lift a.1.2 b.1.2 x) * b.2 * G.lift a.1.1 b.1.1 x * u⟫)
          (G.dom a.1.1 ∩ G'.dom a.1.2 ∩ (G.dom b.1.1 ∩ G'.dom b.1.2)) :=
      (((continuousOn_change G G' a.1.1 a.1.2 u).mono inter_subset_left).mul
        continuousOn_const).inner (((h3.star.mul continuousOn_const).mul h2).mul continuousOn_const)
    refine ((continuousOn_finsetSum Finset.univ fun i _ => h4 (unit i)).div_const 4).congr
      fun x hx => ?_
    have h5 : ⟪Q b.1.1 b.1.2 x, b.2⟫ =
        ⟪Q a.1.1 a.1.2 x, star (G'.lift a.1.2 b.1.2 x) * b.2 * G.lift a.1.1 b.1.1 x⟫ := by
      rw [hQ' hx.1.1 hx.2.1 hx.1.2 hx.2.2]
      have h6 (p r : ℍ[ℝ]) : (p * r).re = (r * p).re := by
        simp only [Quaternion.re_mul]
        ring
      simp only [Quaternion.inner_def, star_mul, star_star, mul_assoc]
      rw [h6]
      simp only [mul_assoc]
    rw [h5, inner_mul_inner]
    simp only [(hQ hx.1.1 hx.1.2).2]
  have h2 (x : M) (hx : x ∈ R) : ∃ a : (κ × κ') × ℍ[ℝ], x ∈ G.dom a.1.1 ∩ G'.dom a.1.2 ∧
      ⟪Q a.1.1 a.1.2 x, a.2⟫ ≠ 0 := by
    obtain ⟨⟨k, hk⟩, k', hk'⟩ := hR x hx
    refine ⟨((k, k'), Q k k' x), ⟨hk, hk'⟩, ?_⟩
    rw [real_inner_self_eq_norm_sq, (hQ hk hk').1]
    norm_num
  obtain ⟨χ, hχ, h⟩ := exists_isSign_of_mul
    (fun a : (κ × κ') × ℍ[ℝ] => (G.isOpen_dom a.1.1).inter (G'.isOpen_dom a.1.2)) h1 h2
  refine ⟨χ, hχ, fun c V m m' hc hcR hc0 ⟨v, hv, hvm⟩ ⟨v', hv', hvm'⟩ => ?_⟩
  set w : κ → κ' → ℝ → ℍ[ℝ] := fun k k' t => v' k' t * star (v k t)
  have hw {k k' t} (ht : t ∈ Icc 0 (2 * Real.pi)) (hk : c t ∈ G.dom k) (hk' : c t ∈ G'.dom k') :
      w k k' t = Q k k' (c t) ∨ w k k' t = -Q k k' (c t) := by
    have h3 := hv.norm_eq_one ht hk
    refine GaugeAnalysis.eq_or_neg_of_conj_eq ?_ (hQ hk hk').1 fun u => ?_
    · rw [norm_mul, norm_star, h3, hv'.norm_eq_one ht hk', mul_one]
    · have h4 := hv.turn_apply (star (v k t) * imQuaternion u * v k t) ht hk
      rw [conj_conj h3, ← LinearIsometryEquiv.eq_symm_apply] at h4
      rw [← (hQ hk hk').2, change, LinearIsometryEquiv.trans_apply, ← h4,
        hv'.turn_apply _ ht hk']
      simp only [w, star_mul, star_star, mul_assoc]
  have hε (t : ℝ) (ht : t ∈ Icc 0 (2 * Real.pi)) : ∃ ε : ℤˣ, ∀ k k', c t ∈ G.dom k →
      c t ∈ G'.dom k' → w k k' t = ((ε : ℤ) : ℝ) • Q k k' (c t) := by
    obtain ⟨⟨j, hj⟩, j', hj'⟩ := hR _ (hcR ⟨t, rfl⟩)
    obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, w j j' t = ((ε : ℤ) : ℝ) • Q j j' (c t) := by
      rcases hw ht hj hj' with h3 | h3
      exacts [⟨1, by simp [h3]⟩, ⟨-1, by simp [h3]⟩]
    refine ⟨ε, fun k k' hk hk' => ?_⟩
    rw [hQ' hj hk hj' hk', ← smul_mul_assoc, ← mul_smul_comm, ← hε]
    simp only [w, ← hv.lift_mul ht hj hk, ← hv'.lift_mul ht hj' hk', star_mul, mul_assoc]
  choose! ε hε using hε
  have h3 := h c ε hc hcR fun a => ?_
  · obtain ⟨⟨k, hk⟩, k', hk'⟩ := hR _ (hcR ⟨0, rfl⟩)
    have h0 : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := ⟨le_rfl, Real.two_pi_pos.le⟩
    have h4 := hε _ h0 k k' hk hk'
    have h5 := hε _ ⟨Real.two_pi_pos.le, le_rfl⟩ k k' (hc0 ▸ hk) (hc0 ▸ hk')
    rw [h3, hc0, mul_smul, ← h4] at h5
    simp only [w, hvm k hk, hvm' k' hk', star_mul] at h5
    have h6 := (FarTopology.Excision.ParallelFrame.unit_mul_star (hv.norm_eq_one h0 hk)).2
    have h7 := (FarTopology.Excision.ParallelFrame.unit_mul_star (hv'.norm_eq_one h0 hk')).2
    have h8 : star m * m = 1 := by
      refine (FarTopology.Excision.ParallelFrame.unit_mul_star ?_).2
      have h9 := congrArg norm (hvm k hk)
      rwa [hv.norm_eq_one ⟨Real.two_pi_pos.le, le_rfl⟩ (hc0 ▸ hk), norm_mul, hv.norm_eq_one h0 hk,
        one_mul, eq_comm] at h9
    have h9 := congrArg (fun p => star (v' k' 0) * p * (v k 0 * m)) h5
    simp only [mul_smul_comm, smul_mul_assoc] at h9
    simp only [← mul_assoc, h7, one_mul] at h9
    simpa only [mul_assoc, h6, h8, mul_one, ← mul_assoc (star (v k 0)), one_mul] using h9
  · refine ContinuousOn.congr (f := fun t => ⟪w a.1.1 a.1.2 t, a.2⟫) ?_ fun t ht => ?_
    · exact (((hv'.continuousOn _).mono fun t ht => ⟨ht.1, ht.2.2⟩).mul
        ((hv.continuousOn _).mono fun t ht => ⟨ht.1, ht.2.1⟩).star).inner continuousOn_const
    · beta_reduce
      rw [hε t ht.1 _ _ ht.2.1 ht.2.2, real_inner_smul_left]

/-- **The signs of a map of bundles** with unit frames.  The holonomies of connections which
correspond agree up to these signs and the conjugation with one quaternion. -/
theorem exists_isSign_of_isBundleMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] {T' : MetricFrame I N n}
    {F' : InstantonKnot.QuaternionBundle T'} {j : OpenPartialHomeomorph M N}
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : M → Matrix (Fin n) (Fin n) ℝ}
    {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : F.IsBundleMap F' j U B b) (hj : j.source = univ)
    (G' : UnitFrames F' κ') (hR : ∀ x ∈ R, (∃ k, x ∈ G.dom k) ∧ ∃ k, j x ∈ G'.dom k) :
    ∃ χ : (ℝ → M) → ℝ, IsSign R χ ∧ ∀ {l : ℕ} {A : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
      {c : Fin l → ℝ → M} {s : Set (Fin l)} {V V' m m'}, (∀ k ∈ s, range (c k) ⊆ R) →
        G.IsHolonomy (fun y => formMap (B y) (U y).symm (A (j y)) + b y) c s V m →
          G'.IsHolonomy A (fun k => j ∘ c k) s V' m' → ∃ q : ℍ[ℝ], ‖q‖ = 1 ∧ ∀ k,
            (∀ u, m k * u * star (m k) = q * m' k * star q * u * star (q * m' k * star q)) ∧
              (k ∈ s → q * m' k * star q = χ (c k) • m k) := by
  obtain ⟨χ, hχ, h1⟩ := exists_isSign_of_unitFrames G (G'.comap h hj) hR
  refine ⟨χ, hχ, fun {l A c s V V' m m'} hc hV hV' => ?_⟩
  obtain ⟨q, hq, h2⟩ := hV.exists_conj h hj hV'
  exact ⟨q, hq, fun k => ⟨(h2 k).1, fun hk => h1 _ _ _ _ (hV.contMDiff k).continuous (hc k hk)
    (hV.apply_two_pi k) (hV.isMonodromy hk) ((h2 k).2 hk)⟩⟩

end FurtherProofs.Orbifold
