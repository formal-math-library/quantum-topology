/-
Loops near a knot of Euclidean 3-space and the boundary torus of a tube.
-/
import Canon.Lemmas.GroupTheory.PeripheralPairEquiv
import Canon.Lemmas.Knot.ConormalR3.LoopsNear
import Canon.Lemmas.Knot.PeripheralLoops

/-!
# Loops near a knot and the torus of a tube

The loops in a tube of a knot, off the knot, lie in the group of the boundary torus, up to a change
of the base point; and the loops on the boundary torus shrink into any neighbourhood of the knot.
So an isomorphism of the groups of two knots that matches loops nearby carries a power of the group
of the one torus into a conjugate of the group of the other.

## Main definitions

* `FundamentalGroup.IsGroupNear K Q`: the subgroup `Q` consists of the loops near `K`.

## Main results

* `FundamentalGroup.MatchesLoopsNear.exists_mulEquiv`
* `Knot.Tube.isGroupNear`
-/

open FundamentalGroup Set Topology unitInterval
open scoped Manifold

noncomputable section

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- A path joined on carries the classes of the loops in a subset along. -/
theorem loopsIn_trans (V : Set X) {x m m' : X} (c : Path x m) (d : Path m m') :
    loopsIn V (c.trans d) = fundamentalGroupMulEquivOfPath d '' loopsIn V c := by
  ext g
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨_, ⟨γ, hγ, rfl⟩, (fundamentalGroupMulEquivOfPath_trans c d _).symm⟩
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    exact ⟨γ, hγ, (fundamentalGroupMulEquivOfPath_trans c d _).symm⟩

/-- The subgroup `Q` of the group of the complement of `K` consists, up to changes of the base
point, of the classes of the loops near `K`. -/
structure IsGroupNear (K : Set X) {x : ↥Kᶜ} (Q : Subgroup (FundamentalGroup ↥Kᶜ x)) : Prop where
  /-- It contains the loops in some connected punctured neighbourhood. -/
  exists_loopsIn_subset : ∃ T : Set X, IsOpen T ∧ K ⊆ T ∧ IsPathConnected (T \ K) ∧ x.1 ∈ T ∧
    ∃ c : Path x x, loopsIn (Subtype.val ⁻¹' T) c ⊆ Q
  /-- Its loops shrink into every neighbourhood. -/
  exists_subset_loopsIn : ∀ V : Set X, IsOpen V → K ⊆ V →
    ∃ (y : ↥Kᶜ) (c : Path y x), y.1 ∈ V ∧ (Q : Set _) ⊆ loopsIn (Subtype.val ⁻¹' V) c

variable {K K' : Set X} {m x : ↥Kᶜ} {m' x' : ↥K'ᶜ}
  {θ : FundamentalGroup ↥Kᶜ m ≃* FundamentalGroup ↥K'ᶜ m'}
  {Q : Subgroup (FundamentalGroup ↥Kᶜ x)} {Q' : Subgroup (FundamentalGroup ↥K'ᶜ x')}

/-- **If an isomorphism matches loops nearby, then the loops near `K'` have a common power that is
conjugate into the image of the loops near `K`**, after a change of the base points. -/
theorem MatchesLoopsNear.exists_mulEquiv (h : MatchesLoopsNear θ) (hQ : IsGroupNear K Q)
    (hQ' : IsGroupNear K' Q') (a : Path x m) (a' : Path x' m') :
    ∃ (φ : FundamentalGroup ↥Kᶜ x ≃* FundamentalGroup ↥K'ᶜ x') (g : FundamentalGroup ↥K'ᶜ x')
      (n : ℕ), n ≠ 0 ∧ ∀ p ∈ Q', g * p ^ n * g⁻¹ ∈ Q.map φ.toMonoidHom := by
  let α := fundamentalGroupMulEquivOfPath a
  let α' := fundamentalGroupMulEquivOfPath a'
  obtain ⟨T, hT, hKT, hTK, hx, c, hc⟩ := hQ.exists_loopsIn_subset
  obtain ⟨V, hV, hKV, hVP⟩ := h (Q.map α.toMonoidHom) T x (c.trans a) hT hKT hTK hx (by
    rw [loopsIn_trans]
    exact image_mono hc)
  obtain ⟨y, c', hy, hc'⟩ := hQ'.exists_subset_loopsIn V hV hKV
  obtain ⟨g, n, hn, H⟩ := hVP y (c'.trans a') hy
  refine ⟨α.trans (θ.trans α'.symm), α'.symm (θ g), n, hn, fun p hp => ?_⟩
  obtain ⟨q, hq, hqe⟩ := H (α' p) (by
    rw [loopsIn_trans]
    exact mem_image_of_mem _ (hc' hp))
  refine ⟨q, hq, (congrArg (fun z => α'.symm (θ z)) hqe).trans ?_⟩
  simp only [map_mul, map_pow, map_inv, MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]

end FundamentalGroup

namespace Knot.Tube

section General

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- The loops in the image of a tube, off the link, lie in the group of the boundary torus, after
a change of the base point. -/
theorem exists_loopsIn_subset_closure (T : Tube L) (i : Fin n) :
    ∃ γ : Path (T.basePoint i) (T.basePoint i), loopsIn (Subtype.val ⁻¹' range (T i)) γ ⊆
      Subgroup.closure {T.meridianClass i, T.parallelClass i} := by
  obtain ⟨γ, hγ⟩ := T.exists_path_forall_transport_eq_winding i (y := T.basePoint i) ⟨(0, 1), rfl⟩
  refine ⟨γ, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  have hcc : Continuous fun s : I => (⟨c s, hc s⟩ : range (T i)) :=
    (continuous_subtype_val.comp c.continuous).subtype_mk _
  have h01 : (⟨c 0, hc 0⟩ : range (T i)) = ⟨c 1, hc 1⟩ :=
    Subtype.ext (congrArg (fun z : L.complement => (z : M)) (c.source.trans c.target.symm))
  let qa : Path (T.angleCoord i ⟨c 0, hc 0⟩) (T.angleCoord i ⟨c 0, hc 0⟩) :=
    { toFun := fun s => T.angleCoord i ⟨c s, hc s⟩
      continuous_toFun := (T.continuous_angleCoord i).comp hcc
      source' := rfl
      target' := by rw [h01] }
  obtain ⟨e, he⟩ := hγ c hc qa (Multiplicative.toAdd (Circle.fundamentalGroupEquiv _ (fromPath
    (Path.Homotopic.Quotient.mk qa)))) (fun _ => rfl) rfl
  rw [SetLike.mem_coe, he]
  exact Subgroup.mul_mem _
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (mem_insert_of_mem _ (mem_singleton _))) _)
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (mem_insert _ _)) _)

end General

variable {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The loops on the boundary torus of a tube of a knot of `ℝ³` shrink into a neighbourhood of the
knot, along a path that moves the base point. -/
theorem exists_closure_subset_loopsIn (T : Tube L) {V : Set (EuclideanSpace ℝ (Fin 3))}
    (hV : IsOpen V) (hLV : L.carrier ⊆ V) :
    ∃ (y : L.complement) (γ : Path y (T.basePoint 0)), y.1 ∈ V ∧
      (Subgroup.closure {T.meridianClass 0, T.parallelClass 0} : Set _) ⊆
        loopsIn (Subtype.val ⁻¹' V) γ := by
  obtain ⟨ε, hε, hTV⟩ := ThinTube.exists_pos_forall_mem (T.continuous 0) (T.periodic 0) hV
    fun t => hLV (mem_iUnion.2 ⟨0, t, (T.core 0 t).symm⟩)
  -- the thin torus has radius `ρ`
  obtain ⟨ρ, hρ, hρε⟩ := exists_between hε
  have hr (r : I) : 0 < (1 - (r : ℝ)) * ρ + r := by
    rcases eq_or_lt_of_le r.2.1 with h | h
    · simpa [← h] using hρ
    · nlinarith [r.2.2, mul_nonneg (sub_nonneg.2 r.2.2) hρ.le]
  let F (p q : ℤ) (x : I × I) : L.complement :=
    ⟨T 0 (q * (2 * Real.pi * x.2), (((1 - (x.1 : ℝ)) * ρ + x.1 : ℝ) : ℂ) *
      Complex.exp (p * (2 * Real.pi * x.2) * Complex.I)),
      T.mem_complement 0 _ (mul_ne_zero (by exact_mod_cast (hr x.1).ne') (Complex.exp_ne_zero _))⟩
  have hF (p q : ℤ) : Continuous (F p q) :=
    Continuous.subtype_mk ((T.continuous 0).comp (by fun_prop)) _
  have hF0 (p q : ℤ) (r : I) : F p q (r, 0) = F 0 0 (r, 0) := by simp [F]
  have hF1 (p q : ℤ) (r : I) : F p q (r, 0) = F p q (r, 1) := by
    refine Subtype.ext ?_
    have h := T.apply_add_int_mul 0 0 q (((1 - (r : ℝ)) * ρ + r : ℝ) : ℂ)
    have h' := Complex.exp_int_mul_two_pi_mul_I p
    rw [← mul_assoc] at h'
    simpa [F, h'] using h.symm
  let y : L.complement := F 0 0 (0, 0)
  let γ : Path y (T.basePoint 0) :=
    { toFun := fun r => F 0 0 (r, 0)
      continuous_toFun := (hF 0 0).comp (by fun_prop)
      source' := rfl
      target' := Subtype.ext (by simp [F, basePoint]) }
  refine ⟨y, γ, ?_, fun g hg => ?_⟩
  · have h := hTV 0 (ρ : ℂ) (by rwa [Complex.norm_real, Real.norm_of_nonneg hρ.le])
    simpa [y, F] using h
  obtain ⟨p, q, rfl⟩ := Subgroup.exists_zpow_mul_zpow_of_mem_closure_pair
    (T.torus_commute 0 (T.torusLoop 0) (fun _ _ _ => rfl) 1 0 0 1) hg
  rw [← T.torus_eq_zpow_mul_zpow 0 (T.torusLoop 0) (fun _ _ _ => rfl) p q]
  let c : Path y y :=
    { toFun := fun s => F p q (0, s)
      continuous_toFun := (hF p q).comp (by fun_prop)
      source' := hF0 p q 0
      target' := (hF1 p q 0).symm.trans (hF0 p q 0) }
  refine ⟨c, fun t => ?_, (transport_of_freeHomotopy ⟨F p q, hF p q⟩ (hF1 p q) c
    (T.torusLoop 0 p q) γ (fun _ => rfl) (fun s => Subtype.ext ?_)
    fun r => (hF0 p q r).symm).symm⟩
  · refine hTV _ _ ?_
    rw [norm_mul, Complex.norm_real,
      show (p : ℂ) * (2 * Real.pi * ((t : ℝ) : ℂ)) * Complex.I =
        ((p * (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    simpa [abs_of_pos hρ] using hρε
  · simp [F, torusLoop]

/-- The image of a tube without the knot is path-connected. -/
theorem isPathConnected_range_diff (T : Tube L) : IsPathConnected (range (T 0) \ L.carrier) := by
  have h : range (T 0) \ L.carrier = T 0 '' (univ ×ˢ {0}ᶜ) := by
    ext x
    constructor
    · rintro ⟨⟨⟨t, w⟩, rfl⟩, hx⟩
      refine ⟨(t, w), ⟨trivial, fun hw => hx ?_⟩, rfl⟩
      obtain rfl : w = 0 := hw
      exact mem_iUnion.2 ⟨0, t, (T.core 0 t).symm⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      exact ⟨⟨_, rfl⟩, T.mem_complement 0 t hw⟩
  rw [h]
  exact (isPathConnected_univ.prod (isPathConnected_compl_singleton_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num) 0)).image (T.continuous 0)

/-- The group of the boundary torus of a tube of a knot of `ℝ³` consists of the loops near the
knot. -/
theorem isGroupNear (T : Tube L) : IsGroupNear L.carrier (x := T.basePoint 0)
    (Subgroup.closure {T.meridianClass 0, T.parallelClass 0}) where
  exists_loopsIn_subset :=
    ⟨range (T 0), (T.isOpenMap 0).isOpen_range,
      iUnion_subset fun i => by
        rintro _ ⟨t, rfl⟩
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact ⟨(t, 0), T.core 0 t⟩,
      T.isPathConnected_range_diff, ⟨(0, 1), rfl⟩, T.exists_loopsIn_subset_closure 0⟩
  exists_subset_loopsIn _ hV hLV := T.exists_closure_subset_loopsIn hV hLV

end Knot.Tube

end
