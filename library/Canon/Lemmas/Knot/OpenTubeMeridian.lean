/-
The meridian of an open tube generates the first homology of the complement of its core.
-/
import Canon.Lemmas.FundamentalGroup.PathValue
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Topology.CircleLog
import Canon.Topology.MovingStartPath
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The meridian of an open tube

Let `ν` be an open embedding of `S¹ × ℂ` into a simply connected Hausdorff space `M`.  The
complement `U` of the core `ν (S¹ × {0})` and the image `V` of `ν` are open and cover `M`, and
`U ∩ V` is the image of `S¹ × (ℂ ∖ {0})`.  The Seifert-van Kampen theorem for this cover shows
that a homomorphism from the fundamental group of `U` to a group that kills a
meridian, a loop `s ↦ ν (z, w e^{2πis})`, is trivial: a loop in `U ∩ V` is moved along the rays
of the plane factor onto the torus `ν (S¹ × {w})`, where it differs from its image on the
parallel `ν (S¹ × {w})` by a power of the meridian.

No smoothness is assumed, so the results apply to the tubes of tame topological knots.

## Main results

* `Knot.OpenTube.isPathConnected_compl_core`: the complement of the core is path-connected.
* `Knot.OpenTube.map_eq_one_of_map_meridian`, `Knot.OpenTube.map_eq_one_of_map_meridian_of_eq`:
  a homomorphism from the fundamental group of the complement of the core to a group
  that is trivial on a meridian is trivial, so the meridian generates that group normally.
* `Knot.OpenTube.zpowers_abelianization_meridian`: the class of a meridian generates the
  abelianised fundamental group of the complement of the core.
-/

open Set unitInterval Topology

namespace Knot.OpenTube

variable {M : Type*} [TopologicalSpace M] {ν : Circle × ℂ → M}

omit [TopologicalSpace M] in
/-- A point of an injective tube with non-zero plane coordinate is off the core. -/
theorem apply_notMem_core (hν : Function.Injective ν) {p : Circle × ℂ} (hp : p.2 ≠ 0) :
    ν p ∉ ν '' {p | p.2 = 0} := by
  rintro ⟨q, hq, hqp⟩
  have hq' : q.2 = 0 := hq
  exact hp (hν hqp ▸ hq')

/-- The complement of the core of a continuous tube in a Hausdorff space is open. -/
theorem isOpen_compl_core [T2Space M] (hν : Continuous ν) : IsOpen (ν '' {p | p.2 = 0})ᶜ := by
  have h : {p : Circle × ℂ | p.2 = 0} = univ ×ˢ {0} := by
    ext p
    simp
  rw [isOpen_compl_iff, h]
  exact ((isCompact_univ.prod isCompact_singleton).image hν).isClosed

omit [TopologicalSpace M] in
/-- The complement of the core and the image of a tube cover the space. -/
theorem compl_core_union_range : (ν '' {p | p.2 = 0})ᶜ ∪ range ν = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : x ∈ ν '' {p | p.2 = 0}
  · exact Or.inr (image_subset_range _ _ hx)
  · exact Or.inl hx

omit [TopologicalSpace M] in
/-- The part of the image of an injective tube off the core is the image of the points with
non-zero plane coordinate. -/
theorem compl_core_inter_range (hν : Function.Injective ν) :
    (ν '' {p | p.2 = 0})ᶜ ∩ range ν = ν '' {p | p.2 ≠ 0} := by
  ext x
  constructor
  · rintro ⟨hx, p, rfl⟩
    exact ⟨p, fun h0 => hx ⟨p, h0, rfl⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨apply_notMem_core hν hp, mem_range_self _⟩

/-- The part of the image of a continuous injective tube off the core is path-connected. -/
theorem isPathConnected_compl_core_inter_range (hν : Continuous ν)
    (hinj : Function.Injective ν) : IsPathConnected ((ν '' {p | p.2 = 0})ᶜ ∩ range ν) := by
  rw [compl_core_inter_range hinj]
  have h0 : IsPathConnected ({0}ᶜ : Set ℂ) :=
    isPathConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0
  have h1 : {p : Circle × ℂ | p.2 ≠ 0} = (univ : Set Circle) ×ˢ ({0}ᶜ : Set ℂ) := by
    ext p
    simp
  rw [h1]
  exact (isPathConnected_univ.prod h0).image hν

/-- In a path-connected Hausdorff space, the complement of the core of an open tube is
path-connected. -/
theorem isPathConnected_compl_core [T2Space M] [PathConnectedSpace M] (hν : IsOpenEmbedding ν) :
    IsPathConnected (ν '' {p | p.2 = 0})ᶜ :=
  isPathConnected_of_isOpen_union_of_inter (isOpen_compl_core hν.continuous) hν.isOpen_range
    compl_core_union_range (isPathConnected_compl_core_inter_range hν.continuous hν.injective)

/-- The map of the plane onto the meridian circle `ν ({z} × w S¹)` of a tube, into the complement
of the core: `(u, v) ↦ ν (z, w e^{2πiv})`. -/
noncomputable def meridianPlaneMap (hν : Function.Injective ν) (z : Circle) {w : ℂ} (hw : w ≠ 0)
    (x : ℝ × ℝ) : ↥(ν '' {p | p.2 = 0})ᶜ :=
  ⟨ν (z, w * Complex.exp (2 * Real.pi * x.2 * Complex.I)),
    apply_notMem_core hν (mul_ne_zero hw (Complex.exp_ne_zero _))⟩

/-- The map of the plane onto a meridian circle is continuous. -/
theorem continuous_meridianPlaneMap (hν : Continuous ν) (hinj : Function.Injective ν) (z : Circle)
    {w : ℂ} (hw : w ≠ 0) : Continuous (meridianPlaneMap hinj z hw) :=
  Continuous.subtype_mk (hν.comp (by fun_prop)) _

omit [TopologicalSpace M] in
/-- The map of the plane onto a meridian circle does not depend on the first variable. -/
theorem meridianPlaneMap_add_one_left (hinj : Function.Injective ν) (z : Circle) {w : ℂ}
    (hw : w ≠ 0) (u v : ℝ) :
    meridianPlaneMap hinj z hw (u + 1, v) = meridianPlaneMap hinj z hw (u, v) := rfl

omit [TopologicalSpace M] in
/-- The map of the plane onto a meridian circle has period `1` in the second variable. -/
theorem meridianPlaneMap_add_one_right (hinj : Function.Injective ν) (z : Circle) {w : ℂ}
    (hw : w ≠ 0) (u v : ℝ) :
    meridianPlaneMap hinj z hw (u, v + 1) = meridianPlaneMap hinj z hw (u, v) := by
  apply Subtype.ext
  show ν (z, w * Complex.exp (2 * Real.pi * ((v + 1 : ℝ) : ℂ) * Complex.I)) =
    ν (z, w * Complex.exp (2 * Real.pi * (v : ℂ) * Complex.I))
  have h : 2 * (Real.pi : ℂ) * ((v + 1 : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * (v : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

open FundamentalGroup in
/-- **The meridian normally generates the group of the complement of the core.**  Let `ν` be an
open embedding of `S¹ × ℂ` into a simply connected Hausdorff space, and let `μ` be a meridian: a
loop in the complement of the core with `μ s = ν (z, w e^{2πis})`.  A homomorphism from the
fundamental group of the complement of the core to a group that is trivial on `μ` is trivial. -/
theorem map_eq_one_of_map_meridian [T2Space M] [SimplyConnectedSpace M] (hν : IsOpenEmbedding ν)
    (z : Circle) (w : ℂ) {b : ↥(ν '' {p | p.2 = 0})ᶜ} (μ : Path b b)
    (hμ : ∀ s : I, (μ s : M) = ν (z, w * Complex.exp (2 * Real.pi * s * Complex.I)))
    {A : Type*} [Group A] (φ : FundamentalGroup ↥(ν '' {p | p.2 = 0})ᶜ b →* A)
    (hφ : φ (fromPath (Path.Homotopic.Quotient.mk μ)) = 1)
    (c : FundamentalGroup ↥(ν '' {p | p.2 = 0})ᶜ b) : φ c = 1 := by
  have hinj := hν.injective
  have hb : (b : M) = ν (z, w) := by
    have h := hμ 0
    rw [μ.source] at h
    simpa using h
  have hw : w ≠ 0 := fun h0 => b.2 ⟨(z, w), h0, hb.symm⟩
  have hbV : (b : M) ∈ range ν := ⟨(z, w), hb.symm⟩
  -- the coordinates on the image of the tube
  let e : Circle × ℂ ≃ₜ range ν := hν.isEmbedding.toHomeomorph
  have he : ∀ v : range ν, ν (e.symm v) = v := fun v =>
    congrArg Subtype.val (e.apply_symm_apply v)
  have hbr : e.symm ⟨(b : M), hbV⟩ = (z, w) := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext hb
  -- the projection of the image of the tube onto the parallel torus
  let ρ : C(range ν, ↥(ν '' {p | p.2 = 0})ᶜ) :=
    ⟨fun v => ⟨ν ((e.symm v).1, w), apply_notMem_core hinj hw⟩,
      Continuous.subtype_mk (hν.continuous.comp
        ((continuous_fst.comp e.symm.continuous).prodMk continuous_const)) _⟩
  have hρb : ρ ⟨(b : M), hbV⟩ = b := by
    apply Subtype.ext
    show ν ((e.symm ⟨(b : M), hbV⟩).1, w) = b
    rw [hbr, hb]
  have hUpc : IsPathConnected (ν '' {p | p.2 = 0})ᶜ := isPathConnected_compl_core hν
  have hVpc : IsPathConnected (range ν) := isPathConnected_range hν.continuous
  refine map_eq_one_of_isOpen_union (isOpen_compl_core hν.continuous) hν.isOpen_range
    compl_core_union_range hUpc hVpc
    (isPathConnected_compl_core_inter_range hν.continuous hinj) b.2 hbV
    φ (φ.comp (mapOfEq ρ hρb)) ?_ c (Subsingleton.elim _ _)
  intro γ
  let γU : Path b b := γ.map (continuous_inclusion inter_subset_left)
  let γV : Path (⟨(b : M), hbV⟩ : range ν) ⟨(b : M), hbV⟩ :=
    γ.map (continuous_inclusion inter_subset_right)
  -- the circle coordinate and the plane coordinate along the loop
  have hγV : ∀ s : I, (γV s : M) = ν ((e.symm (γV s)).1, (e.symm (γV s)).2) := fun s =>
    (he (γV s)).symm
  have hγ0 : e.symm (γV 0) = (z, w) := by rw [γV.source, hbr]
  have hγ1 : e.symm (γV 1) = (z, w) := by rw [γV.target, hbr]
  have hd : Continuous fun s : I => (e.symm (γV s)).2 :=
    continuous_snd.comp (e.symm.continuous.comp γV.continuous)
  have hd0 : ∀ s : I, (e.symm (γV s)).2 ≠ 0 := fun s h0 =>
    (γ s).2.1 ⟨e.symm (γV s), h0, he (γV s)⟩
  -- a continuous logarithm of the plane coordinate along the loop
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨l, hl, hlω⟩ := CircleLog.exists_continuous_log _ hd hd0
  have hl0 : Complex.exp (l 0) = w := by rw [hlω, hγ0]
  have hl1 : Complex.exp (l 1) = w := by rw [hlω, hγ1]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, l 1 - l 0 = m * (2 * Real.pi * Complex.I) := by
    have h : Complex.exp (l 1 - l 0) = 1 := by rw [Complex.exp_sub, hl0, hl1, div_self hw]
    exact Complex.exp_eq_one_iff.1 h
  -- the square that moves the loop along the rays onto the parallel torus
  let G : C(I × I, ↥(ν '' {p | p.2 = 0})ᶜ) :=
    ⟨fun x => ⟨ν ((e.symm (γV x.1)).1,
        w * Complex.exp ((1 - ((x.2 : ℝ) : ℂ)) * (l x.1 - l 0))),
      apply_notMem_core hinj (mul_ne_zero hw (Complex.exp_ne_zero _))⟩,
      Continuous.subtype_mk (hν.continuous.comp
        ((continuous_fst.comp (e.symm.continuous.comp (γV.continuous.comp continuous_fst))).prodMk
          (by fun_prop))) _⟩
  let pt : Path b b := (γV.map ρ.continuous).cast hρb.symm hρb.symm
  let F := meridianPlaneMap hinj z hw
  have hF0 : F (0, 0) = b := by
    apply Subtype.ext
    show ν (z, w * Complex.exp (2 * Real.pi * ((0 : ℝ) : ℂ) * Complex.I)) = b
    rw [hb]
    simp
  let mer : ℤ → Path b b := fun q =>
    gridLoop (continuous_meridianPlaneMap hν.continuous hinj z hw)
      (meridianPlaneMap_add_one_left hinj z hw) (meridianPlaneMap_add_one_right hinj z hw) hF0 0 q
  have hmer : ∀ (q : ℤ) (r : I), (mer q r : M) =
      ν (z, w * Complex.exp (2 * Real.pi * ((r * q : ℝ) : ℂ) * Complex.I)) := by
    intro q r
    show ((gridLoop _ _ _ hF0 0 q r : ↥(ν '' {p | p.2 = 0})ᶜ) : M) = _
    rw [gridLoop_apply]
    show ν (z, w * Complex.exp (2 * Real.pi * ((0 + r * q : ℝ) : ℂ) * Complex.I)) = _
    rw [zero_add]
  have hμmer : μ = mer 1 := by
    ext s
    rw [hμ, hmer]
    simp
  have hbot : ∀ s, γU s = G (s, 0) := by
    intro s
    apply Subtype.ext
    show (γV s : M) = ν ((e.symm (γV s)).1,
      w * Complex.exp ((1 - (((0 : I) : ℝ) : ℂ)) * (l s - l 0)))
    have h : w * Complex.exp ((1 - (((0 : I) : ℝ) : ℂ)) * (l s - l 0)) = (e.symm (γV s)).2 := by
      rw [Icc.coe_zero, Complex.ofReal_zero, sub_zero, one_mul, Complex.exp_sub, hl0, hlω,
        mul_div_cancel₀ _ hw]
    rw [h]
    exact hγV s
  have ht : ∀ s, pt s = G (s, 1) := by
    intro s
    apply Subtype.ext
    show ν ((e.symm (γV s)).1, w) = ν ((e.symm (γV s)).1,
      w * Complex.exp ((1 - (((1 : I) : ℝ) : ℂ)) * (l s - l 0)))
    rw [Icc.coe_one, Complex.ofReal_one, sub_self, zero_mul, Complex.exp_zero, mul_one]
  have hleft : ∀ r, Path.refl b r = G (0, r) := by
    intro r
    apply Subtype.ext
    show (b : M) = ν ((e.symm (γV 0)).1, w * Complex.exp ((1 - ((r : ℝ) : ℂ)) * (l 0 - l 0)))
    rw [sub_self, mul_zero, Complex.exp_zero, mul_one, hγ0, hb]
  have hright : ∀ r, mer (-m) r = G (1, r) := by
    intro r
    apply Subtype.ext
    show (mer (-m) r : M) =
      ν ((e.symm (γV 1)).1, w * Complex.exp ((1 - ((r : ℝ) : ℂ)) * (l 1 - l 0)))
    rw [hmer, hγ1, hm]
    have h2 : (1 - ((r : ℝ) : ℂ)) * (m * (2 * Real.pi * Complex.I)) =
        2 * Real.pi * (((r : ℝ) * ((-m : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I +
          m * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsq := congrArg (fun q => φ (fromPath q))
    (MovingStart.trans_eq_trans_of_square G (Path.refl b) pt γU (mer (-m)) hleft ht hbot hright)
  simp only [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans] at hsq
  have e : φ (fromPath (Path.Homotopic.Quotient.mk (mer (-m)))) = 1 := by
    have h := gridLoop_eq_zpow_mul_zpow (continuous_meridianPlaneMap hν.continuous hinj z hw)
      (meridianPlaneMap_add_one_left hinj z hw) (meridianPlaneMap_add_one_right hinj z hw) hF0 0
      (-m)
    rw [zpow_zero, one_mul] at h
    show φ (fromPath (Path.Homotopic.Quotient.mk (gridLoop _ _ _ hF0 0 (-m)))) = 1
    rw [h, map_zpow]
    show φ (fromPath (Path.Homotopic.Quotient.mk (mer 1))) ^ (-m) = 1
    rw [← hμmer, hφ, one_zpow]
  have hmul : fromPath ((Path.Homotopic.Quotient.mk γU).trans
      (Path.Homotopic.Quotient.mk (mer (-m)))) = fromPath (Path.Homotopic.Quotient.mk (mer (-m))) *
        fromPath (Path.Homotopic.Quotient.mk γU) := rfl
  rw [hmul, map_mul, e, one_mul] at hsq
  rw [MonoidHom.comp_apply, mapOfEq_apply]
  exact hsq.symm

/-- The form of `Knot.OpenTube.map_eq_one_of_map_meridian` for a set `K` that is the core of the
open embedding `ν`: a homomorphism from the fundamental group of the complement of `K` to a
group that is trivial on a meridian `μ`, a loop with `μ s = ν (z, w e^{2πis})`, is
trivial. -/
theorem map_eq_one_of_map_meridian_of_eq [T2Space M] [SimplyConnectedSpace M]
    (hν : IsOpenEmbedding ν) {K : Set M} (hK : ν '' {p | p.2 = 0} = K) (z : Circle) (w : ℂ)
    {b : ↥Kᶜ} (μ : Path b b)
    (hμ : ∀ s : I, (μ s : M) = ν (z, w * Complex.exp (2 * Real.pi * s * Complex.I)))
    {A : Type*} [Group A] (φ : FundamentalGroup ↥Kᶜ b →* A)
    (hφ : φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) = 1)
    (c : FundamentalGroup ↥Kᶜ b) : φ c = 1 := by
  subst hK
  exact map_eq_one_of_map_meridian hν z w μ hμ φ hφ c

/-- **The meridian generates the first homology of the complement of the core.**  For an open
embedding `ν` of `S¹ × ℂ` into a simply connected Hausdorff space, the class of a meridian, a
loop `μ` with `μ s = ν (z, w e^{2πis})`, generates the abelianised fundamental group of the
complement of the core. -/
theorem zpowers_abelianization_meridian [T2Space M] [SimplyConnectedSpace M]
    (hν : IsOpenEmbedding ν) (z : Circle) (w : ℂ) {b : ↥(ν '' {p | p.2 = 0})ᶜ} (μ : Path b b)
    (hμ : ∀ s : I, (μ s : M) = ν (z, w * Complex.exp (2 * Real.pi * s * Complex.I))) :
    Subgroup.zpowers
      (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ))) = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  obtain ⟨c, rfl⟩ : ∃ c, Abelianization.of c = a := QuotientGroup.mk_surjective a
  have h := map_eq_one_of_map_meridian hν z w μ hμ
    ((QuotientGroup.mk' (Subgroup.zpowers
      (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ))))).comp
        Abelianization.of)
    ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)) c
  exact (QuotientGroup.eq_one_iff _).1 h

end Knot.OpenTube
