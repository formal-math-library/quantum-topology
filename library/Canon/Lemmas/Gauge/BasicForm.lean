/-
The trace form of a group of matrices is its Dynkin index times the basic form.
-/
import Canon.Gauge.DynkinIndex
import Canon.Lemmas.Algebra.Lie.Sl2Eigenvector
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.SemisimplePart
import Canon.Lemmas.LanglandsSpectral.LS.JacobsonMorozovTriple
import Canon.Lemmas.Lie.HighestRoot
import Canon.Lemmas.FurtherProofs.CompactFactors.TraceIndex

/-!
# The trace form and the basic form

Let `G` be a group of complex matrices whose complexified Lie algebra `L` is simple.  The basic form
of `L` is the invariant form in which the coroot of the highest root has square length two, and the
trace form `tr (X Y)` is a multiple of it.  The factor is `Gauge.dynkinIndex G`, half the least of
the numbers `tr (h h)` for the `sl₂`-triples `(h, e, f)` in `L`: in the basic form `h` has square
length at least two, with equality for the triple of the highest root.

For the proof let `H` be a Cartan subalgebra that contains `h`, and let `α` be a root with
`α h = 2`, which exists because of `e`.  Then `h` and the coroot of `α` have the same product with
the coroot of `α`, and the difference of the two has integers as eigenvalues, so that its square
length is not negative.  Hence `h` is at least as long as the coroot of `α`.

## Main results

* `Gauge.isLeast_apply_self_of_isSl2Triple`: the least square length of an `sl₂`-triple.
* `Gauge.trace_mul_eq_dynkinIndex_mul`: the trace form is the Dynkin index times the basic form.
-/

open Module LieAlgebra LieAlgebra.IsKilling LieModule Checks.NormalisedForm
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Gauge

section Lie

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {h e f : L}

/-- The raising element of an `sl₂`-triple acts nilpotently. -/
theorem isNilpotent_ad_of_isSl2Triple (t : IsSl2Triple h e f) : IsNilpotent (ad ℂ L e) := by
  let H : LieSubalgebra ℂ L :=
    { Submodule.span ℂ {h} with
      lie_mem' := by
        intro x y hx hy
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
        simp }
  have hH (x : H) : ∃ a : ℂ, a • h = x := Submodule.mem_span_singleton.1 x.2
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext <| by
    obtain ⟨a, ha⟩ := hH x
    obtain ⟨b, hb⟩ := hH y
    simp [← ha, ← hb]⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Dual ℂ L, φ e ≠ 0 := by
    simpa using (forall_dual_apply_eq_zero_iff ℂ e).not.2 t.e_ne_zero
  have key (x : H) : ⁅(x : L), e⁆ = ((φ e)⁻¹ * φ ⁅(x : L), e⁆) • e := by
    obtain ⟨a, ha⟩ := hH x
    rw [← ha, smul_lie, t.lie_h_e_smul ℂ, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    match_scalars
    field_simp
  refine isNilpotent_ad_of_mem_rootSpace H (χ := fun x => (φ e)⁻¹ * φ ⁅(x : L), e⁆) (fun h0 => ?_)
    ((mem_genWeightSpace L _ e).2 fun x => ⟨1, ?_⟩)
  · have := congrFun h0 ⟨h, Submodule.mem_span_singleton_self h⟩
    simp [t.lie_h_e_smul ℂ, hφ] at this
  · simpa [sub_eq_zero] using key x

/-- The neutral element of an `sl₂`-triple lies in a Cartan subalgebra. -/
theorem exists_isCartanSubalgebra_mem_of_isSl2Triple (t : IsSl2Triple h e f) :
    ∃ H : LieSubalgebra ℂ L, H.IsCartanSubalgebra ∧ h ∈ H := by
  refine exists_isCartanSubalgebra_mem_of_isSemisimple ?_
  rw [← t.lie_e_f]
  exact LanglandsSpectral.isSemisimple_ad_lie (by rw [t.lie_e_f, t.lie_h_e_smul ℂ])
    (by rw [t.lie_e_f, t.lie_lie_smul_f ℂ]) (isNilpotent_ad_of_isSl2Triple t)

/-- An eigenvalue of an element of a Cartan subalgebra is the value of a weight. -/
theorem exists_weight_apply_eq [IsKilling ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
    {x : H} {y : L} {c : ℂ} (hy : y ≠ 0) (hc : ⁅(x : L), y⁆ = c • y) :
    ∃ α : Weight ℂ H L, α x = c := by
  by_contra! hα
  have hle : (⊤ : Submodule ℂ L) ≤ ⨆ μ ≠ c, (ad ℂ L x).eigenspace μ := by
    have h := congrArg LieSubmodule.toSubmodule (iSup_genWeightSpace_eq_top' ℂ H L)
    rw [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule] at h
    rw [← h]
    refine iSup_le fun α => fun z hz => ?_
    refine Submodule.mem_iSup_of_mem (α x) (Submodule.mem_iSup_of_mem (hα α) ?_)
    exact End.mem_eigenspace_iff.2 (lie_eq_smul_of_mem_rootSpace hz x)
  have hd := (ad ℂ L (x : L)).eigenspaces_iSupIndep c
  exact hy (Submodule.disjoint_def.1 hd y (End.mem_eigenspace_iff.2 hc) (hle trivial))

/-- In the Killing form the neutral element of an `sl₂`-triple is at least as long as the coroot of
some root. -/
theorem exists_killingForm_eq_corootLength_add [IsKilling ℂ L] {H : LieSubalgebra ℂ L}
    [H.IsCartanSubalgebra] (t : IsSl2Triple h e f) (hh : h ∈ H) :
    ∃ α : Weight ℂ H L, α.IsNonZero ∧ ∃ n : ℕ, killingForm ℂ L h h = corootLength H α + n := by
  obtain ⟨α, hα⟩ := exists_weight_apply_eq (x := (⟨h, hh⟩ : H)) t.e_ne_zero (t.lie_h_e_smul ℂ)
  have hα0 : α.IsNonZero := fun h0 => by
    rw [h0, Pi.zero_apply] at hα
    exact two_ne_zero hα.symm
  let x : H := ⟨h, hh⟩ - coroot α
  have hint (β : Weight ℂ H L) : ∃ n : ℤ, (β : H →ₗ[ℂ] ℂ) x = n := by
    obtain ⟨y, hy, hy0⟩ := β.exists_ne_zero
    obtain ⟨n, hn⟩ := t.exists_int_of_lie_h (R := ℂ) hy0
      (lie_eq_smul_of_mem_rootSpace hy (⟨h, hh⟩ : H))
    refine ⟨n - (chainBotCoeff α β - chainTopCoeff α β : ℤ), ?_⟩
    have h1 : (β : H →ₗ[ℂ] ℂ) x = β ⟨h, hh⟩ - β (coroot α) := map_sub _ _ _
    rw [h1, hn, apply_coroot_eq_cast α β, Int.cast_sub _ (_ - _)]
  choose z hz using hint
  refine ⟨α, hα0, ∑ β ∈ H.root, (z β).natAbs ^ 2, ?_⟩
  have hsum : killingForm ℂ L x x = ((∑ β ∈ H.root, (z β).natAbs ^ 2 : ℕ) : ℂ) := by
    refine (LinearMap.congr_fun₂ (restrict_killingForm_eq_sum (K := ℂ) (L := L) (H := H))
      x x).trans ?_
    rw [LinearMap.sum_apply, LinearMap.sum_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [LinearMap.smulRight_apply, LinearMap.smul_apply, hz, smul_eq_mul, Nat.cast_pow, ← sq,
      ← Int.cast_natCast (R := ℂ), ← Int.cast_pow, ← Int.cast_pow, Int.natAbs_sq]
  have h1 : killingForm ℂ L (coroot α) h = corootLength H α := by
    have := killingForm_coroot_apply hα0 (⟨h, hh⟩ : H)
    rwa [hα, div_mul_cancel₀ _ two_ne_zero] at this
  have h2 : killingForm ℂ L h (coroot α) = corootLength H α :=
    (traceForm_comm ℂ L L _ _).trans h1
  rw [← hsum, show (x : L) = h - coroot α from rfl, map_sub, map_sub, LinearMap.sub_apply,
    LinearMap.sub_apply, h1, h2, killingForm_coroot]
  ring

/-- **The square lengths of `sl₂`-triples.**  In the invariant form of a simple Lie algebra for
which the long roots have square length two, the least square length of the neutral element of an
`sl₂`-triple is two. -/
theorem isLeast_apply_self_of_isSl2Triple [IsSimple ℂ L] {T : LieSubalgebra ℂ L}
    {B : LinearMap.BilinForm ℂ L} (hB : T.IsLongRootNormalized B) :
    IsLeast {r : ℝ | ∃ h e f : L, IsSl2Triple h e f ∧ B h h = r} 2 := by
  have key (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] : ∃ α : Weight ℂ H L, α.IsNonZero ∧
      (∀ β : Weight ℂ H L, β.IsNonZero → corootLength H α ≤ corootLength H β) ∧
        B = (2 / (corootLength H α : ℂ)) • killingForm ℂ L := by
    have : Nontrivial L := IsSimple.nontrivial ℂ L
    obtain ⟨α₀, hα₀⟩ := exists_isNonZero H
    obtain ⟨α, hα, hmin⟩ := H.root.exists_min_image (corootLength H)
      ⟨α₀, by simpa [LieSubalgebra.root] using hα₀⟩
    replace hα : α.IsNonZero := by simpa [LieSubalgebra.root] using hα
    replace hmin : ∀ β : Weight ℂ H L, β.IsNonZero → corootLength H α ≤ corootLength H β :=
      fun β hβ => hmin β (by simpa [LieSubalgebra.root] using hβ)
    have hN : (corootLength H α : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (corootLength_pos hα).ne'
    exact ⟨α, hα, hmin, FurtherProofs.CompactFactors.eq_of_isLongRootNormalized hB
      ((isLongRootNormalized_smul_killingForm_iff H (div_ne_zero two_ne_zero hN) hα hmin).2
        (div_mul_cancel₀ 2 hN))⟩
  constructor
  · have := hB.1
    obtain ⟨α, hα, -, rfl⟩ := key T
    have hN : (corootLength T α : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (corootLength_pos hα).ne'
    obtain ⟨h, e, f, t, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hα
    refine ⟨h, e, f, t, ?_⟩
    rw [t.h_eq_coroot hα he hf, LinearMap.smul_apply, LinearMap.smul_apply, killingForm_coroot,
      smul_eq_mul, div_mul_cancel₀ 2 hN, Complex.ofReal_ofNat]
  · rintro r ⟨h, e, f, t, hr⟩
    obtain ⟨H, hH, hh⟩ := exists_isCartanSubalgebra_mem_of_isSl2Triple t
    obtain ⟨α, hα, hmin, rfl⟩ := key H
    obtain ⟨β, hβ, n, hn⟩ := exists_killingForm_eq_corootLength_add t hh
    have hN : (0 : ℝ) < corootLength H α := Nat.cast_pos.2 (corootLength_pos hα)
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hn, smul_eq_mul] at hr
    have h1 : 2 / (corootLength H α : ℝ) * (corootLength H β + n) = r :=
      Complex.ofReal_injective (by push_cast; exact hr)
    have h2 : (corootLength H α : ℝ) ≤ corootLength H β := Nat.cast_le.2 (hmin β hβ)
    have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [← h1, div_mul_eq_mul_div, le_div_iff₀ hN]
    linarith

end Lie

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {L : LieSubalgebra ℂ (Matrix n n ℂ)} [IsSimple ℂ L] {H : LieSubalgebra ℂ L}
  {B : LinearMap.BilinForm ℂ L}

/-- The trace form is the Dynkin index times the invariant form for which the long roots have square
length two. -/
theorem trace_mul_eq_dynkinIndex_mul_of_isLongRootNormalized
    (hL : L.toSubmodule = Submodule.span ℂ (lieAlgebra G)) (hB : H.IsLongRootNormalized B)
    (X Y : L) : (X * Y : Matrix n n ℂ).trace = dynkinIndex G * B X Y := by
  obtain ⟨m, hm, hmB⟩ := FurtherProofs.CompactFactors.exists_trace_mul_eq hB (φ := L.incl)
    Subtype.val_injective
  obtain ⟨⟨h, e, f, t, h2⟩, hle⟩ := isLeast_apply_self_of_isSl2Triple hB
  suffices h : IsLeast {r : ℝ | ∃ h ∈ Submodule.span ℂ (lieAlgebra G),
      ∃ e ∈ Submodule.span ℂ (lieAlgebra G), ∃ f ∈ Submodule.span ℂ (lieAlgebra G),
        IsSl2Triple h e f ∧ (h * h).trace = ((2 * r : ℝ) : ℂ)} m by
    rw [dynkinIndex, h.csInf_eq]
    exact hmB X Y
  rw [← hL]
  constructor
  · refine ⟨h, h.2, e, e.2, f, f.2, ⟨by simpa using t.h_ne_zero, ?_, ?_, ?_⟩, ?_⟩
    · rw [← t.lie_e_f, LieSubalgebra.coe_bracket]
    · rw [← LieSubalgebra.coe_bracket, t.lie_h_e_nsmul]
      rfl
    · rw [← LieSubalgebra.coe_bracket, t.lie_h_f_nsmul]
      rfl
    · refine (hmB h h).trans ?_
      rw [h2]
      push_cast
      ring
  · rintro r ⟨h, hh, e, he, f, hf, t, hr⟩
    have h1 := (hmB ⟨h, hh⟩ ⟨h, hh⟩).symm.trans hr
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have h3 : (2 : ℝ) ≤ 2 * r / m := hle ⟨⟨h, hh⟩, ⟨e, he⟩, ⟨f, hf⟩,
      ⟨fun h0 => t.h_ne_zero (congrArg Subtype.val h0), Subtype.ext t.lie_e_f,
        Subtype.ext t.lie_h_e_nsmul, Subtype.ext t.lie_h_f_nsmul⟩, by
      push_cast at h1 ⊢
      rw [← h1, mul_div_cancel_left₀ _ hm0]⟩
    rw [le_div_iff₀ (Nat.cast_pos.2 hm)] at h3
    linarith

/-- **The trace form is the Dynkin index times the basic form.**  Let the complexified Lie algebra
`L` of a group `G` of complex matrices be simple, and let `θ` be its highest root: every root is
`θ` minus a sum of simple roots.  Let `B` be the basic form of `L`, the invariant form in which the
coroot of `θ` has square length two.  Then `tr (X Y)` is `dynkinIndex G` times `B X Y`. -/
theorem trace_mul_eq_dynkinIndex_mul (hL : L.toSubmodule = Submodule.span ℂ (lieAlgebra G))
    [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}
    (hθ : ∀ i, ∃ c : H.root → ℕ, (rootSystem H).root θ =
      (rootSystem H).root i + ∑ j ∈ b.support, c j • (rootSystem H).root j)
    (hB : B.lieInvariant L) (h2 : B ((rootSystem H).coroot θ) ((rootSystem H).coroot θ) = 2)
    (X Y : L) : (X * Y : Matrix n n ℂ).trace = dynkinIndex G * B X Y :=
  trace_mul_eq_dynkinIndex_mul_of_isLongRootNormalized hL
    ((LieSubalgebra.isLongRootNormalized_iff_of_highest hθ hB).2 h2) X Y

end Gauge
