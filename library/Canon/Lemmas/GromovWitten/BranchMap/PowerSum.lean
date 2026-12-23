/-
Power sums of the branch divisor by an auxiliary function.
-/
import Canon.Lemmas.GromovWitten.BranchMap.SpecialPoints
import Canon.Lemmas.GromovWitten.BranchMap.MarkPoles
import Canon.Lemmas.GromovWitten.BranchMap.PoleResidue
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Euler

/-!
# Power sums of the branch divisor

Let `f₀` be an auxiliary function on a stable curve, nowhere constant and unramified at the marks.
The power sums of the branch divisor of `f` are sums of values of `f`: over the critical points and
poles of `f₀`, with their orders, and over the branches, together with one contribution of each
mark.  The formula has the same form for all curves, whether `f` is constant on components or not.

## Main definitions

* `GromovWitten.powerSum`.

## Main results

* `GromovWitten.HasMarkPoles.powerSum_branchDivisor`.
* `GromovWitten.IsPolarFunction.powerSum_branchDivisor`: the contributions of the marks in a form
  that is continuous in all data.
-/

open Set Filter Topology
open StableMappingClass.Moduli TopologicalRecursion
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

/-- The sum of the `m`th powers of the members of a multiset. -/
def powerSum (m : ℕ) : Multiset ℂ →+ ℂ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (· ^ m))

/-- The definition, unfolded. -/
theorem powerSum_apply (m : ℕ) (S : Multiset ℂ) : powerSum m S = (S.map (· ^ m)).sum :=
  rfl

/-- The power sum of a repeated number. -/
@[simp]
theorem powerSum_replicate (m N : ℕ) (b : ℂ) : powerSum m (.replicate N b) = N * b ^ m := by
  simp [powerSum_apply]

namespace HasMarkPoles

variable {g n : ℕ} {C : StableNodalCurve g n} {μ : Fin n → ℕ} {u : Fin n → ℂ} {f : C.carrier → ℂ}
  (hf : HasMarkPoles C μ u f) {f₀ : C.carrier → ℂ} {P₀ : Finset C.carrier}
  (hhol₀ : ∀ x ∉ P₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f₀ x)
  (hneg₀ : ∀ p ∈ P₀, RiemannSurface.order f₀ p < 0)
  (hne₀ : ∀ x, RiemannSurface.order (fun y => f₀ y - f₀ x) x ≠ ⊤)
  (hmark : ∀ i, StableMappingClass.Moduli.ramification f₀ (C.mark i) = 0)
include hf hhol₀ hneg₀ hne₀ hmark

open scoped Classical in
/-- The power sums of the part of the branch divisor that comes from a component. -/
theorem powerSum_componentBranch (x₀ : C.carrier) (m : ℕ) :
    powerSum m (componentBranch C u f x₀) =
      ∑ᶠ x ∈ connectedComponent x₀,
        ((StableMappingClass.Moduli.ramification f₀ x : ℂ) * f x ^ m +
          if x ∈ finiteSpecial C u then f x ^ m else 0) -
        ∑ p ∈ poles C u with p ∈ connectedComponent x₀, poleResidue m f f₀ p := by
  have := C.compactSpace
  set K := connectedComponent x₀
  set S := finiteSpecial C u
  have hfin₀ := finite_order_sub_ne_one hhol₀ hneg₀ (hne₀ x₀)
  have hSfin : (S ∩ K).Finite := finite_finiteSpecial.inter_of_left _
  have hA : (K ∩ Function.support fun x =>
      (StableMappingClass.Moduli.ramification f₀ x : ℂ) * f x ^ m).Finite := by
    refine hfin₀.subset fun x hx => ⟨hx.1, fun h1 => hx.2 ?_⟩
    simp [StableMappingClass.Moduli.ramification, h1]
  have hB : (K ∩ Function.support fun x => if x ∈ S then f x ^ m else 0).Finite := by
    refine hSfin.subset fun x hx => ⟨?_, hx.1⟩
    by_contra hxS
    exact hx.2 (if_neg hxS)
  have hBsum : ∑ᶠ x ∈ K, (if x ∈ S then f x ^ m else 0) = ∑ x ∈ hSfin.toFinset, f x ^ m := by
    rw [finsum_mem_eq_sum_of_inter_support_eq (t := hSfin.toFinset) _ ?_]
    · exact Finset.sum_congr rfl fun x hx => if_pos (hSfin.mem_toFinset.1 hx).1
    · ext x
      simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe, hSfin.mem_toFinset]
      refine ⟨fun hx => ⟨⟨?_, hx.1⟩, hx.2⟩, fun hx => ⟨hx.1.2, hx.2⟩⟩
      by_contra hxS
      exact hx.2 (if_neg hxS)
  rw [finsum_mem_add_distrib' hA hB, hBsum]
  by_cases h : RiemannSurface.order (fun y => f y - f x₀) x₀ = ⊤
  · have hc : ∀ y ∈ K, y ∉ poles C u ∧ f y = f x₀ := fun y hy =>
      have := apply_eq_of_order_eq_top hf.mdifferentiableAt_of_notMem hf.order_neg h hy
      ⟨this.1, this.2.1⟩
    have hst := three_le_genus_add_ncard C x₀
    have hK : S ∩ K = (range C.mark ∪ C.branchSet) ∩ K := by
      rw [← finiteSpecial_union_poles (u := u), union_inter_distrib_right]
      exact (union_eq_left.2 fun y hy => absurd hy.1 (hc y hy.2).1).symm
    have hram := finsum_mem_ramification hhol₀ hneg₀ hne₀ x₀
    have hsupp : ∀ {R : Type} [AddCommMonoid R] (F : C.carrier → R),
        (∀ x, StableMappingClass.Moduli.ramification f₀ x = 0 → F x = 0) →
          ∑ᶠ x ∈ K, F x = ∑ x ∈ hfin₀.toFinset, F x := fun F hF => by
      refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
      ext x
      simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe, hfin₀.mem_toFinset]
      refine ⟨fun hx => ⟨⟨hx.1, fun h1 => hx.2 (hF x ?_)⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
      simp [StableMappingClass.Moduli.ramification, h1]
    rw [hsupp _ fun x hx => hx] at hram
    rw [hsupp _ fun x hx => by rw [hx]; simp, Finset.sum_congr rfl fun x hx => by
        rw [(hc x (hfin₀.mem_toFinset.1 hx).1).2], ← Finset.sum_mul, ← Int.cast_sum, hram,
      Finset.sum_congr rfl fun x hx => by rw [(hc x (hSfin.mem_toFinset.1 hx).2).2],
      Finset.sum_const, ← ncard_eq_toFinset_card _ hSfin, hK, componentBranch, if_pos h,
      powerSum_replicate, Finset.sum_eq_zero]
    · rw [Nat.cast_sub (by omega)]
      push_cast
      simp only [nsmul_eq_mul]
      ring
    · intro p hp
      exact absurd (Finset.mem_filter.1 hp).1 (hc p (Finset.mem_filter.1 hp).2).1
  · have hfin := hf.finite_branchWeight h
    obtain ⟨T, hT⟩ : ∃ T : Finset C.carrier, ∀ y, y ∈ T ↔ y ∈ K ∧ branchWeight C u f y ≠ 0 :=
      ⟨hfin.toFinset, fun y => hfin.mem_toFinset⟩
    have hres := finsum_ramification_mul_pow hf.mdifferentiableAt_of_notMem hf.order_neg hhol₀
      hneg₀ h (hne₀ x₀) (fun p hp => by
        obtain ⟨i, -, rfl⟩ := mem_poles.1 hp
        exact hmark i) m
    have h1 : ∑ᶠ x ∈ K, (ramification f x : ℂ) * f x ^ m =
        ∑ x ∈ T, (ramification f x : ℂ) * f x ^ m := by
      refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
      ext x
      simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe, hT, branchWeight]
      exact ⟨fun hx => ⟨⟨hx.1, fun h0 => hx.2 (by simp [(add_eq_zero.1 h0).1])⟩, hx.2⟩,
        fun hx => ⟨hx.1.1, hx.2⟩⟩
    have h2 : ∑ x ∈ T, ((if x ∈ S then 1 else 0 : ℕ) : ℂ) * f x ^ m =
        ∑ x ∈ hSfin.toFinset, f x ^ m := by
      rw [← hBsum, finsum_mem_eq_sum_of_inter_support_eq (t := T) _ ?_]
      · exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      · ext x
        simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe, hT, branchWeight]
        refine ⟨fun hx => ⟨⟨hx.1, fun h0 => hx.2 ?_⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
        have hxS : x ∉ S := fun hxS => by simp [S, hxS] at h0
        exact if_neg hxS
    rw [componentBranch, if_neg h, finsum_mem_eq_sum_of_inter_support_eq (t := T) _ ?_,
      map_sum, Finset.sum_congr rfl fun y _ => by
        rw [powerSum_replicate, branchWeight, Nat.cast_add, add_mul], Finset.sum_add_distrib, h2,
      ← h1, hres]
    · simp only [poleResidue]
      ring
    · ext y
      simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe, hT]
      exact ⟨fun hy => ⟨⟨hy.1, fun h0 => hy.2 (by simp [h0])⟩, hy.2⟩, fun hy => ⟨hy.1.1, hy.2⟩⟩

omit hf hhol₀ hneg₀ hne₀ hmark in
/-- A sum over the components of sums over the points of a component. -/
theorem sum_component_finsum [Fintype (ConnectedComponents C.carrier)] {F : C.carrier → ℂ}
    (hF : F.support.Finite) : ∑ K : ConnectedComponents C.carrier,
      ∑ᶠ x ∈ connectedComponent (componentPoint K), F x = ∑ᶠ x, F x := by
  classical
  rw [finsum_eq_sum F hF]
  refine Eq.trans (Finset.sum_congr rfl fun K _ => ?_)
    (Finset.sum_fiberwise hF.toFinset (fun x => ConnectedComponents.mk x) F)
  rw [finsum_mem_eq_sum_filter _ _ hF]
  refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun _ _ => rfl
  rw [← ConnectedComponents.coe_eq_coe', mk_componentPoint]

/-- **The power sums of the branch divisor**: values of `f` at the critical points and poles of an
auxiliary function and at the nodes, and contributions of the marks. -/
theorem powerSum_branchDivisor (Q : Fin n → Polynomial ℂ) (m : ℕ) :
    powerSum m (branchDivisor C Q u f) =
      ∑ᶠ x, (StableMappingClass.Moduli.ramification f₀ x : ℂ) * f x ^ m +
        ∑ k, 2 * f (C.node k).1 ^ m + ∑ i, if u i = 0 then 2 * f (C.mark i) ^ m +
          ((Q i).derivative.roots.map fun w => (f (C.mark i) + (Q i).eval w) ^ m).sum
        else -poleResidue m f f₀ (C.mark i) := by
  classical
  have := C.compactSpace
  have : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  let := Fintype.ofFinite (ConnectedComponents C.carrier)
  have hA : (Function.support fun x =>
      (StableMappingClass.Moduli.ramification f₀ x : ℂ) * f x ^ m).Finite := by
    refine (finite_setOf_order_sub_ne_one hhol₀ hneg₀ hne₀).subset fun x hx h1 => hx ?_
    simp [StableMappingClass.Moduli.ramification, h1]
  have hB : (Function.support fun x => if x ∈ finiteSpecial C u then f x ^ m else 0).Finite := by
    refine (finite_finiteSpecial (C := C) (u := u)).subset fun x hx => ?_
    by_contra hxS
    exact hx (if_neg hxS)
  rw [branchDivisor_eq, map_add, map_sum, map_sum,
    Finset.sum_congr rfl fun K _ => hf.powerSum_componentBranch hhol₀ hneg₀ hne₀ hmark _ m,
    Finset.sum_sub_distrib]
  have hS : ∑ᶠ x, (if x ∈ finiteSpecial C u then f x ^ m else 0) =
      ∑ k, 2 * f (C.node k).1 ^ m + ∑ i with u i = 0, f (C.mark i) ^ m := by
    have hd : Disjoint C.branchSet (C.mark '' {i | u i = 0}) := disjoint_left.2 <| by
      rintro _ hx ⟨i, -, rfl⟩
      exact mark_notMem_branchSet C i hx
    rw [finsum_congr fun x => (finsum_eq_if (p := x ∈ finiteSpecial C u)).symm, finiteSpecial,
      finsum_mem_union hd (finite_branchSet C) ((toFinite _).image _), ← range_branch_eq,
      finsum_mem_range C.injective_branch, finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
      finsum_mem_image C.injective_mark.injOn, finsum_mem_eq_finite_toFinset_sum _ (toFinite _)]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [← hf.node_eq k, two_mul]
    · exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have hP : ∑ K : ConnectedComponents C.carrier,
      ∑ p ∈ poles C u with p ∈ connectedComponent (componentPoint K), poleResidue m f f₀ p =
        ∑ i with u i ≠ 0, poleResidue m f f₀ (C.mark i) := by
    rw [← Finset.sum_image (f := poleResidue m f f₀) C.injective_mark.injOn]
    refine Eq.trans (Finset.sum_congr rfl fun K _ => Finset.sum_congr ?_ fun _ _ => rfl)
      (Finset.sum_fiberwise (poles C u) (fun x => ConnectedComponents.mk x) (poleResidue m f f₀))
    refine Finset.filter_congr fun x _ => ?_
    rw [← ConnectedComponents.coe_eq_coe', mk_componentPoint]
  have hQ : ∑ i with u i = 0, powerSum m (f (C.mark i) ::ₘ
      (Q i).derivative.roots.map fun w => f (C.mark i) + (Q i).eval w) =
      ∑ i with u i = 0, (f (C.mark i) ^ m +
        ((Q i).derivative.roots.map fun w => (f (C.mark i) + (Q i).eval w) ^ m).sum) := by
    simp [powerSum_apply]
  rw [sum_component_finsum ((hA.union hB).subset (Function.support_add _ _)),
    finsum_add_distrib hA hB, hS, hP, hQ, Finset.sum_add_distrib, Finset.sum_ite,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  simp only [← Finset.mul_sum]
  ring

end HasMarkPoles

variable {g n : ℕ} {C : StableNodalCurve g n}

/-- **The power sums of the branch divisor of a function with given polar parts**, by an auxiliary
function `f₀` and discs at the marks in which `f₀` is affine. -/
theorem IsPolarFunction.powerSum_branchDivisor {Q : Fin n → Polynomial ℂ} {u : Fin n → ℂ}
    {z : Fin n → C.carrier → ℂ} {f : C.carrier → ℂ}
    (h : IsPolarFunction C (fun i => polarPart (Q i) (u i) (z i)) f)
    (hQ : ∀ i, (Q i).Monic ∧ 0 < (Q i).natDegree ∧ (Q i).eval 0 = 0) {d : Fin n → ℂ → C.carrier}
    (hd : ∀ i, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (d i) 0 ∧ d i 0 = C.mark i)
    {k : Fin n → ℂ → ℂ} (hk : ∀ i, AnalyticAt ℂ (k i) 0 ∧ k i 0 ≠ 0)
    (hz : ∀ i, ∀ᶠ ζ in 𝓝 0, z i (d i ζ) = ζ * k i ζ) {f₀ : C.carrier → ℂ} {P₀ : Finset C.carrier}
    (hhol₀ : ∀ x ∉ P₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f₀ x)
    (hneg₀ : ∀ p ∈ P₀, RiemannSurface.order f₀ p < 0)
    (hne₀ : ∀ x, RiemannSurface.order (fun y => f₀ y - f₀ x) x ≠ ⊤) (hmark : ∀ i, C.mark i ∉ P₀)
    (hf₀ : ∀ i, ∃ c r : ℂ, r ≠ 0 ∧ ∀ᶠ ζ in 𝓝 0, f₀ (d i ζ) = c + r * ζ) (m : ℕ) :
    powerSum m (branchDivisor C Q u f) =
      ∑ᶠ x, (StableMappingClass.Moduli.ramification f₀ x : ℂ) * f x ^ m +
        ∑ k, 2 * f (C.node k).1 ^ m + ∑ i, markPowerSum m fun s =>
          (Q i).eval (1 / (s * k i (u i * s))) +
            (f (d i (u i * s)) - polarPart (Q i) (u i) (z i) (d i (u i * s))) := by
  have hz1 : ∀ i, RiemannSurface.order (z i) (C.mark i) = 1 := fun i => by
    rw [← (hd i).2, ← order_comp_isLocalDiffeomorphAt (hd i).1, order_eq_of_plane]
    have ha : AnalyticAt ℂ (fun ζ => ζ * k i ζ) 0 := analyticAt_id.mul (hk i).1
    have hzi : z i ∘ d i =ᶠ[𝓝[≠] 0] fun ζ => ζ * k i ζ := (hz i).filter_mono nhdsWithin_le_nhds
    rw [meromorphicOrderAt_congr hzi]
    refine (meromorphicOrderAt_eq_int_iff ha.meromorphicAt (n := 1)).2
      ⟨k i, (hk i).1, (hk i).2, ?_⟩
    exact Eventually.of_forall fun ζ => by simp
  have hf := h.hasMarkPoles (fun i => ⟨(hQ i).1, (hQ i).2.1⟩) hz1
  have hram : ∀ i, StableMappingClass.Moduli.ramification f₀ (C.mark i) = 0 := fun i => by
    obtain ⟨c, r, hr, ha⟩ := hf₀ i
    rw [← (hd i).2, ← ramification_comp (hd i).1,
      (ramification_eq_of_factor (m := 1) (g := fun _ => r) analyticAt_const hr ?_).2]
    · simp
    · filter_upwards [ha] with ζ hζ
      have h0 := ha.self_of_nhds
      simp only [Function.comp_apply]
      rw [hζ, h0]
      ring
  rw [hf.powerSum_branchDivisor hhol₀ hneg₀ hne₀ hram]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hu : u i = 0
  · have hQ' : (Q i).derivative ≠ 0 := fun h0 =>
      (hQ i).2.1.ne' (Polynomial.derivative_eq_zero.1 h0)
    have hc := markPowerSum_polynomial hQ' (f (C.mark i)) m
    simp only [add_comm _ (f (C.mark i)), (hQ i).2.2, add_zero] at hc
    have hmer : MeromorphicAt (fun s => f (C.mark i) + (Q i).eval (1 / s)) 0 := by
      simp only [Polynomial.eval_eq_sum_range]
      fun_prop
    rw [if_pos hu, ← hc, ← markPowerSum_comp_mul hmer (hk i).2]
    simp only [hu, zero_mul, mul_comm (k i 0), (hd i).2, polarPart, zero_div, (hQ i).2.2, sub_zero,
      add_comm _ (f (C.mark i))]
  · obtain ⟨c, r, hr, ha⟩ := hf₀ i
    rw [if_neg hu, ← (hd i).2, neg_poleResidue_eq_markPowerSum (hd i).1
      (by rw [(hd i).2]; exact hf.order_neg _ (HasMarkPoles.mem_poles.2 ⟨i, hu, rfl⟩))
      (eventually_of_mem (P₀.finite_toSet.isClosed.isOpen_compl.mem_nhds
        (by rw [(hd i).2]; exact hmark i)) fun x hx => hhol₀ x hx) hr ha hu]
    refine markPowerSum_congr ?_ m
    have hlim : Tendsto (fun s : ℂ => u i * s) (𝓝 0) (𝓝 0) :=
      (continuous_const.mul continuous_id).tendsto' _ _ (mul_zero _)
    filter_upwards [nhdsWithin_le_nhds (hlim.eventually (hz i)), self_mem_nhdsWithin]
      with s hs (hs0 : s ≠ 0)
    have hs' : u i / (u i * s * k i (u i * s)) = 1 / (s * k i (u i * s)) := by
      rw [mul_assoc, div_mul_eq_div_div, div_self hu]
    rw [polarPart, hs, hs', add_sub_cancel]

end GromovWitten
