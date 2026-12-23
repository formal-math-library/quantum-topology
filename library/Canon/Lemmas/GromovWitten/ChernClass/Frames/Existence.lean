import Canon.Lemmas.GromovWitten.ChernClass.Frames.Linear
import Mathlib.Topology.PartitionOfUnity

/-!
# Existence of unordered linear forms

A complex vector bundle over an orbifold with compact Hausdorff base has finitely many linear forms
on its fibres, without order and without a common zero. In a chart they are the coordinates of the
images of a vector under the group, times a function on the base that vanishes off the chart.

## Main definitions

* `GromovWitten.Unordered.sigma`: families without order, put together.

## Main results

* `GromovWitten.IsOrbibundleAtlas.exists_isFibrewiseLinear`.
-/

open Set Function Topology

noncomputable section

namespace GromovWitten

namespace Unordered

variable {ι : Type} {κ : ι → Type}

/-- The function underlying `sigma`. -/
def sigmaFun (x : ∀ i, Unordered (κ i)) : Unordered (Σ i, κ i) :=
  mk fun k => Quotient.out (x k.1) k.2

theorem sigmaFun_mk (a : ∀ i, κ i → ℂ) : sigmaFun (fun i => mk (a i)) = mk fun k => a k.1 k.2 := by
  choose σ hσ using fun i => mk_eq_mk_iff.1 (Quotient.out_eq (mk (a i)))
  exact mk_eq_mk_iff.2 ⟨Equiv.sigmaCongrRight σ, funext fun k => congrFun (hσ k.1) k.2⟩

variable (κ) in
/-- Families without order, put together to one. -/
def sigma [Finite ι] : C(∀ i, Unordered (κ i), Unordered (Σ i, κ i)) where
  toFun := sigmaFun
  continuous_toFun := by
    have h : Continuous fun (a : ∀ i, κ i → ℂ) (k : Σ i, κ i) => a k.1 k.2 := by fun_prop
    exact (IsOpenQuotientMap.piMap fun i =>
      isOpenQuotientMap_mk (κ := κ i)).isQuotientMap.continuous_iff.2
        ((mk.continuous.comp h).congr fun a => (sigmaFun_mk a).symm)

end Unordered

variable {V B : Type} [TopologicalSpace V] [TopologicalSpace B] [MulAction ℂ V] {r : ℕ}
  {p : C(V, B)}

/-- In a chart the coordinates of the images of a vector under the group are linear forms without
order. Times a function on the base that vanishes off the chart they are defined everywhere. -/
theorem exists_chartForms {U : Type} [TopologicalSpace U] {φ : C(U, B)}
    {ψ : C(U × (Fin r → ℂ), V)} (h : IsOrbibundleChart p φ ψ) {l : C(B, ℝ)}
    (hl : tsupport l ⊆ range φ) :
    ∃ (κ : Type) (_ : Finite κ) (A : (Fin r → ℂ) →ₗ[ℂ] (κ → ℂ)) (N : C(V, Unordered κ)),
      Injective A ∧ (∀ u y, N (ψ (u, y)) = .mk ((l (φ u) : ℂ) • A y)) ∧
        ∀ x, p x ∉ range φ → N x = .mk 0 := by
  classical
  obtain ⟨-, hψ, hr, hp, -, G, _, _, _, _, ρ, -, hV⟩ := h
  let A : (Fin r → ℂ) →ₗ[ℂ] (G × Fin r → ℂ) := LinearMap.pi fun k => LinearMap.proj k.2 ∘ₗ ρ k.1
  let N : V → Unordered (G × Fin r) := fun x =>
    if hx : x ∈ range ψ then .mk ((l (p x) : ℂ) • A hx.choose.2) else .mk 0
  have hN : ∀ q, N (ψ q) = .mk ((l (φ q.1) : ℂ) • A q.2) := fun q => by
    have hq : ∃ q', ψ q' = ψ q := ⟨q, rfl⟩
    obtain ⟨g, -, hg⟩ := (hV hq.choose.1 q.1 hq.choose.2 q.2).1 hq.choose_spec
    refine (dif_pos hq).trans (Unordered.mk_eq_mk_iff.2
      ⟨(Equiv.mulRight g).prodCongr (Equiv.refl _), funext fun k => ?_⟩)
    change (l (p (ψ q)) : ℂ) * ρ (k.1 * g) hq.choose.2 k.2 = l (φ q.1) * ρ k.1 q.2 k.2
    rw [hp q.1 q.2, map_mul, ← hg]
    rfl
  have hN0 : ∀ x, l (p x) = 0 → N x = .mk 0 := fun x hx => by
    unfold N
    split_ifs
    · rw [hx, Complex.ofReal_zero, zero_smul]
    · rfl
  have hA : Continuous A := A.continuous_of_finiteDimensional
  refine ⟨G × Fin r, inferInstance, A, ⟨N, continuous_iff_continuousAt.2 fun x => ?_⟩,
    fun y z h => funext fun j => ?_, fun u y => hN (u, y), fun x hx => dif_neg (by rwa [hr])⟩
  · by_cases hx : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hx
      refine Filter.Tendsto.mono_left (Filter.tendsto_map'_iff.2 ?_) (hψ.nhds_le q)
      have h : Continuous fun q : U × (Fin r → ℂ) => Unordered.mk ((l (φ q.1) : ℂ) • A q.2) := by
        fun_prop
      exact (h.congr fun q => (hN q).symm).continuousAt
    · rw [hr] at hx
      have h : ∀ᶠ x' in 𝓝 x, N x' = .mk 0 := Filter.eventually_of_mem
        (((isClosed_tsupport l).isOpen_compl.preimage p.continuous).mem_nhds
          (notMem_subset hl hx)) fun x' h => hN0 x' (image_eq_zero_of_notMem_tsupport h)
      exact continuousAt_const.congr (h.mono fun _ h => h.symm)
  · have h1 := congrFun h (1, j)
    change ρ 1 y j = ρ 1 z j at h1
    rwa [map_one] at h1

variable {ι : Type} {U : ι → Type} [∀ i, TopologicalSpace (U i)] {φ : ∀ i, C(U i, B)}
  {ψ : ∀ i, C(U i × (Fin r → ℂ), V)}

/-- **Linear forms without order exist** on a complex vector bundle over an orbifold with compact
Hausdorff base. -/
theorem IsOrbibundleAtlas.exists_isFibrewiseLinear [CompactSpace B] [T2Space B]
    (h : IsOrbibundleAtlas p φ ψ) :
    ∃ (κ : Type) (_ : Finite κ) (f : C(V, Unordered κ)), IsFibrewiseLinear ψ f := by
  have ho : ∀ i, IsOpen (range (φ i)) := fun i => (h.isOrbibundleChart i).1.isOpen_range
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun i => range (φ i)) ho fun b _ =>
    mem_iUnion.2 (h.exists_mem_range b)
  obtain ⟨l, hl⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : s => range (φ i)) (fun i => ho i) (by simpa [iUnion_subtype] using hs)
  choose κ hκ A N hA hN hN0 using fun i : s => exists_chartForms (h.isOrbibundleChart i) (hl i)
  refine ⟨Σ i, κ i, inferInstance, (Unordered.sigma κ).comp (.pi N), fun i u => ?_⟩
  -- the forms of each chart are linear in the coordinates of another one
  have key : ∀ j : s, ∃ L : (Fin r → ℂ) →ₗ[ℂ] (κ j → ℂ), (∀ y, N j (ψ i (u, y)) = .mk (L y)) ∧
      (l j (φ i u) ≠ 0 → Injective L) := fun j => by
    by_cases hj : φ i u ∈ range (φ j)
    · obtain ⟨v, hv⟩ := hj
      obtain ⟨T, hT⟩ := h.exists_linearEquiv i j u v hv.symm
      refine ⟨(l j (φ i u) : ℂ) • A j ∘ₗ T.toLinearMap, fun y => ?_, fun hl => ?_⟩
      · rw [hT, hN, hv]
        rfl
      · exact (smul_right_injective _ (Complex.ofReal_ne_zero.2 hl)).comp ((hA j).comp T.injective)
    · refine ⟨0, fun y => hN0 j _ ?_, fun h' => absurd (hl j (subset_tsupport _ h')) hj⟩
      rwa [(h.isOrbibundleChart i).2.2.2.1]
  choose L hL hLi using key
  refine ⟨LinearMap.pi fun k => LinearMap.proj k.2 ∘ₗ L k.1, fun y z hyz => ?_, fun y => ?_⟩
  · obtain ⟨j, hj⟩ := l.exists_pos (mem_univ (φ i u))
    exact hLi j hj.ne' (funext fun k => congrFun hyz ⟨j, k⟩)
  · exact (congrArg Unordered.sigmaFun (funext fun j => hL j y)).trans (Unordered.sigmaFun_mk _)

end GromovWitten
