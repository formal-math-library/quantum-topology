/-
Framings of a Cauchy-Riemann operator by even numbers of unknowns.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ListExchange
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ListSegments

/-!
# Framings with an even number of unknowns

Every Cauchy-Riemann operator with the end of a given one has a framing with an even number of added
unknowns, the images of which vanish far out, and an invariant has the same value at all of them.

## Main results

* `KnotContact.EndRealisation.exists_even_framing`: the framing.
* `KnotContact.IsInvariant.eq_of_even`: invariants depend only on the operator.
-/

open FloerAnalysis.Orientation Module Set SingularInstanton Topology
open ContinuousLinearMap (IsFredholm)
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {top : EndOperator} {r : Vec}
  {ρ : EndProblem → ℤˣ} {B : ℂ → Vec →L[ℝ] Vec}

/-- Independent lists that span the cokernel have framings. -/
theorem EndRealisation.exists_framing_of_isSpanning (R : EndRealisation top r W E)
    (hB : B ∈ top.potentials) {m : ℕ} {ψ : Fin m → ℂ → Vec}
    (h : IsSpanning (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B) R.source R.target ψ) :
    ∃ (n : ℕ) (q : Fin n → (ℂ → Vec) → ℝ), (top.problem B ψ q).IsFramed r := by
  have hD := (R.realises B hB).isLinearMap
  obtain ⟨b, hb⟩ := R.spaces.exists_framing (R.realises B hB) (R.isFredholm B hB)
  have := finiteDimensional_preimageSpan hD hb ψ
  obtain ⟨n, Q, hQ⟩ := h.exists_isFraming hD (Q0 := formSpace)
    (fun q => isLinearMap_of_mem_discForms) fun ξ hξ h => congrArg Subtype.val
      (R.spaces.forms_separate ⟨ξ, hξ⟩ h)
  exact ⟨n, fun i ξ => Q ξ i, R.isFramed_iff.2 hQ⟩

omit [CompleteSpace W] [CompleteSpace E] in
/-- Right-hand sides that vanish far out span the cokernel. -/
theorem EndRealisation.exists_isSpanning (R : EndRealisation top r W E) (hB : B ∈ top.potentials) :
    ∃ (m : ℕ) (ψ : Fin m → ℂ → Vec), (∀ j, ψ j ∈ vanishingFar) ∧
      IsSpanning (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B) R.source R.target ψ := by
  have hR := R.realises B hB
  set L := R.operator B
  have hL : IsFredholm L := R.isFredholm B hB
  have hfin : FiniteDimensional ℝ (E ⧸ L.range) := hL.finite_coker
  have : IsClosed (L.range : Set E) := hL.isClosed_range
  let T1 : Submodule ℝ R.target := vanishingFar.comap R.target.subtype
  let f : T1 →ₗ[ℝ] E ⧸ L.range := L.range.mkQ ∘ₗ R.spaces.tgt ∘ₗ T1.subtype
  have hdense : DenseRange fun g : T1 => R.spaces.tgt g := Metric.denseRange_iff.2 fun y η hη => by
    obtain ⟨g, hg, hgy⟩ := R.dense_tgt y η hη
    exact ⟨⟨g, hg⟩, by rwa [dist_comm, dist_eq_norm]⟩
  have hspan : LinearMap.range f = ⊤ := by
    have hd : DenseRange f := (Submodule.Quotient.mk_surjective L.range).denseRange.comp hdense
      continuous_quot_mk
    have hc := (LinearMap.range f).closed_of_finiteDimensional
    exact eq_top_iff.2 fun z _ => (hc.closure_subset_iff.2 le_rfl) (by
      simpa [LinearMap.coe_range] using hd z)
  let β := finBasis ℝ (E ⧸ L.range)
  choose g hg using fun j => LinearMap.range_eq_top.1 hspan (β j)
  have hsum (p : Fin (finrank ℝ (E ⧸ L.range)) → ℝ) :
      L.range.mkQ (R.spaces.tgt (∑ j, p j • (g j : R.target))) = β.equivFun.symm p := by
    simp only [map_sum, map_smul, Basis.equivFun_symm_apply, ← hg]
    rfl
  refine ⟨_, fun j => ((g j : R.target) : ℂ → Vec), fun j => (g j).2, fun j => (g j).1.2,
    fun h hh => ?_, fun p hp => ?_⟩
  · let p := β.equivFun (L.range.mkQ (R.spaces.tgt ⟨h, hh⟩))
    obtain ⟨w, hw⟩ : R.spaces.tgt (⟨h, hh⟩ - ∑ j, p j • (g j : R.target)) ∈ L.range := by
      rw [← Submodule.Quotient.mk_eq_zero, map_sub, Submodule.Quotient.mk_sub, sub_eq_zero]
      exact ((hsum p).trans (β.equivFun.symm_apply_apply _)).symm
    obtain ⟨u, rfl⟩ := hR.regular w _ hw
    have h1 := congrArg Subtype.val (R.spaces.tgt_injective ((hR.comm u).symm.trans hw))
    exact ⟨u, u.2, p, by simpa using! eq_sub_iff_add_eq.1 h1⟩
  · have h1 : ∑ j, p j • (g j : R.target) = 0 := Subtype.ext (by simpa using! hp)
    refine β.equivFun.symm.map_eq_zero_iff.1 ((hsum p).symm.trans ?_)
    rw [h1, map_zero, map_zero]

/-- **Even framings** exist. -/
theorem EndRealisation.exists_even_framing (R : EndRealisation top r W E)
    (hB : B ∈ top.potentials) : ∃ (m n : ℕ) (ψ : Fin m → ℂ → Vec) (q : Fin n → (ℂ → Vec) → ℝ),
      Even m ∧ (∀ j, ψ j ∈ vanishingFar) ∧ (top.problem B ψ q).IsFramed r := by
  have hD := (R.realises B hB).isLinearMap
  obtain ⟨m, ψ, hψ, hψs⟩ := R.exists_isSpanning hB
  obtain ⟨b, hb⟩ := R.spaces.exists_framing (R.realises B hB) (R.isFredholm B hB)
  have : FiniteDimensional ℝ (Submodule.span ℝ (range ψ)) :=
    FiniteDimensional.span_of_finite ℝ (finite_range _)
  obtain ⟨η, hη, -, hηS⟩ := exists_sections R hB hb (q := Fin.elim0) (fun i => i.elim0)
    (Submodule.span ℝ (range ψ)) m
  have h : IsSpanning (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B) R.source R.target
      (Fin.append ψ fun j => dbarOperator (Fin.elim0 : Fin 0 → ℝ) B (η j)) := by
    refine hψs.of_mem_sup hD (fun j => ?_) (fun j => Submodule.mem_sup_right
      (Submodule.subset_span ⟨Fin.castAdd m j, Fin.append_left _ _ j⟩)) fun p hp => ?_
    · induction j using Fin.addCases with
      | left j => exact (Fin.append_left ψ _ j).symm ▸ hψs.mem j
      | right j =>
        rw [Fin.append_right]
        exact (R.realises B hB).mapsTo ⟨η j, (hη j).1⟩
    · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right] at hp
      have h1 : (fun j => p (Fin.natAdd m j)) = 0 := hηS _ (by
        rw [eq_neg_of_add_eq_zero_right hp]
        exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
          (Submodule.subset_span (mem_range_self j))))
      have h2 (j : Fin m) : p (Fin.natAdd m j) = 0 := congrFun h1 j
      simp only [h2, zero_smul, Finset.sum_const_zero, add_zero] at hp
      funext j
      induction j using Fin.addCases with
      | left j => exact congrFun (hψs.eq_zero _ hp) j
      | right j => exact h2 j
  obtain ⟨n, q, hq⟩ := R.exists_framing_of_isSpanning hB h
  exact ⟨m + m, n, _, q, ⟨m, rfl⟩,
    append_mem_vanishingFar hψ fun j => dbarOperator_mem_vanishingFar B (hη j).2, hq⟩

/-- Invariants of framings by lists of the same even length. -/
private theorem eq_of_length (hρ : IsInvariant top r ρ) (R : EndRealisation top r W E)
    (htop : top.IsFramed r) (hB : B ∈ top.potentials) {k n n' : ℕ} {ψ χ : Fin (2 * k) → ℂ → Vec}
    {q : Fin n → (ℂ → Vec) → ℝ} {q' : Fin n' → (ℂ → Vec) → ℝ} (hψ : ∀ j, ψ j ∈ vanishingFar)
    (hχ : ∀ j, χ j ∈ vanishingFar) (hf : (top.problem B ψ q).IsFramed r)
    (hf' : (top.problem B χ q').IsFramed r) :
    ρ (top.problem B ψ q) = ρ (top.problem B χ q') := by
  have hD := (R.realises B hB).isLinearMap
  have hQ0 : ∀ q ∈ formSpace, IsLinearMap ℝ q := fun q => isLinearMap_of_mem_discForms
  set D := dbarOperator (Fin.elim0 : Fin 0 → ℝ) B with hDdef
  let S : Submodule ℝ (ℂ → Vec) := Submodule.span ℝ (range ψ) ⊔ Submodule.span ℝ (range χ)
  have h1 : FiniteDimensional ℝ (Submodule.span ℝ (range ψ)) :=
    FiniteDimensional.span_of_finite ℝ (finite_range _)
  have h2 : FiniteDimensional ℝ (Submodule.span ℝ (range χ)) :=
    FiniteDimensional.span_of_finite ℝ (finite_range _)
  obtain ⟨η, hη, hηS, n₁, q₁, hf₁, hρ₁⟩ := hρ.exists_pad R htop hB hψ hf S k
  have h3 : FiniteDimensional ℝ (Submodule.span ℝ (range fun j => D (η j))) :=
    FiniteDimensional.span_of_finite ℝ (finite_range _)
  obtain ⟨ζ, hζ, hζS, n₂, q₂, hf₂, hρ₂⟩ := hρ.exists_pad R htop hB hχ hf'
    (S ⊔ Submodule.span ℝ (range fun j => D (η j))) k
  rw [← hρ₁, ← hρ₂]
  have hψs := ((isFraming_iff_isSpanning hD hQ0 hf.2.1).1 (R.isFramed_iff.1 hf)).1
  have hχs := ((isFraming_iff_isSpanning hD hQ0 hf'.2.1).1 (R.isFramed_iff.1 hf')).1
  have hψS (j) : ψ j ∈ S := Submodule.mem_sup_left (Submodule.subset_span (mem_range_self j))
  have hχS (j) : χ j ∈ S := Submodule.mem_sup_right (Submodule.subset_span (mem_range_self j))
  have himg {ξ : ℂ → Vec} (hξ : ξ ∈ R.source) :
      D ξ ∈ R.target ∧ D ξ ∈ LinearMap.range (IsLinearMap.mk' _ hD) :=
    ⟨(R.realises B hB).mapsTo ⟨ξ, hξ⟩, ⟨ξ, hξ⟩, rfl⟩
  have hleft (t : ℝ) := hψs.exchange_left hD hχs (fun j => himg (hη j).1)
    (fun j => himg (hζ j).1) hψS hχS hηS hζS t
  have hright (t : ℝ) := hχs.exchange_right hD (fun j => himg (hη j).1)
    (fun j => himg (hζ j).1) hχS hηS hζS t
  have ha (j) := dbarOperator_mem_vanishingFar B (hη j).2
  have hb (j) := dbarOperator_mem_vanishingFar B (hζ j).2
  have hbχ := append_mem_vanishingFar hb fun j => vanishingFar.add_mem (ha j) (hχ j)
  obtain ⟨n₃, q₃, hf₃⟩ := R.exists_framing_of_isSpanning hB (hright 0)
  simp only [sub_zero, one_smul, zero_smul, add_zero] at hf₃
  exact (hρ.eq_of_segment R htop hB (append_mem_vanishingFar hψ ha) hbχ (fun t _ => hleft t) hf₁
    hf₃).trans (hρ.eq_of_segment R htop hB hbχ (append_mem_vanishingFar hχ hb)
      (fun t _ => hright t) hf₃ hf₂)

/-- **Invariants depend only on the operator**, for framings by even numbers of unknowns. -/
theorem IsInvariant.eq_of_even (hρ : IsInvariant top r ρ) (R : EndRealisation top r W E)
    (htop : top.IsFramed r) (hB : B ∈ top.potentials) {m m' n n' : ℕ} (hm : Even m) (hm' : Even m')
    {ψ : Fin m → ℂ → Vec} {χ : Fin m' → ℂ → Vec} {q : Fin n → (ℂ → Vec) → ℝ}
    {q' : Fin n' → (ℂ → Vec) → ℝ} (hψ : ∀ j, ψ j ∈ vanishingFar) (hχ : ∀ j, χ j ∈ vanishingFar)
    (hf : (top.problem B ψ q).IsFramed r) (hf' : (top.problem B χ q').IsFramed r) :
    ρ (top.problem B ψ q) = ρ (top.problem B χ q') := by
  obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 hm
  obtain ⟨k', rfl⟩ := even_iff_exists_two_mul.1 hm'
  obtain ⟨η, hη, -, n₁, q₁, hf₁, hρ₁⟩ := hρ.exists_pad R htop hB hψ hf ⊥ k'
  obtain ⟨ζ, hζ, -, n₂, q₂, hf₂, hρ₂⟩ := hρ.exists_pad R htop hB hχ hf' ⊥ k
  rw [← hρ₁, ← hρ₂]
  have key {M M' l n n' : ℕ} (hM : M = 2 * l) (hM' : M' = 2 * l) {ψ : Fin M → ℂ → Vec}
      {χ : Fin M' → ℂ → Vec} {q : Fin n → (ℂ → Vec) → ℝ} {q' : Fin n' → (ℂ → Vec) → ℝ}
      (hψ : ∀ j, ψ j ∈ vanishingFar) (hχ : ∀ j, χ j ∈ vanishingFar)
      (hf : (top.problem B ψ q).IsFramed r) (hf' : (top.problem B χ q').IsFramed r) :
      ρ (top.problem B ψ q) = ρ (top.problem B χ q') := by
    subst hM hM'
    exact eq_of_length hρ R htop hB hψ hχ hf hf'
  exact key (l := k + k') (by ring) (by ring)
    (append_mem_vanishingFar hψ fun j => dbarOperator_mem_vanishingFar B (hη j).2)
    (append_mem_vanishingFar hχ fun j => dbarOperator_mem_vanishingFar B (hζ j).2) hf₁ hf₂

end KnotContact

end
