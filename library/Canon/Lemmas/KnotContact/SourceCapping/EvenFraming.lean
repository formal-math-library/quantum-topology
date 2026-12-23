/-
Even framings of operators with one end.
-/
import Canon.Lemmas.KnotContact.SourceCapping
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.RegularProblems
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FarSections
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FrameSections

/-!
# Even framings

A Cauchy-Riemann operator with one end that has an index is not onto in general.  It becomes
uniquely solvable with an even number of added unknowns, whose images have compact support in the
open half plane, and with values at points of any dense set as equations.  In particular the capping
operators of the source can be oriented.

## Main results

* `KnotContact.exists_even_isFramed`: even framings.
* `KnotContact.ClosingPath.exists_sourceCapping_of_hasIndex`: orientations of the operator of a
  closing path.
-/

open MeasureTheory Module Polynomial Set
open ScaledHalfPlane (area openTests scale)
open scoped ContDiff

noncomputable section

namespace KnotContact

open Gluing (endWeight)

/-- A subspace of finite codimension in an infinite-dimensional space is supplemented by an even
number of independent vectors. -/
theorem exists_even_linearIndependent {k V : Type*} [DivisionRing k] [AddCommGroup V]
    [Module k V] (hV : ¬ FiniteDimensional k V) {I : Submodule k V} (hI : I.CoFG) :
    ∃ (d : ℕ) (g : Fin d → V), Even d ∧ LinearIndependent k g ∧
      ∀ v, ∃ c : Fin d → k, v - ∑ j, c j • g j ∈ I := by
  obtain ⟨W, hW, hd, hWI⟩ : ∃ W : Submodule k V, FiniteDimensional k W ∧ Even (finrank k W) ∧
      I ⊔ W = ⊤ := by
    obtain ⟨W, hW⟩ := I.exists_isCompl
    have hf : FiniteDimensional k W := .of_fg (hI.fg_of_isCompl hW)
    rcases Nat.even_or_odd (finrank k W) with h | h
    · exact ⟨W, hf, h, hW.sup_eq_top⟩
    · obtain ⟨g, -, hg⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 fun h : W = ⊤ =>
        hV (.equiv (h ▸ Submodule.topEquiv : W ≃ₗ[k] V)))
      have h0 : g ≠ 0 := fun h0 => hg (h0 ▸ W.zero_mem)
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (k ∙ g)
      rw [(Submodule.disjoint_span_singleton_of_notMem hg).eq_bot, finrank_bot, add_zero,
        finrank_span_singleton h0] at h1
      exact ⟨W ⊔ k ∙ g, inferInstance, h1 ▸ h.add_one,
        eq_top_iff.2 (hW.sup_eq_top.ge.trans (sup_le_sup_left le_sup_left _))⟩
  let β := finBasis k W
  refine ⟨_, fun j => β j, hd, β.linearIndependent.map' W.subtype W.ker_subtype, fun v => ?_⟩
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (hWI ▸ Submodule.mem_top (x := v))
  refine ⟨β.repr ⟨w, hw⟩, ?_⟩
  have h1 := congrArg W.subtype (β.sum_repr ⟨w, hw⟩)
  simp only [map_sum, map_smul, Submodule.subtype_apply] at h1
  rwa [h1, add_sub_cancel_right]

/-- The smooth maps with compact support in the open half plane form an infinite-dimensional
space. -/
theorem not_finiteDimensional_openTests : ¬ FiniteDimensional ℝ (openTests Vec) := fun _ => by
  obtain ⟨χ, hχs, hχc, hχ, -, hχ1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (show (0 : ℝ) < Complex.I.im by simp))
  obtain ⟨v, hv⟩ := exists_ne (0 : Vec)
  have hg : (fun z => χ z • v) ∈ openTests Vec := ⟨hχ.smul contDiff_const, tsupport χ, hχs, hχc,
    fun z hz => (congrArg (· • v) (image_eq_zero_of_notMem_tsupport hz)).trans (zero_smul _ v)⟩
  let L : ℝ[X] →ₗ[ℝ] openTests Vec :=
    { toFun q := ⟨fun z => q.eval z.re • χ z • v, ScaledHalfPlane.smul_mem_openTests hg
        ((q.contDiff_aeval ∞).comp Complex.reCLM.contDiff).contDiffOn⟩
      map_add' q q' := Subtype.ext (funext fun z => by simp [add_smul])
      map_smul' a q := Subtype.ext (funext fun z => by simp [mul_smul]) }
  refine Polynomial.not_finite (R := ℝ) (Module.Finite.of_injective L
    ((injective_iff_map_eq_zero L).2 fun q hq => q.eq_zero_of_infinite_isRoot ?_))
  have h1 : ∀ᶠ x : ℝ in nhds 0, χ (x + Complex.I) ≠ 0 :=
    (hχ.continuous.comp (by fun_prop : Continuous fun x : ℝ => (x + Complex.I))).continuousAt
      |>.eventually_ne (by simp [hχ1])
  refine (infinite_of_mem_nhds 0 h1).mono fun x hx => ?_
  have h2 : q.eval (x + Complex.I).re • χ (x + Complex.I) • v = 0 :=
    congrFun (congrArg Subtype.val hq) _
  simpa [hv, show χ (x + Complex.I) ≠ 0 from hx] using h2

/-- A problem with an index takes a subspace of finite codimension of the smooth maps with compact
support in the open half plane. -/
theorem DiscProblem.HasIndex.coFG_imageSpace {P : DiscProblem} {m : ℤ} (h : P.HasIndex m) :
    (P.imageSpace.comap (openTests Vec).subtype).CoFG := by
  obtain ⟨X, hX⟩ := P.exists_isMarkedBy
  obtain ⟨δ, hδ, h0⟩ := h.exists_isSolvedBy hX
  have S := h0 _ ⟨half_pos hδ, half_lt_self hδ⟩
  obtain ⟨C, hw⟩ := S.isWeight
  have := S.isFredholm.finite_coker
  have hg (g : openTests Vec) := IsSolvedBy.memLp_openTests hX hw g.2
  let L : openTests Vec →ₗ[ℝ] Lp Vec 4 (area X (endWeight X (δ / 2) 0)) :=
    { toFun g := (hg g).toLp
      map_add' g g' := by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_forall fun z => smul_add _ _ _)
      map_smul' a g := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_forall fun z => smul_comm (scale X z) a (g.1 z)) }
  refine (Submodule.CoFG.ker ((P.weightedOperator X (endWeight X (δ / 2) 0)).range.mkQ ∘ₗ L)).of_le
    fun g hg0 => ?_
  obtain ⟨ξ, hξ⟩ := (Submodule.Quotient.mk_eq_zero _).1 hg0
  obtain ⟨v, hv, hvg, -⟩ := S.exists_solution g (openTests_le_discTargetSpace _ g.2) ξ
    (hξ ▸ (hg g).coeFn_toLp)
  exact show (g : ℂ → Vec) ∈ P.imageSpace from hvg ▸ operator_mem_imageSpace hv

/-- **Even framings.**  An operator with one end that has an index becomes uniquely solvable with an
even number of added unknowns, whose images have compact support in the open half plane, and with
values at points of a dense set `S` as equations. -/
theorem exists_even_isFramed {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec} {r : Vec}
    {m : ℤ} (h : (⟨0, Fin.elim0, F, B, r, 0, Fin.elim0⟩ : DiscProblem).HasIndex m) {S : Set ℂ}
    (hS : S ⊆ upperHalf) (hS' : upperHalf ⊆ closure S) :
    ∃ (u n : ℕ) (ψ : Fin u → ℂ → Vec) (f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)), Even u ∧
      (∀ j, ψ j ∈ openTests Vec) ∧ (∀ i, ∀ z ∈ (f i).support, z ∈ S) ∧
        EndProblem.IsFramed ⟨F, B, u, ψ, n, fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z)⟩ r := by
  obtain ⟨u, g, hu, hg, hgI⟩ :=
    exists_even_linearIndependent not_finiteDimensional_openTests h.coFG_imageSpace
  let P : DiscProblem := ⟨0, Fin.elim0, F, B, r, u, fun j => g j⟩
  have hsum (v : Fin u → ℝ) : ∑ j, v j • P.image j = (∑ j, v j • g j : openTests Vec) := by
    simp [P]
  have hP : P.HasIndex (m + u) := by
    obtain ⟨hr, -, Φ, T, n, hΦ, hT, hm⟩ := h
    refine ⟨hr, fun j => openTests_le_discTargetSpace _ (g j).2, Φ, T, n, ⟨hΦ.1, hΦ.2, hΦ.3, hΦ.4,
      hΦ.5, hΦ.6, hΦ.7, hΦ.8, hΦ.9, hΦ.10⟩, hT, ?_⟩
    rw [← hm, Nat.cast_zero, add_zero]
  have hreg : P.IsRegular := fun k hk => by
    obtain ⟨ξ, hξ, k', hk', rfl⟩ := h.exists_add_openTests hk
    obtain ⟨v, η, hη, w, hv⟩ := hgI ⟨k', hk'⟩
    have h1 : P.operator η = k' - ∑ j, v j • P.image j := by
      rw [hsum]
      exact (add_eq_left.2 (Finset.sum_of_isEmpty _)).symm.trans hv
    refine P.imageSpace.add_mem (DiscProblem.operator_mem_imageSpace hξ) ?_
    rw [← sub_add_cancel k' (∑ j, v j • P.image j), ← h1]
    exact ⟨η, hη, v, rfl⟩
  obtain ⟨n, f, hf, hfr⟩ := hP.exists_isFramedBy hreg (puncturedHalf_elim0.symm ▸ hS)
    fun ξ hξ v hv h0 => by
      have h1 : EqOn ξ 0 upperHalf := EqOn.of_subset_closure h0
        (puncturedHalf_elim0 ▸ hξ.2.1.continuousOn) continuousOn_const hS hS'
      have h2 : ξ = 0 := funext fun z => by
        by_cases hz : z ∈ upperHalf
        exacts [h1 hz, hξ.1 z (puncturedHalf_elim0 ▸ hz)]
      subst h2
      refine ⟨rfl, funext (Fintype.linearIndependent_iff.1 hg v (Subtype.ext ?_))⟩
      rwa [DiscProblem.operator, dbarOperator_zero, zero_add, hsum] at hv
  exact ⟨u, n, _, f, hu, fun j => (g j).2, hf, hfr⟩

/-- **The operator of a closing path can be oriented** if it has an index. -/
theorem ClosingPath.exists_sourceCapping_of_hasIndex {E : CappingEnds} (P : ClosingPath E) {m : ℤ}
    (h : (⟨0, Fin.elim0, P.frame, 0, E.radial, 0, Fin.elim0⟩ : DiscProblem).HasIndex m) :
    ∃ S : SourceCapping E, S.toClosingPath = P := by
  have h0 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨u, n, ψ, f, hu, hψ, hf, hfr⟩ := exists_even_isFramed h
    (S := {z | 0 < z.im} ∩ {Complex.I}ᶜ) (fun z hz => show 0 ≤ z.im from le_of_lt hz.1) <| by
      rw [show upperHalf = closure {z | 0 < z.im} from (Complex.closure_setOfPred_lt_im 0).symm]
      exact closure_minimal ((dense_compl_singleton _).open_subset_closure_inter h0)
        isClosed_closure
  refine ⟨⟨P, u, ψ, n, _, hu, hfr, exists_radius fun j => ?_, fun i ξ η h => ?_⟩, rfl⟩
  · obtain ⟨-, K, -, hK, h0⟩ := hψ j
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    exact ⟨R, fun z _ hz => h0 z fun hz' => (mem_ball_zero_iff.1 (hR hz')).not_ge hz⟩
  · exact Finsupp.sum_congr fun z hz => by rw [h z (hf i z hz).2]

end KnotContact

end
