/-
Framings without added unknowns.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation
import Mathlib.Algebra.Module.LinearMap.Index

/-!
# Framings without added unknowns

A map of good sections that is realised by a Fredholm operator has a framing without added unknowns
exactly when it is onto, and the number of equations is then the dimension of its kernel.

## Main results

* `SeidelSmith.StripIndex.exists_isFraming_iff`: such framings by the operator.
* `SeidelSmith.StripIndex.surjective_iff`: the operator is onto when the map is.
-/

open Set FloerAnalysis.Orientation SingularInstanton Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace SeidelSmith.StripIndex

/-- Some functionals of a separating set are coordinates. -/
theorem exists_coordinates {K : Type*} [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    {S : Set (Dual ℝ K)} (hS : ∀ k, (∀ f ∈ S, f k = 0) → k = 0) :
    ∃ f : Fin (finrank ℝ K) → Dual ℝ K, (∀ i, f i ∈ S) ∧ Function.Bijective fun k i => f i k := by
  have hspan : Submodule.span ℝ S = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℝ S)]
    suffices h : (Submodule.span ℝ S).dualCoannihilator = ⊥ by simp [h]
    exact (Submodule.eq_bot_iff _).2 fun k hk => hS k fun f hf =>
      (Submodule.mem_dualCoannihilator k).1 hk f (Submodule.subset_span hf)
  obtain ⟨s, hsS, hss, hli⟩ := exists_linearIndependent ℝ S
  rw [hspan] at hss
  let γ := Basis.mk hli (by simp [hss])
  have : Fintype s := FiniteDimensional.fintypeBasisIndex γ
  have hc : Fintype.card s = finrank ℝ K := by
    rw [← finrank_eq_card_basis γ, Subspace.dual_finrank_eq]
  let en : Fin (finrank ℝ K) ≃ s := (finCongr hc.symm).trans (Fintype.equivFin s).symm
  refine ⟨fun i => (en i).1, fun i => hsS (en i).2, ?_⟩
  set Φ : K →ₗ[ℝ] (Fin (finrank ℝ K) → ℝ) := LinearMap.pi fun i => (en i).1 with hΦ
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun k hk =>
      (forall_dual_apply_eq_zero_iff ℝ k).1 fun f => ?_
    have hf : f ∈ Submodule.span ℝ s := hss ▸ Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem f hf => simpa [hΦ] using congrFun hk (en.symm ⟨f, hf⟩)
    | zero => rfl
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj⟩

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (R : Realisation U0 T0 Q0 W E) {D : U → T} {L : W →L[ℝ] E}

/-- The operator is onto exactly when the map of good sections is. -/
theorem surjective_iff [CompleteSpace W] [CompleteSpace E] (hR : R.Realises D L)
    (hL : IsFredholm L) : Function.Surjective L ↔ ∀ f ∈ T0, ∃ u ∈ U0, D u = f := by
  refine ⟨fun h f hf => ?_, fun h => ?_⟩
  · obtain ⟨w, hw⟩ := h (R.tgt ⟨f, hf⟩)
    obtain ⟨u, rfl⟩ := hR.regular w _ hw
    rw [hR.comm] at hw
    exact ⟨u, u.2, congrArg Subtype.val (R.tgt_injective hw)⟩
  · have hcl : IsClosed (Set.range L) := by
      have := hL.isClosed_range
      simpa [LinearMap.coe_range] using this
    refine fun z => (hcl.closure_subset_iff.2 ?_) (R.denseRange_tgt z)
    rintro _ ⟨f, rfl⟩
    obtain ⟨u, hu, hf⟩ := h f f.2
    exact ⟨R.emb ⟨u, hu⟩, (hR.comm ⟨u, hu⟩).trans (congrArg R.tgt (Subtype.ext hf))⟩

/-- **Framings without added unknowns.** -/
theorem exists_isFraming_iff [CompleteSpace W] [CompleteSpace E] (hR : R.Realises D L)
    (hL : IsFredholm L) (n : ℕ) :
    (∃ b : Border U T, b.m = 0 ∧ b.n = n ∧ b.IsFraming D U0 T0 Q0) ↔
      Function.Surjective L ∧ finrank ℝ L.ker = n := by
  constructor
  · rintro ⟨b, hm, rfl, hb⟩
    obtain ⟨ℓ, hℓ⟩ := R.exists_borderForms hb.2.1
    have h := (R.isFraming_iff hR hL b hb.1 hb.2.1 ℓ hℓ).1 hb
    have : IsEmpty (Fin b.m) := hm ▸ Fin.isEmpty
    have hval : ∀ x : W × (Fin b.m → ℝ), bordered L (fun j => R.tgt ⟨b.ψ j, hb.1 j⟩) ℓ b.M x =
        (L x.1, fun i => ℓ i x.1) := fun x => by
      rw [bordered_apply, Subsingleton.elim x.2 0, Matrix.mulVec_zero, add_zero]
      simp
    refine ⟨fun z => ?_, ?_⟩
    · obtain ⟨x, hx⟩ := h.2 (z, 0)
      exact ⟨x.1, congrArg Prod.fst ((hval x).symm.trans hx)⟩
    · set Φ : L.ker →ₗ[ℝ] (Fin b.n → ℝ) :=
        LinearMap.pi fun i => (ℓ i).toLinearMap ∘ₗ L.ker.subtype with hΦ
      have hΦb : Function.Bijective Φ := by
        refine ⟨(injective_iff_map_eq_zero Φ).2 fun k hk => Subtype.ext ?_, fun y => ?_⟩
        · refine congrArg Prod.fst (h.1 (a₁ := ((k : W), 0)) (a₂ := 0) ?_)
          rw [hval, map_zero]
          exact Prod.ext k.2 hk
        · obtain ⟨x, hx⟩ := h.2 (0, y)
          rw [hval] at hx
          exact ⟨⟨x.1, congrArg Prod.fst hx⟩, congrArg Prod.snd hx⟩
      simpa using (LinearEquiv.ofBijective Φ hΦb).finrank_eq
  · rintro ⟨hs, rfl⟩
    have hfin : FiniteDimensional ℝ L.ker := hL.finite_ker
    obtain ⟨f, hf, hfb⟩ := exists_coordinates (K := L.ker)
      (S := {f | ∃ q ∈ Q0, ∃ ℓ : W →L[ℝ] ℝ, (∀ u : U0, q u = ℓ (R.emb u)) ∧
        f = ℓ.toLinearMap ∘ₗ L.ker.subtype}) fun k hk => by
      obtain ⟨u, hu⟩ := hR.regular (k : W) 0 (by rw [map_zero]; exact k.2)
      have : u = 0 := R.forms_separate u fun q hq => by
        obtain ⟨ℓ, hℓ⟩ := R.exists_form q hq
        rw [hℓ u, hu]
        exact hk _ ⟨q, hq, ℓ, hℓ, rfl⟩
      exact Subtype.ext (by rw [← hu, this, map_zero]; rfl)
    choose q hq ℓ hℓ hfℓ using hf
    refine ⟨⟨0, finrank ℝ L.ker, Fin.elim0, fun u i => q i u, 0⟩, rfl, rfl,
      (R.isFraming_iff hR hL ⟨0, finrank ℝ L.ker, Fin.elim0, fun u i => q i u, 0⟩
        (fun j => j.elim0) hq ℓ hℓ).2 ?_⟩
    have hval : ∀ x : W × (Fin 0 → ℝ), bordered L (fun j => j.elim0) ℓ 0 x =
        (L x.1, fun i => ℓ i x.1) := fun x => by
      rw [bordered_apply]
      simp
    have hfk : ∀ (k : L.ker) i, f i k = ℓ i k := fun k i => by rw [hfℓ i]; rfl
    refine ⟨fun x y hxy => ?_, fun z => ?_⟩
    · have h := (hval x).symm.trans (hxy.trans (hval y))
      have hk : x.1 - y.1 ∈ L.ker := by
        rw [LinearMap.mem_ker]
        exact (map_sub L _ _).trans (sub_eq_zero.2 (congrArg Prod.fst h))
      have h0 : (⟨x.1 - y.1, hk⟩ : L.ker) = 0 := hfb.1 (funext fun i =>
        (hfk _ i).trans (((map_sub (ℓ i) _ _).trans
          (sub_eq_zero.2 (congrFun (congrArg Prod.snd h) i))).trans (map_zero (f i)).symm))
      exact Prod.ext (sub_eq_zero.1 (congrArg Subtype.val h0)) (Subsingleton.elim _ _)
    · obtain ⟨w, hw⟩ := hs z.1
      obtain ⟨k, hk⟩ := hfb.2 fun i => z.2 i - ℓ i w
      refine ⟨(w + k, 0), (hval _).trans (Prod.ext ?_ (funext fun i => ?_))⟩
      · have hk0 : L k = 0 := k.2
        rw [map_add, hk0, add_zero, hw]
      · have h3 : ℓ i k = z.2 i - ℓ i w := (hfk k i).symm.trans (congrFun hk i)
        exact (map_add (ℓ i) w k).trans (by rw [h3, add_sub_cancel])

/-- An operator whose kernel has at most the dimension of its index is onto: it suffices that more
good sections that the map kills are never independent. -/
theorem surjective_of_independent (hR : R.Realises D L) (hL : IsFredholm L) {N : ℕ}
    (hN : L.toLinearMap.index = N)
    (h : ∀ ξ : Fin (N + 1) → U, (∀ i, ξ i ∈ U0 ∧ D (ξ i) = 0) → ¬ LinearIndependent ℝ ξ) :
    Function.Surjective L := by
  have hfin : FiniteDimensional ℝ L.ker := hL.finite_ker
  have hcofin : FiniteDimensional ℝ (E ⧸ L.range) := hL.finite_coker
  have hker : finrank ℝ L.ker ≤ N := by
    by_contra hlt
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := ℝ) (M := L.ker)
      (Nat.succ_le_of_lt (not_le.1 hlt))
    have hu : ∀ i, ∃ u : U0, R.emb u = v i := fun i =>
      hR.regular (v i : W) 0 (by rw [map_zero]; exact (v i).2)
    choose u hu using hu
    have hvW : LinearIndependent ℝ fun i => (v i : W) := hv.map' L.ker.subtype (by simp)
    have huU : LinearIndependent ℝ u := LinearIndependent.of_comp R.emb (by
      rwa [show R.emb ∘ u = fun i => (v i : W) from funext hu])
    refine h (fun i => u i) (fun i => ⟨(u i).2, ?_⟩) (huU.map' U0.subtype (by simp))
    have h0 : R.tgt ⟨D (u i), hR.mapsTo (u i)⟩ = R.tgt 0 := by
      rw [← hR.comm, hu, map_zero]
      exact (v i).2
    exact congrArg Subtype.val (R.tgt_injective h0)
  rw [LinearMap.index_eq_finrank_sub] at hN
  have h0 : finrank ℝ (E ⧸ L.range) = 0 := by omega
  have h1 : Subsingleton (E ⧸ L.range) := finrank_zero_iff.1 h0
  exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 h1)

end SeidelSmith.StripIndex
