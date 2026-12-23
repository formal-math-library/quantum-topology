/-
Framings of continuous families of linear maps by operators between Banach spaces.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TransportHomotopy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OrientationExists

/-!
# Borders for families of linear maps

Let the operators `L t` depend continuously on `t` and realise the linear maps `D t`.  A border
which frames one of the maps frames all near ones, with solutions that depend continuously on `t`.

## Main definition

* `FurtherProofs.InstantonKnot.WeakSpaces.RealisesFamily Q₀ I D L`: families.

## Main results

* `FurtherProofs.InstantonKnot.WeakSpaces.Realises.index_eq`: the index.
* `FurtherProofs.InstantonKnot.WeakSpaces.RealisesFamily.exists_isContinuousFraming`
-/

open Set Filter Topology Module
open SingularInstanton (Border)
open SingularInstanton.Border (IsUniquelySolvable extend)

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP
open ContinuousLinearMap (IsFredholm)
open FarTopology.InstantonClosed (IsContinuousFraming)

variable {X E F Λ : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Λ]

namespace WeakSpaces

variable {U : Submodule ℝ X} (P : WeakSpaces U E F)

theorem HasVectors.corner_eq {P : WeakSpaces U E F} {L : E →L[ℝ] F} {m n : ℕ} {ψ : Fin m → X}
    {S : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)} (hS : P.HasVectors L ψ S) : corner S = L := by
  ext x
  exact (hS.fst_eq x 0).trans (by simp)

/-- **The index** of an operator which realises a map with a border is the number of the functions
of the border minus the number of its vectors. -/
theorem Realises.index_eq [CompleteSpace E] [CompleteSpace F] {P : WeakSpaces U E F} {D : X → X}
    {L : E →L[ℝ] F} (h : P.Realises D L) (hL : IsFredholm L) {m n : ℕ} {ψ : Fin m → X}
    {Q : X → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} (hb : IsUniquelySolvable D U U ψ Q M) :
    L.toLinearMap.index = (n : ℤ) - m := by
  let V : Submodule ℝ U := Submodule.span ℝ (range fun j => (⟨ψ j, hb.mem j⟩ : U))
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (finite_range _)
  obtain ⟨S, hS, -⟩ := h.exists_reads hL hb V fun j => Submodule.subset_span ⟨j, rfl⟩
  rw [← hS.toHasVectors.corner_eq, index_corner hS.isInvertible, finrank_fin_fun, finrank_fin_fun]

/-- The operators `L t`, `t` in `I`, realise a continuous family of maps `D t`: they depend
continuously on `t`, and the test forms are continuous along solutions. -/
structure RealisesFamily (Q₀ : Set (X → ℝ)) (I : Set Λ) (D : Λ → X → X) (L : Λ → E →L[ℝ] F) :
    Prop where
  realises : ∀ t ∈ I, P.Realises (D t) (L t)
  isFredholm : ∀ t ∈ I, IsFredholm (L t)
  continuousOn : ContinuousOn L I
  isLinearMap_form : ∀ q ∈ Q₀, IsLinearMap ℝ fun u : U => q u
  continuousOn_form {q : X → ℝ} (hq : q ∈ Q₀) {J : Set Λ} (hJ : J ⊆ I) {n : ℕ} {f : Fin n → U}
    {c : Λ → Fin n → ℝ} {u : Λ → U} {x : Λ → E} (hc : ContinuousOn c J) (hx : ContinuousOn x J)
    (hu : ∀ t ∈ J, P.incl (x t) = P.value (u t))
    (hD : ∀ t ∈ J, D t (u t) = ∑ j, c t j • (f j : X)) : ContinuousOn (fun t => q (u t)) J

variable {P} {Q₀ : Set (X → ℝ)} {I J : Set Λ} {D : Λ → X → X} {L : Λ → E →L[ℝ] F} {m n : ℕ}
  {ψ : Fin m → X}

/-- Solutions with continuous last components are continuous. -/
private theorem exists_solution [CompleteSpace E] (h : P.RealisesFamily Q₀ I D L) (hJ : J ⊆ I)
    {S : Λ → E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)} (hS : ∀ t ∈ J, P.HasVectors (L t) ψ (S t))
    (hψ : ∀ j, ψ j ∈ U) (hc : ContinuousOn S J) (hi : ∀ t ∈ J, (S t).IsInvertible) (f : U)
    {y : Λ → Fin n → ℝ} (hy : ContinuousOn y J) :
    ∃ (u : Λ → U) (x : Λ → E × (Fin m → ℝ)),
      (∀ t ∈ J, P.incl (x t).1 = P.value (u t) ∧ S t (x t) = (P.value f, y t) ∧
        D t (u t) + ∑ j, (x t).2 j • ψ j = f) ∧
      ContinuousOn x J ∧ ∀ q ∈ Q₀, ContinuousOn (fun t => q (u t)) J := by
  have h1 : ContinuousOn (fun t => (S t).inverse (P.value f, y t)) J := fun t ht => by
    obtain ⟨e, he⟩ := hi t ht
    have h2 : ContinuousAt ContinuousLinearMap.inverse (S t) := by
      rw [← he]
      exact (contDiffAt_map_inverse (n := 0) e).continuousAt
    exact (h2.comp_continuousWithinAt (hc t ht)).clm_apply
      (continuousWithinAt_const.prodMk (hy t ht))
  have h2 : ∀ t ∈ J, ∃ u : U, P.incl ((S t).inverse (P.value f, y t)).1 = P.value u ∧
      D t u + ∑ j, ((S t).inverse (P.value f, y t)).2 j • ψ j = f := fun t ht =>
    (hS t ht).exists_good (h.realises t (hJ ht)) (congrArg Prod.fst
      ((hi t ht).self_apply_inverse (P.value f, y t)))
  choose! u hu using h2
  refine ⟨u, fun t => (S t).inverse (P.value f, y t),
    fun t ht => ⟨(hu t ht).1, (hi t ht).self_apply_inverse _, (hu t ht).2⟩, h1, fun q hq => ?_⟩
  refine h.continuousOn_form hq hJ (f := Fin.cons f fun j => ⟨ψ j, hψ j⟩)
    (c := fun t => Fin.cons 1 (-((S t).inverse (P.value f, y t)).2)) ?_
    (continuous_fst.comp_continuousOn h1) (fun t ht => (hu t ht).1) fun t ht => ?_
  · refine continuousOn_pi.2 fun j => Fin.cases ?_ (fun j => ?_) j
    · exact continuousOn_const
    · exact ((continuous_apply j).comp (continuous_neg.comp continuous_snd)).comp_continuousOn h1
  · rw [eq_sub_of_add_eq (hu t ht).2]
    simp [Fin.sum_univ_succ, sub_eq_add_neg]

section Local

omit [NormedSpace ℝ E] in
private theorem continuousOn_last {g : Border X X} (hQ₀ : ∀ i, (fun u => g.Q u i) ∈ Q₀) {u : Λ → U}
    {x : Λ → E × (Fin g.m → ℝ)} (hx : ContinuousOn x J)
    (hu : ∀ q ∈ Q₀, ContinuousOn (fun t => q (u t)) J) :
    ContinuousOn (fun t => g.Q (u t) + g.M.mulVec (x t).2) J :=
  (continuousOn_pi.2 fun i => hu _ (hQ₀ i)).add
    ((Continuous.matrix_mulVec continuous_const continuous_snd).comp_continuousOn hx)

variable {g : Border X X} {S : Λ → E × (Fin g.m → ℝ) →L[ℝ] F × (Fin g.n → ℝ)}
  {A : Λ → (Fin g.n → ℝ) →L[ℝ] Fin g.n → ℝ} [CompleteSpace E] (h : P.RealisesFamily Q₀ I D L)
  (hJ : J ⊆ I) (hQ₀ : ∀ i, (fun u => g.Q u i) ∈ Q₀) (hS : ∀ t ∈ J, P.HasVectors (L t) g.ψ (S t))
  (hψ : ∀ j, g.ψ j ∈ U) (hc : ContinuousOn S J) (hi : ∀ t ∈ J, (S t).IsInvertible)
  (hA : ∀ t ∈ J, ∀ (z : E × (Fin g.m → ℝ)) (u : U) (y : Fin g.n → ℝ), P.incl z.1 = P.value u →
    S t z = (0, y) → g.Q u + g.M.mulVec z.2 = A t y)

include h hJ hQ₀ hS hψ hc hi hA

/-- The functions of a border on solutions depend continuously on the parameter. -/
private theorem continuousOn_lastMap : ContinuousOn A J := continuousOn_clm_apply.2 fun y => by
  obtain ⟨u, x, hu, hx, hq⟩ := exists_solution h hJ hS hψ hc hi 0 (y := fun _ => y)
    continuousOn_const
  exact (continuousOn_last hQ₀ hx hq).congr fun t ht =>
    (hA t ht (x t) (u t) y (hu t ht).1 (by rw [(hu t ht).2.1, map_zero])).symm

private theorem isContinuousFraming (hQ : IsLinearMap ℝ fun u : U => g.Q u)
    (hA' : ∀ t ∈ J, 0 < (A t).det) : IsContinuousFraming D U U Q₀ J g := by
  have hs : ∀ t ∈ J, IsUniquelySolvable (D t) U U g.ψ g.Q g.M := fun t ht =>
    Reads.isUniquelySolvable ⟨hS t ht, hi t ht, A t, hA' t ht, hA t ht⟩ (h.realises t (hJ ht)) hQ
  refine ⟨fun t ht => ⟨hψ, hQ₀, fun u hu v hv => hQ.map_add ⟨u, hu⟩ ⟨v, hv⟩,
    fun c u hu => hQ.map_smul c ⟨u, hu⟩, (hs t ht).existsUnique⟩, fun f hf y => ?_⟩
  obtain ⟨v, z, hv, hz, hvq⟩ := exists_solution h hJ hS hψ hc hi ⟨f, hf⟩ (y := fun _ => 0)
    continuousOn_const
  have hAi : ∀ t ∈ J, (A t).IsInvertible := fun t ht =>
    ⟨_, (A t).coe_toContinuousLinearEquivOfDetNeZero (hA' t ht).ne'⟩
  have hy : ContinuousOn (fun t => (A t).inverse (y - (g.Q (v t) + g.M.mulVec (z t).2))) J :=
    fun t ht => by
      obtain ⟨e, he⟩ := hAi t ht
      have h4 : ContinuousAt ContinuousLinearMap.inverse (A t) := by
        rw [← he]
        exact (contDiffAt_map_inverse (n := 0) e).continuousAt
      exact (h4.comp_continuousWithinAt
        (continuousOn_lastMap h hJ hQ₀ hS hψ hc hi hA t ht)).clm_apply
          (continuousWithinAt_const.sub (continuousOn_last hQ₀ hz hvq t ht))
  obtain ⟨u, x, hu, hx, hq⟩ := exists_solution h hJ hS hψ hc hi ⟨f, hf⟩ hy
  have hsolve : ∀ t ∈ J, Border.solve (D t) U g.ψ g.Q g.M (f, y) = ((u t : X), (x t).2) :=
    fun t ht => by
      refine SingularInstanton.Border.solve_eq ((hs t ht).existsUnique f hf y) ⟨(u t).2,
        Prod.ext (hu t ht).2.2 ?_⟩
      have h1 := hA t ht (x t - z t) (u t - v t) _ (by
        rw [Prod.fst_sub, map_sub, map_sub, (hu t ht).1, (hv t ht).1]) (by
          rw [map_sub, (hu t ht).2.1, (hv t ht).2.1, Prod.mk_sub_mk, sub_self, sub_zero])
      rw [(hAi t ht).self_apply_inverse] at h1
      have h2 : g.Q ((u t - v t : U) : X) = g.Q (u t) - g.Q (v t) := hQ.map_sub _ _
      rw [h2, Prod.snd_sub, Matrix.mulVec_sub, sub_add_sub_comm, sub_left_inj] at h1
      exact h1
  exact ⟨(continuous_snd.comp_continuousOn hx).congr fun t ht => congrArg Prod.snd (hsolve t ht),
    fun q hqQ => (hq q hqQ).congr fun t ht => congrArg (fun z => q z.1) (hsolve t ht)⟩

end Local

/-- **Framings serve nearby maps**, with continuous solutions, and are read by continuous
operators. -/
theorem RealisesFamily.exists_isContinuousFraming [CompleteSpace E] [CompleteSpace F]
    (h : P.RealisesFamily Q₀ I D L) {t₀ : Λ} (ht₀ : t₀ ∈ I) {g : Border X X}
    (hg : g.IsFraming (D t₀) U U Q₀) :
    ∃ J ∈ 𝓝[I] t₀, J ⊆ I ∧ IsContinuousFraming D U U Q₀ J g ∧
      ∃ S : Λ → E × (Fin g.m → ℝ) →L[ℝ] F × (Fin g.n → ℝ), ContinuousOn S J ∧
        ∀ t ∈ J, P.Reads (L t) g.ψ g.Q g.M (S t) := by
  have hQ : IsLinearMap ℝ fun u : U => g.Q u :=
    ⟨fun u v => hg.2.2.1 u u.2 v v.2, fun c u => hg.2.2.2.1 c u u.2⟩
  let ψ : Fin g.m → U := fun j => ⟨g.ψ j, hg.1 j⟩
  have := FiniteDimensional.span_of_finite ℝ (finite_range ψ)
  obtain ⟨S₀, hS₀, -⟩ := (h.realises t₀ ht₀).exists_reads (h.isFredholm t₀ ht₀)
    ⟨hg.1, hQ, hg.2.2.2.2⟩ (.span ℝ (range ψ)) fun j => Submodule.subset_span ⟨j, rfl⟩
  have hS₀c : corner S₀ = L t₀ := hS₀.toHasVectors.corner_eq
  -- the operators with the further unknowns and equations of `S₀`
  let S : Λ → E × (Fin g.m → ℝ) →L[ℝ] F × (Fin g.n → ℝ) := fun t => withCorner S₀ (L t)
  have hS : ∀ t, P.HasVectors (L t) g.ψ (S t) := fun t => ⟨hg.1, fun x p => by
    change (S₀ (x, p)).1 + (L t x - corner S₀ x) = _
    rw [hS₀.fst_eq, hS₀c]
    abel⟩
  have hSt₀ : S t₀ = S₀ := by rw [← withCorner_corner S₀, hS₀c]
  have hSc : ContinuousOn S I := (continuous_withCorner S₀).comp_continuousOn h.continuousOn
  let J₀ : Set Λ := {t ∈ I | (S t).IsInvertible}
  have hJ₀ : J₀ ⊆ I := fun t ht => ht.1
  have hi : ∀ t ∈ J₀, (S t).IsInvertible := fun t ht => ht.2
  have ht₀' : t₀ ∈ J₀ := ⟨ht₀, hSt₀ ▸ hS₀.isInvertible⟩
  have hn : J₀ ∈ 𝓝[I] t₀ := inter_mem self_mem_nhdsWithin
    ((hSc t₀ ht₀).eventually (hi t₀ ht₀').eventually_nhds)
  have hA : ∀ t ∈ J₀, ∃ A : (Fin g.n → ℝ) →L[ℝ] Fin g.n → ℝ,
      ∀ (z : E × (Fin g.m → ℝ)) (u : U) (y : Fin g.n → ℝ), P.incl z.1 = P.value u →
        S t z = (0, y) → g.Q u + g.M.mulVec z.2 = A y := fun t ht =>
    (hS t).exists_lastMap (h.realises t ht.1) ht.2 hQ g.M
  choose! A hA using hA
  have hAc : ContinuousOn A J₀ :=
    continuousOn_lastMap h hJ₀ hg.2.1 (fun t _ => hS t) hg.1 (hSc.mono hJ₀) hi hA
  have hA₀ : 0 < (A t₀).det := by
    obtain ⟨A₀, hA₀, hAQ⟩ := hS₀.exists_lastMap
    convert hA₀
    refine ContinuousLinearMap.ext fun y => ?_
    obtain ⟨z, hz⟩ := (hi t₀ ht₀').surjective (0, y)
    obtain ⟨u, hu, -⟩ := (hS t₀).exists_good (h.realises t₀ ht₀) (x := z.1) (p := z.2) (f := 0)
      ((congrArg Prod.fst hz).trans (map_zero _).symm)
    exact (hA t₀ ht₀' z u y hu hz).symm.trans (hAQ z u y hu (hSt₀ ▸ hz))
  have hJ : {t ∈ J₀ | 0 < (A t).det} ⊆ J₀ := fun t ht => ht.1
  have h5 : ∀ᶠ t in 𝓝[J₀] t₀, 0 < (A t).det :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
      (hAc t₀ ht₀')).eventually_const_lt hA₀
  exact ⟨{t ∈ J₀ | 0 < (A t).det}, inter_mem hn (nhdsWithin_le_of_mem hn h5), hJ.trans hJ₀,
    isContinuousFraming h (hJ.trans hJ₀) hg.2.1 (fun t _ => hS t) hg.1 (hSc.mono (hJ.trans hJ₀))
      (fun t ht => hi t ht.1) (fun t ht => hA t ht.1) hQ fun t ht => ht.2,
    S, hSc.mono (hJ.trans hJ₀), fun t ht => ⟨hS t, hi t ht.1, A t, ht.2, hA t ht.1⟩⟩

end WeakSpaces

end FurtherProofs.InstantonKnot
