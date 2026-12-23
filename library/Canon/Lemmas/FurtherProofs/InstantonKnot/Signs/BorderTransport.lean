/-
Signs transported along families of linear maps and orientations of families of operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BorderFamily

/-!
# Transported signs and orientations

Borders at the two ends of a path of linear maps have a sign, by transport along the path.  If
operators between Banach spaces realise the maps, it is the product of the signs which an
orientation of the family of these operators gives to the borders.

## Main result

* `FurtherProofs.InstantonKnot.WeakSpaces.RealisesFamily.transportSign_iff`
-/

open Set Filter Topology Module
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP
open ContinuousLinearMap (IsFredholm)
open FarTopology.InstantonClosed (exists_transportSign_of_local)

variable {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace WeakSpaces

variable {U : Submodule ℝ X} {P : WeakSpaces U E F} {Q₀ : Set (X → ℝ)} {m n : ℕ}

section

variable {D : X → X} {L : E →L[ℝ] F} {Z : Type*} [TopologicalSpace Z] {K : Z → E →L[ℝ] F}

/-- All operators which read one border have one sign. -/
theorem Reads.sign_eq (h : P.Realises D L) (o : Orientation K) {z : Z} (hz : K z = L)
    {ψ : Fin m → X} {Q : X → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
    {S S' : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)} (hS : P.Reads L ψ Q M S)
    (hS' : P.Reads L ψ Q M S') : o.sign z S = o.sign z S' := by
  rw [o.sign_eq_mul_relSign (hS.toHasVectors.corner_eq.trans hz.symm)
    (hS'.toHasVectors.corner_eq.trans hz.symm) hS.isInvertible hS'.isInvertible, ← sign,
    sign_eq_relSign hS.isInvertible hS'.isInvertible (hS.toHasVectors.sub_mem hS'.toHasVectors),
    hS.relSign_eq_one h hS', mul_one]

variable [CompleteSpace E] [CompleteSpace F]

/-- The relative sign of two borders is the product of their signs for an orientation. -/
theorem Reads.sign_mul_sign (h : P.Realises D L) (hL : IsFredholm L) (o : Orientation K) {z : Z}
    (hz : K z = L) {f g : Border X X} (hf : f.IsFraming D U U Q₀) (hg : g.IsFraming D U U Q₀)
    {S : E × (Fin f.m → ℝ) →L[ℝ] F × (Fin f.n → ℝ)}
    {S' : E × (Fin g.m → ℝ) →L[ℝ] F × (Fin g.n → ℝ)} (hS : P.Reads L f.ψ f.Q f.M S)
    (hS' : P.Reads L g.ψ g.Q g.M S') :
    o.sign z S * o.sign z S' = SingularInstanton.relSign D U U Q₀ f g := by
  have h1 := hS.toHasVectors.corner_eq.trans hz.symm
  rw [Reads.relSign_eq h hL hf hg hS hS', sign, o.sign_eq_mul_relSign h1
    (hS'.toHasVectors.corner_eq.trans hz.symm) hS.isInvertible hS'.isInvertible, ← mul_assoc]
  rcases o.sign_eq_one_or h1 hS.isInvertible with h2 | h2 <;> simp [h2]

end

section

variable [CompleteSpace E] [CompleteSpace F] {Z : Type*} [TopologicalSpace Z]
  {K : Z → E →L[ℝ] F} {D : ℝ → X → X} {L : ℝ → E →L[ℝ] F}
  (h : P.RealisesFamily Q₀ (Icc 0 1) D L) (o : Orientation K) {z : ℝ → Z}
  (hz : ContinuousOn z (Icc 0 1)) (hK : ∀ t ∈ Icc (0 : ℝ) 1, K (z t) = L t)

include h hz hK

/-- A border which frames the maps on an interval has one sign there. -/
private theorem exists_sign {a b : ℝ} (hab : Icc a b ⊆ Icc 0 1) {g : Border X X}
    (hg : ∀ t ∈ Icc a b, g.IsFraming (D t) U U Q₀) : ∃ c : ℤ, ∀ t ∈ Icc a b,
      ∃ S : E × (Fin g.m → ℝ) →L[ℝ] F × (Fin g.n → ℝ), P.Reads (L t) g.ψ g.Q g.M S ∧
        o.sign (z t) S = c := by
  have h1 : ∀ t ∈ Icc a b, ∃ J ∈ 𝓝[Icc a b] t,
      ∃ S : ℝ → E × (Fin g.m → ℝ) →L[ℝ] F × (Fin g.n → ℝ), ContinuousWithinAt S (Icc a b) t ∧
        ∀ t ∈ J, P.Reads (L t) g.ψ g.Q g.M (S t) := fun t ht => by
    obtain ⟨J, hJ, -, -, S, hS, hS'⟩ := h.exists_isContinuousFraming (hab ht) (hg t ht)
    have hJ' := nhdsWithin_mono t hab hJ
    exact ⟨J, hJ', S, (hS t (mem_of_mem_nhdsWithin (hab ht) hJ)).mono_of_mem_nhdsWithin hJ', hS'⟩
  have h2 : ∀ t ∈ Icc a b, ∃ S : E × (Fin g.m → ℝ) →L[ℝ] F × (Fin g.n → ℝ),
      P.Reads (L t) g.ψ g.Q g.M S := fun t ht => by
    obtain ⟨J, hJ, S, -, hS⟩ := h1 t ht
    exact ⟨S t, hS t (mem_of_mem_nhdsWithin ht hJ)⟩
  choose! T hT using h2
  rcases (Icc a b).eq_empty_or_nonempty with h3 | ⟨t₁, ht₁⟩
  · exact ⟨1, fun t ht => absurd ht (h3 ▸ notMem_empty t)⟩
  refine ⟨o.sign (z t₁) (T t₁), fun t ht => ⟨T t, hT t ht, ?_⟩⟩
  refine isPreconnected_Icc.constant (f := fun t => o.sign (z t) (T t)) (fun t₀ ht₀ => ?_) ht ht₁
  obtain ⟨J, hJ, S, hS, hS'⟩ := h1 t₀ ht₀
  have h4 := hS' t₀ (mem_of_mem_nhdsWithin ht₀ hJ)
  have h5 : ContinuousWithinAt (fun t => (z t, S t)) (Icc a b) t₀ :=
    ((hz t₀ (hab ht₀)).mono hab).prodMk hS
  refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => o.sign (z t₀) (T t₀))
    continuousWithinAt_const ?_ rfl
  filter_upwards [hJ, self_mem_nhdsWithin, h5.eventually (o.eventually_sign_eq
    (h4.toHasVectors.corner_eq.trans (hK t₀ (hab ht₀)).symm)
    h4.isInvertible)]
    with t htJ ht h6
  rw [(hT t ht).sign_eq (h.realises t (hab ht)) o (hK t (hab ht)) (hS' t htJ),
    h6 ((hS' t htJ).toHasVectors.corner_eq.trans (hK t (hab ht)).symm)]
  exact h4.sign_eq (h.realises t₀ (hab ht₀)) o (hK t₀ (hab ht₀)) (hT t₀ ht₀)

private theorem eq_sign_mul_sign {f₀ f₁ : Border X X} {s : ℤ}
    (hs : TransportSign D U U Q₀ f₀ f₁ s) (hf₀ : f₀.IsFraming (D 0) U U Q₀)
    (hf₁ : f₁.IsFraming (D 1) U U Q₀) {S₀ : E × (Fin f₀.m → ℝ) →L[ℝ] F × (Fin f₀.n → ℝ)}
    (hS₀ : P.Reads (L 0) f₀.ψ f₀.Q f₀.M S₀)
    {S₁ : E × (Fin f₁.m → ℝ) →L[ℝ] F × (Fin f₁.n → ℝ)}
    (hS₁ : P.Reads (L 1) f₁.ψ f₁.Q f₁.M S₁) : s = o.sign (z 0) S₀ * o.sign (z 1) S₁ := by
  obtain ⟨-, N, r, g, h0, h1, hm, hfr, -, rfl⟩ := hs
  have hr := SingularInstanton.mem_Icc_of_subdivision h0 h1 hm
  have hleft : ∀ i : Fin (N + 1), r i.castSucc ∈ Icc (r i.castSucc) (r i.succ) := fun i =>
    left_mem_Icc.2 (hm.monotone Fin.castSucc_lt_succ.le)
  have hright : ∀ i : Fin (N + 1), r i.succ ∈ Icc (r i.castSucc) (r i.succ) := fun i =>
    right_mem_Icc.2 (hm.monotone Fin.castSucc_lt_succ.le)
  choose c hc using fun i : Fin (N + 1) => exists_sign h o hz hK
    (Icc_subset_Icc (hr i.castSucc).1 (hr i.succ).2) (hfr i)
  have hmul : ∀ {t : ℝ} (_ : t ∈ Icc (0 : ℝ) 1) {f f' : Border X X}
      {S : E × (Fin f.m → ℝ) →L[ℝ] F × (Fin f.n → ℝ)}
      {S' : E × (Fin f'.m → ℝ) →L[ℝ] F × (Fin f'.n → ℝ)}, f.IsFraming (D t) U U Q₀ →
      f'.IsFraming (D t) U U Q₀ → P.Reads (L t) f.ψ f.Q f.M S →
      P.Reads (L t) f'.ψ f'.Q f'.M S' →
        SingularInstanton.relSign (D t) U U Q₀ f f' = o.sign (z t) S * o.sign (z t) S' :=
    fun {t} ht {f f' S S'} hf hf' hS hS' => (hS.sign_mul_sign (h.realises t ht) (h.isFredholm t ht)
      o (hK t ht) hf hf' hS').symm
  have e0 : SingularInstanton.relSign (D 0) U U Q₀ f₀ (g 0) = o.sign (z 0) S₀ * c 0 := by
    have h2 : (0 : ℝ) ∈ Icc (r (Fin.castSucc 0)) (r (Fin.succ 0)) := by
      rw [← h0]
      exact hleft 0
    obtain ⟨S, hS, hSc⟩ := hc 0 0 h2
    rw [← hSc, hmul ⟨le_rfl, zero_le_one⟩ hf₀ (hfr 0 0 h2) hS₀ hS]
  have e1 : SingularInstanton.relSign (D 1) U U Q₀ (g (Fin.last N)) f₁ =
      c (Fin.last N) * o.sign (z 1) S₁ := by
    have h2 : (1 : ℝ) ∈ Icc (r (Fin.last N).castSucc) (r (Fin.last N).succ) := by
      rw [← h1]
      exact hright (Fin.last N)
    obtain ⟨S, hS, hSc⟩ := hc (Fin.last N) 1 h2
    rw [← hSc, hmul ⟨zero_le_one, le_rfl⟩ (hfr _ 1 h2) hf₁ hS hS₁]
  have e2 : ∀ i : Fin N, SingularInstanton.relSign (D (r i.succ.castSucc)) U U Q₀ (g i.castSucc)
      (g i.succ) = c i.castSucc * c i.succ := fun i => by
    have h2 : r i.succ.castSucc ∈ Icc (r i.castSucc.castSucc) (r i.castSucc.succ) := by
      rw [← Fin.succ_castSucc]
      exact hright _
    obtain ⟨S, hS, hSc⟩ := hc i.castSucc _ h2
    obtain ⟨S', hS', hSc'⟩ := hc i.succ _ (hleft _)
    rw [hmul (hr _) (hfr _ _ h2) (hfr _ _ (hleft _)) hS hS', hSc, hSc']
  have e3 : (∏ i, c i) * ∏ i, c i = 1 := by
    rw [← Finset.prod_mul_distrib, Finset.prod_eq_one fun i _ => ?_]
    obtain ⟨S, hS, hSc⟩ := hc i _ (hleft i)
    rw [← hSc, ← hmul (hr _) (hfr i _ (hleft i)) (hfr i _ (hleft i)) hS hS]
    exact SingularInstanton.relSign_self (hfr i _ (hleft i)) U.zero_mem U.zero_mem
      (h.realises _ (hr _)).isLinearMap.map_zero
  rw [e0, e1, Finset.prod_congr rfl fun i _ => e2 i, Finset.prod_mul_distrib]
  nth_rw 1 [Fin.prod_univ_succ] at e3
  rw [Fin.prod_univ_castSucc] at e3
  linear_combination (o.sign (z 0) S₀ * o.sign (z 1) S₁) * e3

/-- **The transported sign** is the product of the signs of an orientation at the two ends. -/
theorem RealisesFamily.transportSign_iff (hsep : ∀ u ∈ U, (∀ q ∈ Q₀, q u = 0) → u = 0)
    {f₀ f₁ : Border X X} (hf₀ : f₀.IsFraming (D 0) U U Q₀) (hf₁ : f₁.IsFraming (D 1) U U Q₀)
    {S₀ : E × (Fin f₀.m → ℝ) →L[ℝ] F × (Fin f₀.n → ℝ)}
    (hS₀ : P.Reads (L 0) f₀.ψ f₀.Q f₀.M S₀)
    {S₁ : E × (Fin f₁.m → ℝ) →L[ℝ] F × (Fin f₁.n → ℝ)}
    (hS₁ : P.Reads (L 1) f₁.ψ f₁.Q f₁.M S₁) {s : ℤ} :
    TransportSign D U U Q₀ f₀ f₁ s ↔ s = o.sign (z 0) S₀ * o.sign (z 1) S₁ := by
  refine ⟨fun hs => eq_sign_mul_sign h o hz hK hs hf₀ hf₁ hS₀ hS₁, ?_⟩
  rintro rfl
  obtain ⟨s, -, hs⟩ := exists_transportSign_of_local (fun t ht => (h.realises t ht).isLinearMap)
    (fun t ht => by
      obtain ⟨g, hg⟩ := (h.realises t ht).exists_isFraming (h.isFredholm t ht) h.isLinearMap_form
        hsep
      obtain ⟨J, hJ, -, hgJ, -⟩ := h.exists_isContinuousFraming ht hg
      exact ⟨g, J, hJ, hgJ⟩) hf₀ hf₁
  rwa [← eq_sign_mul_sign h o hz hK hs hf₀ hf₁ hS₀ hS₁]

end

end WeakSpaces

end FurtherProofs.InstantonKnot
