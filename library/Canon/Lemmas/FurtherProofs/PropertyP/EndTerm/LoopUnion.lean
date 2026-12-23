/-
Sums of terms of loops on disjoint unions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.ExtendedTerm
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.LoopSum

/-!
# Terms of loops on disjoint unions

If a closed three-manifold is the disjoint union of finitely many open parts, then a term which
restricts to sums of terms of layers of loops on the parts is a sum of such terms.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.IsLoopSum.exists_image`: the term on a larger manifold.
* `FurtherProofs.PropertyP.SliceTerm.exists_isLoopSum_union`: terms of the parts are one term.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [Finite G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}
  {ht : IsTwist f q}

namespace SliceTerm.IsLoopSum

omit [BoundarylessManifold J N] in
theorem mono {V V' : Set N} {S : SliceTerm hf q} (hS : S.IsLoopSum ht V) (h : V' ⊆ V) :
    S.IsLoopSum ht V' := by
  induction hS with
  | loops hf' hT hc hW h' hS => exact .loops hf' hT hc hW (fun y hy => h' y (h hy)) hS
  | zero => exact .zero
  | add _ _ h h' => exact .add h h'
  | congr _ h1 h2 h => exact .congr h h1 h2

omit [BoundarylessManifold J N] in
theorem sum {κ : Type*} {V : Set N} {S : κ → SliceTerm hf q} (hS : ∀ k, (S k).IsLoopSum ht V)
    (s : Finset κ) : (SliceTerm.sum s S).IsLoopSum ht V := by
  have h : ∀ l : List κ, (l.map S).sum.IsLoopSum ht V := fun l => by
    induction l with
    | nil => exact .zero
    | cons k l ih => exact .add (hS k) ih
  exact h _

variable {K : Type*} [TopologicalSpace K] [ChartedSpace H' K] [IsManifold J ∞ K]
  [MeasurableSpace K] [BorelSpace K] [BoundarylessManifold J K] [CompactSpace K] [T2Space K]
  [MulAction G K] {e : Fin 3 → (y : K) → TangentSpace J y} {he : IsLocalFrameOn J E' ∞ e univ}
  {ht' : IsTwist e q} {V : Set K} {P : SliceTerm he q} {φ : K → N}

/-- The term on a manifold which contains the given one as an open part. -/
theorem exists_image (hP : P.IsLoopSum ht' V) (hφ : IsFrameEmbedding J J G e f φ)
    (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist f q) :
    ∃ S : SliceTerm hf q, S.IsLoopSum ht (φ '' V ∪ (range φ)ᶜ) ∧
      (∀ A i y, S.toFun A i (φ y) = P.toFun (fun i y => A i (φ y)) i y) ∧
        ∀ A a i y, S.deriv A a i (φ y) =
          P.deriv (fun i y => A i (φ y)) (fun i y => a i (φ y)) i y := by
  induction hP with
  | @loops F _ _ c D C b k r W e' he' hT hc hW h v P hP =>
    obtain ⟨S, hS, hS'⟩ := P.exists_extension hφ hf
    obtain ⟨f', hf', hT', hφ', h1⟩ := hφ.exists_frame he' hf hT
    have h2 : ∀ i (y : K), extend φ (v i) (fun _ => 0) (φ y) = v i y := fun i y =>
      hφ.injective.extend_apply (v i) _ y
    refine ⟨S, .loops hf' hT' (hc.comp hφ') (hW.comp hφ') ?_
      (v := fun i => extend φ (v i) fun _ => 0) ⟨fun i => ?_, fun i g z => ?_, fun A i z => ?_,
        fun A a i z => ?_⟩, fun A i y => ?_, fun A a i y => ?_⟩
    · rintro z (⟨y, hy, rfl⟩ | hz)
      · exact (hφ'.weight_apply hc he' hf' (ht'.of_frameMatrix hT) (ht.of_frameMatrix hT') hW
          y).trans (h y hy)
      · exact hφ'.weight_eq_zero hc hf' (ht.of_frameMatrix hT') hW hz
    · exact hφ.contMDiff_extend_const 0 (hP.contMDiff i)
    · exact hφ.extend_smul 0 (hP.apply_smul i) g z
    · by_cases hz : z ∈ range φ
      · obtain ⟨y, rfl⟩ := hz
        rw [hS, hφ.injective.extend_apply, h2, hP.toFun_eq]
        refine congrArg (v i y • ·) (Eq.trans ?_ (hφ'.term_apply hc he' hf' (ht'.of_frameMatrix hT)
          (ht.of_frameMatrix hT') hW _ k y).symm)
        simp only [h1]
        rfl
      · rw [hS, extend_apply' _ _ _ hz, extend_apply' _ _ _ hz, zero_smul]
    · by_cases hz : z ∈ range φ
      · obtain ⟨y, rfl⟩ := hz
        rw [hS', hφ.injective.extend_apply, h2, hP.deriv_eq]
        refine congrArg (v i y • ·) (Eq.trans ?_ (hφ'.termDeriv_apply hc he' hf'
          (ht'.of_frameMatrix hT) (ht.of_frameMatrix hT') hW _ _ k y).symm)
        simp only [h1]
        rfl
      · rw [hS', extend_apply' _ _ _ hz, extend_apply' _ _ _ hz, zero_smul]
    · rw [hS]
      exact hφ.injective.extend_apply _ _ y
    · rw [hS']
      exact hφ.injective.extend_apply _ _ y
  | zero => exact ⟨0, .zero, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | add _ _ h h' =>
    obtain ⟨S, hS, h1, h2⟩ := h
    obtain ⟨S', hS', h1', h2'⟩ := h'
    exact ⟨S + S', .add hS hS', fun A i y => congrArg₂ (· + ·) (h1 A i y) (h1' A i y),
      fun A a i y => congrArg₂ (· + ·) (h2 A a i y) (h2' A a i y)⟩
  | congr _ h1 h2 h =>
    obtain ⟨S, hS, h3, h4⟩ := h
    exact ⟨S, hS, fun A i y => (h3 A i y).trans (by rw [h1]),
      fun A a i y => (h4 A a i y).trans (by rw [h2])⟩

end SliceTerm.IsLoopSum

section Union

variable {ι : Type*} [Fintype ι] {K : ι → Type*} [∀ l, TopologicalSpace (K l)]
  [∀ l, ChartedSpace H' (K l)] [∀ l, MulAction G (K l)]
  {e : ∀ l, Fin 3 → (y : K l) → TangentSpace J y} {φ : ∀ l, K l → N}
  (h : ∀ l, IsFrameEmbedding J J G (e l) f (φ l))
  (hb : Bijective fun p : Σ l, K l => φ p.1 p.2) {V : ∀ l, Set (K l)}
include h hb

/-- **The terms of the parts** of a disjoint union are one term. -/
theorem SliceTerm.exists_isLoopSum_union [∀ l, IsManifold J ∞ (K l)]
    [∀ l, MeasurableSpace (K l)] [∀ l, BorelSpace (K l)] [∀ l, BoundarylessManifold J (K l)]
    [∀ l, CompactSpace (K l)] [∀ l, T2Space (K l)] {he : ∀ l, IsLocalFrameOn J E' ∞ (e l) univ}
    {ht' : ∀ l, IsTwist (e l) q} {P : ∀ l, SliceTerm (he l) q}
    (hP : ∀ l, (P l).IsLoopSum (ht' l) (V l)) (hf : IsLocalFrameOn J E' ∞ f univ)
    (ht : IsTwist f q) :
    ∃ S : SliceTerm hf q, S.IsLoopSum ht (⋃ l, φ l '' V l) ∧
      (∀ l A i y, S.toFun A i (φ l y) = (P l).toFun (fun i y => A i (φ l y)) i y) ∧
        ∀ l A a i y, S.deriv A a i (φ l y) =
          (P l).deriv (fun i y => A i (φ l y)) (fun i y => a i (φ l y)) i y := by
  have hne : ∀ {l m : ι} (x : K l) (y : K m), l ≠ m → φ l x ≠ φ m y := fun {l m} x y hlm hxy =>
    hlm (congrArg Sigma.fst (hb.1 (a₁ := ⟨l, x⟩) (a₂ := ⟨m, y⟩) hxy))
  choose Q hQ h1 h2 using fun l => (hP l).exists_image (h l) hf ht
  have h0 : ∀ {l m : ι}, m ≠ l → ∀ y : K l, φ l y ∈ φ m '' V m ∪ (range (φ m))ᶜ :=
    fun hm y => .inr fun ⟨x, hx⟩ => hne x y hm hx
  refine ⟨_, .sum (S := Q) (fun l => (hQ l).mono ?_) Finset.univ, fun l A i y => ?_,
    fun l A a i y => ?_⟩
  · refine iUnion_subset fun m => ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases eq_or_ne l m with rfl | hl
    exacts [.inl ⟨x, hx, rfl⟩, h0 hl x]
  · rw [SliceTerm.sum_toFun, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single l
      (fun m _ hm => (hQ m).toFun_eq_zero A i (h0 hm y)) fun h => absurd (Finset.mem_univ l) h]
    exact h1 l A i y
  · rw [SliceTerm.sum_deriv, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single l
      (fun m _ hm => (hQ m).deriv_eq_zero A a i (h0 hm y)) fun h => absurd (Finset.mem_univ l) h]
    exact h2 l A a i y

end Union

end FurtherProofs.PropertyP
