/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.StolzTeichner.CohomologyRing
import Canon.Lemmas.FurtherTheory.StolzTeichner.RingMaps
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# Function ring spectra of sums of spaces

The ring spectrum of functions on a disjoint sum of two spaces is the product of those of the
summands, and the functions on the empty space are the terminal ring spectrum.

## Main results

* `FurtherNotions.FunctionRing.nonempty_isLimit_sum`: functions on a disjoint sum.
* `FurtherNotions.FunctionRing.nonempty_isTerminal_empty`: functions on the empty space.
-/

open CategoryTheory Limits Opposite FurtherTheory Topology Set

noncomputable section

namespace FurtherNotions.FunctionRing

variable {L M X T : Type} [TopologicalSpace L] [TopologicalSpace M] [TopologicalSpace X]
  [TopologicalSpace T]

/-- A family of functions on `M` is continuous near a point of the open and closed subspace `L` if
its restriction to `L` is continuous. -/
theorem continuousAt_of_mem_range {i : L → M} (hi : IsOpenEmbedding i) (hi' : IsClosed (range i))
    {f : T → MapSpace L X} (hf : Continuous f) {F : T → M → X} (hF : ∀ t x, F t (i x) = f t x)
    {K : CompHaus.{0}} (p : C(K, M)) {q : T × K} (hq : p q.2 ∈ range i) :
    ContinuousAt (fun q => F q.1 (p q.2)) q := by
  let C : Set K := p ⁻¹' range i
  have hC : IsOpen C := hi.isOpen_range.preimage p.continuous
  have : CompactSpace C := isCompact_iff_compactSpace.1 (hi'.preimage p.continuous).isCompact
  choose r hr using fun k : C => k.2
  have hr' : Continuous r := hi.isEmbedding.continuous_iff.2
    ((p.continuous.comp continuous_subtype_val).congr fun k => (hr k).symm)
  refine ((IsOpenEmbedding.id.prodMap hC.isOpenEmbedding_subtypeVal).continuousAt_iff
    (x := (q.1, ⟨q.2, hq⟩))).1 (Continuous.continuousAt ?_)
  exact (MapSpace.continuous_iff.1 hf (K := .of C) ⟨r, hr'⟩).congr fun y =>
    (hF _ _).symm.trans (congrArg (F y.1) (hr y.2))

/-- Two families of functions on the summands give a family of functions on the sum. -/
theorem continuous_sumElim {f : T → MapSpace L X} {g : T → MapSpace M X} (hf : Continuous f)
    (hg : Continuous g) {K : CompHaus.{0}} (p : C(K, L ⊕ M)) :
    Continuous fun q : T × K => Sum.elim (f q.1) (g q.1) (p q.2) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  rcases h : p q.2 with x | x
  · exact continuousAt_of_mem_range (F := fun t => Sum.elim (f t) (g t)) .inl isClosed_range_inl hf
      (fun _ _ => rfl) p ⟨x, h.symm⟩
  · exact continuousAt_of_mem_range (F := fun t => Sum.elim (f t) (g t)) .inr isClosed_range_inr hg
      (fun _ _ => rfl) p ⟨x, h.symm⟩

variable (L M X) in
/-- Functions on a disjoint sum are pairs of functions on the summands. -/
def sumHomeomorph : MapSpace (L ⊕ M) X ≃ₜ MapSpace L X × MapSpace M X where
  toFun f := (f.comp ⟨Sum.inl, continuous_inl.continuousGeneratedBy⟩,
    f.comp ⟨Sum.inr, continuous_inr.continuousGeneratedBy⟩)
  invFun f := ⟨Sum.elim f.1 f.2, fun _ p => (continuous_sumElim (T := PUnit) continuous_const
    continuous_const p).comp ((continuous_const (y := PUnit.unit)).prodMk continuous_id)⟩
  left_inv _ := MapSpace.ext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩)
  right_inv _ := rfl
  continuous_toFun := .prodMk
    (MapSpace.continuous_iff.2 fun p => MapSpace.continuous_iff.1 continuous_id
      ((ContinuousMap.mk Sum.inl continuous_inl).comp p))
    (MapSpace.continuous_iff.2 fun p => MapSpace.continuous_iff.1 continuous_id
      ((ContinuousMap.mk Sum.inr continuous_inr).comp p))
  continuous_invFun := MapSpace.continuous_iff.2 fun p =>
    continuous_sumElim continuous_fst continuous_snd p

variable (A : OrthogonalRing)

/-- Functions on the empty space are the terminal ring spectrum. -/
theorem nonempty_isTerminal_empty :
    Nonempty (IsTerminal ((functionRing.obj A).obj (op (.of PEmpty)))) :=
  ⟨IsTerminal.ofUniqueHom (fun _ =>
    { f n _ := ((functionRing.obj A).obj (op (.of PEmpty))).base n
      continuous_f _ := continuous_const
      f_base _ := rfl
      f_act _ _ _ := MapSpace.ext fun k => k.elim
      f_σ _ _ _ _ _ _ := MapSpace.ext fun k => k.elim
      f_μ _ _ _ _ _ _ := MapSpace.ext fun k => k.elim
      f_ι := MapSpace.ext fun k => k.elim })
    fun _ _ => orthogonalRing_hom_ext fun _ _ => MapSpace.ext fun k => k.elim⟩

variable (L M) in
/-- Functions on a disjoint sum are pairs of functions: restriction to the two summands makes the
ring spectrum of functions on the sum the product of those of the summands. -/
theorem nonempty_isLimit_sum :
    Nonempty (IsLimit (BinaryFan.mk
      ((functionRing.obj A).map (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(L, L ⊕ M))).op)
      ((functionRing.obj A).map (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(M, L ⊕ M))).op))) := by
  let e (n : ℕ) := sumHomeomorph L M (A.X n)
  refine ⟨BinaryFan.isLimitMk (fun s =>
    { f n b := (e n).symm (s.fst.f n b, s.snd.f n b)
      continuous_f n := (e n).symm.continuous.comp
        ((s.fst.continuous_f n).prodMk (s.snd.continuous_f n))
      f_base n := (e n).symm_apply_eq.2 (Prod.ext (s.fst.f_base n) (s.snd.f_base n))
      f_act n C x := (e n).symm_apply_eq.2 (Prod.ext (s.fst.f_act n C x) (s.snd.f_act n C x))
      f_σ n m k h x v := (e k).symm_apply_eq.2
        (Prod.ext (s.fst.f_σ n m k h x v) (s.snd.f_σ n m k h x v))
      f_μ n m k h x y := (e k).symm_apply_eq.2
        (Prod.ext (s.fst.f_μ n m k h x y) (s.snd.f_μ n m k h x y))
      f_ι := (e 0).symm_apply_eq.2 (Prod.ext s.fst.f_ι s.snd.f_ι) }) (fun s => rfl) (fun s => rfl)
    fun s m h₁ h₂ => orthogonalRing_hom_ext fun n b => ((e n).eq_symm_apply).2 (Prod.ext
      (congrArg (fun φ => φ.f n b) h₁) (congrArg (fun φ => φ.f n b) h₂))⟩

end FurtherNotions.FunctionRing
