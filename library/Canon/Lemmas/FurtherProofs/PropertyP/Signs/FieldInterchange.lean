/-
Fields of linear maps which interchange pairs of twisted forms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.Conjugation
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Decay
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Deformation
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Swap

/-!
# Interchanges of pairs of forms

Pairs of functions are interchanged at every point of a manifold, to some degree.  This gives
operators on pairs of twisted forms of class `L²` and `L²_1`, and they exchange complex structures
if they do so at every point.

## Main definitions

* `FurtherProofs.PropertyP.ActsBy ν A S`: the operator `A` acts on functions by the field `S`.
* `FurtherProofs.PropertyP.deformationCommutator he A B S`: the commutator of a field with the
  deformation operators of two connections.
* `FurtherProofs.PropertyP.HasDeformationPart A D`: the operator `D` is the deformation operator
  of `A` up to a limit of operators of finite rank.

## Main results

* `FurtherProofs.PropertyP.isInterchange_of_actsBy`,
  `FurtherProofs.PropertyP.exchanges_of_actsBy`: interchanges are tested at the points.
* `FurtherProofs.PropertyP.HasDeformationPart.comp_twistedJetMul_sub_mem`: commutators with
  deformation operators.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open MeasureTheory Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Pointwise

variable {X V α : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [MeasurableSpace α] {μ : Measure α}

/-- The operator `A` acts on the functions `ν u` by the field `S`. -/
def ActsBy (ν : X →ₗ[ℝ] Lp V 2 μ) (A : X →L[ℝ] X) (S : α → V →L[ℝ] V) : Prop :=
  ∀ u, ν (A u) =ᵐ[μ] fun x => S x (ν u x)

variable {ν : X →ₗ[ℝ] Lp V 2 μ} {A A' B B' K K₁ : X →L[ℝ] X} {c c' S S' J J₁ : α → V →L[ℝ] V}

/-- Operators which act by the same field are equal. -/
theorem ActsBy.comp_eq (hν : Function.Injective ν) (hA : ActsBy ν A c) (hA' : ActsBy ν A' c')
    (hB : ActsBy ν B S) (hB' : ActsBy ν B' S') (h : ∀ x, c x ∘L c' x = S x ∘L S' x) :
    A ∘L A' = B ∘L B' := by
  refine ContinuousLinearMap.ext fun u => hν (Lp.ext ?_)
  filter_upwards [hA (A' u), hA' u, hB (B' u), hB' u] with x h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ h3.symm)
  rw [h2, h4]
  exact DFunLike.congr_fun (h x) _

/-- **Interchanges** are tested at the points. -/
theorem isInterchange_of_actsBy (hν : Function.Injective ν) (hA : ActsBy ν A c)
    (hB : ActsBy ν B S) (hB' : ActsBy ν B' S')
    (h : ∀ x, IsInterchange (c x) (c x) (S x) (S' x)) : IsInterchange A A B B' := by
  have key : ∀ {B B' : X →L[ℝ] X} {S S' : α → V →L[ℝ] V}, ActsBy ν B S → ActsBy ν B' S' →
      (∀ x, S x ∘L S' x - c x ∘L c x = .id ℝ V) → B ∘L B' - A ∘L A = .id ℝ X := fun hB hB' h => by
    refine ContinuousLinearMap.ext fun u => hν (Lp.ext ?_)
    rw [sub_apply, map_sub]
    filter_upwards [hA (A u), hA u, hB _, hB' u, Lp.coeFn_sub (ν _) (ν (A (A u)))]
      with x h1 h2 h3 h4 h5
    refine h5.trans ?_
    rw [Pi.sub_apply]
    refine (congrArg₂ _ (h3.trans (congrArg _ h4)) (h1.trans (congrArg _ h2))).trans ?_
    exact DFunLike.congr_fun (h x) _
  exact ⟨key hB hB' fun x => (h x).left, key hB' hB fun x => (h x).right,
    hA.comp_eq hν hB hB hA fun x => (h x).comm, hA.comp_eq hν hB' hB' hA fun x => (h x).comm'⟩

/-- **Exchanges of complex structures** are tested at the points. -/
theorem exchanges_of_actsBy (hν : Function.Injective ν) (hA : ActsBy ν A c) (hB : ActsBy ν B S)
    (hB' : ActsBy ν B' S') (hK : ActsBy ν K J) (hK₁ : ActsBy ν K₁ J₁)
    (h : ∀ x, Exchanges (c x) (c x) (S x) (S' x) (J x) (J₁ x) (J x) (J₁ x)) :
    Exchanges A A B B' K K₁ K K₁ where
  left := hA.comp_eq hν hK hK₁ hA fun x => (h x).left
  right := hA.comp_eq hν hK₁ hK hA fun x => (h x).right
  comm := hB.comp_eq hν hK₁ hK₁ hB fun x => (h x).comm
  comm' := hB'.comp_eq hν hK hK hB' fun x => (h x).comm'

end Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- The commutator of the field `S` with the deformation operators of `A` and `B`, at a point. -/
def deformationCommutator (he : IsLocalFrameOn I E ∞ e univ) (A B : Fin 4 → M → ℍ[ℝ])
    (S : M → FormSpace →L[ℝ] FormSpace) (x : M) : FormSpace →L[ℝ] FormSpace :=
  ∑ k, (deformationSymbol k).comp (frameDeriv e k S x) +
    ((deformationPotential he A x).comp (S x) - (S x).comp (deformationPotential he B x))

variable {he : IsLocalFrameOn I E ∞ e univ} {A B : Fin 4 → M → ℍ[ℝ]}
  {S : M → FormSpace →L[ℝ] FormSpace}

theorem deformationCommutator_apply (x : M) (a : FormSpace) : deformationCommutator he A B S x a =
    ∑ k, deformationSymbol k (frameDeriv e k S x a) +
      (deformationPotential he A x (S x a) - S x (deformationPotential he B x a)) := by
  simp [deformationCommutator]

variable [FiniteDimensional ℝ E]

theorem continuous_deformationCommutator (hA : ∀ i, Continuous (A i)) (hB : ∀ i, Continuous (B i))
    (hS : ContMDiff I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ S) :
    Continuous (deformationCommutator he A B S) := by
  have hd : ∀ i, Continuous (frameDeriv e i S) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hS (by simp)
  refine continuous_clm_apply.2 fun a => ?_
  simp only [deformationCommutator_apply]
  exact (continuous_finsetSum _ fun k _ => (deformationSymbol k).continuous.comp
    ((hd k).clm_apply continuous_const)).add
    (((continuous_deformationPotential he hA).clm_apply
      (hS.continuous.clm_apply continuous_const)).sub
      (hS.continuous.clm_apply ((continuous_deformationPotential he hB).clm_apply
        continuous_const)))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] {D D' : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}

variable (A D) in
/-- The operator `D` is the deformation operator of `A`, up to a limit of operators of finite
rank. -/
def HasDeformationPart : Prop :=
  ∃ T : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e),
    (∀ J, (T J).1 =ᵐ[frameVolume e] fun x =>
      ∑ k, deformationSymbol k ((J.1.1 x).2 k) + deformationPotential he A x (J.1.1 x).1) ∧
      D - T ∈ approximable (TwistedJets (twistForm q) imaginaryForms he)
        (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e))

variable [T2Space M] [SigmaCompactSpace M] (ht : IsTwist e q)
include ht

theorem HasDeformationPart.isAlmostComplex (h : HasDeformationPart A D)
    (hA : ∀ i, Continuous (A i)) {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) :
    IsAlmostComplex (leftJets ht hs) (leftLp q hs) D := by
  obtain ⟨T, hT, hDT⟩ := h
  exact (isAlmostComplex_deformation ht hs hA hT).of_sub_mem hDT

/-- **Commutators with deformation operators.**  If the commutator with a field is in `L⁴`, it is a
limit of operators of finite rank. -/
theorem HasDeformationPart.comp_twistedJetMul_sub_mem (h : HasDeformationPart A D)
    (h' : HasDeformationPart B D') (hS : IsBoundedField e S)
    (hSq : IsTwistedField S (twistForm q) imaginaryForms (twistForm q) imaginaryForms)
    (hσ : ∀ x k a, deformationSymbol k (S x a) = S x (deformationSymbol k a))
    (hA : ∀ i, Continuous (A i)) (hB : ∀ i, Continuous (B i)) {C : ℝ≥0} (hC : IsEmbedded he q C)
    (h4 : MemLp (deformationCommutator he A B S) 4 (frameVolume e)) :
    D ∘L twistedJetMul he ht hS hSq - twistedField _ _ hS.memLp_top hSq ∘L D' ∈
      approximable (TwistedJets (twistForm q) imaginaryForms he)
        (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) := by
  obtain ⟨T, hT, hDT⟩ := h
  obtain ⟨T', hT', hDT'⟩ := h'
  have key : T ∘L twistedJetMul he ht hS hSq - twistedField _ _ hS.memLp_top hSq ∘L T' ∈
      approximable (TwistedJets (twistForm q) imaginaryForms he)
        (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) := by
    refine mem_approximable_of_memLp_four (continuous_deformationCommutator hA hB hS.contMDiff) h4
      hC fun J => ?_
    rw [sub_apply]
    filter_upwards [Lp.coeFn_sub (T (twistedJetMul he ht hS hSq J)).1
        (twistedField _ _ hS.memLp_top hSq (T' J)).1, hT (twistedJetMul he ht hS hSq J),
      coeFn_twistedJetMul he ht hS hSq J, coeFn_twistedField hS.memLp_top hSq (T' J), hT' J]
      with x h1 h2 h3 h4 h5
    refine h1.trans ?_
    rw [Pi.sub_apply, h2, h3, h4, h5, deformationCommutator_apply]
    simp only [map_add, Finset.sum_add_distrib, map_sum, hσ]
    abel
  convert add_mem key (sub_mem (mem_approximable_comp hDT (twistedJetMul he ht hS hSq))
    (comp_mem_approximable (twistedField _ _ hS.memLp_top hSq) hDT')) using 1
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  abel

end FurtherProofs.PropertyP
