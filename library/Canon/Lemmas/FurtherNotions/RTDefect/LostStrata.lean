/-
Isomorphic labellings of one complex have the same strata of a label.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.SupportSegment
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Closeds

/-!
# Labellings that lose strata

If some strata of a label `x` of a labelled complex get other labels and nothing else changes, the
result is not isomorphic to the complex: there are finitely many strata, and fewer than before.

## Main results

* `FurtherNotions.RTDefect.label_eq_of_iso`: a relabelling that loses whole strata of the label `x` and
  gives an isomorphic complex loses none.
-/

noncomputable section

open Finset Topology TopologicalSpace

universe u

namespace FurtherNotions.RTDefect

open DefectTQFT StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- An open embedding with closed range of a space with finitely many clopen sets in itself is
onto. -/
theorem surjective_of_isOpenEmbedding {X : Type*} [TopologicalSpace X] [Finite (Clopens X)]
    {g : X → X} (hg : IsOpenEmbedding g) (hc : IsClosed (Set.range g)) : Function.Surjective g := by
  let φ : Clopens X → Clopens X := fun A => ⟨g '' A,
    (⟨hg.isEmbedding, hc⟩ : IsClosedEmbedding g).isClosedMap _ A.isClopen.1,
    hg.isOpenMap _ A.isClopen.2⟩
  have hφ : Function.Injective φ := fun A B h => SetLike.coe_injective
    (hg.injective.image_injective (congrArg (fun C : Clopens X => (C : Set X)) h))
  obtain ⟨A, hA⟩ := Finite.injective_iff_surjective.1 hφ ⊤
  intro x
  obtain ⟨y, -, hy⟩ : x ∈ g '' A := (congrArg (fun C : Clopens X => x ∈ (C : Set X)) hA).mpr trivial
  exact ⟨y, hy⟩

/-- The points of the strata with the label `x`. -/
abbrev Stratum (K : StratifiedComplex L c) (x : Σ i, L i) : Type :=
  {z : K.Space // K.labelAt z = some x}

/-- A property of the simplices labelled `x` that passes to faces and cofaces labelled `x` cuts out
a clopen set of points. -/
theorem isClopen_setOf_support {K : StratifiedComplex L c} {x : Σ i, L i} {p : Finset ℕ → Prop}
    (hp : ∀ s t, s ⊆ t → K.label s = some x → K.label t = some x → (p s ↔ p t)) :
    IsClopen {z : Stratum K x | p (K.support z.1.1)} := by
  have h : IsLocallyConstant fun z : Stratum K x => p (K.support z.1.1) := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun z => ?_
    have h1 : ∀ᶠ w : Stratum K x in 𝓝 z, ∀ v ∈ K.support z.1.1, w.1.1 v ≠ 0 := by
      refine (Filter.eventually_all_finset _).2 fun v hv => ?_
      exact ((continuous_apply v).comp
        (continuous_subtype_val.comp continuous_subtype_val)).continuousAt.eventually_ne
          (mem_filter.1 hv).2
    filter_upwards [h1] with w hw
    exact propext (hp _ _ (fun v hv => mem_filter.2 ⟨(mem_filter.1 hv).1, hw v hv⟩) z.2 w.2).symm
  have h2 : {z : Stratum K x | p (K.support z.1.1)} =
      (fun z : Stratum K x => p (K.support z.1.1)) ⁻¹' {True} := by
    ext z
    simp
  exact h2 ▸ h.isClopen_fiber True

/-- The strata of one label have finitely many clopen sets of points. -/
instance finite_clopens (K : StratifiedComplex L c) (x : Σ i, L i) :
    Finite (Clopens (Stratum K x)) := by
  have : Finite K.faces := K.finite_faces.to_subtype
  have key : ∀ (A : Clopens (Stratum K x)) (z w : Stratum K x),
      K.support z.1.1 = K.support w.1.1 → z ∈ A → w ∈ A := by
    intro A z w hzw hz
    obtain ⟨γ, hγ, h0, h1, hs⟩ := exists_segment_of_support_subset (K := K) hzw.le
    have hlab : ∀ τ, K.labelAt (γ τ) = some x := fun τ => by
      by_cases hτ : τ = 0
      · rw [hτ, h0]
        exact z.2
      · exact (congrArg K.label (hs τ hτ)).trans w.2
    let δ : unitInterval → Stratum K x := fun τ => ⟨γ τ, hlab τ⟩
    have h := (A.isClopen.preimage (hγ.subtype_mk hlab : Continuous δ)).eq_univ
      ⟨0, (congrArg (· ∈ A) (Subtype.ext h0 : δ 0 = z)).mpr hz⟩
    exact (congrArg (· ∈ A) (Subtype.ext h1 : δ 1 = w)).mp (Set.eq_univ_iff_forall.1 h 1 :)
  refine Finite.of_injective
    (fun A : Clopens (Stratum K x) => {s : K.faces | ∃ z ∈ A, K.support z.1.1 = s.1})
    fun A B h => SetLike.ext fun z => ?_
  have h' := Set.ext_iff.1 h ⟨K.support z.1.1, z.1.2.2.2.1⟩
  exact ⟨fun hz => let ⟨w, hw, he⟩ := h'.1 ⟨z, hz, rfl⟩; key B w z he hw,
    fun hz => let ⟨w, hw, he⟩ := h'.2 ⟨z, hz, rfl⟩; key A w z he hw⟩

/-- A relabelling of a complex that only takes away strata of the label `x`, whole ones, and gives
an isomorphic complex takes away none. -/
theorem label_eq_of_iso {K K' : StratifiedComplex L c} {x : Σ i, L i} (e : Iso K K')
    (hf : K'.faces = K.faces) (hx : ∀ s, K'.label s = some x → K.label s = some x)
    (hc : ∀ s t, s ⊆ t → K.label s = some x → K.label t = some x →
      (K'.label s = some x ↔ K'.label t = some x))
    {s : Finset ℕ} (hs : K.label s = some x) : K'.label s = some x := by
  have hv : K'.vertexFinset = K.vertexFinset := by
    ext v
    exact K'.finite_vertices.mem_toFinset.trans
      ((Set.ext_iff.1 hf {v}).trans K.finite_vertices.mem_toFinset.symm)
  have hsupp : ∀ y, K'.support y = K.support y := fun y => by rw [support, support, hv]
  have hpts : K'.points = K.points := by
    ext y
    simp only [points, hv, hsupp, hf]
  have hclop := isClopen_setOf_support (K := K) (x := x) (p := fun s => K'.label s = some x) hc
  have hl : ∀ y : K'.Space, K'.labelAt y = K'.label (K.support y.1) := fun y => by
    rw [labelAt, hsupp]
  let h : Stratum K x ≃ₜ {z : Stratum K x | K'.label (K.support z.1.1) = some x} :=
    { toFun := fun z => ⟨⟨⟨(e.toHomeomorph z.1).1, (Set.ext_iff.1 hpts _).1 (e.toHomeomorph z.1).2⟩,
          hx _ ((hl _).symm.trans ((e.labelAt_eq z.1).trans z.2))⟩,
        (hl _).symm.trans ((e.labelAt_eq z.1).trans z.2)⟩
      invFun := fun z => ⟨e.toHomeomorph.symm ⟨z.1.1.1, (Set.ext_iff.1 hpts _).2 z.1.1.2⟩, by
        rw [← e.labelAt_eq, Homeomorph.apply_symm_apply, hl]
        exact z.2⟩
      left_inv := fun z => Subtype.ext (e.toHomeomorph.symm_apply_apply _)
      right_inv := fun z => Subtype.ext (Subtype.ext (Subtype.ext
        (show (e.toHomeomorph (e.toHomeomorph.symm _)).1 = _ by
          rw [Homeomorph.apply_symm_apply])))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hsurj := surjective_of_isOpenEmbedding
    (hclop.2.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding) (by
      rw [Set.range_comp, h.surjective.range_eq, Set.image_univ, Subtype.range_coe]
      exact hclop.1)
  obtain ⟨z, hz⟩ := exists_support_eq (P := K) (s := s) (by rw [mem_faces, hs]; rfl)
  obtain ⟨w, hw⟩ := hsurj ⟨z, by rw [labelAt, hz, hs]⟩
  have h1 := (h w).2
  rw [show (h w).1 = _ from hw] at h1
  exact (congrArg K'.label hz).symm.trans h1

end FurtherNotions.RTDefect

end
