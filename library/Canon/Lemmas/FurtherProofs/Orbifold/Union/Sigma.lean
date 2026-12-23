/-
Disjoint unions of closed orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Agree

/-!
# Disjoint unions of orbifolds

The disjoint union of finitely many closed orbifolds with bundles is an orbifold with a bundle.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_sigma`
-/

open scoped Manifold Topology Quaternion
open Set Filter Function Topology TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {n : ℕ}

/-- A closed space which consists of finitely many orbifolds with bundles. -/
private theorem exists_agreesAt_of_isOpenEmbedding {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, Nonempty (X i)] [∀ i, TopologicalSpace (X i)] [∀ i, OrbifoldSpace I (X i)]
    {T : ∀ i, MetricFrame I (X i) n} (F : ∀ i, QuaternionBundle (T i)) {Z : Type*} [Nonempty Z]
    [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] {f : ∀ i, X i → Z}
    (hf : ∀ i, IsOpenEmbedding (f i)) (hf' : ∀ i, IsClosed (range (f i)))
    (hd : Pairwise (onFun Disjoint fun i => range (f i))) (hZ : ∀ z, ∃ i, z ∈ range (f i)) :
    ∃ (_ : OrbifoldSpace I Z) (T₀ : MetricFrame I Z n) (F₀ : QuaternionBundle T₀),
      ∀ i x, (F i).AgreesAt F₀.toMetricBundle (f i) x := by
  induction ι using Finite.induction_empty_option generalizing Z with
  | of_equiv e h =>
    obtain ⟨O, T₀, F₀, h1⟩ := h (fun a => F (e a)) (fun a => hf (e a)) (fun a => hf' (e a))
      (hd.comp_of_injective e.injective) fun z => (hZ z).imp' e.symm fun i hi => by
        rwa [e.apply_symm_apply]
    exact ⟨O, T₀, F₀, e.surjective.forall.2 h1⟩
  | h_empty => exact (hZ (Classical.arbitrary Z)).elim fun i _ => i.elim
  | h_option h =>
    have := (hf none).isEmbedding.t2Space
    let a := (hf none).toOpenPartialHomeomorph (f none)
    have ha : range (f none) = a.target := by simp [a]
    let O : Opens Z := ⟨(range (f none))ᶜ, (hf' none).isOpen_compl⟩
    have hO (a) (x : X (some a)) : f (some a) x ∈ O := fun h1 =>
      disjoint_left.1 (hd (Option.some_ne_none a)) (mem_range_self x) h1
    cases isEmpty_or_nonempty O with
    | inl hO' =>
      have h1 : a.target = univ := ha.symm.trans (compl_empty_iff.1 (isEmpty_coe_sort.1 hO'))
      obtain ⟨O, T₀, F₀, h2, -⟩ := QuaternionBundle.exists_agreesAlong_of_nonempty (F := F none)
        (F' := F none) (a := a) (a' := a) univ_nonempty univ_nonempty
        (by rw [h1, union_univ]) (.of_forall fun x _ => ((MetricBundle.AgreesAlong.refl
          (F none).toMetricBundle).agreesAt (mem_univ x)).congr
            (.of_forall fun y => a.left_inv (mem_univ y)))
      exact ⟨O, T₀, F₀, Option.rec (fun x => h2.agreesAt (mem_univ x)) fun a x =>
        (hO'.false ⟨_, hO a x⟩).elim⟩
    | inr hO' =>
      have : CompactSpace O :=
        isCompact_iff_compactSpace.1 (hf none).isOpen_range.isClosed_compl.isCompact
      let g (a) (x : X (some a)) : O := ⟨_, hO a x⟩
      have hg (a) : range (g a) = (↑) ⁻¹' range (f (some a)) := by
        ext z
        simp [g, Subtype.ext_iff]
      obtain ⟨O₁, T₁, F₁, h1⟩ := h (fun a => F (some a)) (f := g)
        (fun a => .of_comp _ O.isOpenEmbedding' (hf (some a)))
        (fun a => hg a ▸ (hf' (some a)).preimage continuous_subtype_val) (fun a b hab => by
          simpa only [onFun, hg] using (hd ((Option.some_injective _).ne hab)).preimage _)
        fun z => by
          obtain ⟨i, hi⟩ := hZ z
          cases i with
          | none => exact (z.2 hi).elim
          | some a => exact ⟨a, hg a ▸ hi⟩
      obtain ⟨O₀, T₀, F₀, h2, h3⟩ := QuaternionBundle.exists_agreesAlong_of_nonempty (F := F none)
        (F' := F₁) (a := a) (a' := O.openPartialHomeomorphSubtypeCoe hO') univ_nonempty
        univ_nonempty (by simp [← ha, O]) (.of_forall fun x hx => by
          have h2 : (x : Z) ∈ a.target := by simpa using hx
          exact (x.2 (ha ▸ h2)).elim)
      exact ⟨O₀, T₀, F₀, Option.rec (fun x => h2.agreesAt (mem_univ x)) fun a x =>
        (h3.agreesAt (mem_univ (g a x))).comp (h1 a x)⟩

/-- **Disjoint unions** of finitely many closed orbifolds with bundles. -/
theorem QuaternionBundle.exists_sigma {ι : Type*} [Finite ι] [Nonempty ι] {X : ι → Type*}
    [∀ i, Nonempty (X i)] [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, OrbifoldSpace I (X i)] {T : ∀ i, MetricFrame I (X i) n}
    (F : ∀ i, QuaternionBundle (T i)) :
    ∃ (_ : OrbifoldSpace I (Σ i, X i)) (T₀ : MetricFrame I (Σ i, X i) n)
      (F₀ : QuaternionBundle T₀), ∀ i x, (F i).AgreesAt F₀.toMetricBundle (Sigma.mk i) x := by
  have : Nonempty (Σ i, X i) := ⟨⟨Classical.arbitrary ι, Classical.arbitrary _⟩⟩
  refine exists_agreesAt_of_isOpenEmbedding F (fun _ => .sigmaMk)
    (fun _ => isClosedMap_sigmaMk.isClosed_range) (fun i j hij => disjoint_left.2 fun z => ?_)
      fun z => ⟨z.1, z.2, rfl⟩
  rintro ⟨x, rfl⟩ ⟨y, hy⟩
  exact hij (congrArg Sigma.fst hy).symm

end FurtherProofs.Orbifold
