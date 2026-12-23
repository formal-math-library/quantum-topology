/-
Solid tori which replace other ones in a surgery.
-/
import Canon.Lemmas.Clasper.SurgeryStage
import Canon.Lemmas.FurtherTheory.NullMove.Existence
import Canon.Lemmas.FurtherTheory.NullMove.Successive
import Canon.Lemmas.FurtherNotions.NullFission.Replace

/-!
# Replacements of solid tori

Solid tori replace other ones near them when the surgery along them has the same result, whatever
surgery is made away from them.  When the surgery along some of the solid tori gives the manifold
back, the other ones are replaced by their images.

## Main definitions and results

* `FurtherNotions.NullClaspers.IsReplacement`
* `FurtherNotions.NullClaspers.exists_clasper_of_exchange`: the image of a clasper.
-/

open Set Filter Metric TopologicalSpace Clasper
open FurtherTheory.NullMove FurtherNotions.NullFission
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.NullClaspers

/-- Surgery along no solid tori gives the manifold back. -/
theorem isFramedSurgery_id {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {ι : Type*} [IsEmpty ι] (κ ν : ι → ℝ × ℂ → M) :
    IsFramedSurgery o κ o id ν := by
  refine ⟨⟨inferInstance, isEmptyElim, isEmptyElim, isEmptyElim⟩, contMDiffOn_id, injOn_id _,
    fun p _ => o.preservesAt_id p, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, ?_,
    isEmptyElim⟩
  simp [GraphClasper.tubeCores]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The solid tori `θ` **replace** the solid tori `κ` in the set `U`: a result of the surgery along
`κ` and solid tori `μ` outside of `U` is one of the surgery along `θ` and `μ`, and nothing changes
outside of `U`. -/
def IsReplacement (o : Manifold.Orientation (𝓡 3) M) (U : Set M) {α β : Type} (κ : α → ℝ × ℂ → M)
    (θ : β → ℝ × ℂ → M) : Prop :=
  ∀ ⦃ι : Type⦄ ⦃μ : ι → ℝ × ℂ → M⦄ ⦃M' : Type⦄ [TopologicalSpace M'] [T2Space M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    ⦃o' : Manifold.Orientation (𝓡 3) M'⦄ ⦃f : M → M'⦄ ⦃ν : ι ⊕ α → ℝ × ℂ → M'⦄,
    (∀ i, ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, μ i q ∉ U) →
    IsFramedSurgery o (Sum.elim μ κ) o' f ν →
    ∃ f' ν', IsFramedSurgery o (Sum.elim μ θ) o' f' ν' ∧ ∀ p ∉ U, f' p = f p

/-- The solid tori replace themselves. -/
theorem IsReplacement.refl {U : Set M} {α : Type} {κ : α → ℝ × ℂ → M} : IsReplacement o U κ κ :=
  fun _ _ _ _ _ _ _ _ f ν _ h => ⟨f, ν, h, fun _ _ => rfl⟩

/-- Replacements one after the other. -/
theorem IsReplacement.trans {U V : Set M} {α β δ : Type} {κ : α → ℝ × ℂ → M} {θ : β → ℝ × ℂ → M}
    {ρ : δ → ℝ × ℂ → M} (h₁ : IsReplacement o U κ θ) (h₂ : IsReplacement o V θ ρ) (hV : V ⊆ U) :
    IsReplacement o U κ ρ := by
  intro ι μ M' _ _ _ _ o' f ν hμ h
  obtain ⟨f₁, ν₁, hf₁, he₁⟩ := h₁ hμ h
  obtain ⟨f₂, ν₂, hf₂, he₂⟩ := h₂ (fun i q hq hp => hμ i q hq (hV hp)) hf₁
  exact ⟨f₂, ν₂, hf₂, fun p hp => (he₂ p fun h => hp (hV h)).trans (he₁ p hp)⟩

/-- A replacement with the solid tori numbered in another way; only their values on the closed discs
matter. -/
theorem IsReplacement.of_equiv {U : Set M} {α α₁ β : Type} {κ : α → ℝ × ℂ → M}
    {κ₁ : α₁ → ℝ × ℂ → M} {θ : β → ℝ × ℂ → M} (h : IsReplacement o U κ₁ θ) (e : α₁ ≃ α)
    (hκ : ∀ x t (w : ℂ), ‖w‖ ≤ 1 → κ₁ x (t, w) = κ (e x) (t, w)) : IsReplacement o U κ θ := by
  intro ι μ M' _ _ _ _ o' f ν hμ hf
  refine h hμ (isFramedSurgery_congr (hf.reindex ((Equiv.refl ι).sumCongr e)) ?_)
  rintro (i | x) t w hw
  exacts [rfl, hκ x t w hw]

variable [T2Space M]

/-- Surgery on a clasper exists in every Hausdorff 3-manifold. -/
theorem exists_isFramedSurgery_clasper {γ : Set M} {C : GraphClasper o γ} {U : Set M}
    {κ : Fin C.numEdges × Bool → ℝ × ℂ → M} (hκ : C.IsSurgeryTube U κ) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) W)
      (_ : IsManifold (𝓡 3) ∞ W) (oW : Manifold.Orientation (𝓡 3) W) (f : M → W)
      (ν : Fin C.numEdges × Bool → ℝ × ℂ → W), IsFramedSurgery o κ oW f ν := by
  obtain ⟨c, e₀, L, T, hT, hTo⟩ := exists_tube (fun _ : Unit => hκ)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  let e : Fin c ≃ Fin C.numEdges × Bool := e₀.trans (Equiv.uniqueSigma _)
  obtain ⟨oW, hW⟩ := Manifold3.exists_isOrientedDehnSurgery o T hTo (p := fun _ => 0)
    (q := fun _ => 1) (r := fun _ => -1) (s := fun _ => 0) fun _ => by norm_num
  obtain ⟨f, ν, hf⟩ := exists_isFramedSurgery_of_isOrientedDehnSurgery hW
  refine ⟨_, _, _, inferInstance, oW, f, fun y => ν (e.symm y),
    isFramedSurgery_congr (hf.reindex e.symm) fun x t w hw => ?_⟩
  rw [hT _ t w hw]
  exact congrArg (fun y => κ y (t, w)) (e.apply_symm_apply x).symm

/-- **A clasper after an exchange.**  Let the surgery along some solid tori `κ₁` in an open part `O`
give `O` back, by a map `f` which is the identity outside a compact set.  Then the surgery along
these and the solid tori `κ'` of a clasper in `O` is replaced by the surgery along the solid tori
`f ∘ κ'` of the image of the clasper. -/
theorem exists_clasper_of_exchange [IsManifold (𝓡 3) 1 M] {γ : Set M} {O : Opens M} [Nonempty O]
    (hγ : Disjoint (O : Set M) γ) {α : Type} {κ₁ ν : α → ℝ × ℂ → O} {f : O → O}
    (hf : IsFramedSurgery (o.restrictOpens O) κ₁ (o.restrictOpens O) f ν) {S : Set O}
    (hS : IsCompact S) (hfS : ∀ p ∉ S, f p = p) {G : GraphClasper (o.restrictOpens O) (∅ : Set O)}
    {U : Set O} {κ' : Fin G.numEdges × Bool → ℝ × ℂ → O} (hT : G.IsSurgeryTube U κ')
    (hav : ∀ x t (w : ℂ), ‖w‖ ≤ 1 → κ₁ x (t, w) ∉ U) :
    ∃ (C : GraphClasper o γ) (e : Fin C.numEdges × Bool ≃ Fin G.numEdges × Bool),
      C.IsSurgeryTube ((fun p => (f p : M)) '' U) (fun x q => (f (κ' (e x) q) : M)) ∧
        C.carrier = (fun p => (f p : M)) '' G.carrier ∧ C.numDiskLeaves = G.numDiskLeaves ∧
        C.numNodes = G.numNodes ∧
        IsReplacement o O (Sum.elim (fun x q => (κ₁ x q : M)) fun x q => (κ' x q : M))
          fun x q => (f (κ' (e x) q) : M) := by
  have hopen : IsOpen (GraphClasper.tubeCores κ₁)ᶜ := hf.1.isCompact_tubeCores.isClosed.isOpen_compl
  have hU : U ⊆ (GraphClasper.tubeCores κ₁)ᶜ := fun p hp hm => by
    obtain ⟨x, t, rfl⟩ := mem_iUnion.1 hm
    exact hav x t 0 (by simp) hp
  have hfs : ∀ p ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f p := fun p hp =>
    hf.2.1.contMDiffAt (hopen.mem_nhds (hU hp))
  have hfi : InjOn f U := hf.2.2.1.mono hU
  have hfo : ∀ p ∈ U, (o.restrictOpens O).PreservesAt (o.restrictOpens O) f p := fun p hp =>
    hf.2.2.2.1 p (hU hp)
  have hint : ∀ p : M, p ∈ (𝓡 3).interior M := fun p => by
    rw [ModelWithCorners.interior_eq_univ]; trivial
  have hint' : ∀ p : O, p ∈ (𝓡 3).interior O := fun p => by
    rw [ModelWithCorners.interior_eq_univ]; trivial
  have hv : ∀ p : O, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (Subtype.val : O → M) p := contMDiff_subtype_val
  -- the image in the open part, and the result `W` of the surgery on it
  have hT₀ := hT.mapOn (o' := o.restrictOpens O) (γ' := (∅ : Set O)) (hj := hfs) (hinj := hfi)
    (hor := hfo) (hint := fun p _ => hint' (f p)) (hγ := fun p _ => Iff.rfl) subset_rfl
  obtain ⟨W, _, _, _, oW, ψ, σ, h₂⟩ := exists_isFramedSurgery_clasper hT₀
  have h₁ := isFramedSurgery_sumElim hT.isFramedTubes (fun x y q q' hq hq' h =>
    hav x q.1 q.2 hq (Set.mem_of_eq_of_mem h (hT.apply_mem y q'.1 hq'))) hf h₂
  have hj : ∀ p ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun p => (f p : M)) p := fun p hp =>
    (hv _).comp p (hfs p hp)
  have hor : ∀ p ∈ U, (o.restrictOpens O).PreservesAt o (fun p => (f p : M)) p := fun p hp =>
    Manifold.Orientation.PreservesAt.comp (o.restrictOpens_preserves O (f p)) (hfo p hp)
      ((hv _).mdifferentiableAt (by simp)) ((hfs p hp).mdifferentiableAt (by simp))
  have hT₁ := hT.mapOn (o' := o) (γ' := γ) (hj := hj) (hinj := Subtype.val_injective.injOn.comp hfi
    (mapsTo_univ _ _)) (hor := hor) (hint := fun p _ => hint (f p)) (hγ := fun p _ =>
      iff_of_false (fun h => disjoint_left.1 hγ (f p).2 h) (notMem_empty p)) subset_rfl
  refine ⟨_, Equiv.refl _, hT₁, GraphClasper.carrier_mapOn _ _ _ _ _ _ _, rfl, rfl, ?_⟩
  intro ι μ M' _ _ _ _ o' F ν' hμ h
  have he : (Sum.elim (fun x q => (κ₁ x q : M)) fun x q => (κ' x q : M)) =
      fun x => Subtype.val ∘ Sum.elim κ₁ κ' x := by
    funext x
    rcases x with x | x <;> rfl
  exact exists_isFramedSurgery_replace (O := O) hμ hT₁.isFramedTubes h₁ h₂
    (mem_cocompact.2 ⟨S, hS, fun p hp => congrArg ψ (hfS p hp).symm⟩) (he ▸ h)

end FurtherNotions.NullClaspers

end
