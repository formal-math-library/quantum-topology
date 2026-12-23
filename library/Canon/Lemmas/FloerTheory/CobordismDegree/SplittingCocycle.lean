/-
Classes of first cohomology of a space with a Heegaard splitting, off a subset of one handlebody.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.CocycleExtension
import Canon.Lemmas.FloerAnalysis.BDC.SplittingGlue

/-!
# Gluing classes of first cohomology along a Heegaard surface

Let a subset `T` of a space with a Heegaard splitting have its closure off the lower handlebody,
like the tubes of a link in the upper one.  Classes of first cohomology of the lower handlebody and
of the upper one without `T`, which agree on the Heegaard surface, glue over the complement of `T`.

## Main results

* `FloerTheory.CobordismDegree.exists_map_eq_of_splitting`.
-/

open AlgebraicTopology Manifold3 Set Function
open scoped unitInterval

noncomputable section

namespace FloerTheory.CobordismDegree

variable {M G : Type} [TopologicalSpace M] [T2Space M] [AddCommGroup G] {g : ℕ} {H₁ H₂ T : Set M}

/-- **Gluing along a Heegaard surface**, off a subset of the upper handlebody. -/
theorem exists_map_eq_of_splitting (h : IsHeegaardSplitting g H₁ H₂)
    (hT : Disjoint (closure T) H₁) (hH : H₁ ⊆ Tᶜ) (hS : H₁ ∩ H₂ ⊆ H₂ \ T)
    {a : singularCohomologyB ℤ ↥H₁ G 1} {b : singularCohomologyB ℤ ↥(H₂ \ T) G 1}
    (hab : singularCohomologyB.map ℤ G 1 (.inclusion inter_subset_left) a =
      singularCohomologyB.map ℤ G 1 (.inclusion hS) b) :
    ∃ x : singularCohomologyB ℤ ↥Tᶜ G 1, singularCohomologyB.map ℤ G 1 (.inclusion hH) x = a := by
  classical
  obtain ⟨U₁, D₁, hU₁, hH₁, hD₁0, hD₁1, hD₁fix, hD₁2⟩ := FloerAnalysis.BDC.exists_deformation_fst h
  obtain ⟨U₂, D₂, hU₂, hH₂, hD₂0, hD₂1, hD₂fix, hD₂2⟩ :=
    FloerAnalysis.BDC.exists_deformation_fst h.symm
  have hcov : ∀ x, x ∈ H₁ ∨ x ∈ H₂ := fun x => h.union_eq_univ.symm.subset (mem_univ x)
  -- the points which stay off `T`
  let W : Set ↥U₁ := {y | ∀ t, D₁ (t, y) ∉ closure T}
  have hW : IsOpen W := by
    have h1 : IsClosed (Prod.snd '' (D₁ ⁻¹' closure T)) :=
      isClosedMap_snd_of_compactSpace _ (isClosed_closure.preimage D₁.continuous)
    convert h1.isOpen_compl using 1
    ext y
    simp [W]
  let U : Set ↥Tᶜ := {x | ∃ hx : (x : M) ∈ U₁, ⟨x, hx⟩ ∈ W}
  let V : Set ↥Tᶜ := {x | (x : M) ∈ U₂}
  have hU : IsOpen U := by
    have h1 := (hU₁.isOpenMap_subtype_val W hW).preimage
      (continuous_subtype_val : Continuous (Subtype.val : ↥Tᶜ → M))
    convert h1 using 1
    ext x
    simp [U]
  have hV : IsOpen V := hU₂.preimage continuous_subtype_val
  have hHU : ∀ x : ↥Tᶜ, (x : M) ∈ H₁ → x ∈ U := fun x hx => ⟨hH₁ hx, fun t => by
    rw [hD₁fix t ⟨x, hH₁ hx⟩ hx]
    exact fun hc => disjoint_left.1 hT hc hx⟩
  have hUV : U ∪ V = univ := eq_univ_of_forall fun x => (hcov x).imp (hHU x) fun hx => hH₂ hx
  have hoff : ∀ x : ↥V, D₂ (1, ⟨x, x.2⟩) ∉ T := fun x hx => by
    rcases hcov (x : ↥Tᶜ) with h1 | h2
    · exact disjoint_left.1 hT (subset_closure hx) (hD₂2 1 _ h1)
    · rw [hD₂fix 1 _ h2] at hx
      exact x.1.2 hx
  let r : C(U, ↥H₁) := ⟨fun x => ⟨D₁ (1, ⟨x, x.2.1⟩), hD₁1 _⟩, by fun_prop⟩
  let s : C(V, ↥(H₂ \ T)) := ⟨fun x => ⟨D₂ (1, ⟨x, x.2⟩), hD₂1 _, hoff x⟩, by fun_prop⟩
  let i₁ : C(↥(U ∩ V), ↥U₁) := ⟨fun x => ⟨x.1, x.2.1.1⟩, by fun_prop⟩
  let i₂ : C(↥(U ∩ V), ↥U₂) := ⟨fun x => ⟨x.1, x.2.2⟩, by fun_prop⟩
  have hglue : ∀ {f₁ f₂ : C(I × ↥(U ∩ V), M)},
      (∀ z, (z.2 : M) ∈ H₁ → (z.2 : M) ∈ H₂ → f₁ z = f₂ z) →
        Continuous fun z => if (z.2 : M) ∈ H₁ then f₁ z else f₂ z := fun {f₁ f₂} hf => by
    have hc : Continuous fun z : I × ↥(U ∩ V) => (z.2 : M) := by fun_prop
    refine continuous_if (fun z hz => hf z ?_ ?_) f₁.continuous.continuousOn
      f₂.continuous.continuousOn
    · exact (h.isClosed_fst.preimage hc).closure_subset (frontier_subset_closure hz)
    · rw [← frontier_compl] at hz
      exact closure_minimal (fun y hy => (hcov (y.2 : M)).resolve_left hy)
        (h.isClosed_snd.preimage hc) (frontier_subset_closure hz)
  let F₁ : C(I × ↥(U ∩ V), M) := D₁.comp ((ContinuousMap.id I).prodMap i₁)
  let F₂ : C(I × ↥(U ∩ V), M) := D₂.comp ((ContinuousMap.id I).prodMap i₂)
  let one : C(I × ↥(U ∩ V), I × ↥(U ∩ V)) := (ContinuousMap.const _ 1).prodMk .snd
  have hF : ∀ s t (x : ↥(U ∩ V)), (x : M) ∈ H₁ → (x : M) ∈ H₂ → F₂ (s, x) = F₁ (t, x) :=
    fun s t x h1 h2 => (hD₂fix s (i₂ x) h2).trans (hD₁fix t (i₁ x) h1).symm
  have hQ₁ : ∀ z : I × ↥(U ∩ V), (if (z.2 : M) ∈ H₁ then F₂ z else F₁ (one z)) ∈ H₁ := fun z => by
    split_ifs with hz
    exacts [hD₂2 _ _ hz, hD₁1 _]
  have hQ₂ : ∀ z : I × ↥(U ∩ V), (if (z.2 : M) ∈ H₁ then F₂ (one z) else F₁ z) ∈ H₂ \ T :=
    fun z => by
      split_ifs with hz
      exacts [⟨hD₂1 _, hoff ⟨z.2.1, z.2.2.2⟩⟩, ⟨hD₁2 _ (i₁ z.2) ((hcov (z.2 : M)).resolve_left hz),
        fun hc => z.2.2.1.2 _ (subset_closure hc)⟩]
  let Q₁ : C(I × ↥(U ∩ V), ↥H₁) :=
    ⟨fun z => ⟨_, hQ₁ z⟩, (hglue (f₁ := F₂) (f₂ := F₁.comp one) fun z => hF _ _ _).subtype_mk hQ₁⟩
  let Q₂ : C(I × ↥(U ∩ V), ↥(H₂ \ T)) :=
    ⟨fun z => ⟨_, hQ₂ z⟩, (hglue (f₁ := F₂.comp one) (f₂ := F₁) fun z => hF _ _ _).subtype_mk hQ₂⟩
  let p : C(↥(U ∩ V), ↥(H₁ ∩ H₂)) :=
    ⟨fun x => ⟨Q₁ (1, x), (Q₁ (1, x)).2, by
      show (if (x : M) ∈ H₁ then F₂ (1, x) else F₁ (1, x)) ∈ H₂
      split_ifs with hx
      exacts [hD₂1 _, hD₁2 _ _ ((hcov (x : M)).resolve_left hx)]⟩, by fun_prop⟩
  have hr : (r.comp (.inclusion inter_subset_left)).Homotopic
      ((ContinuousMap.inclusion inter_subset_left).comp p) := ⟨{
    toContinuousMap := Q₁
    map_zero_left := fun x => Subtype.ext (by
      show (if (x : M) ∈ H₁ then F₂ (0, x) else F₁ (1, x)) = F₁ (1, x)
      split_ifs with hx
      exacts [(hD₂0 _).trans (hD₁fix 1 (i₁ x) hx).symm, rfl])
    map_one_left := fun x => rfl }⟩
  have hs : (s.comp (.inclusion inter_subset_right)).Homotopic
      ((ContinuousMap.inclusion hS).comp p) := ⟨{
    toContinuousMap := Q₂
    map_zero_left := fun x => Subtype.ext (by
      show (if (x : M) ∈ H₁ then F₂ (1, x) else F₁ (0, x)) = F₂ (1, x)
      split_ifs with hx
      exacts [rfl, (hD₁0 _).trans (hD₂fix 1 (i₂ x) ((hcov (x : M)).resolve_left hx)).symm])
    map_one_left := fun x => rfl }⟩
  obtain ⟨x, hx⟩ := exists_map_eq_of_retractions hU hV hUV r s hr hs hab
  let k : C(↥H₁, ↥U) := ⟨fun x => ⟨⟨x, hH x.2⟩, hHU _ x.2⟩, by fun_prop⟩
  have hk : r.comp k = .id _ := ContinuousMap.ext fun x => Subtype.ext (hD₁fix 1 _ x.2)
  refine ⟨x, ?_⟩
  rw [show ContinuousMap.inclusion hH =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, ↥Tᶜ)).comp k from rfl,
    singularCohomologyB.map_comp, LinearMap.comp_apply, hx, ← LinearMap.comp_apply,
    ← singularCohomologyB.map_comp, hk, singularCohomologyB.map_id, LinearMap.id_apply]

end FloerTheory.CobordismDegree
