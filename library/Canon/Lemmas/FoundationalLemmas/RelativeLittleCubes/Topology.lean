import Canon.Lemmas.AlgebraicTopology.RelativeLittleCubes
import Canon.Lemmas.Topology.CocountableSetNat
import Mathlib.Tactic.Linarith

/-!
# The topology of the space of labelled little cubes

* A little interval slides continuously, in the tuples of cubes and in `C₁ℝ`.
* The class of one cube with a varying label need not depend continuously on the label when the
  labels do not form a compactly coherent space: this separates the compactly generated topology
  of the products `𝒞ₙ(j) × Xʲ` from the product topology.
* The cubes with the base point as their label do not matter for membership in `Eₙ(X, A)`,
  whether or not the base point lies in `A`.
-/

open RelLittleCubes Topology

namespace FoundationalLemmas.RelativeLittleCubes

/-- A little interval of length `1 / 2` slides continuously from the left end of `(0, 1)` to the
right end, and so does its class with a fixed label in `C₁ℝ`; the positions are all different. -/
theorem exists_slide :
    ∃ γ : Set.Icc (0 : ℝ) (1 / 2) → Config 1 1, Continuous γ ∧ Function.Injective γ ∧
      (∀ t, ((γ t).1 0).image = Set.univ.pi fun _ => Set.Ioo (t : ℝ) ((t : ℝ) + 1 / 2)) ∧
      Continuous fun t => FreeSpace.mk (0 : ℝ) (γ t) ![1] := by
  have h (t : Set.Icc (0 : ℝ) (1 / 2)) : ∀ (_ : Fin 1) (_ : Fin 1),
      (0 : ℝ) ≤ t ∧ (t : ℝ) < t + 1 / 2 ∧ (t : ℝ) + 1 / 2 ≤ 1 := fun _ _ =>
    ⟨t.2.1, by linarith, by linarith [t.2.2]⟩
  let γ (t : Set.Icc (0 : ℝ) (1 / 2)) : Config 1 1 :=
    Config.ofCorners (fun _ _ => (t : ℝ)) (fun _ _ => (t : ℝ) + 1 / 2) (h t)
      fun r s hrs => (hrs (Subsingleton.elim r s)).elim
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk (continuous_pi fun _ => Continuous.subtype_mk ?_ _) _
    fun_prop
  refine ⟨γ, hγ, fun s t hst => ?_, fun t => Cube.image_ofCorners _ _ (h t 0),
    FreeSpace.continuous_mk_of_compactlyCoherent hγ continuous_const⟩
  exact Subtype.ext (congrFun (congrArg (fun c : Config 1 1 => (c.1 0).1.2) hst) 0)

attribute [local instance] CocountableSetNat.topology

/-- For labels in the uncountable set of sets of natural numbers with the cocountable topology
the class of one cube does not depend continuously on its label. In the product topology of
`𝒞ₙ(1) × X` it would. -/
theorem not_continuous_mk_label {n : ℕ} (c : Config n 1) :
    ¬ Continuous fun x : Set (ULift.{0} ℕ) =>
      FreeSpace.mk (Set.univ : Set (ULift.{0} ℕ)) c fun _ => x := by
  intro hf
  let x₀ : Set (ULift.{0} ℕ) := Set.univ
  have h0 : x₀ ≠ ∅ := Set.univ_nonempty.ne_empty
  let S : Set (FreeSpace n x₀) := {z | ∀ a ∈ z.support, a.2 ≠ ∅}
  have hS : IsClosed S := by
    refine FreeSpace.isClosed_iff.2 fun j => CompactCoherentification.isClosed_iff.2 fun K hK => ?_
    have hfin : ∀ r : Fin j, ((fun p : Config n j × (Fin j → Set (ULift.{0} ℕ)) => p.2 r) '' K \
        {∅}).Finite := fun r =>
      (CocountableSetNat.finite_of_isCompact
        (hK.image ((continuous_apply r).comp continuous_snd))).sdiff
    have e : (Subtype.val : K → Config n j × (Fin j → Set (ULift.{0} ℕ))) ⁻¹'
        {p | FreeSpace.mk x₀ p.1 p.2 ∈ S} =
        ⋂ r : Fin j, (fun p : K => p.1.2 r) ⁻¹'
          ((fun p : Config n j × (Fin j → Set (ULift.{0} ℕ)) => p.2 r) '' K \ {∅}) := by
      ext ⟨p, hp⟩
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_sdiff,
        Set.mem_singleton_iff, FreeSpace.mem_support_mk]
      refine ⟨fun h r => ⟨⟨p, hp, rfl⟩, fun hr => ?_⟩, fun h a => ?_⟩
      · exact h (p.1.1 r, p.2 r) ⟨r, rfl, rfl, fun hx => h0 (hx.symm.trans hr)⟩ hr
      · rintro ⟨r, -, hr, -⟩
        exact hr ▸ (h r).2
    change IsClosed ((Subtype.val : K → _) ⁻¹' {p | FreeSpace.mk x₀ p.1 p.2 ∈ S})
    rw [e]
    exact isClosed_iInter fun r =>
      (CocountableSetNat.isClosed_of_countable (hfin r).countable).preimage
        ((continuous_apply r).comp (continuous_snd.comp continuous_subtype_val))
  have hpre : IsClosed ({∅}ᶜ : Set (Set (ULift.{0} ℕ))) := by
    convert hS.preimage hf using 1
    ext x
    simp only [S, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_preimage]
    refine ⟨fun hx a => ?_, fun h hx =>
      h (c.1 0, x) ⟨0, rfl, rfl, fun e => h0 (e.symm.trans hx)⟩ hx⟩
    rintro ⟨i, -, hr, -⟩
    exact hr ▸ hx
  have hopen : IsOpen ({∅} : Set (Set (ULift.{0} ℕ))) := isClosed_compl_iff.1 hpre
  rcases hopen with h | h
  · exact Set.singleton_ne_empty _ h
  · have hu : (Set.univ : Set (Set (ULift.{0} ℕ))).Countable := by
      rw [← Set.compl_union_self {∅}]
      exact h.union (Set.countable_singleton _)
    have := Set.countable_univ_iff.1 hu
    obtain ⟨g, hg⟩ := exists_surjective_nat (Set (ULift.{0} ℕ))
    exact Function.cantor_surjective (g ∘ ULift.down) (hg.comp ULift.down_surjective)

/-- Only the cubes with labels other than the base point matter for `Eₙ(X, A)`: the condition
may be asked of them alone, for every subset `A`. -/
theorem carrier_eq_setOf_reduced {n : ℕ} [NeZero n] {X : Type*} (x₀ : X) (A : Set X) :
    carrier n x₀ A = {z | ∃ (j : ℕ) (c : Config n j) (y : Fin j → X), FreeSpace.mk x₀ c y = z ∧
      ∀ r s, s ≠ r → y r ∉ A → y r ≠ x₀ → y s ≠ x₀ → Disjoint (c.1 r).shadow (c.1 s).image} := by
  ext z
  constructor
  · rintro ⟨j, c, y, hz, h⟩
    exact ⟨j, c, y, hz, fun r s hsr hr _ _ => h r s hsr hr⟩
  · rintro ⟨j, c, y, rfl, h⟩
    obtain ⟨k, f, hf, h1, h2⟩ := FreeSpace.exists_reduced x₀ c y
    rw [← h1]
    exact mk_mem_carrier _ _ fun r s hsr hr =>
      h (f r) (f s) (fun e => hsr (hf e)) hr (h2 r) (h2 s)

end FoundationalLemmas.RelativeLittleCubes
