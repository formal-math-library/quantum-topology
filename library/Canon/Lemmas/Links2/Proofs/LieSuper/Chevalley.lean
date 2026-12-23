import Canon.Lemmas.Links2.Proofs.LieSuper.Subalgebra
import Canon.Published2.LieSuper.Chevalley

/-!
# Chevalley generators of a Lie superalgebra

The classification of the simple Lie superalgebras with a nondegenerate Killing form describes them
by Chevalley generators with an invertible matrix, `LieSuperalgebraB.CartanDatum`. They are compared
with the official notions of `Canon.Published2.LieSuper.Chevalley`.

## Main results

* `Published2.Links.LieSuper.exists_cartanDatum_iff`: the data of the proofs are the official
  Chevalley generators whose Cartan matrix is invertible.
* `Published2.Links.LieSuper.hasGram_iff`: their Gram matrices are the official symmetrisations of
  the Cartan matrix.
-/

namespace Published2.Links.LieSuper

variable {K L ι : Type*} [Field K] [AddCommGroup L] [Module K L] {g : LieSuperalgebraB K L}
  [Fintype ι] [DecidableEq ι]

/-- **The data of the proofs are the official Chevalley generators whose Cartan matrix is
invertible.** -/
theorem exists_cartanDatum_iff {A : Matrix ι ι K} {p : ι → ZMod 2} {e f h : ι → L} :
    (∃ d : g.CartanDatum ι, d.A = A ∧ d.p = p ∧ d.e = e ∧ d.f = f ∧ d.h = h) ↔
      Published2.LieSuper.IsChevalleySystem g A p e f h ∧ A.det ≠ 0 := by
  have hhom : ∀ {e f : ι → L}, (∀ i, e i ∈ g.part (p i)) → (∀ i, f i ∈ g.part (p i)) →
      g.lieSpan (Set.range e ∪ Set.range f) =
        Published2.LieSuper.generatedSubalgebra g (Set.range e ∪ Set.range f) := by
    intro e f he hf
    have h2 : ∀ {i x}, x ∈ g.part (p i) → x ∈ g.part 0 ∨ x ∈ g.part 1 := fun {i x} hx => by
      rcases ZMod.two_eq_zero_or_one (p i) with h | h <;> rw [h] at hx
      exacts [Or.inl hx, Or.inr hx]
    refine lieSpan_eq ?_
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [h2 (he i), h2 (hf i)]
  constructor
  · rintro ⟨d, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨⟨fun i => ⟨d.e_mem i, d.f_mem i⟩, fun i j => ?_, fun i j =>
      ⟨d.bracket_h_e i j, d.bracket_h_f i j⟩, d.linearIndependent_h,
      (hhom d.e_mem d.f_mem).symm.trans d.lieSpan_eq_top⟩, d.det_ne_zero⟩
    split_ifs with hij
    · exact hij ▸ d.bracket_e_f i
    · exact d.bracket_e_f_ne i j hij
  · rintro ⟨H, hA⟩
    have hef : ∀ i, g.bracket (e i) (f i) = h i := fun i => by simpa using H.bracket_e_f i i
    have heven : ∀ i, h i ∈ g.part 0 := fun i => by
      have h1 := g.bracket_mem _ _ _ _ (H.mem_part i).1 (H.mem_part i).2
      rwa [hef, CharTwo.add_self_eq_zero] at h1
    exact ⟨{
      A := A
      p := p
      h := h
      e := e
      f := f
      e_mem := fun i => (H.mem_part i).1
      f_mem := fun i => (H.mem_part i).2
      bracket_e_f := hef
      bracket_e_f_ne := fun i j hij => (H.bracket_e_f i j).trans (if_neg hij)
      bracket_h_h := fun i j => by
        rw [← hef j, g.bracket_bracket_of_mem_part_zero (heven i), (H.bracket_h i j).1,
          (H.bracket_h i j).2, map_smul, map_smul, LinearMap.smul_apply, neg_smul, add_neg_cancel]
      bracket_h_e := fun i j => (H.bracket_h i j).1
      bracket_h_f := fun i j => (H.bracket_h i j).2
      linearIndependent_h := H.linearIndependent
      det_ne_zero := hA
      lieSpan_eq_top := (hhom (fun i => (H.mem_part i).1) fun i => (H.mem_part i).2).trans
        H.generatedSubalgebra_eq }, rfl, rfl, rfl, rfl, rfl⟩

/-- **Gram matrices.** A symmetric matrix `G` is a Gram matrix of Chevalley generators of degrees
`p`, in the sense of the proofs, exactly when it is a symmetrisation of their Cartan matrix. -/
theorem hasGram_iff {d : g.CartanDatum ι} {G : Matrix ι ι K} {p : ι → ZMod 2} :
    d.HasGram G p ∧ G.IsSymm ↔ d.p = p ∧ Published2.LieSuper.IsSymmetrization d.A G :=
  ⟨fun ⟨⟨hp, hG⟩, hs⟩ => ⟨hp, hs, hG⟩, fun ⟨hp, hs, hG⟩ => ⟨⟨hp, hG⟩, hs⟩⟩

end Published2.Links.LieSuper
