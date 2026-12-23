/-
One step over a fold of the chords.
-/
import Canon.Lemmas.NgDGA.IntegerTame
import Canon.Lemmas.FurtherProofs.KnotContact.Cord.Isomorphic
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.RegularDifferential
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.EnhancedData
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.FoldPairs
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StepTriples
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StepsExist

/-!
# Steps over folds

Chords are born or die at some times of a generic isotopy.  Just before and just after such a time
there are regular structures with a small step between them.  So the Legendrian algebras there are
stable tame isomorphic, and the enhanced triples are isomorphic.

## Main results

* `KnotContact.HasSimpleFolds.exists_isSmallStep`: a small step over a fold.
* `KnotContact.HasSimpleFolds.exists_isStableTameIsomorphic`: the algebras on both sides.
* `KnotContact.HasSimpleFolds.exists_isomorphicFixingTorus`: the triples on both sides.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {F : ℝ → SpaceKnot} {P : ℝ → Space} {t₀ ε : ℝ}

/-- **Small steps over a fold.**  Arbitrarily close to a time at which chords are born or die there
are a time before it and one after it, regular structures at both, and small steps up and down
between them, whose ranks follow the lengths. -/
theorem HasSimpleFolds.exists_isSmallStep (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2)
    (hP : ContDiff ℝ ∞ P) (h : HasSimpleFolds F P t₀)
    (hl : HasSimpleLines (unitConormal (F t₀) ∪ unitFibre (P t₀))) (hε : 0 < ε) :
    ∃ t ∈ Ioo (t₀ - ε) t₀, ∃ t' ∈ Ioo t₀ (t₀ + ε), ∃ J J' : Phase → Phase →L[ℝ] Phase,
      (IsStandardRegular (F t) J ∧ IsRegularLinkStructure (F t) (P t) J) ∧
      (IsStandardRegular (F t') J' ∧ IsRegularLinkStructure (F t') (P t') J') ∧
      ∃ (I Q Q' : Type) (_ : Finite I) (_ : Finite Q) (_ : Finite Q')
        (e : I ⊕ (Q ⊕ Q) ≃ LinkChord (F t) (P t)) (e' : I ⊕ (Q' ⊕ Q') ≃ LinkChord (F t') (P t'))
        (w : I ⊕ Q → ℕ) (w' : I ⊕ Q' → ℕ),
        HasLengthRanks (fun x => w (pairName e x)) (fun x => w' (pairName e' x)) ε ∧
          (∃ C : Cobordism (F t) (P t) J (F t') (P t') J', C.IsSmallStep e e' w w') ∧
            ∃ C : Cobordism (F t') (P t') J' (F t) (P t) J, C.IsSmallStep e' e w' w := by
  have := h.finite_linkChord hF hP
  obtain ⟨R, J₀, σ, hJ₀, h1⟩ := h.exists_hasPairs hF hP hl
  obtain ⟨t, e, J, ht, he, hJ, hr⟩ := h1 (-1) (by simp)
  obtain ⟨t', e', J', ht', he', hJ', hr'⟩ := h1 1 (by simp)
  have ht0 := ht.mono_right nhdsWithin_le_nhds
  have ht0' := ht'.mono_right nhdsWithin_le_nhds
  have hinj (s : ℝ) : Function.Injective (Sum.elim
      (fun i : {c : LinkChord (F t₀) (P t₀) // c.IsNondegenerate} => i.1)
      fun q : {c : {c : LinkChord (F t₀) (P t₀) // ¬ c.IsNondegenerate} // σ c = s} => q.1.1) :=
    Subtype.val_injective.sumElim (Subtype.val_injective.comp Subtype.val_injective)
      fun i q hiq => q.1.2 (hiq ▸ i.2)
  have hstep := KnotContact.exists_isSmallStep (knotTendsto_of_family hF ht0)
    (knotTendsto_of_family hF ht0') ((hP.continuous.tendsto t₀).comp ht0)
    ((hP.continuous.tendsto t₀).comp ht0') h.notMem this hJ₀ hJ hJ'
    (fun n => (hr n).1.admissible) (fun n => (hr' n).1.admissible)
    (fun n => (hr n).2.1.nondegenerate.hasMorseLinkChords)
    (fun n => (hr' n).2.1.nondegenerate.hasMorseLinkChords) he he'
    (fun i => ⟨rfl, i.2⟩) (fun q => ⟨rfl, q.1.2⟩) (fun q => ⟨rfl, q.1.2⟩) (hinj _) (hinj _)
    (fun q q' hqq => by
      have h2 := q.2.symm.trans ((congrArg σ (Subtype.ext hqq)).trans q'.2)
      norm_num at h2)
    (fun n => (hr n).2.2) fun n => (hr' n).2.2
  obtain ⟨n, ⟨h0, h1⟩, ⟨h2, h3⟩, h4, h5⟩ := ((hstep.and
    (he.eventually_hasLengthRanks this he' (fun q => rfl) (fun q => rfl) hε)).and
    (((ht0.eventually (Ioi_mem_nhds (sub_lt_self t₀ hε))).and
      (ht.eventually self_mem_nhdsWithin)).and
        ((ht0'.eventually (Iio_mem_nhds (lt_add_of_pos_right t₀ hε))).and
          (ht'.eventually self_mem_nhdsWithin)))).exists
  have h3' : 0 < -1 * (t n - t₀) := h3
  have h5' : 0 < 1 * (t' n - t₀) := h5
  exact ⟨t n, ⟨h2, by linarith⟩, t' n, ⟨by linarith, h4⟩, J n, J' n, ⟨(hr n).1, (hr n).2.1⟩,
    ⟨(hr' n).1, (hr' n).2.1⟩, _, _, _, inferInstance, inferInstance, inferInstance, e n, e' n, _, _,
    h1, h0⟩

section Relations

variable
  (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2) (hP : ContDiff ℝ ∞ P)
  (h : HasSimpleFolds F P t₀) (hl : HasSimpleLines (unitConormal (F t₀) ∪ unitFibre (P t₀)))
  (hε : 0 < ε)

include hF hP h hl hε

/-- **The algebras of the conormal tori over a fold.**  There are a time before the fold and one
after it with stable tame isomorphic Legendrian algebras. -/
theorem HasSimpleFolds.exists_isStableTameIsomorphic :
    ∃ t ∈ Ioo (t₀ - ε) t₀, ∃ t' ∈ Ioo t₀ (t₀ + ε), ∃ (J J' : Phase → Phase →L[ℝ] Phase)
      (d : ReebChord (F t) → FreeAlgebra Coefficient (ReebChord (F t)))
      (d' : ReebChord (F t') → FreeAlgebra Coefficient (ReebChord (F t'))),
      IsFramedDifferential (F t) J d ∧ IsFramedDifferential (F t') J' d' ∧
        IsStableTameIsomorphic ReebChord.degree d ReebChord.degree d' := by
  obtain ⟨t, ht, t', ht', J, J', hJ, hJ', I, Q, Q', _, _, _, e, e', w, w', -, ⟨C, hC⟩, -⟩ :=
    h.exists_isSmallStep hF hP hl hε
  obtain ⟨d, hd⟩ := hJ.1.exists_isFramedDifferential
  obtain ⟨d', hd'⟩ := hJ'.1.exists_isFramedDifferential
  exact ⟨t, ht, t', ht', J, J', d, d', hd, hd', NgDGA.isStableTameIsomorphic_symm
    (hC.isStableTameIsomorphic hJ.2.nondegenerate.hasMorseLinkChords
      hJ'.2.nondegenerate.hasMorseLinkChords hd hd')⟩

/-- **The triples over a fold.**  There are a time before the fold and one after it with isomorphic
enhanced triples. -/
theorem HasSimpleFolds.exists_isomorphicFixingTorus :
    ∃ t ∈ Ioo (t₀ - ε) t₀, ∃ t' ∈ Ioo t₀ (t₀ + ε), ∃ (D : LinkChoices (F t))
      (D' : LinkChoices (F t')), D.point = P t ∧ D'.point = P t' ∧
        D.IsomorphicFixingTorus D' := by
  obtain ⟨t, ht, t', ht', J, J', hJ, hJ', I, Q, Q', _, _, _, e, e', w, w', -, ⟨C, hC⟩, -⟩ :=
    h.exists_isSmallStep hF hP hl hε
  obtain ⟨D, hD, rfl⟩ := hJ.2.exists_linkChoices
  obtain ⟨D', hD', rfl⟩ := hJ'.2.exists_linkChoices
  refine ⟨t, ht, t', ht', D, D', hD, hD', ?_⟩
  generalize P t = p at hD C e
  generalize P t' = p' at hD' C e'
  subst hD hD'
  exact hC.isomorphicFixingTorus.symm

end Relations

end KnotContact

end
