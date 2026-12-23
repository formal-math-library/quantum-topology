import Canon.Lemmas.Khovanov.ColourCycle.Complex

/-!
# The filtration of Lee's complex in colour coordinates

The proofs read the chains of Lee's complex, with complex coefficients, at the colourings of some
points of the diagram (`KhovanovB.ColourCycle.decode`).  The chains of `q`-grading at least `p` are
described there by `KhovanovB.ColourCycle.Fil`, for the circles of one state, and by
`KhovanovB.ColourCycle.colourFil`, for one homological degree.  Both are the official filtration
`KhovanovB.qFiltration`, with complex coefficients, in these coordinates.

## Main results

* `Published3.Links.ColourFiltration.fil_eq_map_qFiltration`: one state of the diagram.
* `Published3.Links.ColourFiltration.colourFil_eq_map_qFiltrationDegree`: one homological degree.
* `Published3.Links.ColourFiltration.iSup_colourFil_eq_map_qFiltration`: all homological degrees.
-/

namespace Published3.Links.ColourFiltration

open KhovanovB KhovanovB.ColourCycle Diagram Finset

/-- The combinations, with complex coefficients, of the rational vectors in a subspace. -/
noncomputable def complexSpan {X : Type*} (V : Submodule ℚ (X → ℚ)) : Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ ((fun f x => (f x : ℂ)) '' (V : Set (X → ℚ)))

/-- If a subspace consists of the vectors supported in a set, so does its complex span. -/
theorem mem_complexSpan_iff {X : Type*} [Fintype X] {V : Submodule ℚ (X → ℚ)} {A : X → Prop}
    (hV : ∀ f, f ∈ V ↔ ∀ x, f x ≠ 0 → A x) (f : X → ℂ) :
    f ∈ complexSpan V ↔ ∀ x, f x ≠ 0 → A x := by
  classical
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨g, hg, rfl⟩ := hf
      exact fun x hx => (hV g).1 hg x fun h => hx (by simp [h])
    | zero => exact fun x hx => absurd rfl hx
    | add f g _ _ hf hg =>
      intro x hx
      by_cases h : f x = 0
      · exact hg x (by simpa [h] using hx)
      · exact hf x h
    | smul c f _ hf => exact fun x hx => hf x fun h => hx (by simp [h])
  · intro hf
    rw [← univ_sum_single f]
    refine Submodule.sum_mem _ fun x _ => ?_
    by_cases h : f x = 0
    · rw [h, Pi.single_zero]
      exact Submodule.zero_mem _
    have hx : Pi.single x (f x) = f x • fun y => ((Pi.single x 1 : X → ℚ) y : ℂ) := by
      funext y
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]
    rw [hx]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hV _).2 fun y hy => ?_, rfl⟩)
    by_cases hyx : y = x
    · exact hyx ▸ hf x h
    · exact absurd (Pi.single_eq_of_ne hyx _) hy

variable {D : PD} {α : Type*} [Fintype α] [DecidableEq α] (Q : Points D α) (hl : D.loops = 0)
  (o : D.Orientation)

/-- **The filtration in colour coordinates is the official one**, in one homological degree: the
members of `colourFil` are the colour coordinates of the chains of homological degree `h` in the
term `p` of the official filtration, with complex coefficients. -/
theorem colourFil_eq_map_qFiltrationDegree (h p : ℤ) :
    colourFil Q o h p = (complexSpan (qFiltrationDegree D o h p)).map (decode Q hl) := by
  have hV := mem_complexSpan_iff (fun f => mem_qFiltrationDegree_iff_inFil (o := o) (h := h)
    (p := p) (f := f))
  ext u
  constructor
  · intro hu
    obtain ⟨f, rfl, hf⟩ := exists_decode_eq_of_mem_colourFil hl hu
    exact ⟨f, (hV f).2 hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact decode_mem_colourFil hl ((hV f).1 hf)

/-- **The filtration in colour coordinates is the official one**: all homological degrees of
`colourFil` together span the colour coordinates of the term `p` of the official filtration, with
complex coefficients. -/
theorem iSup_colourFil_eq_map_qFiltration (p : ℤ) :
    ⨆ h, colourFil Q o h p = (complexSpan (qFiltration D o p)).map (decode Q hl) := by
  classical
  refine le_antisymm (iSup_le fun h => ?_) ?_
  · rw [colourFil_eq_map_qFiltrationDegree Q hl]
    exact Submodule.map_mono (Submodule.span_mono (Set.image_mono fun f hf => hf.1))
  · rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, mem_complexSpan_iff (mem_qFiltration_iff D o p)] at hf
    rw [← univ_sum_single f, map_sum]
    refine Submodule.sum_mem _ fun x _ => ?_
    refine Submodule.mem_iSup_of_mem (x.homologicalDegree o)
      (decode_mem_colourFil hl fun y hy => ?_)
    obtain rfl : y = x := by
      by_contra hne
      exact hy (Pi.single_eq_of_ne hne _)
    rw [Pi.single_eq_same] at hy
    have := hf y hy
    refine ⟨?_, by omega⟩
    unfold EnhancedState.homologicalDegree EnhancedState.height
    omega

/-- **The filtration on the circles of one state is the official one**: for the permutation whose
cycles are the circles of the state `s`, the members of `Fil` are the colour coordinates at `s` of
the term `p` of the official filtration, with complex coefficients. -/
theorem fil_eq_map_qFiltration (s : D.State) (p : ℤ) :
    Fil (Q.perm s) (p - #{c | s c = true} - #{c | D.sign o c = 1} + 2 * #{c | D.sign o c = -1}) =
      (complexSpan (qFiltration D o p)).map (LinearMap.proj s ∘ₗ decode Q hl) := by
  have hV := mem_complexSpan_iff (mem_qFiltration_iff D o p)
  ext u
  constructor
  · intro hu
    obtain ⟨f, rfl, hf⟩ := exists_decode_eq Q hl hu
    refine ⟨f, (hV f).2 fun x hx => ?_, rfl⟩
    obtain ⟨rfl, h⟩ := hf x hx
    unfold EnhancedState.qDegree EnhancedState.height
    omega
  · rintro ⟨f, hf, rfl⟩
    refine mem_fil_decode Q hl fun ε hε => ?_
    have h := (hV f).1 hf _ hε
    simp only [EnhancedState.qDegree, EnhancedState.height] at h
    omega

end Published3.Links.ColourFiltration
