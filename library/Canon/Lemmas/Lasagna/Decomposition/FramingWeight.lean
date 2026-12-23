/-
The relations of the skein lasagna module keep the framing numbers of the input links.
-/
import Canon.Lemmas.Lasagna.Decomposition.Homogeneous
import Canon.Lemmas.Lasagna.GlTwo.Framing.Additive

/-!
# Splitting by framing numbers

The framing number of the output link of a diagram is the sum of those of its input links, and
positive diffeomorphisms of the sphere keep it.  So the sum of the framing numbers of the input
links of a filling is kept by all relations of the skein lasagna module with empty boundary link,
which splits along it.

## Main definitions and results

* `Lasagna.LabelledFilling.framingWeight`: the sum of the framing numbers of the input links.
* `Lasagna.SkeinModule.framingPiece`: the span of the fillings of given weight.
* `Lasagna.SkeinModule.iSupIndep_framingPiece`: these spans are independent.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Lasagna

universe w v

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}

/-- The sum of the framing numbers of the input links of a labelled filling. -/
def LabelledFilling.framingWeight {bd : OrientedFramedLink I W} (F : LabelledFilling A o bd) : ℤ :=
  ∑ i, GlTwo.framingNumber (F.link i)

/-- The weight does not depend on the numbering of the balls. -/
theorem framingWeight_ofFilling {bd : OrientedFramedLink I W} {κ : Type} [Fintype κ]
    [LinearOrder κ] {L : κ → SphereLink} (F : Filling o bd L) (d : κ → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) :
    (LabelledFilling.ofFilling F d v).framingWeight = ∑ i, GlTwo.framingNumber (L i) :=
  (monoEquivOfFin κ rfl).toEquiv.sum_comp fun i => GlTwo.framingNumber (L i)

open Classical in
/-- The parts of the relators of a given weight lie in the span of the relators. -/
theorem filter_mem_relators_of_framingWeight :
    ∀ t ∈ relatorSpan A o, ∀ c : ℤ,
      t.filter (fun F : LabelledFilling A o (OrientedFramedLink.empty I W) =>
        F.framingWeight = c) ∈ relatorSpan A o := by
  refine Finsupp.filter_mem_span (R := R)
    (fun F : LabelledFilling A o (OrientedFramedLink.empty I W) => F.framingWeight) ?_
  intro r hr c
  have hmem : r ∈ relatorSpan A o := Submodule.subset_span hr
  rcases hr with (⟨n, L, F, d, v, i, a, b, x, y, rfl⟩ |
      ⟨F, F', ψ, e, g, -, -, -, hG, -, rfl⟩) |
    ⟨n₁, n₂, L₁, L₂, K, D, F₂, F, d₁, d₂, v₁, v₂, -, rfl⟩
  · by_cases hp : ∑ i, GlTwo.framingNumber (L i) = c
    · rw [Finsupp.filter_eq_self_iff _ _ |>.2]
      · exact hmem
      intro G hG
      by_contra hne
      refine hG ?_
      rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne,
        Finsupp.single_eq_of_ne, add_zero, sub_zero] <;>
        exact fun h => hne (h ▸ hp)
    · rw [Finsupp.filter_eq_zero_iff _ _ |>.2]
      · exact zero_mem _
      intro G hG
      rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne,
        Finsupp.single_eq_of_ne, add_zero, sub_zero] <;>
        exact fun h => hp (h ▸ hG :)
  · rw [Finsupp.smul_single] at hmem ⊢
    refine Finsupp.filter_single_sub_single_mem _ _ hmem (Or.inl ?_) c
    obtain ⟨-, -, -, -, -, hpres, hmap⟩ := hG
    exact (Finset.sum_congr rfl fun i _ => GlTwo.framingNumber_mapped (hpres i) (hmap i)).trans
      (e.sum_comp fun i => GlTwo.framingNumber (F'.link i))
  · let := sumOrder (Fin n₁) (Fin n₂)
    let := optionOrder (Fin n₂)
    refine Finsupp.filter_single_sub_single_mem _ _ hmem (Or.inl ?_) c
    rw [framingWeight_ofFilling, framingWeight_ofFilling, Fintype.sum_sum_type,
      Fintype.sum_option]
    exact congrArg₂ (· + ·) (GlTwo.framingNumber_eq_sum D).symm rfl

namespace SkeinModule

variable (o A) in
/-- The span of the fillings of weight `c`. -/
def framingPiece (c : ℤ) : Submodule R (SkeinModule A o (OrientedFramedLink.empty I W)) :=
  Submodule.span R (mk '' {F | F.framingWeight = c})

/-- The spans of the weights are independent. -/
theorem iSupIndep_framingPiece : iSupIndep (framingPiece A o) := by
  classical
  exact Finsupp.iSupIndep_span_mkQ_fiber (relatorSpan A o) LabelledFilling.framingWeight
    filter_mem_relators_of_framingWeight

/-- The class of a filling lies in the span of its weight. -/
theorem mk_mem_framingPiece (F : LabelledFilling A o (OrientedFramedLink.empty I W)) :
    mk F ∈ framingPiece A o F.framingWeight :=
  Submodule.subset_span ⟨F, rfl, rfl⟩

/-- Diffeomorphisms keep the weights. -/
theorem map_framingPiece {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type} [TopologicalSpace W']
    [ChartedSpace H' W'] [IsManifold I' ∞ W'] [T2Space W'] {o' : Manifold.Orientation I' W'}
    {Φ : SkeinModule A o (OrientedFramedLink.empty I W) →ₗ[R]
      SkeinModule A o' (OrientedFramedLink.empty I' W')}
    (hΦ : ∀ F, ∃ G : LabelledFilling A o' (OrientedFramedLink.empty I' W'),
      G.framingWeight = F.framingWeight ∧ Φ (mk F) = mk G) (c : ℤ) :
    (framingPiece A o c).map Φ ≤ framingPiece A o' c := by
  rw [framingPiece, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  obtain ⟨G, hG, e⟩ := hΦ F
  rw [e]
  exact Submodule.subset_span ⟨G, hG.trans hF, rfl⟩

end SkeinModule

end Lasagna

end
