/-
Sliding the arcs and curves of a diagram along themselves.
-/
import Canon.Lemmas.FoamCategories.Lasagna.Slides.Curve
import Canon.Lemmas.Jordan.SlideAlongArc

/-!
# Slides by isotopies of the plane

The end of an isotopy of the plane that carries an arc, with its ends, or a Jordan curve onto itself
is on this set also the end of an isotopy that keeps it all the time and fixes what is off it.  So
finitely many arcs and curves that meet in ends only are slid along themselves at once.

## Main results

* `FoamCat.exists_slide_iUnion`: the slides of finitely many sets at once.
-/

open Set Jordan

open scoped unitInterval

noncomputable section

namespace FoamCat

/-- An isotopy of the complex plane read as one of the real plane. -/
private theorem exists_planeIsotopy {P : ℝ → ℂ ≃ₜ ℂ} (hP : Continuous fun p : ℝ × ℂ => P p.1 p.2)
    (hP0 : ∀ z, P 0 z = z) : ∃ Q : PlaneIsotopy, ∀ τ x,
      Complex.equivRealProdCLM.symm (Q.toFun τ x) = P τ (Complex.equivRealProdCLM.symm x) := by
  let e := Complex.equivRealProdCLM.symm.toHomeomorph
  refine ⟨⟨fun τ => e.trans ((P τ).trans e.symm), ?_, fun x => ?_⟩, fun τ x => ?_⟩
  · exact e.symm.continuous.comp
      (hP.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  · show e.symm (P 0 (e x)) = x
    rw [hP0, e.symm_apply_apply]
  · exact e.apply_symm_apply _

/-- **Slides along an arc** by an isotopy of the plane. -/
theorem exists_slide_arc {α F : Set (ℝ × ℝ)} {a b : ℝ × ℝ} (hα : IsArc α a b) (hF : IsClosed F)
    (hFα : F ∩ α ⊆ {a, b}) {κ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hκ : MapsTo κ α α) (ha : κ a = a)
    (hb : κ b = b) :
    ∃ P : PlaneIsotopy, (∀ τ, ∀ z ∈ F, P.toFun τ z = z) ∧ (∀ τ, P.toFun τ '' α = α) ∧
      EqOn (P.toFun 1) κ α := by
  let e := Complex.equivRealProdCLM.symm.toHomeomorph
  obtain ⟨P, hP, hP0, hfix, hkeep, h1⟩ := (hα.image e.continuous.continuousOn
    e.injective.injOn).exists_slide (F := e '' F) (e.isClosedMap _ hF) (by
      rw [← image_inter e.injective]
      exact (image_mono hFα).trans_eq (image_pair _ _ _)) (g := fun z => e (κ (e.symm z)))
    (by fun_prop) (fun z _ w _ h => e.symm.injective (κ.injective (e.injective h)))
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨κ x, hκ hx, by simp⟩) (by simp [ha]) (by simp [hb])
  obtain ⟨Q, hQ⟩ := exists_planeIsotopy hP hP0
  have hQ' : ∀ τ x, e (Q.toFun τ x) = P τ (e x) := hQ
  refine ⟨Q, fun τ z hz => e.injective ?_, fun τ => ?_, fun z hz => e.injective ?_⟩
  · rw [hQ', hfix τ _ ⟨z, hz, rfl⟩]
  · refine e.injective.image_injective ?_
    rw [image_image, image_congr fun x _ => hQ' τ x, ← image_image (P τ), hkeep]
  · rw [hQ', h1 ⟨z, hz, rfl⟩]
    simp

/-- **Slides along a Jordan curve** by an isotopy of the plane. -/
theorem exists_slide_jordan {J F : Set (ℝ × ℝ)} (hJ : IsJordanCurve J) (hF : IsClosed F)
    (hFJ : Disjoint F J) {Ψ : PlaneIsotopy} (hΨ : Ψ.toFun 1 '' J = J) :
    ∃ P : PlaneIsotopy, (∀ τ, ∀ z ∈ F, P.toFun τ z = z) ∧ (∀ τ, P.toFun τ '' J = J) ∧
      EqOn (P.toFun 1) (Ψ.toFun 1) J := by
  let e := Complex.equivRealProdCLM.symm.toHomeomorph
  obtain ⟨γ, hγ, hγi, hγJ⟩ := hJ
  obtain ⟨P, hP, hP0, hfix, hkeep, h1⟩ := exists_slide_curve (J := e '' J) (F := e '' F)
    ⟨e ∘ γ, e.continuous.comp hγ, e.injective.comp hγi, by rw [range_comp, hγJ]⟩
    (e.isClosedMap _ hF) ((disjoint_image_iff e.injective).2 hFJ)
    (Ψ := fun t : I => e.symm.trans ((Ψ.toFun t).trans e))
    (e.continuous.comp (Ψ.2.1.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (e.symm.continuous.comp continuous_snd))))
    (fun z => by
      show e (Ψ.toFun 0 (e.symm z)) = z
      rw [show Ψ.toFun 0 (e.symm z) = e.symm z from Ψ.2.2 _, e.apply_symm_apply])
    (by
      show (fun z => e (Ψ.toFun 1 (e.symm z))) '' (e '' J) = e '' J
      rw [image_image]
      simp only [Homeomorph.symm_apply_apply]
      rw [← image_image e, hΨ])
  obtain ⟨Q, hQ⟩ := exists_planeIsotopy hP hP0
  have hQ' : ∀ τ x, e (Q.toFun τ x) = P τ (e x) := hQ
  refine ⟨Q, fun τ z hz => e.injective ?_, fun τ => ?_, fun z hz => e.injective ?_⟩
  · rw [hQ', hfix τ _ ⟨z, hz, rfl⟩]
  · refine e.injective.image_injective ?_
    rw [image_image, image_congr fun x _ => hQ' τ x, ← image_image (P τ), hkeep]
  · rw [hQ', h1 ⟨z, hz, rfl⟩]
    show e (Ψ.toFun 1 (e.symm (e z))) = _
    rw [e.symm_apply_apply]

/-- **Slides at once.**  If every one of finitely many sets is slid along itself by an isotopy that
fixes the others and a set `F`, then they all are by one isotopy that fixes `F`. -/
theorem exists_slide_iUnion {ι : Type*} [Finite ι] {α : ι → Set (ℝ × ℝ)} {F : Set (ℝ × ℝ)}
    {κ : ℝ × ℝ → ℝ × ℝ}
    (h : ∀ i, ∃ P : PlaneIsotopy, (∀ τ, ∀ z ∈ F ∪ ⋃ j ∈ {j | j ≠ i}, α j, P.toFun τ z = z) ∧
      (∀ τ, P.toFun τ '' α i = α i) ∧ EqOn (P.toFun 1) κ (α i)) :
    ∃ P : PlaneIsotopy, (∀ τ, ∀ z ∈ F, P.toFun τ z = z) ∧ (∀ τ i, P.toFun τ '' α i = α i) ∧
      EqOn (P.toFun 1) κ (⋃ i, α i) := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, ∃ P : PlaneIsotopy,
      (∀ τ, ∀ z ∈ F, P.toFun τ z = z) ∧ (∀ τ, ∀ i ∉ s, ∀ z ∈ α i, P.toFun τ z = z) ∧
      (∀ τ, ∀ i ∈ s, P.toFun τ '' α i = α i) ∧ ∀ i ∈ s, EqOn (P.toFun 1) κ (α i) by
    obtain ⟨P, hF, -, hα, h1⟩ := key Finset.univ
    refine ⟨P, hF, fun τ i => hα τ i (Finset.mem_univ _), fun z hz => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact h1 i (Finset.mem_univ _) hi
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨PlaneIsotopy.refl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, by simp, by simp⟩
  | @insert i s his ih =>
    obtain ⟨P, hPF, hPs, hPα, hP1⟩ := ih
    obtain ⟨Q, hQF, hQα, hQ1⟩ := h i
    have hQj : ∀ τ, ∀ j ≠ i, ∀ z ∈ α j, Q.toFun τ z = z := fun τ j hj z hz =>
      hQF τ z (.inr (mem_biUnion (show j ∈ {j | j ≠ i} from hj) hz))
    refine ⟨⟨fun τ => (Q.toFun τ).trans (P.toFun τ), P.2.1.comp (continuous_fst.prodMk Q.2.1),
      fun x => ?_⟩, fun τ z hz => ?_, fun τ j hj z hz => ?_, fun τ j hj => ?_, fun j hj z hz => ?_⟩
    · show P.toFun 0 (Q.toFun 0 x) = x
      rw [show Q.toFun 0 x = x from Q.2.2 x]
      exact P.2.2 x
    · show P.toFun τ (Q.toFun τ z) = z
      rw [hQF τ z (.inl hz), hPF τ z hz]
    · rw [Finset.mem_insert, not_or] at hj
      show P.toFun τ (Q.toFun τ z) = z
      rw [hQj τ j hj.1 z hz, hPs τ j hj.2 z hz]
    · show (fun z => P.toFun τ (Q.toFun τ z)) '' α j = α j
      rw [← image_image (P.toFun τ)]
      rcases eq_or_ne j i with rfl | hji
      · rw [hQα, image_congr (hPs τ j his), image_id']
      · rw [image_congr (hQj τ j hji), image_id',
          hPα τ j ((Finset.mem_insert.1 hj).resolve_left hji)]
    · show P.toFun 1 (Q.toFun 1 z) = κ z
      rcases eq_or_ne j i with rfl | hji
      · rw [hPs 1 j his _ (hQα 1 ▸ mem_image_of_mem _ hz), hQ1 hz]
      · rw [hQj 1 j hji z hz, hP1 j ((Finset.mem_insert.1 hj).resolve_left hji) hz]

end FoamCat
