import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.Stable.FullInclusion

/-!
# Sections of full subfamilies over a map

Let `p : X ⟶ K` be a coCartesian fibration and `P` a set of objects that is closed under
pushforward.  The coCartesian sections over `τ : T ⟶ K` with values in `P` are those of the full
subfamily on `P`, a full part of all coCartesian sections over `τ`.

## Main results

* `FurtherTheorems.PerfectTransforms.exists_isIso_of_isFullInclusion`: full parts with the same objects
* `FurtherTheorems.PerfectTransforms.exists_fullSections`
* `FurtherTheorems.PerfectTransforms.comp_eq_comp_restriction`: restriction of such sections.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.MarkedPair
open SSet hiding fullSubcomplex

namespace FurtherTheorems.PerfectTransforms

variable {X K T S S' Y : SSet.{u}}

/-- Full parts of `Y` with the same objects are isomorphic. -/
theorem exists_isIso_of_isFullInclusion {i : S ⟶ Y} {j : S' ⟶ Y} (hi : IsFullInclusion i)
    (hj : IsFullInclusion j)
    (h : ∀ y : Y _⦋0⦌, (∃ s, i.app _ s = y) ↔ ∃ s, j.app _ s = y) :
    ∃ φ : S ⟶ S', IsIso φ ∧ φ ≫ j = i := by
  obtain ⟨φ, hφ⟩ := hj.exists_lift i fun s => (h _).1 ⟨s, rfl⟩
  obtain ⟨ψ, hψ⟩ := hi.exists_lift j fun s => (h _).2 ⟨s, rfl⟩
  have := hi.mono
  have := hj.mono
  exact ⟨φ, ⟨ψ, by rw [← cancel_mono i, Category.assoc, hψ, hφ, Category.id_comp],
    by rw [← cancel_mono j, Category.assoc, hφ, hψ, Category.id_comp]⟩, hφ⟩

variable {p : X ⟶ K} {P : Set (X _⦋0⦌)}

/-- **Sections of a full subfamily** are the sections with values in it. -/
theorem exists_fullSections [Quasicategory K] (hp : IsCoCartesianFibration p)
    (hP : IsPushforwardClosed p P) (τ : T ⟶ K) :
    ∃ j : sectionsOver ((fullSubcomplex X P).ι ≫ p) τ ⟶ sectionsOver p τ,
      T ◁ j ≫ sectionFamily p (fst T Δ[0] ≫ τ) (stdSimplex.obj₀Equiv.symm 0) =
        sectionFamily ((fullSubcomplex X P).ι ≫ p) (fst T Δ[0] ≫ τ)
          (stdSimplex.obj₀Equiv.symm 0) ≫ (fullSubcomplex X P).ι ∧
      IsFullInclusion j ∧ ∀ y : (sectionsOver p τ) _⦋0⦌, (∃ x, j.app _ x = y) ↔
        ∀ t : T _⦋0⦌, (sectionFamily p (fst T Δ[0] ≫ τ) (stdSimplex.obj₀Equiv.symm 0)).app _
          (t, y) ∈ P := by
  obtain ⟨j, hj⟩ := exists_hom_sectionsAt (q := p) (g := fst T (Δ[0] : SSet.{u}) ≫ τ)
    (t := stdSimplex.obj₀Equiv.symm 0)
    (sectionFamily ((fullSubcomplex X P).ι ≫ p) (fst T Δ[0] ≫ τ)
      (stdSimplex.obj₀Equiv.symm 0) ≫ (fullSubcomplex X P).ι)
    (by rw [Category.assoc, sectionFamily_comp])
    fun e y => isCoCartesianEdge_of_fullSubfamily hp hP (isCoCartesianEdge_sectionFamily e y)
  have hmem (x : (sectionsOver ((fullSubcomplex X P).ι ≫ p) τ) _⦋0⦌) (t : T _⦋0⦌) :
      (sectionFamily p (fst T Δ[0] ≫ τ) (stdSimplex.obj₀Equiv.symm 0)).app _ (t, j.app _ x) ∈
        P := by
    have e := congrArg (fun φ : T ⊗ sectionsOver ((fullSubcomplex X P).ι ≫ p) τ ⟶ X =>
      φ.app (op ⦋0⦌) (t, x)) hj
    exact Set.mem_of_eq_of_mem e ((vertex_mem_fullSubcomplex_iff _).1 (Subtype.prop _))
  have hlift {Z : SSet.{u}} (f : Z ⟶ sectionsOver p τ)
      (hf : ∀ (z : Z _⦋0⦌) (t : T _⦋0⦌), (sectionFamily p (fst T Δ[0] ≫ τ)
        (stdSimplex.obj₀Equiv.symm 0)).app _ (t, f.app _ z) ∈ P) : ∃ g, g ≫ j = f := by
    let l := Subcomplex.lift
      (T ◁ f ≫ sectionFamily p (fst T Δ[0] ≫ τ) (stdSimplex.obj₀Equiv.symm 0))
      (range_le_fullSubcomplex _ fun z => hf z.2 z.1)
    obtain ⟨g, hg⟩ := exists_hom_sectionsAt (q := (fullSubcomplex X P).ι ≫ p)
      (g := fst T (Δ[0] : SSet.{u}) ≫ τ) (t := stdSimplex.obj₀Equiv.symm 0) l
      (by
        rw [Subcomplex.lift_ι_assoc, Category.assoc, sectionFamily_comp, whiskerLeft_fst_assoc])
      fun e z => isCoCartesianEdge_fullSubcomplex_ι_comp p P _
        ((whiskerLeft_sectionFamily_spec f).2 e z)
    refine ⟨g, sectionsAt_hom_ext ?_⟩
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hj, reassoc_of% hg, Subcomplex.lift_ι]
  refine ⟨j, hj, ⟨⟨fun x x' h => sectionsAt_hom_ext ?_⟩, fun f hf => hlift f fun z t => ?_⟩,
    fun y => ⟨?_, fun h => ?_⟩⟩
  · rw [← cancel_mono (fullSubcomplex X P).ι, Category.assoc, Category.assoc, ← hj,
      ← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc]
  · obtain ⟨x, hx⟩ := hf z
    exact hx ▸ hmem x t
  · rintro ⟨x, rfl⟩ t
    exact hmem x t
  · obtain ⟨g, hg⟩ := hlift (SSet.const y : Δ[0] ⟶ _) fun z t => by
      rw [const_app_zero]
      exact h t
    exact ⟨g.app _ (stdSimplex.obj₀Equiv.symm 0), (congrArg (fun φ : Δ[0] ⟶ sectionsOver p τ =>
      φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hg).trans (const_app_zero _ _)⟩

section Values

variable {L L' : SSet.{u}} {τ : T ⟶ K} {s : L ⟶ sectionsOver ((fullSubcomplex X P).ι ≫ p) τ}
  {v : L ⟶ sectionsOver p τ}
  (hs : (T ◁ s ≫ sectionFamily _ (fst T Δ[0] ≫ τ) (stdSimplex.obj₀Equiv.symm 0)) ≫
    (fullSubcomplex X P).ι = T ◁ v ≫ sectionFamily _ (fst T Δ[0] ≫ τ) (stdSimplex.obj₀Equiv.symm 0))

include hs

/-- Restriction of sections with values in a full subfamily. -/
theorem comp_eq_comp_restriction {T' : SSet.{u}} {σ : T' ⟶ T} {τ' : T' ⟶ K} (hσ : σ ≫ τ = τ')
    {s' : L' ⟶ sectionsOver ((fullSubcomplex X P).ι ≫ p) τ'} {v' : L' ⟶ sectionsOver p τ'}
    (hs' : (T' ◁ s' ≫ sectionFamily _ (fst T' Δ[0] ≫ τ') (stdSimplex.obj₀Equiv.symm 0)) ≫
      (fullSubcomplex X P).ι =
        T' ◁ v' ≫ sectionFamily _ (fst T' Δ[0] ≫ τ') (stdSimplex.obj₀Equiv.symm 0))
    {Z : SSet.{u}} {c : Z ⟶ L} {c' : Z ⟶ L'} (hc : c' ≫ v' = c ≫ v ≫ restriction _ σ hσ) :
    c' ≫ s' = c ≫ s ≫ restriction _ σ hσ := by
  refine sectionsAt_hom_ext ((cancel_mono (fullSubcomplex X P).ι).1 ?_)
  rw [MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, hs',
    ← MonoidalCategory.whiskerLeft_comp_assoc, hc, MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, restriction_family, whisker_exchange_assoc, ← hs,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc (T' ◁ c),
    Category.assoc (T' ◁ s), restriction_family]
  simp only [Category.assoc, whisker_exchange_assoc]

/-- The image under a map over the base of sections with values in a full subfamily. -/
theorem comp_eq_comp_of_family {Y : SSet.{u}} {p' : Y ⟶ K} {U : X ⟶ Y}
    {v' : L' ⟶ sectionsOver p' τ} {J : L ⟶ L'} {R : sectionsOver p τ ⟶ sectionsOver p' τ}
    (hR : T ◁ R ≫ sectionFamily _ (fst T Δ[0] ≫ τ) (stdSimplex.obj₀Equiv.symm 0) =
      sectionFamily _ (fst T Δ[0] ≫ τ) (stdSimplex.obj₀Equiv.symm 0) ≫ U)
    (hJ : J ≫ v' = v ≫ R)
    {R' : sectionsOver ((fullSubcomplex X P).ι ≫ p) τ ⟶ sectionsOver p' τ}
    (hR' : T ◁ R' ≫ sectionFamily _ (fst T Δ[0] ≫ τ) (stdSimplex.obj₀Equiv.symm 0) =
      sectionFamily _ (fst T Δ[0] ≫ τ) (stdSimplex.obj₀Equiv.symm 0) ≫
        (fullSubcomplex X P).ι ≫ U) :
    J ≫ v' = s ≫ R' := by
  refine hJ.trans (sectionsAt_hom_ext ?_)
  rw [MonoidalCategory.whiskerLeft_comp_assoc, hR, MonoidalCategory.whiskerLeft_comp_assoc, hR',
    ← Category.assoc, ← hs]
  simp only [Category.assoc]

end Values

end FurtherTheorems.PerfectTransforms
