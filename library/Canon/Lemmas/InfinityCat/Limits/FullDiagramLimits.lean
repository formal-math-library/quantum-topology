import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.Limits.FunctorLimit

/-!
# Limits in full subcategories of diagrams

Limits of diagrams in a quasicategory are taken vertex by vertex.  A full subcategory of diagrams
that is closed under these has limits too, and they are taken vertex by vertex.

## Main results

* `InfinityCat.exists_isFinalCone_fullSubcomplex`: existence.
* `InfinityCat.isFinalCone_fullSubcomplex_iff`: limit cones are detected vertex by vertex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K L X : SSet.{u}} [Quasicategory X] {P : Set (((ihom K).obj X) _⦋0⦌)}
  (hL : ∀ p : L ⟶ X, ∃ (c : L ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
    ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y)
  (hP : ∀ (h : L ⊗ Δ[1] ⟶ (ihom K).obj X) (x : ((ihom K).obj X) _⦋0⦌), ι₀ ≫ h = const x →
    (∀ b, IsFinalCone (h ≫ evalAt X b) ((evalAt X b).app _ x)) →
      (∀ l : L _⦋0⦌, (ι₁ ≫ h).app _ l ∈ P) → x ∈ P)
include hL hP

/-- **Full subcategories of diagrams that are closed under limits taken vertex by vertex** have
them. -/
theorem exists_isFinalCone_fullSubcomplex
    (q : L ⟶ (InfinityCat.fullSubcomplex _ P : SSet.{u})) :
    ∃ (h : L ⊗ Δ[1] ⟶ (InfinityCat.fullSubcomplex _ P : SSet.{u}))
      (x : (InfinityCat.fullSubcomplex _ P : SSet.{u}) _⦋0⦌),
      ι₁ ≫ h = q ∧ ι₀ ≫ h = const x ∧ IsFinalCone h x ∧
        ∀ b, IsFinalCone (h ≫ (InfinityCat.fullSubcomplex _ P).ι ≫ evalAt X b)
          (((InfinityCat.fullSubcomplex _ P).ι ≫ evalAt X b).app _ x) := by
  let S := InfinityCat.fullSubcomplex _ P
  obtain ⟨h', x, h₁, hι₀, -, hpt⟩ := exists_isFinalCone_evalAt (q ≫ S.ι) hL
  have hl : ∀ l, (ι₁ ≫ h').app _ l ∈ P := fun l => by
    rw [h₁]
    exact (vertex_mem_fullSubcomplex_iff _).1 (q.app _ l).2
  have hx := hP h' x hι₀ hpt hl
  obtain ⟨g, hg⟩ : ∃ g : L ⊗ Δ[1] ⟶ (S : SSet.{u}), g ≫ S.ι = h' := by
    refine ⟨Subcomplex.lift h' (range_le_fullSubcomplex _ fun p => ?_), Subcomplex.lift_ι _ _⟩
    obtain ⟨l, t⟩ := p
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact ((congrArg (fun φ : L ⟶ _ => φ.app (op ⦋0⦌) l) hι₀).trans
        (SSet.const_app_vertex _ _)).symm ▸ hx
    · exact hl l
  have hx' : x ∈ S.obj (op ⦋0⦌) := (vertex_mem_fullSubcomplex_iff _).2 hx
  refine ⟨g, ⟨x, hx'⟩, ?_, ?_, ?_, fun b => ?_⟩
  · rw [← cancel_mono S.ι, Category.assoc, hg, h₁]
  · rw [← cancel_mono S.ι, Category.assoc, hg, hι₀]
    exact (const_comp (⟨x, hx'⟩ : (S : SSet.{u}) _⦋0⦌) S.ι).symm
  · exact IsFinalCone.of_isFullInclusion (i := S.ι)
      (SSet.isFullInclusion_infinityCat_fullSubcomplex _)
      (Eq.mpr (congrArg (IsFinalCone · _) hg) (isFinalCone_of_evalAt hpt))
  · rw [reassoc_of% hg]
    exact hpt b

/-- **Limits in a full subcategory of diagrams** that is closed under limits taken vertex by vertex
are taken vertex by vertex. -/
theorem isFinalCone_fullSubcomplex_iff
    {h : L ⊗ Δ[1] ⟶ (InfinityCat.fullSubcomplex _ P : SSet.{u})}
    {x : (InfinityCat.fullSubcomplex _ P : SSet.{u}) _⦋0⦌} (h₀ : ι₀ ≫ h = const x) :
    IsFinalCone h x ↔ ∀ b, IsFinalCone (h ≫ (InfinityCat.fullSubcomplex _ P).ι ≫ evalAt X b)
      (((InfinityCat.fullSubcomplex _ P).ι ≫ evalAt X b).app _ x) := by
  refine ⟨fun hh b => ?_, fun hh => IsFinalCone.of_isFullInclusion
    (SSet.isFullInclusion_infinityCat_fullSubcomplex _) (isFinalCone_of_evalAt fun b => ?_)⟩
  · obtain ⟨h', x', h₁, h₀', hh', hpt⟩ := exists_isFinalCone_fullSubcomplex hL hP (ι₁ ≫ h)
    exact IsFinalCone.comp_of_comp _ h₁.symm h₀ h₀' hh hh' (hpt b)
  · rw [Category.assoc]
    exact hh b

end InfinityCat
