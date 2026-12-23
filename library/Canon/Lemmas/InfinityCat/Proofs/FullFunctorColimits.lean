import Canon.InfinityCat.RightExact
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.Proofs.ColimitFamilyPreserves
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Colimits in full subcategories of functors

A colimit of functors, computed vertex by vertex, preserves every colimit cocone that all the
functors preserve.  So the full subcategory of the functors preserving colimits of given shapes
has colimits computed vertex by vertex: evaluation at an object preserves them.  Evaluations
jointly reflect invertible edges.

See more: Lurie, *Higher topos theory*, Lemma 5.5.2.3 and Corollary 5.1.2.3.

## Main results

* `InfinityCat.isColimitCocone_comp_homOfVertex`: colimits of functors preserve colimits.
* `InfinityCat.exists_isColimitCocone_colimitPreserving`: colimits exist in the full subcategory.
* `InfinityCat.preservesColimitsOfShape_evalAt_colimitPreserving`: evaluations preserve them.
* `InfinityCat.isInvertibleEdge_fullSubcomplex_of_evalAt`: evaluations are jointly conservative.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

namespace InfinityCat

variable {J L X E : SSet.{u}}

/-- The map named by the value of a family of maps at a vertex of the parameters. -/
theorem homOfVertex_app_eq_lift_comp_uncurry {T : SSet.{u}} (g : T ⟶ (ihom X).obj E) (j : T _⦋0⦌) :
    homOfVertex (g.app _ j) = lift (𝟙 X) (SSet.const j) ≫ uncurry g := by
  rw [homOfVertex, yonedaEquiv_symm_zero, ← const_comp, uncurry_natural_left]
  simp only [lift_whiskerLeft_assoc, comp_const]

/-- **A colimit of functors preserves what the functors preserve.** -/
theorem isColimitCocone_comp_homOfVertex [Quasicategory E] {h : J ⊗ Δ[1] ⟶ (ihom X).obj E}
    {x : ((ihom X).obj E) _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hev : ∀ k : X _⦋0⦌, IsColimitCocone (h ≫ SSet.evalAt E k) ((SSet.evalAt E k).app _ x))
    {c : L ⊗ Δ[1] ⟶ X} {a : X _⦋0⦌} (hc : ι₁ ≫ c = SSet.const a)
    (hj : ∀ j : J _⦋0⦌, IsColimitCocone (c ≫ homOfVertex ((ι₀ ≫ h).app _ j))
      ((homOfVertex ((ι₀ ≫ h).app _ j)).app _ a)) :
    IsColimitCocone (c ≫ homOfVertex x) ((homOfVertex x).app _ a) := by
  let s : (J ⊗ X) ⊗ Δ[1] ⟶ X ⊗ (J ⊗ Δ[1]) :=
    lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _))
  let G : (J ⊗ X) ⊗ Δ[1] ⟶ E := s ≫ uncurry h
  have h₁ : ι₁ ≫ G = snd J X ≫ homOfVertex x := by
    rw [homOfVertex, ← Category.assoc (snd J X), ← Category.assoc ι₁]
    have e : uncurry (ι₁ ≫ h) = X ◁ ι₁ ≫ uncurry h := uncurry_natural_left _ _
    rw [hx] at e
    have e' : uncurry (SSet.const (X := J) x) =
        X ◁ stdSimplex.isTerminalObj₀.from J ≫ uncurry (yonedaEquiv.symm x) := by
      rw [← uncurry_natural_left, yonedaEquiv_symm_zero, comp_const]
    rw [e'] at e
    have e₁ : ι₁ ≫ s = lift (snd J X) (fst J X) ≫ X ◁ (ι₁ : J ⟶ J ⊗ Δ[1]) := by
      ext d ⟨j, v⟩ <;> rfl
    rw [e₁, Category.assoc, ← e, ← Category.assoc]
    congr 1
  have hG : ∀ v : X _⦋0⦌, IsColimitCocone (lift (𝟙 J) (SSet.const v) ▷ Δ[1] ≫ G)
      ((homOfVertex x).app _ v) := fun v => by
    have e : lift (𝟙 J) (SSet.const v) ▷ Δ[1] ≫ G = h ≫ SSet.evalAt E v := by
      rw [comp_evalAt, ← Category.assoc]
      congr 1
    rw [e, ← evalAt_app_eq_homOfVertex_app]
    exact hev v
  refine isColimitCocone_comp_colimitFamily G (homOfVertex x) h₁ hG c a hc fun j => ?_
  have e : lift (SSet.const j) (𝟙 X) ≫ ι₀ ≫ G = homOfVertex ((ι₀ ≫ h).app _ j) := by
    rw [homOfVertex_app_eq_lift_comp_uncurry, uncurry_natural_left]
    ext d v
    rfl
  have e' : (ι₀ ≫ G).app _ (j, a) = (homOfVertex ((ι₀ ≫ h).app _ j)).app _ a := by
    rw [← e]
    exact congrArg (fun t => (ι₀ ≫ G).app (op ⦋0⦌) (t, a)) (const_app_vertex j a).symm
  rw [e, e']
  exact hj j

/-- The functors preserving the colimit cocones of the shapes in `W`. -/
def colimitPreserving (W : SSet.{u} → Prop) (X E : SSet.{u}) : Set (((ihom X).obj E) _⦋0⦌) :=
  {F | ∀ L, W L → PreservesColimitsOfShape L (homOfVertex F)}

variable {W : SSet.{u} → Prop}

/-- A diagram of colimit-preserving functors has a colimit among them, vertex by vertex. -/
theorem exists_isColimitCocone_colimitPreserving [Quasicategory E]
    (hE : HasColimitsOfShape J E)
    (q : J ⟶ (fullSubcomplex _ (colimitPreserving W X E) : SSet.{u})) :
    ∃ (h : J ⊗ Δ[1] ⟶ (fullSubcomplex _ (colimitPreserving W X E) : SSet.{u}))
      (x : (fullSubcomplex _ (colimitPreserving W X E) : SSet.{u}) _⦋0⦌),
      ι₀ ≫ h = q ∧ IsColimitCocone h x ∧ ∀ k : X _⦋0⦌,
        IsColimitCocone (h ≫ (fullSubcomplex _ (colimitPreserving W X E)).ι ≫ SSet.evalAt E k)
          ((SSet.evalAt E k).app _ x.1) := by
  let S := fullSubcomplex _ (colimitPreserving W X E)
  obtain ⟨h, x, h₀, hh, hev⟩ := exists_isColimitCocone_evalAt (q ≫ S.ι) fun k => hE _
  obtain ⟨hx, -⟩ := id hh
  have hq : ∀ j : J _⦋0⦌, (ι₀ ≫ h).app _ j ∈ colimitPreserving W X E := fun j => by
    rw [h₀]
    exact (vertex_mem_fullSubcomplex_iff _).1 (q.app _ j).2
  have hxP : x ∈ colimitPreserving W X E := fun L hL c a hc => by
    obtain ⟨hca, -⟩ := id hc
    exact isColimitCocone_comp_homOfVertex hx hev hca fun j => hq j L hL c a hc
  have hle : Subcomplex.range h ≤ S := range_le_fullSubcomplex h fun y => by
    obtain ⟨j, t⟩ := y
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact (congrArg (fun t => h.app (op ⦋0⦌) (j, t))
        (const_app_vertex (stdSimplex.obj₀Equiv.symm 0) j).symm : h.app _
          (j, stdSimplex.obj₀Equiv.symm 0) = (ι₀ ≫ h).app _ j) ▸ hq j
    · refine (show h.app _ (j, stdSimplex.obj₀Equiv.symm 1) = x from ?_) ▸ hxP
      exact (congrArg (fun φ : J ⟶ (ihom X).obj E => φ.app (op ⦋0⦌) j) hx).trans
        (const_app_vertex x j)
  refine ⟨Subcomplex.lift h hle, ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hxP⟩, ?_, ?_, fun k => ?_⟩
  · rw [← cancel_mono S.ι, Category.assoc, Subcomplex.lift_ι, h₀]
  · exact isColimitCocone_of_comp_fullSubcomplex_ι _ _ (by rwa [Subcomplex.lift_ι])
  · rw [← Category.assoc, Subcomplex.lift_ι]
    exact hev k

/-- Evaluation at an object preserves colimits of colimit-preserving functors. -/
theorem preservesColimitsOfShape_evalAt_colimitPreserving [Quasicategory E]
    (hE : HasColimitsOfShape J E) (k : X _⦋0⦌) :
    PreservesColimitsOfShape J
      ((fullSubcomplex _ (colimitPreserving W X E)).ι ≫ SSet.evalAt E k) :=
  preservesColimitsOfShape_of_exists _ fun q => by
    obtain ⟨h, x, h₀, hh, hev⟩ := exists_isColimitCocone_colimitPreserving hE q
    exact ⟨h, x, h₀, hh, hev k⟩

/-- An edge of a full subcategory of functors is invertible if all its values are. -/
theorem isInvertibleEdge_fullSubcomplex_of_evalAt [Quasicategory E]
    {P : Set (((ihom X).obj E) _⦋0⦌)} (e : (fullSubcomplex _ P : SSet.{u}) _⦋1⦌)
    (he : ∀ k : X _⦋0⦌, E.IsInvertibleEdge ((SSet.evalAt E k).app _ e.1)) :
    IsInvertibleEdge (Edge.mk' e) := by
  refine isInvertibleEdge_fullSubcomplex e ?_
  obtain ⟨I⟩ := isInvertibleEdge_of_components (Edge.mk' e.1) he
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e.1) rfl
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end InfinityCat
