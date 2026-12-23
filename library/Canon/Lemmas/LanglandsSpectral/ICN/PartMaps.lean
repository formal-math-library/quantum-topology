import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.PathFibreProduct.MapTerms
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# Parts of objects over a base and fibre products by paths of parts

A map over the base that sends the points of a part into a part restricts to these parts.  When
every point of a fibre product by paths has its two points in parts of the factors, it is the fibre
product by paths of the parts: the paths between two points of a full part stay in it.

## Main definitions and results

* `LanglandsSpectral.fullPart W P`, with `fullPartι` and `fullPartMap`.
* `LanglandsSpectral.isIso_pathFibreProductOfParts`: fibre products by paths of parts containing
  all points.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace LanglandsSpectral

open InfinityCat

variable {B : SSet.{u}}

/-- The part of an object over a base spanned by a set of its vertices. -/
abbrev fullPart (W : Over B) (P : Set (W.left _⦋0⦌)) : Over B :=
  Over.mk ((fullSubcomplex W.left P).ι ≫ W.hom)

/-- The inclusion of a part. -/
def fullPartι (W : Over B) (P : Set (W.left _⦋0⦌)) : fullPart W P ⟶ W :=
  Over.homMk (fullSubcomplex W.left P).ι rfl

instance (W : Over B) (P : Set (W.left _⦋0⦌)) : Mono (fullPartι W P).left :=
  inferInstanceAs (Mono (fullSubcomplex W.left P).ι)

variable {W W' : Over B}

/-- A map with values in a part, corestricted. -/
def fullPartLift (r : W' ⟶ W) {P : Set (W.left _⦋0⦌)} (h : ∀ x, r.left.app _ x ∈ P) :
    W' ⟶ fullPart W P :=
  Over.homMk (SSet.Subcomplex.lift r.left (range_le_fullSubcomplex r.left h))
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ W.hom) (SSet.Subcomplex.lift_ι r.left
        (range_le_fullSubcomplex r.left h))).trans (Over.w r)))

/-- The corestriction followed by the inclusion. -/
@[reassoc (attr := simp)]
theorem fullPartLift_ι (r : W' ⟶ W) {P : Set (W.left _⦋0⦌)} (h : ∀ x, r.left.app _ x ∈ P) :
    fullPartLift r h ≫ fullPartι W P = r :=
  Over.OverMorphism.ext (SSet.Subcomplex.lift_ι r.left (range_le_fullSubcomplex r.left h))

/-- A map over the base restricted to parts. -/
def fullPartMap (r : W' ⟶ W) {P' : Set (W'.left _⦋0⦌)} {P : Set (W.left _⦋0⦌)}
    (h : ∀ x ∈ P', r.left.app _ x ∈ P) : fullPart W' P' ⟶ fullPart W P :=
  fullPartLift (fullPartι W' P' ≫ r) fun x ↦ h _ ((vertex_mem_fullSubcomplex_iff x.1).1 x.2)

/-- The restricted map lies under the map. -/
@[simp]
theorem fullPartMap_ι (r : W' ⟶ W) {P' : Set (W'.left _⦋0⦌)} {P : Set (W.left _⦋0⦌)}
    (h : ∀ x ∈ P', r.left.app _ x ∈ P) :
    fullPartMap r h ≫ fullPartι W P = fullPartι W' P' ≫ r :=
  fullPartLift_ι _ _

/-- A part closed under targets of edges of a left fibration is a left fibration. -/
theorem leftFibrations_fullPart (hW : SSet.leftFibrations W.hom) {P : Set (W.left _⦋0⦌)}
    (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P) : SSet.leftFibrations (fullPart W P).hom :=
  MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
    (leftFibrations_fullSubcomplex_ι P hP) hW

/-- The vertices of a homotopy are those of its two ends. -/
private theorem forall_homotopy_mem {Z X : SSet.{u}} (H : Z ⊗ Δ[1] ⟶ X) {R : Set (X _⦋0⦌)}
    (h₀ : ∀ z, (SSet.ι₀ ≫ H).app _ z ∈ R) (h₁ : ∀ z, (SSet.ι₁ ≫ H).app _ z ∈ R)
    (y : (Z ⊗ Δ[1] : SSet.{u}) _⦋0⦌) : H.app _ y ∈ R := by
  obtain ⟨z, v⟩ := y
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases i
  · exact h₀ z
  · exact h₁ z

section

open pathFibreProduct

variable {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V) {P : Set (X.left _⦋0⦌)}
  {Q : Set (U.left _⦋0⦌)} {R : Set (V.left _⦋0⦌)} (hf : ∀ x ∈ P, f.left.app _ x ∈ R)
  (hg : ∀ x ∈ Q, g.left.app _ x ∈ R)

/-- The map from the fibre product by paths of parts. -/
abbrev pathFibreProductOfParts : pathFibreProduct (fullPartMap f hf) (fullPartMap g hg) ⟶
    pathFibreProduct f g :=
  mapTerms (fullPartι X P) (fullPartι U Q) (fullPartι V R) (fullPartMap_ι f hf)
    (fullPartMap_ι g hg)

/-- **Parts containing all points of the fibre product**: the fibre product by paths of parts is
then the whole one. -/
theorem isIso_pathFibreProductOfParts (hP : ∀ z, (fst f g).left.app _ z ∈ P)
    (hQ : ∀ z, (snd f g).left.app _ z ∈ Q) : IsIso (pathFibreProductOfParts f g hf hg) := by
  have hR := forall_homotopy_mem (homotopy f g) (R := R)
    (fun z ↦ by rw [ι₀_homotopy]; exact hf _ (hP z))
    (fun z ↦ by rw [ι₁_homotopy]; exact hg _ (hQ z))
  let G := SSet.Subcomplex.lift (homotopy f g) (range_le_fullSubcomplex _ hR)
  have hG : G ≫ (fullSubcomplex V.left R).ι = homotopy f g := SSet.Subcomplex.lift_ι _ _
  let inv : pathFibreProduct f g ⟶ pathFibreProduct (fullPartMap f hf) (fullPartMap g hg) :=
    ofPath (fullPartLift (fst f g) hP) (fullPartLift (snd f g) hQ) G
      (by
        change G ≫ (fullSubcomplex V.left R).ι ≫ V.hom = _
        rw [reassoc_of% hG]
        exact homotopy_hom f g)
      ((cancel_mono (fullSubcomplex V.left R).ι).1 (by
        rw [Category.assoc, hG, ι₀_homotopy]
        exact congrArg CommaMorphism.left
          (((congrArg (fullPartLift (fst f g) hP ≫ ·) (fullPartMap_ι f hf))).trans
            (fullPartLift_ι_assoc _ _ _)).symm))
      ((cancel_mono (fullSubcomplex V.left R).ι).1 (by
        rw [Category.assoc, hG, ι₁_homotopy]
        exact congrArg CommaMorphism.left
          (((congrArg (fullPartLift (snd f g) hQ ≫ ·) (fullPartMap_ι g hg))).trans
            (fullPartLift_ι_assoc _ _ _)).symm))
  refine ⟨inv, ?_, ?_⟩
  · refine Over.OverMorphism.ext (hom_ext ?_ ?_ ?_)
    · refine (cancel_mono (fullPartι X P).left).1 ?_
      simp only [← Over.comp_left, Category.assoc, Category.id_comp, inv, pathFibreProductOfParts]
      rw [← Category.assoc (ofPath ..), ofPath_fst, fullPartLift_ι, mapTerms_fst]
    · refine (cancel_mono (fullPartι U Q).left).1 ?_
      simp only [← Over.comp_left, Category.assoc, Category.id_comp, inv, pathFibreProductOfParts]
      rw [← Category.assoc (ofPath ..), ofPath_snd, fullPartLift_ι, mapTerms_snd]
    · refine (cancel_mono (fullSubcomplex V.left R).ι).1 ?_
      rw [Over.comp_left, comp_whiskerRight]
      simp only [Category.assoc, inv]
      rw [reassoc_of% (ofPath_homotopy ..), hG]
      exact (mapTerms_homotopy ..).trans (by simp [fullPartι])
  · refine Over.OverMorphism.ext (hom_ext ?_ ?_ ?_)
    · simp only [← Over.comp_left, Category.assoc, Category.id_comp, inv, pathFibreProductOfParts]
      rw [mapTerms_fst, ← Category.assoc, ofPath_fst, fullPartLift_ι]
    · simp only [← Over.comp_left, Category.assoc, Category.id_comp, inv, pathFibreProductOfParts]
      rw [mapTerms_snd, ← Category.assoc, ofPath_snd, fullPartLift_ι]
    · rw [Over.comp_left, comp_whiskerRight, Category.assoc, mapTerms_homotopy, ← Category.assoc,
        ofPath_homotopy]
      exact hG.trans (by simp)

end

end LanglandsSpectral

end
