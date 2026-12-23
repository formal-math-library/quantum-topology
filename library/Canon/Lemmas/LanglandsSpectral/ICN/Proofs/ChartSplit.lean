import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.LanglandsSpectral.ICN.AdaptedPoleChart
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramChart
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramSquares
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.Presentation
import Canon.Lemmas.InfinityCat.PathFibreProduct.MapTerms
import Canon.Lemmas.InfinityCat.PathFibreProduct.RigidifiedFibreMap

/-!
# Local systems are the zero locus of the polar part, chart by chart

The diagram of connections with poles is covered by the parts on the two charts, meeting in the
part on the overlap, and local systems glue along the charts.  So local systems are the zero locus
of the polar part of connections with poles as soon as on the second chart and on the overlap they
are the maps out of the parts of the diagram, and on the first chart they are the zero locus of
the polar part of that part.

## Main results

* `LanglandsSpectral.PoleChart.isEquivalenceOver_toZeroLocus_of_charts`
-/

universe u

open CategoryTheory Limits Simplicial AlgebraicGeometry DerivedGeometry InfinityCat
open LanglandsStatement
open SSet (overFibreMap)
open HigherCat (IsWeakEquivalence IsHomotopyPullback)
open CobordismSingularities.Pullback

noncomputable section

namespace LanglandsSpectral.PoleChart

/-- The vertices on the first chart. -/
abbrev IsFirstVertex : ObjectProperty PoleVertex.{u} := fun v =>
  v = .chart₀ ∨ v = .chart₀' ∨ v = .dual₀ ∨ v = .polar ∨ v = .overlap ∨ v = .overlap' ∨ v = .dual

/-- The vertices on the second chart. -/
abbrev IsSecondVertex : ObjectProperty PoleVertex.{u} := fun v =>
  v = .chart₁ ∨ v = .chart₁' ∨ v = .dual₁ ∨ v = .overlap ∨ v = .overlap' ∨ v = .dual

/-- The polar vertices on the first chart. -/
abbrev IsFirstPolarVertex : ObjectProperty IsPolarVertex.{u}.FullSubcategory := fun v =>
  IsFirstVertex v.obj

/-- The bundle vertices on the first chart. -/
abbrev IsFirstBundleVertex : ObjectProperty IsPolarVertex.{u}.FullSubcategory :=
  (fun v => IsBundleVertex v.obj) ⊓ IsFirstPolarVertex

/-- The polar vertices on the first chart, among the vertices on it. -/
abbrev firstPolarToFirst :
    IsFirstPolarVertex.{u}.FullSubcategory ⥤ IsFirstVertex.{u}.FullSubcategory :=
  IsFirstVertex.lift (IsFirstPolarVertex.ι ⋙ IsPolarVertex.ι) fun v => v.property

/-- The bundle vertices on the first chart, among the polar ones. -/
abbrev firstBundleToPolar :
    IsFirstBundleVertex.{u}.FullSubcategory ⥤ IsFirstPolarVertex.{u}.FullSubcategory :=
  ObjectProperty.ιOfLE inf_le_right

/-- The retraction of the polar vertices on the first chart onto the bundle vertices. -/
abbrev firstPolarToBundle :
    IsFirstPolarVertex.{u}.FullSubcategory ⥤ IsFirstBundleVertex.{u}.FullSubcategory :=
  IsFirstBundleVertex.lift (IsFirstPolarVertex.ι ⋙ polarToBundle ⋙ bundleToPolar) fun v => by
    obtain ⟨⟨v, hv⟩, hv'⟩ := v
    rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      simp [IsFirstBundleVertex, IsFirstPolarVertex, IsFirstVertex, IsBundleVertex, polarToBundle,
        collapse, collapseVertex] at hv' ⊢

/-- Functors to the vertices agree when they agree on objects. -/
theorem functor_ext_of_obj {J : Type*} [Category J] {p : ObjectProperty PoleVertex.{u}}
    {Φ Ψ : J ⥤ p.FullSubcategory} (h : ∀ v, (Φ.obj v).obj = (Ψ.obj v).obj) : Φ = Ψ :=
  CategoryTheory.Functor.ext (fun v => ObjectProperty.FullSubcategory.ext (h v))
    fun _ _ _ => InducedCategory.hom_ext (Subsingleton.elim (α := PoleArrow _ _) _ _)

/-- An equivalence over the base of left fibrations is a weak equivalence on fibres. -/
theorem isWeakEquivalence_overFibreMap_of_isEquivalenceOver {B : SSet.{u}} [SSet.Quasicategory B]
    {A A' : Over B} (hA : SSet.leftFibrations A.hom) (hA' : SSet.leftFibrations A'.hom)
    {f : A ⟶ A'} (h : IsEquivalenceOver A.hom A'.hom f.left) (s : B _⦋0⦌) :
    IsWeakEquivalence (overFibreMap f s) := by
  have := hA.innerFibration
  have := hA'.innerFibration
  have := InfinityCat.kanComplex_fibre_of_leftFibration hA s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hA' s
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  exact (SSet.isEquivalence_iff_isWeakEquivalence _).1 (h.isEquivalence_baseChange
    (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _) (pullback.lift_fst _ _ _)
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))

section Squares

variable {L L₀ L₁ L₁₂ E A S R B₀ P₀ B V : SSet.{u}}

/-- A space glued of two pieces over a space glued of two parts, the pieces and parts agreeing on
the second piece and on the intersection, is the first piece with an extension to the whole. -/
theorem isHomotopyPullback_of_parts {r : L ⟶ E} {l₀ : L ⟶ L₀} {l₁ : L ⟶ L₁} {l₀' : L₀ ⟶ L₁₂}
    {l₁' : L₁ ⟶ L₁₂} {eA : E ⟶ A} {eS : E ⟶ S} {aR : A ⟶ R} {sR : S ⟶ R} {t₀ : L₀ ⟶ A}
    {t₁ : L₁ ⟶ S} {t₁₂ : L₁₂ ⟶ R} (hL : IsHomotopyPullback l₀ l₁ l₀' l₁')
    (hE : IsHomotopyPullback eA eS aR sR) (h₁ : IsWeakEquivalence t₁)
    (h₁₂ : IsWeakEquivalence t₁₂) (w₀ : r ≫ eA = l₀ ≫ t₀) (w₁ : r ≫ eS = l₁ ≫ t₁)
    (w₀' : t₀ ≫ aR = l₀' ≫ t₁₂) (w₁' : t₁ ≫ sR = l₁' ≫ t₁₂) :
    IsHomotopyPullback r l₀ eA t₀ := by
  refine (isHomotopyPullback_paste_iff ((isHomotopyPullback_flip_iff _ _ _ _).1 hE) w₀).2 ?_
  refine (HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence
    (HigherCat.isWeakEquivalence_id _) h₁ (HigherCat.isWeakEquivalence_id _) h₁₂
    (w₁.symm.trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) w₁'.symm
    (w₀'.symm.trans (Category.id_comp _).symm) hL.w.symm ?_).1
      ((isHomotopyPullback_flip_iff _ _ _ _).1 hL)
  rw [Category.assoc, ← reassoc_of% w₀, hE.w]

/-- Pasting: the zero locus on a piece gives the zero locus. -/
theorem isHomotopyPullback_of_piece {r : L ⟶ E} {l₀ : L ⟶ L₀} {eA : E ⟶ A} {t₀ : L₀ ⟶ A}
    {b₀ : L₀ ⟶ B₀} {aP : A ⟶ P₀} {z₀ : B₀ ⟶ P₀} {bb : L ⟶ B} {z : B ⟶ V} {u : B ⟶ B₀}
    {eV : E ⟶ V} {vP : V ⟶ P₀} (h₁ : IsHomotopyPullback r l₀ eA t₀)
    (h₀ : IsHomotopyPullback t₀ b₀ aP z₀) (h₃ : IsHomotopyPullback z u vP z₀)
    (w : r ≫ eV = bb ≫ z) (wb : l₀ ≫ b₀ = bb ≫ u) (we : eA ≫ aP = eV ≫ vP) :
    IsHomotopyPullback bb r z eV := by
  refine (isHomotopyPullback_flip_iff _ _ _ _).2 ?_
  refine (isHomotopyPullback_paste_vert_iff h₃ w).2 ?_
  rw [← wb, ← we]
  exact (isHomotopyPullback_paste_vert_iff h₀ h₁.w).1 h₁

end Squares

section Fibres

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {J J' J'' K : Type (u + 1)} [Category.{u} J] [Category.{u} J'] [Category.{u} J'']
  [Category.{u} K] {F : J ⥤ ReductionPoint X} {F' : J' ⥤ ReductionPoint X}
  {F'' : J'' ⥤ ReductionPoint X} {G : K ⥤ ReductionPoint X} (Z : Prestack k)
  (s : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)

omit [CharZero k] in
/-- Maps of fibres of equal maps are equal. -/
theorem overFibreMap_congr {A B : Over (animatedAlgebras k : SSet.{u + 1})} {f g : A ⟶ B}
    (h : f = g) : overFibreMap f s = overFibreMap g s :=
  h ▸ rfl

omit [CharZero k] in
/-- The restrictions along two paths of functors of diagrams agree on fibres. -/
theorem overFibreMap_diagramRestrict_comm {Φ : J' ⥤ J} (h : Φ ⋙ F = F') {Ψ : K ⥤ J'}
    (h' : Ψ ⋙ F' = G) {Φ' : J'' ⥤ J} (g : Φ' ⋙ F = F'') {Ψ' : K ⥤ J''} (g' : Ψ' ⋙ F'' = G)
    (e : Ψ ⋙ Φ = Ψ' ⋙ Φ') :
    overFibreMap (diagramRestrict Z Φ h) s ≫ overFibreMap (diagramRestrict Z Ψ h') s =
      overFibreMap (diagramRestrict Z Φ' g) s ≫ overFibreMap (diagramRestrict Z Ψ' g') s := by
  rw [← pathFibreProduct.overFibreMap_comp_eq, ← pathFibreProduct.overFibreMap_comp_eq,
    diagramRestrict_comp, diagramRestrict_comp]
  exact overFibreMap_congr s (diagramRestrict_congr Z e _)

omit [CharZero k] in
/-- Composable restrictions on fibres. -/
theorem overFibreMap_diagramRestrict_comp {Φ : J' ⥤ J} (h : Φ ⋙ F = F') {Ψ : J'' ⥤ J'}
    (h' : Ψ ⋙ F' = F'') {Χ : J'' ⥤ J} (g : Χ ⋙ F = F'') (e : Ψ ⋙ Φ = Χ) :
    overFibreMap (diagramRestrict Z Φ h) s ≫ overFibreMap (diagramRestrict Z Ψ h') s =
      overFibreMap (diagramRestrict Z Χ g) s := by
  rw [← pathFibreProduct.overFibreMap_comp_eq, diagramRestrict_comp]
  exact overFibreMap_congr s (diagramRestrict_congr Z e _)

omit [CharZero k] in
/-- Restriction along the identity is the identity on fibres. -/
theorem overFibreMap_diagramRestrict_id {Φ : J ⥤ J} (h : Φ ⋙ F = F) (e : Φ = 𝟭 J) :
    overFibreMap (diagramRestrict Z Φ h) s = 𝟙 _ := by
  rw [overFibreMap_congr s ((diagramRestrict_congr Z e h).trans (diagramRestrict_id Z))]
  exact pullback.map_id

omit [CharZero k] in
/-- Restriction along an isomorphism of diagrams is an isomorphism on fibres. -/
theorem isIso_overFibreMap_diagramRestrict (Φ : J' ⥤ J) (h : Φ ⋙ F = F') (Ψ : J ⥤ J')
    (h' : Ψ ⋙ F' = F) (e : Ψ ⋙ Φ = 𝟭 J) (e' : Φ ⋙ Ψ = 𝟭 J') :
    IsIso (overFibreMap (diagramRestrict Z Φ h) s) :=
  ⟨overFibreMap (diagramRestrict Z Ψ h') s,
    (overFibreMap_diagramRestrict_comp Z s h h' (Functor.id_comp F) e).trans
      (overFibreMap_diagramRestrict_id Z s _ rfl),
    (overFibreMap_diagramRestrict_comp Z s h' h (Functor.id_comp F') e').trans
      (overFibreMap_diagramRestrict_id Z s _ rfl)⟩

omit [CharZero k] in
/-- Let a diagram covered by two parts retract onto the first compatibly with the second.  Then
maps out of the first are those out of the whole whose restriction to the second part comes from
the intersection. -/
theorem isHomotopyPullback_retraction (P Q : ObjectProperty J)
    (hPQ : ∀ ⦃x y : J⦄, (x ⟶ y) → ¬ P x → Q y) (hQP : ∀ ⦃x y : J⦄, (x ⟶ y) → ¬ Q x → P y)
    {i : J' ⥤ J} (hi : i ⋙ F = F') (hiP : ∀ v, P (i.obj v)) {ρ : J ⥤ J'} (hρ : ρ ⋙ F' = F)
    (hiρ : i ⋙ ρ = 𝟭 J') (hρi : P.ι ⋙ ρ ⋙ i = P.ι)
    (hiρP : (P.ι ⋙ ρ) ⋙ P.lift i hiP = 𝟭 _)
    {σ : Q.FullSubcategory ⥤ (P ⊓ Q).FullSubcategory}
    (hσ : σ ⋙ (P ⊓ Q).ι ⋙ F = Q.ι ⋙ F) (hσρ : σ ⋙ (P ⊓ Q).ι ⋙ ρ = Q.ι ⋙ ρ)
    (hσi : ObjectProperty.ιOfLE (inf_le_right : P ⊓ Q ≤ Q) ⋙ σ = 𝟭 _) :
    IsHomotopyPullback (overFibreMap (diagramRestrict Z ρ hρ) s)
      (overFibreMap (diagramRestrict Z ((P ⊓ Q).ι ⋙ ρ)
        (congrArg ((P ⊓ Q).ι ⋙ ·) hρ)) s)
      (overFibreMap (diagramRestrict (F := F) Z Q.ι rfl) s)
      (overFibreMap (diagramRestrict (F' := Q.ι ⋙ F) Z σ hσ) s) := by
  have := animatedAlgebras.quasicategory k
  have hL' : P.lift i hiP ⋙ P.ι ⋙ F = F' := hi
  have hL : (P.ι ⋙ ρ) ⋙ F' = P.ι ⋙ F := congrArg (P.ι ⋙ ·) hρ
  have := isIso_overFibreMap_diagramRestrict Z s (P.lift i hiP) hL' (P.ι ⋙ ρ) hL hiρP hiρ
  have hV := isHomotopyPullback_fibre_diagramRestrict F P Q Z hPQ hQP s
  have hV' : IsHomotopyPullback (overFibreMap (diagramRestrict Z i hi) s)
      (overFibreMap (diagramRestrict (F := F) Z Q.ι rfl) s)
      (overFibreMap (diagramRestrict Z ((P ⊓ Q).ι ⋙ ρ) (congrArg ((P ⊓ Q).ι ⋙ ·) hρ)) s)
      (overFibreMap (diagramRestrict (F := Q.ι ⋙ F) Z
        (ObjectProperty.ιOfLE (inf_le_right : P ⊓ Q ≤ Q)) (rfl : _ = (P ⊓ Q).ι ⋙ F)) s) := by
    refine (HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence
      (HigherCat.isWeakEquivalence_id _) (HigherCat.isWeakEquivalence_of_isIso
        (overFibreMap (diagramRestrict Z (P.lift i hiP) hL') s))
      (HigherCat.isWeakEquivalence_id _) (HigherCat.isWeakEquivalence_id _) ?_
      ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
      ((Category.comp_id _).trans (Category.id_comp _).symm) hV.w ?_).1 hV
    · exact (overFibreMap_diagramRestrict_comp Z s _ _ hi rfl).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (overFibreMap_diagramRestrict_comp Z s hL' _ _
        (congrArg (ObjectProperty.ιOfLE (inf_le_left : P ⊓ Q ≤ P) ⋙ ·) hiρP)).symm
    · refine overFibreMap_diagramRestrict_comm Z s _ _ _ _ ?_
      exact congrArg (ObjectProperty.ιOfLE (inf_le_left : P ⊓ Q ≤ P) ⋙ ·) hρi
  refine (isHomotopyPullback_paste_iff hV'
    (overFibreMap_diagramRestrict_comm Z s _ _ _ _ hσρ.symm)).2 ?_
  rw [(overFibreMap_diagramRestrict_comp Z s hρ hi (Functor.id_comp _) hiρ).trans
      (overFibreMap_diagramRestrict_id Z s _ rfl),
    (overFibreMap_diagramRestrict_comp Z s hσ _ (Functor.id_comp _) hσi).trans
      (overFibreMap_diagramRestrict_id Z s _ rfl)]
  have := kanComplex_fibre_of_leftFibration (diagramStack F' Z).property s
  have := kanComplex_fibre_of_leftFibration (diagramStack ((P ⊓ Q).ι ⋙ F) Z).property s
  exact HigherCat.isHomotopyPullback_id_left _

omit [CharZero k] in
/-- Let a diagram on a scheme covered by two opens be covered by parts in them, the maps out of
the second part and of the intersection being local systems on the second open and on the
intersection.  Then local systems on the scheme are those on the first open with an extension of
their restriction to the first part. -/
theorem isHomotopyPullback_restrictToDiagram (P Q : ObjectProperty J)
    (hPQ : ∀ ⦃x y : J⦄, (x ⟶ y) → ¬ P x → Q y) (hQP : ∀ ⦃x y : J⦄, (x ⟶ y) → ¬ Q x → P y)
    {U U₁ U₂ : Over (Spec (CommRingCat.of k))} {a : U ⟶ U₁} {b : U ⟶ U₂} {c : U₁ ⟶ X}
    {d : U₂ ⟶ X} [IsOpenImmersion c.left] [IsOpenImmersion d.left] (hab : IsPullback a b c d)
    (hcov : Set.range c.left ∪ Set.range d.left = Set.univ)
    (hbasic : ∀ (s : (animatedAlgebras k) _⦋0⦌) (n : ℕ)
      (f : Fin n → pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k)) s),
      Ideal.span (Set.range f) = ⊤ →
        LeftLocalization.Restricts (LeftLocalization.subι (LeftLocalization.sliceEnd s)
          (fullSubcomplex _ (unitArrows (animatedAlgebras.piZero k) f))) Z.obj)
    {θ₁ : diagramSupport (P.ι ⋙ F) ⟶ (schemeDeRham U₁).obj}
    (hθ₁ : θ₁ ≫ chartDeRhamMap c = diagramToDeRham (P.ι ⋙ F))
    {θ₂ : diagramSupport (Q.ι ⋙ F) ⟶ (schemeDeRham U₂).obj}
    (hθ₂ : θ₂ ≫ chartDeRhamMap d = diagramToDeRham (Q.ι ⋙ F))
    {θ : diagramSupport ((P ⊓ Q).ι ⋙ F) ⟶ (schemeDeRham U).obj}
    (hθ : θ ≫ chartDeRhamMap (a ≫ c) = diagramToDeRham ((P ⊓ Q).ι ⋙ F))
    (h₂ : IsWeakEquivalence (overFibreMap (mappingFibration.precomp θ₂ Z.obj) s))
    (h : IsWeakEquivalence (overFibreMap (mappingFibration.precomp θ Z.obj) s)) :
    IsHomotopyPullback (overFibreMap (restrictToDiagram F Z) s)
      (overFibreMap (mappingFibration.precomp (chartDeRhamMap c) Z.obj) s)
      (overFibreMap (diagramRestrict (F := F) Z P.ι rfl) s)
      (overFibreMap (mappingFibration.precomp θ₁ Z.obj) s) := by
  have := animatedAlgebras.quasicategory k
  have hθa : diagramSupportMap (F := P.ι ⋙ F) (ObjectProperty.ιOfLE (inf_le_left : P ⊓ Q ≤ P))
      (rfl : _ = (P ⊓ Q).ι ⋙ F) ≫ θ₁ = θ ≫ chartDeRhamMap a := by
    refine eq_of_comp_chartDeRhamMap c ?_
    rw [Category.assoc, hθ₁, diagramSupportMap_toDeRham, Category.assoc, ← chartDeRhamMap_comp, hθ]
  have hθb : diagramSupportMap (F := Q.ι ⋙ F) (ObjectProperty.ιOfLE (inf_le_right : P ⊓ Q ≤ Q))
      (rfl : _ = (P ⊓ Q).ι ⋙ F) ≫ θ₂ = θ ≫ chartDeRhamMap b := by
    refine eq_of_comp_chartDeRhamMap d ?_
    rw [Category.assoc, hθ₂, diagramSupportMap_toDeRham, Category.assoc, ← chartDeRhamMap_comp,
      ← hab.w, hθ]
  have w : restrictToDiagram F Z ≫ diagramRestrict Z P.ι (rfl : _ = P.ι ⋙ F) =
      mappingFibration.precomp (chartDeRhamMap c) Z.obj ≫ mappingFibration.precomp θ₁ Z.obj := by
    rw [restrictToDiagram_diagramRestrict, ← mappingFibration.precomp_comp', hθ₁]
    rfl
  have wab : mappingFibration.precomp (chartDeRhamMap c) Z.obj ≫
      mappingFibration.precomp (chartDeRhamMap a) Z.obj =
      mappingFibration.precomp (chartDeRhamMap d) Z.obj ≫
        mappingFibration.precomp (chartDeRhamMap b) Z.obj := by
    rw [← mappingFibration.precomp_comp', ← mappingFibration.precomp_comp',
      ← chartDeRhamMap_comp, ← chartDeRhamMap_comp, hab.w]
  have hX : SSet.leftFibrations (mappingFibration (schemeDeRham X).obj Z.obj).hom :=
    mappingFibration.leftFibrations_hom Z.property
  have hUa : SSet.leftFibrations (mappingFibration (schemeDeRham U₁).obj Z.obj).hom :=
    mappingFibration.leftFibrations_hom Z.property
  have hUb : SSet.leftFibrations (mappingFibration (schemeDeRham U₂).obj Z.obj).hom :=
    mappingFibration.leftFibrations_hom Z.property
  have hUc : SSet.leftFibrations (mappingFibration (schemeDeRham U).obj Z.obj).hom :=
    mappingFibration.leftFibrations_hom Z.property
  let π := pathFibreProduct.lift (mappingFibration.precomp (chartDeRhamMap c) Z.obj)
    (mappingFibration.precomp (chartDeRhamMap d) Z.obj) wab
  have hY := pathFibreProduct.leftFibrations_hom
    (mappingFibration.precomp (chartDeRhamMap a) Z.obj)
    (mappingFibration.precomp (chartDeRhamMap b) Z.obj) hUa hUb hUc
  have hg : IsEquivalenceOver _ _ π.left :=
    isEquivalenceOver_chartGluing hab hcov Z.property hbasic
  have hE : IsWeakEquivalence (overFibreMap π s) :=
    isWeakEquivalence_overFibreMap_of_isEquivalenceOver (f := π) hX hY hg s
  have hLS := (pathFibreProduct.isWeakEquivalence_fibre_lift_iff
    (mappingFibration.precomp (chartDeRhamMap a) Z.obj)
    (mappingFibration.precomp (chartDeRhamMap b) Z.obj)
    hUa hUb hUc (mappingFibration.precomp (chartDeRhamMap c) Z.obj)
    (mappingFibration.precomp (chartDeRhamMap d) Z.obj) wab s).1 hE
  have hU := isHomotopyPullback_fibre_diagramRestrict F P Q Z hPQ hQP s
  have w₁ : overFibreMap (restrictToDiagram F Z) s ≫
      overFibreMap (diagramRestrict (F := F) Z Q.ι rfl) s =
      overFibreMap (mappingFibration.precomp (chartDeRhamMap d) Z.obj) s ≫
        overFibreMap (mappingFibration.precomp θ₂ Z.obj) s := by
    rw [← pathFibreProduct.overFibreMap_comp_eq, ← pathFibreProduct.overFibreMap_comp_eq]
    refine overFibreMap_congr s ?_
    rw [restrictToDiagram_diagramRestrict, ← mappingFibration.precomp_comp', hθ₂]
    rfl
  have w₀ : overFibreMap (restrictToDiagram F Z) s ≫
      overFibreMap (diagramRestrict (F := F) Z P.ι rfl) s =
      overFibreMap (mappingFibration.precomp (chartDeRhamMap c) Z.obj) s ≫
        overFibreMap (mappingFibration.precomp θ₁ Z.obj) s := by
    rw [← pathFibreProduct.overFibreMap_comp_eq, ← pathFibreProduct.overFibreMap_comp_eq]
    exact overFibreMap_congr s w
  have w₀' : overFibreMap (mappingFibration.precomp θ₁ Z.obj) s ≫
      overFibreMap (diagramRestrict (F := P.ι ⋙ F) Z
        (ObjectProperty.ιOfLE (inf_le_left : P ⊓ Q ≤ P)) (rfl : _ = (P ⊓ Q).ι ⋙ F)) s =
      overFibreMap (mappingFibration.precomp (chartDeRhamMap a) Z.obj) s ≫
        overFibreMap (mappingFibration.precomp θ Z.obj) s := by
    refine (pathFibreProduct.overFibreMap_comp_eq _ _).symm.trans
      ((overFibreMap_congr s ?_).trans (pathFibreProduct.overFibreMap_comp_eq _ _))
    exact (mappingFibration.precomp_comp' _ _ _).symm.trans
      ((congrArg (mappingFibration.precomp · Z.obj) hθa).trans
        (mappingFibration.precomp_comp' _ _ _))
  have w₁' : overFibreMap (mappingFibration.precomp θ₂ Z.obj) s ≫
      overFibreMap (diagramRestrict (F := Q.ι ⋙ F) Z
        (ObjectProperty.ιOfLE (inf_le_right : P ⊓ Q ≤ Q)) (rfl : _ = (P ⊓ Q).ι ⋙ F)) s =
      overFibreMap (mappingFibration.precomp (chartDeRhamMap b) Z.obj) s ≫
        overFibreMap (mappingFibration.precomp θ Z.obj) s := by
    refine (pathFibreProduct.overFibreMap_comp_eq _ _).symm.trans
      ((overFibreMap_congr s ?_).trans (pathFibreProduct.overFibreMap_comp_eq _ _))
    exact (mappingFibration.precomp_comp' _ _ _).symm.trans
      ((congrArg (mappingFibration.precomp · Z.obj) hθb).trans
        (mappingFibration.precomp_comp' _ _ _))
  exact isHomotopyPullback_of_parts hLS hU h₂ h w₀ w₁ w₀' w₁'

omit [CharZero k] in
/-- Restriction of local systems to a chart and to a smaller diagram. -/
theorem overFibreMap_precomp_comm {U : Over (Spec (CommRingCat.of k))} {c : U ⟶ X}
    {θ : diagramSupport F ⟶ (schemeDeRham U).obj} (hθ : θ ≫ chartDeRhamMap c = diagramToDeRham F)
    {Φ : K ⥤ J} (h : Φ ⋙ F = G) {Ψ : K ⥤ J'} (g : Ψ ⋙ F' = G) :
    overFibreMap (mappingFibration.precomp (chartDeRhamMap c) Z.obj) s ≫
        overFibreMap (mappingFibration.precomp θ Z.obj ≫ diagramRestrict Z Φ h) s =
      overFibreMap (restrictToDiagram F' Z) s ≫ overFibreMap (diagramRestrict Z Ψ g) s := by
  rw [← pathFibreProduct.overFibreMap_comp_eq, ← pathFibreProduct.overFibreMap_comp_eq]
  refine overFibreMap_congr s ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ diagramRestrict Z Φ h)
    ((mappingFibration.precomp_comp' _ _ _).symm.trans
      (congrArg (mappingFibration.precomp · Z.obj) hθ))).trans
    ((restrictToDiagram_diagramRestrict Z Φ h).trans
      (restrictToDiagram_diagramRestrict Z Ψ g).symm))

end Fibres

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (P : PoleChart X)

/-- The part of the diagram on the first chart. -/
abbrev firstDiagram : IsFirstVertex.{u}.FullSubcategory ⥤ ReductionPoint X :=
  IsFirstVertex.ι ⋙ P.poleDiagram

/-- The part of the diagram on the second chart. -/
abbrev secondDiagram : IsSecondVertex.{u}.FullSubcategory ⥤ ReductionPoint X :=
  IsSecondVertex.ι ⋙ P.poleDiagram

/-- The part of the diagram on the overlap. -/
abbrev overlapDiagram :
    (IsFirstVertex ⊓ IsSecondVertex : ObjectProperty PoleVertex.{u}).FullSubcategory ⥤
      ReductionPoint X :=
  (IsFirstVertex ⊓ IsSecondVertex : ObjectProperty PoleVertex.{u}).ι ⋙ P.poleDiagram

/-- The polar part of the diagram on the first chart. -/
abbrev firstPolarDiagram : IsFirstPolarVertex.{u}.FullSubcategory ⥤ ReductionPoint X :=
  IsFirstPolarVertex.ι ⋙ P.polarDiagram

/-- The bundle part of the diagram on the first chart. -/
abbrev firstBundleDiagram : IsFirstBundleVertex.{u}.FullSubcategory ⥤ ReductionPoint X :=
  IsFirstBundleVertex.ι ⋙ P.polarDiagram

omit [CharZero k] in
/-- The retraction is compatible with the classical points. -/
theorem firstPolarToBundle_firstBundleDiagram :
    firstPolarToBundle ⋙ P.firstBundleDiagram = P.firstPolarDiagram :=
  congrArg (IsFirstPolarVertex.ι ⋙ ·) P.polarToBundle_bundleDiagram

omit [CharZero k] in
/-- The second part lies in the second chart. -/
theorem exists_lift_secondDiagram (v : IsSecondVertex.{u}.FullSubcategory) :
    ∃ a, a ≫ P.ι₁ = (P.secondDiagram.obj v).2 := by
  obtain ⟨v, hv⟩ := v
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact ⟨_, rfl⟩
      | exact ⟨_, (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) P.ι_comm.symm)⟩

omit [CharZero k] in
/-- The first part lies in the first chart. -/
theorem exists_lift_firstDiagram (v : IsFirstVertex.{u}.FullSubcategory) :
    ∃ a, a ≫ P.ι₀ = (P.firstDiagram.obj v).2 := by
  obtain ⟨v, hv⟩ := v
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact ⟨_, rfl⟩
      | exact ⟨_, Category.assoc _ _ _⟩

omit [CharZero k] in
/-- The common part lies in the overlap. -/
theorem exists_lift_overlapDiagram
    (v : (IsFirstVertex ⊓ IsSecondVertex : ObjectProperty PoleVertex.{u}).FullSubcategory) :
    ∃ a, a ≫ algHomEquivSpec P.C.i₀ ≫ P.ι₀ = (P.overlapDiagram.obj v).2 := by
  obtain ⟨v, hv, hv'⟩ := v
  rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact ⟨_, rfl⟩
      | simp [IsFirstVertex] at hv

variable (Z : Prestack k)

omit [CharZero k] in
/-- Bundles with zero polar part are the bundles whose polar part on the first chart is zero. -/
theorem isHomotopyPullback_zeroPolar (s : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    IsHomotopyPullback (overFibreMap (P.zeroPolar Z) s)
      (overFibreMap (diagramRestrict (F := P.bundleDiagram) Z
        (IsFirstBundleVertex.ι ⋙ polarToBundle)
        (congrArg (IsFirstBundleVertex.ι ⋙ ·) P.polarToBundle_bundleDiagram)) s)
      (overFibreMap (diagramRestrict (F := P.polarDiagram) Z IsFirstPolarVertex.ι rfl) s)
      (overFibreMap (diagramRestrict (F := P.firstBundleDiagram) Z firstPolarToBundle
        P.firstPolarToBundle_firstBundleDiagram) s) := by
  delta zeroPolar
  refine isHomotopyPullback_retraction (F := P.polarDiagram) (F' := P.bundleDiagram) Z s
    (fun v => IsBundleVertex v.obj) IsFirstPolarVertex
    ?_ ?_ P.bundleToPolar_polarDiagram (fun v => v.property) P.polarToBundle_bundleDiagram
    bundleToPolar_polarToBundle ?_ ?_ P.firstPolarToBundle_firstBundleDiagram ?_ ?_
  · intro x y f hx
    obtain ⟨x, hx'⟩ := x
    obtain ⟨y, hy'⟩ := y
    obtain ⟨f⟩ := f
    change PoleArrow x y at f
    rcases hx' with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy' with rfl | rfl | rfl | rfl | rfl <;> cases f <;>
        simp [IsFirstPolarVertex, IsFirstVertex, IsBundleVertex] at hx ⊢
  · intro x y f hx
    obtain ⟨x, hx'⟩ := x
    obtain ⟨y, hy'⟩ := y
    obtain ⟨f⟩ := f
    change PoleArrow x y at f
    rcases hx' with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy' with rfl | rfl | rfl | rfl | rfl <;> cases f <;>
        simp [IsFirstPolarVertex, IsFirstVertex, IsBundleVertex] at hx ⊢
  · exact functor_ext_of_obj fun ⟨⟨v, hv⟩, hv'⟩ => by
      rcases hv' with h | h | h | h <;> (cases h; rfl)
  · refine CategoryTheory.Functor.ext (fun v => ?_) fun _ _ _ => InducedCategory.hom_ext
      (InducedCategory.hom_ext (Subsingleton.elim (α := PoleArrow _ _) _ _))
    obtain ⟨⟨v, hv⟩, hv'⟩ := v
    refine ObjectProperty.FullSubcategory.ext (ObjectProperty.FullSubcategory.ext ?_)
    rcases hv' with h | h | h | h <;> (cases h; rfl)
  · exact functor_ext_of_obj fun ⟨⟨v, hv⟩, hv'⟩ => by
      rcases hv with h | h | h | h | h <;> (cases h; rfl)
  · refine CategoryTheory.Functor.ext (fun v => ?_) fun _ _ _ => InducedCategory.hom_ext
      (InducedCategory.hom_ext (Subsingleton.elim (α := PoleArrow _ _) _ _))
    obtain ⟨⟨v, hv⟩, hv', hv''⟩ := v
    refine ObjectProperty.FullSubcategory.ext (ObjectProperty.FullSubcategory.ext ?_)
    rcases hv' with h | h | h | h <;> (cases h; rfl)

omit [CharZero k] in
/-- **Local systems are the zero locus of the polar part if they are so chart by chart.** -/
theorem isEquivalenceOver_toZeroLocus_of_charts (hP : P.IsAdapted)
    (hbasic : ∀ (s : (animatedAlgebras k) _⦋0⦌) (n : ℕ)
      (f : Fin n → pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k)) s),
      Ideal.span (Set.range f) = ⊤ →
        LeftLocalization.Restricts (LeftLocalization.subι (LeftLocalization.sliceEnd s)
          (fullSubcomplex _ (unitArrows (animatedAlgebras.piZero k) f))) Z.obj)
    (h₁ : ∀ θ, θ ≫ chartDeRhamMap P.ι₁ = diagramToDeRham P.secondDiagram → ∀ s,
      IsWeakEquivalence (overFibreMap (mappingFibration.precomp θ Z.obj) s))
    (h₁₂ : ∀ θ, θ ≫ chartDeRhamMap (algHomEquivSpec P.C.i₀ ≫ P.ι₀) =
        diagramToDeRham P.overlapDiagram → ∀ s,
      IsWeakEquivalence (overFibreMap (mappingFibration.precomp θ Z.obj) s))
    (h₀ : ∀ θ, θ ≫ chartDeRhamMap P.ι₀ = diagramToDeRham P.firstDiagram → ∀ s,
      IsHomotopyPullback (overFibreMap (mappingFibration.precomp θ Z.obj) s)
        (overFibreMap (mappingFibration.precomp θ Z.obj ≫
          diagramRestrict (F := P.firstDiagram) Z (firstBundleToPolar ⋙ firstPolarToFirst)
            (rfl : _ = P.firstBundleDiagram)) s)
        (overFibreMap (diagramRestrict (F := P.firstDiagram) Z firstPolarToFirst
          (rfl : _ = P.firstPolarDiagram)) s)
        (overFibreMap (diagramRestrict Z firstPolarToBundle
          P.firstPolarToBundle_firstBundleDiagram) s)) :
    IsEquivalenceOver (localSystems X Z).obj.hom
      (pathFibreProduct (P.zeroPolar Z) (P.polarPart Z)).hom (P.toZeroLocus Z).left := by
  have := animatedAlgebras.quasicategory k
  have := hP.isOpenImmersion₀
  have := hP.isOpenImmersion₁
  have : IsOpenImmersion (algHomEquivSpec P.C.i₀ ≫ P.ι₀).left := by
    have : IsOpenImmersion (algHomEquivSpec P.C.i₀).left :=
      MorphismProperty.of_isPullback (hP.isPullback.map (Over.forget _)).flip ‹_›
    exact inferInstanceAs (IsOpenImmersion ((algHomEquivSpec P.C.i₀).left ≫ P.ι₀.left))
  obtain ⟨θ₀, hθ₀⟩ := exists_diagramToChart P.ι₀ P.firstDiagram P.exists_lift_firstDiagram
  obtain ⟨θ₁, hθ₁⟩ := exists_diagramToChart P.ι₁ P.secondDiagram P.exists_lift_secondDiagram
  obtain ⟨θ, hθ⟩ := exists_diagramToChart (algHomEquivSpec P.C.i₀ ≫ P.ι₀) P.overlapDiagram
    P.exists_lift_overlapDiagram
  have hLS : SSet.leftFibrations (localSystems X Z).obj.hom := (localSystems X Z).property
  have hY := pathFibreProduct.leftFibrations_hom (P.zeroPolar Z) (P.polarPart Z)
    (P.bundleStack Z).property (P.poleStack Z).property (P.polarStack Z).property
  refine isEquivalenceOver_of_isWeakEquivalence_fibres hLS hY (P.toZeroLocus Z) fun s => ?_
  have h1 := isHomotopyPullback_restrictToDiagram (F := P.poleDiagram) Z s IsFirstVertex
    IsSecondVertex
    (fun x y f hx => by
      change PoleArrow x y at f
      cases f <;> simp [IsFirstVertex, IsSecondVertex] at hx ⊢)
    (fun x y f hx => by
      change PoleArrow x y at f
      cases f <;> simp [IsFirstVertex, IsSecondVertex] at hx ⊢)
    hP.isPullback hP.covers hbasic hθ₀ hθ₁ hθ (h₁ θ₁ hθ₁ s) (h₁₂ θ hθ s)
  have h3 := P.isHomotopyPullback_zeroPolar Z s
  have w : overFibreMap (restrictToDiagram P.poleDiagram Z) s ≫ overFibreMap (P.polarPart Z) s =
      overFibreMap (restrictToDiagram P.bundleDiagram Z) s ≫ overFibreMap (P.zeroPolar Z) s := by
    rw [← pathFibreProduct.overFibreMap_comp_eq, ← pathFibreProduct.overFibreMap_comp_eq]
    exact overFibreMap_congr s (P.restrictToDiagram_zeroPolar Z).symm
  have hw := isHomotopyPullback_of_piece h1 (h₀ θ₀ hθ₀ s) h3 w
    (overFibreMap_precomp_comm Z s hθ₀ _ _) (overFibreMap_diagramRestrict_comm Z s _ _ _ _ rfl)
  exact (pathFibreProduct.isWeakEquivalence_fibre_lift_iff (P.zeroPolar Z) (P.polarPart Z)
    (P.bundleStack Z).property (P.poleStack Z).property (P.polarStack Z).property
    (restrictToDiagram P.bundleDiagram Z) (restrictToDiagram P.poleDiagram Z)
    (P.restrictToDiagram_zeroPolar Z) s).2 hw

end LanglandsSpectral.PoleChart

end
