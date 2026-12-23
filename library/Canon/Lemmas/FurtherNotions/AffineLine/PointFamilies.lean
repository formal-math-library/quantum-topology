import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.InfinityCat.RelativeNerveConstantSections
import Canon.Lemmas.FurtherNotions.AffineLine.StrictPoints
import Canon.Lemmas.SSet.ClassesTransport

/-!
# Families of pointed spaces along an edge

The families of pointed spaces over the edge of a map of Kan complexes are weakly the points of the
source, and restriction to the end of the edge is weakly the map.  So along an edge from an initial
vertex restriction of families acts on homotopy classes as the map does.

## Main results

* `FurtherNotions.exists_square`: families over the edge of a map.
* `FurtherNotions.bijective_postcomp_restriction`: restriction along an edge, on homotopy classes.
* `FurtherNotions.hasSubtraction_families`: subtractions of families.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat CoherentNerve InfinityFoundations
open InfinityCat.Monadicity (valueIncl valueIncl_proj)
open InfinityCat.RelativeNerve
open Export (relativeNerve)

noncomputable section

namespace FurtherNotions

variable {I : Type (u + 1)} [SmallCategory I] (T : I ⥤ Spaces.{u}) {K : SSet.{u + 1}}

/-- Families of elements of the values, as families of pointed spaces. -/
def pointsOver (b : K ⟶ nerve I) : mapOver b (relativeNerve.proj (liftedValues T)) ⟶
    mapOver (b ≫ spacesMap T) pointedSpacesProjection where
  app _ := ↾fun h => ⟨h.1 ≫ pointsMap T, by
    rw [Category.assoc, pointsMap_projection, ← Category.assoc, h.2, Category.assoc]⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (Category.assoc _ _ _)

/-- Families of elements restrict to families of elements. -/
theorem pointsOver_precomp {L : SSet.{u + 1}} {b : K ⟶ nerve I} {b' : L ⟶ nerve I} (g : L ⟶ K)
    (hg : g ≫ b = b') (h : g ≫ b ≫ spacesMap T = b' ≫ spacesMap T) :
    pointsOver T b ≫ mapOver.precomp g h pointedSpacesProjection =
      mapOver.precomp g hg (relativeNerve.proj (liftedValues T)) ≫ pointsOver T b' :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext (Category.assoc _ _ _).symm

/-- The elements of a value, as pointed spaces over a vertex. -/
def vertexPoints (i : I) : (liftedValues T).obj i ⟶
    mapOver ((SSet.const (Monadicity.objVertex i) : Δ[0] ⟶ nerve I) ≫ spacesMap T)
      pointedSpacesProjection :=
  pointConstants (liftedValues T) i ≫ pointsOver T _

/-- They are weakly all of them. -/
theorem isWeakEquivalence_vertexPoints (i : I) :
    HigherCat.IsWeakEquivalence (vertexPoints T i) := by
  have hz := nerveToCoherent_objVertex T i
  let z := vertexOf (T.obj i)
  let V := (liftedValues T).obj i
  let s : V ⟶ altSliceUnder kanComplexNerve.point.{u} := valueIncl (liftedValues T) i ≫ pointsMap T
  have w : s ≫ pointedSpacesProjection = stdSimplex.isTerminalObj₀.from V ≫ SSet.const z := by
    rw [Category.assoc, pointsMap_projection, ← Category.assoc, valueIncl_proj, const_comp, hz,
      comp_const]
  have key : ∀ (p : Δ[0] ⟶ kanComplexNerve.{u}) (_ : p = SSet.const z)
      (κ : V ⟶ mapOver p pointedSpacesProjection)
      (_ : (Δ[0] ◁ κ) ≫ mapOver.ev p pointedSpacesProjection = snd _ _ ≫ s),
      HigherCat.IsWeakEquivalence κ := by
    rintro _ rfl κ hκ
    have e : κ = pullback.lift s _ w ≫ (mapOver.pointIso pointedSpacesProjection z).inv := by
      refine mapOver.hom_ext _ _ (hκ.trans ?_)
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.pointIso,
        mapOver.whiskerLeft_curry_ev, whiskerLeft_snd_assoc, pullback.lift_fst]
    rw [e]
    exact (isWeakEquivalence_pointsMap T i rfl w).comp
      (@HigherCat.isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_inv _))
  refine key _ ((const_comp _ _).trans (congrArg SSet.const hz)) _ ?_
  have he : (Δ[0] ◁ pointConstants (liftedValues T) i) ≫ mapOver.ev _ _ = snd _ _ ≫ valueIncl _ i :=
    mapOver.whiskerLeft_curry_ev _ _ _ _
  refine Eq.trans ?_ ((congrArg (· ≫ pointsMap T) he).trans (Category.assoc _ _ _))
  rfl

variable {i₀ : I} (hi₀ : IsInitial i₀) (b : K ⟶ nerve I)

/-- The elements of the first value give families of pointed spaces. -/
def initialPoints : (liftedValues T).obj i₀ ⟶
    mapOver (b ≫ spacesMap T) pointedSpacesProjection :=
  constantSectionsOn (initialConstant (liftedValues T) hi₀) b ≫ pointsOver T b

/-- The families at a vertex. -/
theorem initialPoints_precomp (v : K _⦋0⦌) (h : SSet.yonedaEquiv.symm v ≫ b ≫ spacesMap T =
      (SSet.const (Monadicity.objVertex (Monadicity.lastObj b v)) : Δ[0] ⟶ nerve I) ≫ spacesMap T) :
    initialPoints T hi₀ b ≫ mapOver.precomp (SSet.yonedaEquiv.symm v) h pointedSpacesProjection =
      (liftedValues T).map (hi₀.to (Monadicity.lastObj b v)) ≫
        vertexPoints T (Monadicity.lastObj b v) := by
  rw [initialPoints, Category.assoc, pointsOver_precomp T _ (vertex_comp b v) h, ← Category.assoc,
    vertexPoints, ← Category.assoc]
  refine congrArg (· ≫ pointsOver T _) ?_
  exact constantsOn_precomp_vertex b
    (fun _ a => (initialConstant (liftedValues T) hi₀).app (Monadicity.lastObj b a))
    (constant_compat (initialConstant (liftedValues T) hi₀) b) v

section Edge

variable {P Y : Spaces.{u}} (f : P ⟶ Y)

/-- The diagram of one map. -/
abbrev mapDiagram : AsSmall.{u + 1} (Fin 2) ⥤ Spaces.{u} :=
  AsSmall.down ⋙ ComposableArrows.mk₁ f

/-- The interval, as a map to the nerve. -/
abbrev interval : Δ[1] ⟶ nerve (AsSmall.{u + 1} (Fin 2)) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (AsSmall.up.map (homOfLE (Fin.zero_le (1 : Fin 2)))))

/-- The start of the interval is initial. -/
def isInitialStart : IsInitial (AsSmall.up.obj (0 : Fin 2) : AsSmall.{u + 1} (Fin 2)) :=
  IsInitial.ofUniqueHom (fun X => AsSmall.up.map (homOfLE (Fin.zero_le (AsSmall.down.obj X))))
    fun _ _ => ULift.ext _ _ (Subsingleton.elim _ _)

/-- The diagram of a map on the interval is the edge of the map. -/
theorem interval_spacesMap : interval ≫ spacesMap (mapDiagram f) =
    SSet.yonedaEquiv.symm ((ofNerve Spaces.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  have h : (spacesMap (mapDiagram f)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (AsSmall.up.map (homOfLE (Fin.zero_le (1 : Fin 2))))) =
        (ofNerve Spaces.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    congrArg (fun x : ComposableArrows Spaces.{u} 1 =>
      ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ x))
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
  exact (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _)).trans
    (h.trans (SSet.yonedaEquiv.apply_symm_apply _).symm)

/-- The start of the interval is left anodyne. -/
theorem leftAnodyne_start : leftAnodyne
    (SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
  (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ Δ[1] => leftAnodyne φ)
    (SSet.yonedaEquiv_symm_zero _)).mpr (leftAnodyne_vertexZero 1)

/-- Pointed spaces over spaces form a left fibration. -/
theorem leftFibrations_pointedSpacesProjection :
    SSet.leftFibrations pointedSpacesProjection.{u} :=
  have := kanComplexNerve_isQuasicategory.{u}
  altSlice.leftFibrations_forget _

/-- **Families of pointed spaces over the edge of a map.**  They are weakly the elements of the
source, and restriction to the end of the edge is weakly the map. -/
theorem exists_square {t : Δ[1] ⟶ kanComplexNerve.{u}}
    (ht : SSet.yonedaEquiv.symm ((ofNerve Spaces.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) = t)
    {p : Δ[0] ⟶ kanComplexNerve.{u}}
    (hp : SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ t = p) :
    ∃ (a : SSet.uliftFunctor.{u + 1}.obj P.obj ⟶ mapOver t pointedSpacesProjection)
      (b : SSet.uliftFunctor.{u + 1}.obj Y.obj ⟶ mapOver p pointedSpacesProjection),
      HigherCat.IsWeakEquivalence a ∧ HigherCat.IsWeakEquivalence b ∧
        a ≫ mapOver.precomp _ hp _ = SSet.uliftFunctor.{u + 1}.map f.hom ≫ b := by
  let T := mapDiagram f
  let v : Fin 2 → (Δ[1] : SSet.{u + 1}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm
  let i : Fin 2 → AsSmall.{u + 1} (Fin 2) := fun s => Monadicity.lastObj interval.{u} (v s)
  obtain rfl := (interval_spacesMap f).trans ht
  have hv (s : Fin 2) : SSet.yonedaEquiv.symm (v s) ≫ interval ≫ spacesMap T =
      (SSet.const (Monadicity.objVertex (i s)) : Δ[0] ⟶ _) ≫ spacesMap T :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ spacesMap T) (vertex_comp interval (v s)))
  obtain rfl := (hv 1).symm.trans hp
  refine ⟨initialPoints T isInitialStart interval, vertexPoints T (i 1), ?_,
    isWeakEquivalence_vertexPoints T (i 1), ?_⟩
  · have : Mono (SSet.yonedaEquiv.symm (v 0)) := SSet.stdSimplex.isTerminalObj₀.mono_from _
    refine HigherCat.IsWeakEquivalence.of_comp_right
      (leftFibrations_pointedSpacesProjection.isWeakEquivalence_precomp _ leftAnodyne_start
        (hv 0)) ?_
    refine (congrArg HigherCat.IsWeakEquivalence
      (initialPoints_precomp T isInitialStart interval (v 0) (hv 0))).mpr ?_
    have e : IsIso (isInitialStart.{u}.to (i 0)) :=
      inferInstanceAs (IsIso (𝟙 (AsSmall.up.obj (0 : Fin 2) : AsSmall.{u + 1} (Fin 2))))
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_vertexPoints T (i 0))
  · exact (initialPoints_precomp T isInitialStart interval (v 1) (hv 1)).trans rfl

end Edge

section Comparison

variable {K S : SSet.{u + 1}} {t : K ⟶ kanComplexNerve.{u}} {e : Δ[1] ⟶ K} {s : S ⟶ K}
  {x : Δ[0] ⟶ S} {P Y : Spaces.{u}} {f : P ⟶ Y}

/-- **Restriction of families of pointed spaces along an edge.**  If an edge starts at an initial
vertex and ends at the initial vertex of `S`, restriction to `S` is weakly the map along the
edge. -/
theorem bijective_postcomp_restriction
    (he : leftAnodyne (SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ e))
    (hx : leftAnodyne x)
    (hs : SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ e = x ≫ s)
    (hf : SSet.yonedaEquiv.symm ((ofNerve Spaces.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      e ≫ t) {L : SSet.{u + 1}}
    (h : Function.Bijective (HigherCat.HomotopyClass.postcomp L
      (SSet.uliftFunctor.{u + 1}.map f.hom))) :
    Function.Bijective (HigherCat.HomotopyClass.postcomp L
      (mapOver.precomp s rfl pointedSpacesProjection : mapOver t _ ⟶ _)) := by
  have hq := leftFibrations_pointedSpacesProjection.{u}
  let v : Fin 2 → (Δ[0] ⟶ (Δ[1] : SSet.{u + 1})) := fun i =>
    SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm i)
  have : Mono x := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have (i : Fin 2) : Mono (v i) := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have : Mono (v 0 ≫ e) := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have {A : SSet.{u + 1}} (p : A ⟶ kanComplexNerve.{u}) :
      KanComplex (mapOver p pointedSpacesProjection) := hq.kanComplex_mapOver p
  have : KanComplex P.obj := P.property
  have : KanComplex Y.obj := Y.property
  have : KanComplex (SSet.uliftFunctor.{u + 1}.obj P.obj) := (Ulift.kanComplex_iff _).2 P.property
  have : KanComplex (SSet.uliftFunctor.{u + 1}.obj Y.obj) := (Ulift.kanComplex_iff _).2 Y.property
  obtain ⟨a, b, ha, hb, w⟩ := exists_square f hf (p := x ≫ s ≫ t)
    (by rw [← Category.assoc, hs, Category.assoc])
  have h₁ := (bijective_postcomp_of_square w ha hb).1 h
  have he' : HigherCat.IsWeakEquivalence
      (mapOver.precomp e rfl pointedSpacesProjection : mapOver t _ ⟶ _) :=
    HigherCat.IsWeakEquivalence.of_comp_right
      (hq.isWeakEquivalence_precomp (v 0) leftAnodyne_start (h := e ≫ t) rfl)
      (hq.isWeakEquivalence_precomp (v 0 ≫ e) he (h := t) (Category.assoc _ _ _))
  have h₂ := h₁.comp (bijective_postcomp_of_isWeakEquivalence (K := L) he')
  rw [← postcomp_comp_eq] at h₂
  have h₃ := bijective_postcomp_of_isWeakEquivalence (K := L)
    (hq.isWeakEquivalence_precomp x hx (h := s ≫ t) rfl)
  refine (Function.Bijective.of_comp_iff' h₃ _).1 ?_
  rw [← postcomp_comp_eq]
  refine (congrArg (fun φ => Function.Bijective (HigherCat.HomotopyClass.postcomp L φ)) ?_).mp h₂
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun c => Subtype.ext ?_
  change (v 1 ▷ _) ≫ (e ▷ _) ≫ c.1 = (x ▷ _) ≫ (s ▷ _) ≫ c.1
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hs]

/-- A subtraction on the target of the edge gives one on the families over `S`. -/
theorem hasSubtraction_families (hx : leftAnodyne x)
    (hs : SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ e = x ≫ s)
    (hf : SSet.yonedaEquiv.symm ((ofNerve Spaces.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      e ≫ t) (h : HasSubtraction Y.obj) :
    HasSubtraction (mapOver (s ≫ t) pointedSpacesProjection) := by
  have hq := leftFibrations_pointedSpacesProjection.{u}
  have : Mono x := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have {A : SSet.{u + 1}} (p : A ⟶ kanComplexNerve.{u}) :
      KanComplex (mapOver p pointedSpacesProjection) := hq.kanComplex_mapOver p
  have : KanComplex (SSet.uliftFunctor.{u + 1}.obj Y.obj) := (Ulift.kanComplex_iff _).2 Y.property
  obtain ⟨-, b, -, hb, -⟩ := exists_square f hf (p := x ≫ s ≫ t)
    (by rw [← Category.assoc, hs, Category.assoc])
  obtain ⟨g, hbg, hgb⟩ := hb.exists_homotopyInverse
  exact (h.ulift.of_isWeakEquivalence
    (HigherCat.isWeakEquivalence_of_homotopyInverse g b hgb hbg)).of_isWeakEquivalence
      (hq.isWeakEquivalence_precomp x hx (h := s ≫ t) rfl)

end Comparison

end FurtherNotions
