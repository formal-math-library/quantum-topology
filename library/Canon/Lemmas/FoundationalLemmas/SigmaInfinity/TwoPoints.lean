import Canon.InfinityFoundations.Spectra
import Canon.Lemmas.FoundationalLemmas.SpacesBinaryCoproduct
import Canon.Lemmas.InfinityCat.DiscreteValuesComponents
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.SpacesHomotopyProduct
import Canon.Lemmas.InfinityCat.SpacesPoint
import Canon.Lemmas.InfinityCat.SpacesPointwiseProducts
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.NonzeroSpectrum

/-!
# The suspension spectrum of two points

In the homotopy category of spaces the space of two points is the coproduct of two points.  A left
adjoint of `Ω^∞` therefore sends it to a spectrum whose maps to a spectrum `E` are the pairs of
maps to `E` from the image of the point, and the images of the two inclusions differ.

## Main results

* `FoundationalLemmas.SigmaInfinity.exists_twoPoints_coproduct`.
* `FoundationalLemmas.SigmaInfinity.existsUnique_desc_of_isLeftAdjoint`.
* `FoundationalLemmas.SigmaInfinity.exists_twoPoints_pairs_of_isLeftAdjoint`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat InfinityCat.SpacesProduct
open SSet.Truncated (HomotopyCategory)
open InfinityFoundations (spectra omegaInfinity)

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

/-- The Kan complex with two points. -/
abbrev twoKan : InfinityCat.SpacesProduct.Kan.{u} :=
  DerivedGeometry.discreteKanComplex.obj (ULift.{u} (Fin 2))

/-- The inclusion of the point at one of two points. -/
def twoKanPoint (i : Fin 2) : pointKan.{u} ⟶ twoKan.{u} :=
  ObjectProperty.homMk { app := fun _ => ↾fun _ => (ULift.up i : ULift.{u} (Fin 2)) }

/-- Two maps from the point to two points with one class are equal. -/
theorem eq_of_homotopyHom_eq {f g : pointKan.{u} ⟶ twoKan.{u}}
    (h : homotopyHom (edgeOfHom f) = homotopyHom (edgeOfHom g)) : f = g := by
  have h' := congrArg Edge.edge (nerve.homEquiv.injective (componentsOfEdge_congr h))
  replace h' : componentsMap.{u}.app _ (edgeOfHom f).edge =
    componentsMap.{u}.app _ (edgeOfHom g).edge := h'
  have h'' := ((CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_componentsFunctor 1
    _).symm.trans h').trans (CoherentNerve.toNerveApp_ofOrderFunctor
      isConstantOnEdges_componentsFunctor 1 _)
  have e := CategoryTheory.Functor.congr_hom h'' (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  simp only [Nat.reduceAdd, Fin.isValue, Functor.comp_obj, homOfLE_leOfHom, Functor.comp_map,
    ComposableArrows.mk₁_map, ComposableArrows.Mk₁.map] at e
  have e' := congrArg (fun f => π₀.lift (X := ((Functor.const SimplexCategoryᵒᵖ).obj
      (ULift.{u} (Fin 2)) : SSet.{u})) (fun t => (t : ULift.{u} (Fin 2)))
      (fun a b ε => ε.src_eq.symm.trans ε.tgt_eq)
      (f (π₀.mk (stdSimplex.obj₀Equiv.symm 0)))) e
  refine ObjectProperty.hom_ext _ ?_
  ext d a
  have key : ∀ φ : pointKan.{u} ⟶ twoKan.{u},
      φ.hom.app d a = φ.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := fun φ => by
    obtain rfl : a = (Δ[0] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm 0) :=
      stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact NatTrans.naturality_apply φ.hom _ _
  exact (key f).trans (Eq.trans e' (key g).symm)

/-- **Two points are the coproduct of two points in the homotopy category of spaces**, and the two
inclusions have different classes. -/
theorem exists_twoPoints_coproduct :
    ∃ i : Fin 2 → Edge kanComplexNerve.point.{u} SpacesPoint.twoPoints.{u},
      homotopyHom (i 0) ≠ homotopyHom (i 1) ∧
        ∀ (y : infinityCategoryOfSpaces.{u} _⦋0⦌)
          (f : Fin 2 → (homotopyObj kanComplexNerve.point.{u} ⟶ homotopyObj y)),
          ∃! m : homotopyObj SpacesPoint.twoPoints.{u} ⟶ homotopyObj y,
            ∀ b, homotopyHom (i b) ≫ m = f b := by
  have : Quasicategory kanComplexNerve.{u} := CoherentNerve.quasicategory_simplicialNerve
  let incl := twoKanPoint.{u}
  rw [show kanComplexNerve.point.{u} = CoherentNerve.vertexOf pointKan from
      SpacesPoint.vertex_ext _ _ rfl,
    show SpacesPoint.twoPoints.{u} = CoherentNerve.vertexOf twoKan from
      SpacesPoint.vertex_ext _ _ rfl]
  refine ⟨fun b => edgeOfHom (incl b), fun h => ?_, fun y f => ?_⟩
  · have := congrArg (fun φ : pointKan.{u} ⟶ twoKan.{u} =>
      φ.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) (eq_of_homotopyHom_eq h)
    exact absurd (show (0 : Fin 2) = 1 from congrArg ULift.down this) (by decide)
  -- a coproduct of two points in the homotopy category
  obtain ⟨h, S, h₀, hh⟩ := hasColimitsOfShape_discrete_spaces.{u} (ULift.{u} Bool)
    (DiscreteDiagram.hom fun _ => (CoherentNerve.vertexOf pointKan.{u} : kanComplexNerve.{u} _⦋0⦌))
  obtain ⟨Z, rfl⟩ := exists_vertexOf_eq S
  obtain ⟨hL⟩ := DiscreteDiagram.nonempty_isColimit_cofan hh
  have hs : ∀ s, (ι₀ ≫ h).app (op ⦋0⦌) s = CoherentNerve.vertexOf pointKan.{u} := fun s => by
    rw [h₀]
    exact DiscreteDiagram.hom_app_zero _ _
  let ix : Fin 2 → ULift.{u + 1} (ULift.{u} Bool) := fun b => ⟨⟨b = 1⟩⟩
  let xi : ULift.{u + 1} (ULift.{u} Bool) → Fin 2 := fun s => cond s.down.down 1 0
  have hxi : ∀ b, xi (ix b) = b := fun b => by fin_cases b <;> rfl
  have hix : ∀ s, ix (xi s) = s := fun ⟨⟨s⟩⟩ => by cases s <;> rfl
  let l : Fin 2 → Edge (CoherentNerve.vertexOf pointKan.{u}) (CoherentNerve.vertexOf Z) :=
    fun b => (DiscreteDiagram.leg hh (ix b)).ofEq (hs _) rfl
  choose lf hlf using fun b => exists_edgeOfHom_eq (l b)
  -- maps out of the coproduct are determined by their values on the two legs
  have hext : ∀ {w : kanComplexNerve.{u} _⦋0⦌}
      (p q : homotopyObj (CoherentNerve.vertexOf Z) ⟶ homotopyObj w),
      (∀ b, homotopyHom (edgeOfHom (lf b)) ≫ p = homotopyHom (edgeOfHom (lf b)) ≫ q) → p = q := by
    intro w p q hpq
    refine hL.hom_ext fun ⟨s⟩ => ?_
    have key : ∀ {x : kanComplexNerve.{u} _⦋0⦌} (e : Edge x (CoherentNerve.vertexOf Z))
        (hx : x = CoherentNerve.vertexOf pointKan.{u}), homotopyHom (e.ofEq hx rfl) ≫ p =
          homotopyHom (e.ofEq hx rfl) ≫ q → homotopyHom e ≫ p = homotopyHom e ≫ q := by
      rintro x e rfl h'
      exact h'
    have := hpq (xi s)
    rw [hlf (xi s)] at this
    refine key (DiscreteDiagram.leg hh s) (hs s) ?_
    have e : ∀ (s' : ULift.{u + 1} (ULift.{u} Bool)), s' = s →
        homotopyHom ((DiscreteDiagram.leg hh s').ofEq (hs s') rfl) =
          homotopyHom ((DiscreteDiagram.leg hh s).ofEq (hs s) rfl) := by
      rintro s' rfl
      rfl
    rw [← e _ (hix s)]
    exact this
  -- the comparison with two points
  let φ : twoKan.{u} ⟶ Z := ObjectProperty.homMk
    { app := fun d => ↾fun t => (lf (show ULift.{u} (Fin 2) from t).down).hom.app d
        ((Δ[0] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (stdSimplex.obj₀Equiv.symm 0))
      naturality := fun d d' θ => by
        ext t
        refine Eq.trans (congrArg (fun a => (lf (show ULift.{u} (Fin 2) from t).down).hom.app d' a)
          ?_) (NatTrans.naturality_apply (lf (show ULift.{u} (Fin 2) from t).down).hom θ _)
        exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _) }
  have hφ : ∀ b, incl b ≫ φ = lf b := fun b => by
    refine ObjectProperty.hom_ext _ ?_
    ext d a
    exact congrArg ((lf b).hom.app d)
      (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
  have hcof : ∀ {w : kanComplexNerve.{u} _⦋0⦌}
      (g : Fin 2 → (homotopyObj (CoherentNerve.vertexOf pointKan.{u}) ⟶ homotopyObj w)),
      ∃ p : homotopyObj (CoherentNerve.vertexOf Z) ⟶ homotopyObj w,
        ∀ b, homotopyHom (edgeOfHom (lf b)) ≫ p = g b := by
    intro w g
    have key : ∀ {x : kanComplexNerve.{u} _⦋0⦌} (e : Edge x (CoherentNerve.vertexOf Z))
        (hx : x = CoherentNerve.vertexOf pointKan.{u})
        (p : homotopyObj (CoherentNerve.vertexOf Z) ⟶ homotopyObj w) (r : homotopyObj x ⟶ _)
        (g₀ : homotopyObj (CoherentNerve.vertexOf pointKan.{u}) ⟶ homotopyObj w),
        homotopyHom e ≫ p = r → r = eqToHom (congrArg homotopyObj hx) ≫ g₀ →
          homotopyHom (e.ofEq hx rfl) ≫ p = g₀ := by
      rintro x e rfl p r g₀ h₁ h₂
      exact h₁.trans (h₂.trans (Category.id_comp _))
    let c := Limits.Cofan.mk
      (f := fun s : (DiscreteDiagram.sset (ULift.{u + 1} (ULift.{u} Bool))) _⦋0⦌ =>
      homotopyObj ((ι₀ ≫ h).app _ s)) (homotopyObj w) fun s =>
        eqToHom (congrArg homotopyObj (hs s)) ≫ g (xi s)
    refine ⟨hL.desc c, fun b => ?_⟩
    rw [hlf b]
    refine key (DiscreteDiagram.leg hh (ix b)) (hs _) _ _ _ (hL.fac c ⟨ix b⟩) ?_
    change eqToHom _ ≫ g (xi (ix b)) = _
    rw [hxi]
  obtain ⟨ψ, hψ⟩ := hcof fun b => homotopyHom (edgeOfHom (incl b))
  have hfg : homotopyHom (edgeOfHom φ) ≫ ψ = 𝟙 _ := by
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq ψ
    obtain ⟨ψf, rfl⟩ := exists_edgeOfHom_eq e
    have hb : ∀ b, incl b ≫ φ ≫ ψf = incl b := fun b => eq_of_homotopyHom_eq (by
      rw [← Category.assoc, hφ, ← homotopyHom_edgeOfHom_comp]
      exact hψ b)
    have : φ ≫ ψf = 𝟙 twoKan.{u} := by
      refine ObjectProperty.hom_ext _ ?_
      ext d t
      exact congrArg (fun χ : pointKan.{u} ⟶ twoKan.{u} => χ.hom.app d
        ((Δ[0] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (stdSimplex.obj₀Equiv.symm 0))) (hb (show ULift.{u} (Fin 2) from t).down)
    refine (homotopyHom_edgeOfHom_comp φ ψf).trans ?_
    rw [this]
    exact homotopyHom_eq_id_of_edgeOfHom _ rfl
  obtain ⟨p, hp⟩ := hcof f
  refine ⟨homotopyHom (edgeOfHom φ) ≫ p, fun b => ?_, fun m hm => ?_⟩
  · rw [← Category.assoc, homotopyHom_edgeOfHom_comp, hφ]
    exact hp b
  · have : p = ψ ≫ m := hext _ _ fun b => by
      rw [hp, ← Category.assoc, hψ, hm]
    rw [this, ← Category.assoc, hfg, Category.id_comp]

/-- A left adjoint of quasicategories takes a coproduct of copies of one object in the homotopy
category to a coproduct; if two maps from the object to some value of the right adjoint differ,
then so do the images of two inclusions. -/
theorem existsUnique_desc_of_isLeftAdjoint {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {F : C ⟶ D} {U : D ⟶ C} (hF : IsLeftAdjoint F U) {ι : Type*} {p q : C _⦋0⦌}
    {i : ι → Edge p q}
    (hi : ∀ (y : C _⦋0⦌) (f : ι → (homotopyObj p ⟶ homotopyObj y)),
      ∃! m : homotopyObj q ⟶ homotopyObj y, ∀ b, homotopyHom (i b) ≫ m = f b) :
    (∀ (y : D _⦋0⦌) (g : ι → (homotopyObj (F.app _ p) ⟶ homotopyObj y)),
      ∃! m : homotopyObj (F.app _ q) ⟶ homotopyObj y,
        ∀ b, homotopyHom ((i b).map F) ≫ m = g b) ∧
      ∀ {y : D _⦋0⦌} {a a' : Edge p (U.app _ y)}, homotopyHom a ≠ homotopyHom a' →
        ∀ {b b' : ι}, b ≠ b' → homotopyHom ((i b).map F) ≠ homotopyHom ((i b').map F) := by
  obtain ⟨η, hη₀, hη₁, hη⟩ := hF
  choose e he hu using hη
  let G := HoCat.functor (C := (⟨D, inferInstance⟩ : SSet.QCat.{u})) (D := ⟨C, inferInstance⟩)
    (ObjectProperty.homMk U)
  have hnat : ∀ {x x' : C _⦋0⦌} (d : Edge x x'),
      homotopyHom d ≫ homotopyHom (e x') =
        homotopyHom (e x) ≫ G.map (homotopyHom (d.map F)) := by
    intro x x' d
    exact HoCat.square_congr (HoCat.component_natural (f := 𝟙 (⟨C, inferInstance⟩ : SSet.QCat.{u}))
      (g := ObjectProperty.homMk (F ≫ U)) η hη₀ hη₁ d) rfl (he x').symm (he x).symm rfl
  have hbij : ∀ (x : C _⦋0⦌) (y : D _⦋0⦌),
      Function.Bijective fun g : homotopyObj (F.app _ x) ⟶ homotopyObj y =>
        homotopyHom (e x) ≫ G.map g := fun x y => (hu x).bijective_homMk y
  have huniv : ∀ (y : D _⦋0⦌) (g : ι → (homotopyObj (F.app _ p) ⟶ homotopyObj y)),
      ∃! m : homotopyObj (F.app _ q) ⟶ homotopyObj y,
        ∀ b, homotopyHom ((i b).map F) ≫ m = g b := by
    intro y g
    obtain ⟨k, hk, hk'⟩ := hi (U.app _ y) fun b => homotopyHom (e p) ≫ G.map (g b)
    obtain ⟨m, hm⟩ := (hbij q y).2 k
    have step : ∀ (m : homotopyObj (F.app _ q) ⟶ homotopyObj y) b,
        homotopyHom (i b) ≫ homotopyHom (e q) ≫ G.map m =
          homotopyHom (e p) ≫ G.map (homotopyHom ((i b).map F) ≫ m) := fun m b =>
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.map m) (hnat (i b))).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (G.map_comp _ _).symm)))
    refine ⟨m, fun b => (hbij p y).1 ?_,
      fun m' hm' => (hbij q y).1 (Eq.trans (hk' _ fun b => ?_) hm.symm)⟩
    · exact (step m b).symm.trans ((congrArg (_ ≫ ·) hm).trans (hk b))
    · exact (step m' b).trans (congrArg (fun t => homotopyHom (e p) ≫ G.map t) (hm' b))
  refine ⟨huniv, fun {y a a'} ha {b b'} hb h => ha ?_⟩
  classical
  obtain ⟨c, hc⟩ := (hbij p y).2 (homotopyHom a)
  obtain ⟨c', hc'⟩ := (hbij p y).2 (homotopyHom a')
  obtain ⟨m, hm, -⟩ := huniv y fun s => if s = b then c else c'
  have hcc : c = c' := by
    have h₁ := hm b
    have h₂ := hm b'
    rw [if_pos rfl] at h₁
    rw [if_neg hb.symm] at h₂
    exact h₁.symm.trans ((congrArg (· ≫ m) h).trans h₂)
  exact hc.symm.trans ((congrArg (fun t => homotopyHom (e p) ≫ G.map t) hcc).trans hc')

/-- **The suspension spectrum of two points.**  For a left adjoint `L` of `Ω^∞`, giving a map from
the image of two points to a spectrum is giving a pair of maps to it from the image of the point,
and the images of the two inclusions differ. -/
theorem exists_twoPoints_pairs_of_isLeftAdjoint
    {L : infinityCategoryOfSpaces.{u} ⟶ spectra.{u}} (hL : IsLeftAdjoint L omegaInfinity.{u}) :
    ∃ i : Fin 2 → Edge kanComplexNerve.point.{u} SpacesPoint.twoPoints.{u},
      homotopyHom ((i 0).map L) ≠ homotopyHom ((i 1).map L) ∧
        ∀ (E : spectra.{u} _⦋0⦌)
          (g : Fin 2 → (homotopyObj (L.app _ kanComplexNerve.point.{u}) ⟶ homotopyObj E)),
          ∃! m : homotopyObj (L.app _ SpacesPoint.twoPoints.{u}) ⟶ homotopyObj E,
            ∀ b, homotopyHom ((i b).map L) ≫ m = g b := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have := InfinityFoundations.quasicategory_spectra.{u}
  obtain ⟨i, -, hi⟩ := exists_twoPoints_coproduct.{u}
  obtain ⟨E, a, a', ha⟩ := exists_spectrum_two_classes.{u}
  obtain ⟨huniv, hne⟩ := existsUnique_desc_of_isLeftAdjoint hL hi
  exact ⟨i, hne ha Fin.zero_ne_one, huniv⟩

end FoundationalLemmas.SigmaInfinity

end
