/-
The functor of Khovanov–Rozansky homology on linked balls, from its inputs.
-/
import Canon.FoamCategories.Ball.Bigraded
import Canon.Lemmas.FurtherNotions.LinkedBalls.Readings

/-!
# The functor on linked balls

A linked ball goes to the homology of its link in a chosen chart and a morphism to its map.  The
clauses of functoriality for links in boundaries of 4-balls follow from one map for each cobordism
of `ℝ³` and from the topology of charts, readings and composites.

## Main definitions and results

* `FloerLinks.Ball.exists_liftBall_of_iso`: the clauses from values in chosen charts.
* `FloerLinks.Ball.exists_ballFunctor`: the clauses about the functor and its charts.
-/

open FoamCat Knot CategoryTheory DirectSum FurtherNotions.LinkedBalls
open scoped Manifold ContDiff DirectSum

noncomputable section

namespace FloerLinks.Ball

variable {N : ℕ} {k : Type} [CommRing k]

variable (N k) in
/-- The bigraded module of the homology of a link. -/
def homologyModule {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : BigradedModule k :=
  ⟨fun p => ModuleCat.of k ↥(LinkKhR.family N k L p)⟩

/-- The sum of the parts of the bigraded module is the homology of the link. -/
def homologySum {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (⨁ p, (homologyModule N k L).part p) ≃ₗ[k] LinkKhR N k L :=
  LinearEquiv.refl k _

/-- A part goes into the classes of its bidegree. -/
theorem homologySum_lof_mem_part {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (p : ℤ × ℤ) (x : (homologyModule N k L).part p) :
    homologySum L (DirectSum.lof k _ (fun p => (homologyModule N k L).part p) p x) ∈
      LinkKhR.part L p :=
  LinearMap.mem_range_self _ x

/-- A map of link homologies that moves the bidegree by one amount is a map of bigraded modules. -/
def homologyHom {a b : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a}
    {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b} (g : LinkKhR N k L →ₗ[k] LinkKhR N k M)
    (hg : ∃ d : ℤ × ℤ, ∀ p, ∀ x ∈ LinkKhR.part L p, g x ∈ LinkKhR.part M (p + d)) :
    homologyModule N k L ⟶ homologyModule N k M :=
  ⟨(homologySum M).symm.toLinearMap.comp (g.comp (homologySum L).toLinearMap), by
    obtain ⟨d, hd⟩ := hg
    refine ⟨d, fun p x => ?_⟩
    obtain ⟨y, hy⟩ := hd p _ (homologySum_lof_mem_part L p x)
    exact ⟨y, (congrArg (homologySum M).symm hy.symm :)⟩⟩

/-- A composite of maps of link homologies is one of maps of bigraded modules. -/
theorem homologyHom_comp {a b c : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a}
    {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b} {P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c}
    {f : LinkKhR N k L →ₗ[k] LinkKhR N k M} {g : LinkKhR N k M →ₗ[k] LinkKhR N k P}
    {h : LinkKhR N k L →ₗ[k] LinkKhR N k P}
    (hf : ∃ d : ℤ × ℤ, ∀ p, ∀ x ∈ LinkKhR.part L p, f x ∈ LinkKhR.part M (p + d))
    (hg : ∃ d : ℤ × ℤ, ∀ p, ∀ x ∈ LinkKhR.part M p, g x ∈ LinkKhR.part P (p + d))
    (hh : ∃ d : ℤ × ℤ, ∀ p, ∀ x ∈ LinkKhR.part L p, h x ∈ LinkKhR.part P (p + d))
    (e : h = g.comp f) : homologyHom f hf ≫ homologyHom g hg = homologyHom h hh := by
  subst e
  rfl

/-- Some chart of each linked ball. -/
def HasCharts : Prop := ∀ X : BallLink, Nonempty (LinkChart X)

/-- Paths of one arrow with equal images have equal images. -/
theorem lift_map_toPath_congr {C : Type*} [Category C] (φ : Prefunctor BallLink C) {X Y : BallLink}
    {f g : X ⟶ Y} (h : φ.map f = φ.map g) :
    (Paths.lift φ).map (X := X) (Y := Y) f.toPath = (Paths.lift φ).map (X := X) (Y := Y) g.toPath :=
  (Paths.lift_toPath φ f).trans (h.trans (Paths.lift_toPath φ g).symm)

/-- A path of two arrows goes to the composite. -/
theorem lift_map_two {C : Type*} [Category C] (φ : Prefunctor BallLink C) {X Y Z : BallLink}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : φ.map f ≫ φ.map g = φ.map h) :
    (Paths.lift φ).map (X := X) (Y := Z) (f.toPath.comp g.toPath) =
      (Paths.lift φ).map (X := X) (Y := Z) h.toPath :=
  ((Paths.lift φ).map_comp (X := X) (Y := Y) (Z := Z) f.toPath g.toPath).trans <| by
    refine Eq.trans ?_ (e.trans (Paths.lift_toPath φ h).symm)
    exact congr (congrArg CategoryStruct.comp (Paths.lift_toPath φ f)) (Paths.lift_toPath φ g)

section lift

variable {C : Type*} [Category C] (φ : Prefunctor BallLink C)
  (h : ∀ (x y : Paths BallLink) (p q : x ⟶ y),
    BallRel (ball := id) (fun f => f) p q → (Paths.lift φ).map p = (Paths.lift φ).map q)

/-- The functor of a prefunctor that respects the relations. -/
def liftBall : BallCat ⥤ C :=
  CategoryTheory.Quotient.lift _ (Paths.lift φ) fun _ _ _ _ r => h _ _ _ _ r

/-- It sends the class of a morphism to its image. -/
theorem liftBall_map {X Y : BallLink} (f : BallCobordism X Y) :
    (liftBall φ h).map (BallCat.homMk f) = φ.map f :=
  Paths.lift_toPath φ f

end lift

/-- A prefunctor whose values are the homologies in chosen charts and whose maps are those of
readings gives a functor with the clauses about charts. -/
theorem exists_liftBall_of_iso (hM : HasLinkMaps N k) (hP : HasChartPaths)
    (hind : IsPathIndependent N k) (φ : Prefunctor BallLink (BigradedModule k))
    (hrel : ∀ (x y : Paths BallLink) (p q : x ⟶ y),
      BallRel (ball := id) (fun f => f) p q → (Paths.lift φ).map p = (Paths.lift φ).map q)
    (base : ∀ X : BallLink, LinkChart X)
    (e : ∀ X : BallLink, (⨁ d, (φ.obj X).part d) ≃ₗ[k] LinkKhR N k (base X).link)
    (he : ∀ (X : BallLink) (d : ℤ × ℤ) (m : (φ.obj X).part d),
      e X (DirectSum.lof k _ (fun d => (φ.obj X).part d) d m) ∈ LinkKhR.part (base X).link d)
    (hmap : ∀ (X Y : BallLink) (f : BallCobordism X Y) (c : LinkChart X) (c' : LinkChart Y)
      (S : LinkCobordism c.link c'.link), IsReading f c c' S →
      ∀ g : LinkKhR N k c.link →ₗ[k] LinkKhR N k c'.link, IsKhRMap N k S g →
        (e Y).toLinearMap.comp (φ.map f).toLinearMap =
          (((comparison hM hP hind c' (base Y)).toLinearMap.comp g).comp
            (comparison hM hP hind (base X) c).toLinearMap).comp (e X).toLinearMap) :
    ∃ (F : BallCat ⥤ BigradedModule k)
      (Ψ : ∀ (X : BallLink) (c : LinkChart X),
        (⨁ d, (F.obj ⟨X⟩).part d) ≃ₗ[k] LinkKhR N k c.link),
      (∀ (X : BallLink) (c : LinkChart X) (d : ℤ × ℤ) (m : (F.obj ⟨X⟩).part d),
        Ψ X c (DirectSum.lof k _ (fun d => (F.obj ⟨X⟩).part d) d m) ∈ LinkKhR.part c.link d) ∧
      (∀ (X : BallLink) (c c' : LinkChart X),
        (∃ q χ, BallLink.IsChartPath c c' q χ) ∧
        ∀ q χ, BallLink.IsChartPath c c' q χ →
          (∃ φ : Knot.Link.Isotopy c.link c'.link, ∀ t, X.IsLinkInChart (χ t) (φ.toFun t)) ∧
          ∀ φ : Knot.Link.Isotopy c.link c'.link, (∀ t, X.IsLinkInChart (χ t) (φ.toFun t)) →
            (∃ S : Knot.LinkCobordism c.link c'.link, S.IsTrackOf φ) ∧
            ∀ S : Knot.LinkCobordism c.link c'.link, S.IsTrackOf φ →
              IsKhRMap N k S ((Ψ X c').toLinearMap.comp (Ψ X c).symm.toLinearMap)) ∧
      ∀ (X Y : BallLink) (f : BallCobordism X Y) (c : LinkChart X) (c' : LinkChart Y)
        (S : LinkCobordism c.link c'.link), IsReading f c c' S →
          IsKhRMap N k S ((Ψ Y c').toLinearMap.comp
            ((F.map (BallCat.homMk f)).toLinearMap.comp (Ψ X c).symm.toLinearMap)) := by
  refine ⟨liftBall φ hrel, fun X c => (e X).trans (comparison hM hP hind (base X) c),
    fun X c d m => comparison_mem_part hM hP hind (base X) c d _ (he X d m),
    fun X c c' => ⟨(hP X c c').1, fun q χ hq => ⟨((hP X c c').2 q χ hq).1, fun ψ hψ =>
      ⟨((hP X c c').2 q χ hq).2 ψ hψ, fun S hS => ?_⟩⟩⟩, fun X Y f c c' S hS => ?_⟩
  · suffices h : ((e X).trans (comparison hM hP hind (base X) c')).toLinearMap.comp
        ((e X).trans (comparison hM hP hind (base X) c)).symm.toLinearMap =
          (comparison hM hP hind c c').toLinearMap by
      exact h.symm ▸ (isComparison_comparison hM hP hind c c').isKhRMap hind hq hψ hS
    rw [← comparison_trans hM hP hind c (base X) c', ← comparison_symm hM hP hind (base X) c]
    refine LinearMap.ext fun x => ?_
    simp
  · obtain ⟨g, hg, -⟩ := hM.existsUnique S
    suffices h : ((e Y).trans (comparison hM hP hind (base Y) c')).toLinearMap.comp
        ((φ.map f).toLinearMap.comp
          ((e X).trans (comparison hM hP hind (base X) c)).symm.toLinearMap) = g by
      rw [liftBall_map φ hrel f]
      exact h.symm ▸ hg
    refine LinearMap.ext fun x => ?_
    have hf := fun v => LinearMap.congr_fun (hmap X Y f c c' S hS g hg) v
    have hc : ∀ (Z : BallLink) (a b : LinkChart Z) (v : LinkKhR N k a.link),
        comparison hM hP hind b a (comparison hM hP hind a b v) = v := fun Z a b v =>
      LinearMap.congr_fun
        ((comparison_trans hM hP hind a b a).trans (comparison_self hM hP hind a)) v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hf
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      LinearEquiv.trans_symm, hf, LinearEquiv.apply_symm_apply, hc]

variable (hM : HasLinkMaps N k) (hP : HasChartPaths) (hind : IsPathIndependent N k)
  (hK : HasCoordinates) (hE : RespectsEquivalence N k) (hC : RespectsComposites N k)
  (hX : HasCharts)

/-- The prefunctor on linked balls and morphisms before equivalence. -/
def ballPrefunctor : Prefunctor BallLink (BigradedModule k) where
  obj X := homologyModule N k (hX X).some.link
  map {X Y} f := homologyHom (morphismMap hM hP hind (hasReadings hK) f (hX X).some (hX Y).some)
    (exists_morphismMap_mem_part hM hP hind (hasReadings hK) f _ _)

/-- Morphisms with one map have one image. -/
theorem ballPrefunctor_congr {X Y : BallLink} {f g : X ⟶ Y}
    (h : morphismMap hM hP hind (hasReadings hK) f (hX X).some (hX Y).some =
      morphismMap hM hP hind (hasReadings hK) g (hX X).some (hX Y).some) :
    (ballPrefunctor hM hP hind hK hX).map f = (ballPrefunctor hM hP hind hK hX).map g :=
  BigradedModule.Hom.ext (LinearMap.ext fun v =>
    congrArg (homologySum _).symm (LinearMap.congr_fun h (homologySum _ v)))

include hE hC in
/-- The relations of the category of linked balls hold for the maps. -/
theorem ballPrefunctor_rel {x y : Paths BallLink} {p q : x ⟶ y}
    (h : BallRel (ball := id) (fun f => f) p q) :
    (Paths.lift (ballPrefunctor hM hP hind hK hX)).map p =
      (Paths.lift (ballPrefunctor hM hP hind hK hX)).map q := by
  cases h
  case isotopic h =>
    exact lift_map_toPath_congr _ (ballPrefunctor_congr hM hP hind hK hX
      (morphismMap_eq_of_equivalent_rel hM hP hind h _ hE _ _))
  case composite Y f g fg h =>
    exact lift_map_two _ (homologyHom_comp (exists_morphismMap_mem_part hM hP hind _ f _ _)
      (exists_morphismMap_mem_part hM hP hind _ g _ _)
      (exists_morphismMap_mem_part hM hP hind _ fg _ _)
      (morphismMap_comp hM hP hind _ hC h _ (hX Y).some _))
  case cylinder c h =>
    have e := h.morphismMap_eq_id hM hP hind hK (hasReadings hK) hE (hX x).some
    refine (Paths.lift_toPath _ c).trans (BigradedModule.Hom.ext (LinearMap.ext fun v => ?_))
    exact congrArg (homologySum (hX x).some.link).symm (LinearMap.congr_fun e (homologySum _ v))

include hM hP hind hK hE hC hX in
/-- The clauses about the functor and the charts of linked balls. -/
theorem exists_ballFunctor :
    ∃ (F : BallCat ⥤ BigradedModule k)
      (Ψ : ∀ (X : BallLink) (c : LinkChart X),
        (⨁ d, (F.obj ⟨X⟩).part d) ≃ₗ[k] LinkKhR N k c.link),
      (∀ (X : BallLink) (c : LinkChart X) (d : ℤ × ℤ) (m : (F.obj ⟨X⟩).part d),
        Ψ X c (DirectSum.lof k _ (fun d => (F.obj ⟨X⟩).part d) d m) ∈ LinkKhR.part c.link d) ∧
      (∀ (X : BallLink) (c c' : LinkChart X),
        (∃ q χ, BallLink.IsChartPath c c' q χ) ∧
        ∀ q χ, BallLink.IsChartPath c c' q χ →
          (∃ φ : Knot.Link.Isotopy c.link c'.link, ∀ t, X.IsLinkInChart (χ t) (φ.toFun t)) ∧
          ∀ φ : Knot.Link.Isotopy c.link c'.link, (∀ t, X.IsLinkInChart (χ t) (φ.toFun t)) →
            (∃ S : Knot.LinkCobordism c.link c'.link, S.IsTrackOf φ) ∧
            ∀ S : Knot.LinkCobordism c.link c'.link, S.IsTrackOf φ →
              IsKhRMap N k S ((Ψ X c').toLinearMap.comp (Ψ X c).symm.toLinearMap)) ∧
      ∀ (X Y : BallLink) (f : BallCobordism X Y) (c : LinkChart X) (c' : LinkChart Y)
        (S : LinkCobordism c.link c'.link), IsReading f c c' S →
          IsKhRMap N k S ((Ψ Y c').toLinearMap.comp
            ((F.map (BallCat.homMk f)).toLinearMap.comp (Ψ X c).symm.toLinearMap)) :=
  exists_liftBall_of_iso hM hP hind
    (ballPrefunctor hM hP hind hK hX)
    (fun _ _ _ _ h => ballPrefunctor_rel hM hP hind hK hE hC hX h)
    (fun X => (hX X).some) (fun X => homologySum (hX X).some.link)
    (fun X p m => homologySum_lof_mem_part (hX X).some.link p m)
    fun X Y f c c' S hS g hg => by
      show LinearMap.comp (homologySum (hX Y).some.link).toLinearMap
        ((homologyHom (morphismMap hM hP hind (hasReadings hK) f (hX X).some (hX Y).some)
          (exists_morphismMap_mem_part hM hP hind (hasReadings hK) f _ _)).toLinearMap) = _
      rw [← morphismMap_eq hM hP hind (hasReadings hK) hE (equivalent_refl f) hS hg]
      exact LinearMap.ext fun x => (homologySum (hX Y).some.link).apply_symm_apply _

end FloerLinks.Ball

end
