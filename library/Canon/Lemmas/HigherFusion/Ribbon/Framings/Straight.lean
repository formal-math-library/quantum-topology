import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Full
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Unframed

/-!
# Straightened constructible bundles

A constructible bundle of solidly framed manifolds has homotopies of frames along its link maps.  A
straightening is a path of matrices to the identity at every point of the unzips that is compatible
with these homotopies.  The matrices at time zero turn the solid framings of the unzips into one
that the link maps preserve.

## Main definitions

* `HigherFusion.ConstructibleBundle.IsStraightening`
* `HigherFusion.ConstructibleBundle.StraightChain`: chains of isomorphisms of straightened bundles.
* `HigherFusion.straightBundles`: their simplicial spaces.
* `HigherFusion.straightToFull`: the map that forgets the straightenings.
-/

open CategoryTheory Opposite Set
open scoped Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube simplex IsSmooth)
open Region (face lower unzipMap_mem unzipMap_mem_Ioc unzipMap_mem_face simplexMap
  isSmooth_simplexMap simplexMap_id simplexMap_comp isSmooth_unzipMap)

namespace ConstructibleBundle

variable {P Q : ParameterSpace} {l m n p q : ℕ}

/-- The matrices `K` straighten the homotopies of frames of a constructible bundle: they are a path
to the identity at every point of the unzips, of positive determinant after time zero, and the
homotopies of frames take them to each other.  At time zero they take the tangent spaces of the
strata of the fibres injectively to `ℝ³`. -/
structure IsStraightening (X : ConstructibleBundle P n) (K : ∀ j : Fin (n + 1),
    (P.prod (cube j)).Points (X.unzip j).dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  eq_zero : ∀ j, ∀ w ∉ (X.unzip j).space, K j w = 0
  continuousOn : ∀ j : Fin (n + 1), ContinuousOn
    (fun z : (P.prod (cube j)).Points (X.unzip j).dim × unitInterval => K j z.1 z.2)
    ((X.unzip j).space ×ˢ univ)
  apply_one : ∀ j, ∀ w ∈ (X.unzip j).space, K j w 1 = 1
  det_pos : ∀ j, ∀ w ∈ (X.unzip j).space, ∀ t, 0 < t → 0 < (K j w t).det
  injOn : ∀ j, ∀ w ∈ (X.unzip j).space, w.2 ∈ overStratum P j →
    InjOn (fun v => K j w 0 *ᵥ ((X.unzip j).frame w *ᵥ v)) ((X.unzip j).shape.tangent w)
  link : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ w ∈ (X.unzip j).space, w.2.2 ∈ face i j → ∀ t,
    K i (X.link i j h w, w.2.1, lower h w.2.2) t * X.frame i j h w t = K j w t

/-- A chain of `q` isomorphisms of families of straightened constructible bundles over the
`n`-simplex. -/
@[ext (flat := false)]
structure StraightChain (P : ParameterSpace) (q n : ℕ) extends Chain P q n where
  /-- The straightenings. -/
  straight : ∀ (a : Fin (q + 1)) (j : Fin (n + 1)),
    (P.prod (cube j)).Points ((bundle a).unzip j).dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ
  isStraightening : ∀ a, (bundle a).IsStraightening (straight a)
  straight_iso : ∀ a b j, ∀ w ∈ ((bundle a).unzip j).space, ∀ t,
    straight b j (iso a b j w, w.2) t * isoFrame a b j w t = straight a j w t

/-- Straightenings pull back along smooth maps of the parameters. -/
theorem IsStraightening.pull {X : ConstructibleBundle Q n} {K : ∀ j : Fin (n + 1),
    (Q.prod (cube j)).Points (X.unzip j).dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
    (hK : X.IsStraightening K) {g : P.Point → Q.Point} (hg : IsSmooth g) :
    (X.pull g hg).IsStraightening fun j w => K j (w.1, g w.2.1, w.2.2) where
  eq_zero j _ hw := hK.eq_zero j _ hw
  continuousOn j := (hK.continuousOn j).comp
    (f := fun z : (P.prod (cube j)).Points (X.unzip j).dim × unitInterval =>
      ((z.1.1, g z.1.2.1, z.1.2.2), z.2)) (by
        have := hg.continuous
        fun_prop) fun _ hz => ⟨hz.1, trivial⟩
  apply_one j _ hw := hK.apply_one j _ hw
  det_pos j _ hw := hK.det_pos j _ hw
  injOn j _ hw := hK.injOn j _ hw
  link i j h _ hw := hK.link i j h _ hw

variable (θ : Fin (m + 1) →o Fin (n + 1))

/-- The restriction of matrices at the points of the unzips along an operator of the simplex. -/
def reindexStraight (X : ConstructibleBundle P n) (K : ∀ j : Fin (n + 1),
    (P.prod (cube j)).Points (X.unzip j).dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ)
    (j : Fin (m + 1)) : (P.prod (cube j)).Points (X.unzip (θ j)).dim → unitInterval →
      Matrix (Fin 3) (Fin 3) ℝ :=
  ((X.reindex θ).unzip j).space.indicator fun w => K (θ j) (unzipPoint θ j w)

/-- The restriction on the unzips. -/
theorem reindexStraight_of_mem {X : ConstructibleBundle P n} (K : ∀ j : Fin (n + 1),
    (P.prod (cube j)).Points (X.unzip j).dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ)
    {j : Fin (m + 1)} {w : (P.prod (cube j)).Points (X.unzip (θ j)).dim}
    (hw : w ∈ ((X.reindex θ).unzip j).space) :
    reindexStraight θ X K j w = K (θ j) (unzipPoint θ j w) :=
  indicator_of_mem hw fun w => K (θ j) (unzipPoint θ j w)

/-- Straightenings restrict along the operators of the simplex. -/
theorem IsStraightening.reindex {X : ConstructibleBundle P n} {K : ∀ j : Fin (n + 1),
    (P.prod (cube j)).Points (X.unzip j).dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
    (hK : X.IsStraightening K) : (X.reindex θ).IsStraightening (reindexStraight θ X K) where
  eq_zero j w hw := indicator_of_notMem hw _
  continuousOn j := by
    refine ((hK.continuousOn (θ j)).comp
      (f := fun z : (P.prod (cube j)).Points (X.unzip (θ j)).dim × unitInterval =>
        (unzipPoint θ j z.1, z.2)) ?_ fun z hz => ⟨hz.1.1, trivial⟩).congr fun z hz =>
          congrFun (reindexStraight_of_mem θ K hz.1) z.2
    have := (isSmooth_unzipMap θ j).continuous
    unfold unzipPoint
    fun_prop
  apply_one j w hw := by
    rw [reindexStraight_of_mem θ K hw]
    exact hK.apply_one _ _ hw.1
  det_pos j w hw := by
    rw [reindexStraight_of_mem θ K hw]
    exact hK.det_pos _ _ hw.1
  injOn j w hw ho := by
    rw [reindexStraight_of_mem θ K hw]
    have h := (hK.injOn _ _ hw.1 (unzipMap_mem_Ioc θ j ho)).mono
      (s₁ := ((X.reindex θ).unzip j).shape.tangent w) (tangentConeAt_mono fun y hy => ?_)
    · rwa [← indicator_of_mem hw.2 (X.reindexFamily θ j).frame] at h
    · exact ⟨hy.1.1, (and_iff_left hw.2).symm.trans (hy.2.trans (and_iff_left hw.2))⟩
  link i j h w hw hi t := by
    have h₁ := X.reindex_of_mem θ h (w := w) ⟨hw.1, hi⟩
    have h₂ : ((X.reindex θ).link i j h w, w.2.1, lower h w.2.2) ∈ ((X.reindex θ).unzip i).space :=
      ((X.reindex θ).isFramedMap i j h).mapsTo w hw hi
    rw [reindexStraight_of_mem θ K hw, reindexStraight_of_mem θ K h₂, h₁.1, h₁.2, unzipPoint_lower]
    exact hK.link _ _ (θ.monotone h) _ hw.1 (unzipMap_mem_face θ h hi) t

namespace StraightChain

/-- The chain of families over the parameters `P` given by one over `Q`. -/
def pull (c : StraightChain Q q n) (g : P.Point → Q.Point) (hg : IsSmooth g) :
    StraightChain P q n where
  toChain := c.toChain.pull g hg
  straight a j w := c.straight a j (w.1, g w.2.1, w.2.2)
  isStraightening a := (c.isStraightening a).pull hg
  straight_iso a b j _ hw t := c.straight_iso a b j _ hw t

/-- Some of the bundles of a chain. -/
def select (β : Fin (p + 1) → Fin (q + 1)) (c : StraightChain P q n) : StraightChain P p n where
  toChain := c.toChain.select β
  straight a := c.straight (β a)
  isStraightening a := c.isStraightening (β a)
  straight_iso a b := c.straight_iso (β a) (β b)

/-- The restriction of a chain along an operator of the simplex. -/
def reindex (c : StraightChain P q n) : StraightChain P q m where
  toChain := c.toChain.reindex θ
  straight a := reindexStraight θ (c.bundle a) (c.straight a)
  isStraightening a := (c.isStraightening a).reindex θ
  straight_iso a b j w hw t := by
    have h := c.reindexIso_of_mem θ a b hw
    have h' := c.reindexIso_mem θ a b hw
    rw [reindexStraight_of_mem θ (c.straight a) hw]
    refine (congrArg₂ (· * ·) (congrFun (reindexStraight_of_mem θ (c.straight b) h') t)
      (congrFun h.2 t)).trans ?_
    rw [h.1]
    exact c.straight_iso a b (θ j) _ hw.1 t

/-- Restriction along the identity changes nothing. -/
theorem reindex_id (c : StraightChain P q n) : c.reindex OrderHom.id = c :=
  StraightChain.ext c.toChain.reindex_id <| heq_of_eq <| funext fun a => funext fun j =>
    funext fun w => by
      have e := unzipPoint_id j w
      by_cases hw : w ∈ c.reindexSpace OrderHom.id a j
      · exact (reindexStraight_of_mem OrderHom.id (c.straight a) hw).trans
          (congrArg (c.straight a j) e)
      · have h := (c.isStraightening a).eq_zero j w fun h =>
          hw ⟨(congrArg (· ∈ ((c.bundle a).unzip j).space) e).mpr h,
            mem_overCube (X := c.bundle a) h⟩
        exact (indicator_of_notMem hw fun w => c.straight a j (unzipPoint OrderHom.id j w)).trans
          h.symm

/-- Restriction in two steps is restriction along the composite. -/
theorem reindex_comp (c : StraightChain P q n) (φ : Fin (l + 1) →o Fin (m + 1)) :
    c.reindex (θ.comp φ) = (c.reindex θ).reindex φ :=
  StraightChain.ext (c.toChain.reindex_comp θ φ) <| heq_of_eq <| funext fun a => funext fun j =>
    funext fun w => by
      have e := unzipPoint_comp θ φ j w
      by_cases hw : w ∈ (c.reindex θ).reindexSpace φ a j
      · have h₁ := reindexStraight_of_mem (θ.comp φ) (c.straight a) (w := w)
          ⟨(congrArg (· ∈ ((c.bundle a).unzip (θ (φ j))).space) e).mpr hw.1.1, hw.2⟩
        have h₂ := reindexStraight_of_mem φ ((c.reindex θ).straight a) hw
        have h₃ := reindexStraight_of_mem θ (c.straight a) hw.1
        exact (h₁.trans (congrArg (c.straight a (θ (φ j))) e)).trans (h₂.trans h₃).symm
      · have hw' : w ∉ c.reindexSpace (θ.comp φ) a j := fun h => hw
          ⟨⟨(congrArg (· ∈ ((c.bundle a).unzip (θ (φ j))).space) e).mp h.1,
            unzipMap_mem φ j h.2⟩, h.2⟩
        exact (indicator_of_notMem hw' fun w => c.straight a _ (unzipPoint (θ.comp φ) j w)).trans
          (indicator_of_notMem hw fun w => (c.reindex θ).straight a _ (unzipPoint φ j w)).symm

/-- Chains pull back along equal maps to equal chains. -/
theorem pull_congr (c : StraightChain Q q n) {g g' : P.Point → Q.Point} (h : g = g')
    (hg : IsSmooth g) (hg' : IsSmooth g') : c.pull g hg = c.pull g' hg' := by
  subst h
  rfl

end StraightChain

/-- The simplicial set of the chains of `a` isomorphisms of families over simplices of straightened
constructible bundles over the `n`-simplex with the property `p`. -/
def straightChains (p : StableProperty) (a n : ℕ) : SSet.{0} where
  obj L := {c : StraightChain (simplex L.unop.len) a n // ∀ d, p.holds (c.bundle d)}
  map α := TypeCat.ofHom fun c => ⟨c.1.pull (simplexMap α.unop.toOrderHom) (isSmooth_simplexMap _),
    fun d => p.pull _ (c.2 d)⟩
  map_id L := by
    ext c : 3
    exact Subtype.ext (c.1.pull_congr (simplexMap_id _) _ (ParameterSpace.contDiff_vec_retract _))
  map_comp α β := by
    ext c : 3
    exact Subtype.ext (c.1.pull_congr (simplexMap_comp α.unop.toOrderHom β.unop.toOrderHom) _
      ((isSmooth_simplexMap _).comp (isSmooth_simplexMap _)))

end ConstructibleBundle

open ConstructibleBundle

variable (p : StableProperty)

/-- The nerves of the simplicial groupoids of straightened constructible bundles with the property
`p`. -/
def straightBundles : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj N :=
    { obj := fun A => straightChains p A.unop.len N.unop.len
      map := fun β =>
        { app := fun _ => TypeCat.ofHom fun c =>
            ⟨c.1.select β.unop.toOrderHom, fun _ => c.2 _⟩
          naturality := fun _ _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map θ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom fun c =>
            ⟨c.1.reindex θ.unop.toOrderHom, fun d => p.reindex _ (c.2 d)⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  map_id N := by
    ext A L c : 5
    exact Subtype.ext c.1.reindex_id
  map_comp θ φ := by
    ext A L c : 5
    exact Subtype.ext (c.1.reindex_comp θ.unop.toOrderHom φ.unop.toOrderHom)

/-- The map that forgets the straightenings. -/
def straightToFull : straightBundles p ⟶ fullBundles p where
  app _ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom fun c => ⟨c.1.toChain, c.2⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

end HigherFusion

end
