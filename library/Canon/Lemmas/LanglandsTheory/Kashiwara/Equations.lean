import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsPullback
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Equations
import Canon.Lemmas.DerivedGeometry.IndProper.LocusSections

/-!
# Equations of closed loci of de Rham prestacks of prestacks in groupoids

A locus of a prestack in groupoids `W` and a complementary one are cut out when at each point over
a reduced algebra finitely many functions vanish at a point under it exactly when it lies in the
locus, and generate the unit ideal exactly when it lies in the complementary one.  At a dg point
of `W_dR` the functions lift to cycles of degree zero, which then cut out the preimages of the two
loci in the dg points under it.

## Main definitions

* `LanglandsTheory.Kashiwara.CutOut W S O`: the loci `S` and `O` are cut out by finitely many
  functions at each point over a reduced algebra.
* `LanglandsTheory.Kashiwara.deRhamSet W S`: the points of `W_dR` over a set of points of `W`.

## Main results

* `LanglandsTheory.Kashiwara.CutOut.exists_equations`: the equations at dg points.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits SSet
  DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsTheory.Kashiwara

open DerivedGeometry.ClosedSupport DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {W : ClassicalPrestack k}

/-- The loci `S` and `O` are cut out at every point over a reduced algebra by finitely many
functions: a point under it lies in `S` exactly when they vanish there and in `O` exactly when
they generate the unit ideal there. -/
def CutOut (W : ClassicalPrestack k) (S O : Set W.obj) : Prop :=
  ∀ a : W.obj, IsReduced (W.p.obj a) → ∃ t : Finset (W.p.obj a), ∀ (b : W.obj) (φ : a ⟶ b),
    IsReduced (W.p.obj b) →
      (b ∈ S ↔ ∀ x ∈ t, (W.p.map φ).hom x = 0) ∧
      (b ∈ O ↔ Ideal.span ((W.p.map φ).hom '' (t : Set (W.p.obj a))) = ⊤)

variable (W) in
/-- The points of `W_dR` whose point over the reduced quotient lies in a set. -/
def deRhamSet (S : Set W.obj) : Set ((deRham W).points _⦋0⦌) :=
  {z | nerveEquiv ((deRhamPoints W).app _ z) ∈ S}

/-- The algebra under a point of `W_dR` is reduced. -/
theorem isReduced_obj_deRhamPoints (z : (deRham W).points _⦋0⦌) :
    IsReduced (W.p.obj (nerveEquiv ((deRhamPoints W).app _ z))) := by
  have h : W.p.obj (nerveEquiv ((deRhamPoints W).app _ z)) = _ := congrArg nerveEquiv z.2
  exact h.symm ▸ ReducedPoints.isReduced_quotient_nilradical

/-- The algebra of the point under a dg point is reduced. -/
theorem isReduced_obj_classicalPointAt
    (b : (Prestack.dgPoints (deRham W) : SSet.{u + 1}) _⦋0⦌) :
    IsReduced (W.p.obj (classicalPointAt b)) :=
  isReduced_obj_deRhamPoints b.1.1

namespace CutOut

variable {S O : Set W.obj} (h : CutOut W S O)

include h in
/-- A cut-out locus contains the points over reduced algebras under its points. -/
theorem mem_of_hom {a b : W.obj} (φ : a ⟶ b) (ha : IsReduced (W.p.obj a))
    (hb : IsReduced (W.p.obj b)) (haS : a ∈ S) : b ∈ S := by
  obtain ⟨t, ht⟩ := h a ha
  refine (ht b φ hb).1.2 fun x hx => ?_
  have := (ht a (𝟙 a) ha).1.1 haS x hx
  rw [W.p.map_id] at this
  rw [show x = 0 from this, map_zero]

include h in
/-- The points of `W_dR` over a cut-out locus are closed under targets of edges. -/
theorem deRhamSet_closed (a b : (deRham W).points _⦋0⦌) (g : SSet.Edge a b)
    (ha : a ∈ deRhamSet W S) : b ∈ deRhamSet W S :=
  h.mem_of_hom (nerve.homEquiv (g.map (deRhamPoints W))) (isReduced_obj_deRhamPoints a)
    (isReduced_obj_deRhamPoints b) ha

end CutOut

/-- The algebra of the point under a dg point is the reduced quotient of the components. -/
theorem classicalPointAt_algebra (b : (Prestack.dgPoints (deRham W) : SSet.{u + 1}) _⦋0⦌) :
    W.p.obj (classicalPointAt b) = (CommAlgCat.nilradicalReduction k).obj
      (vertexPiZero ((Prestack.dgPoints.algebra (deRham W)).app _ b)) :=
  obj_classicalPointAt rfl

/-- The value at the point under a dg point of a cycle of degree zero. -/
def classicalValue (b : (Prestack.dgPoints (deRham W) : SSet.{u + 1}) _⦋0⦌) :
    CommDGAlgCat.zeroCycles (algebraOf ((Prestack.dgPoints.algebra (deRham W)).app _ b)).1 →ₐ[k]
      W.p.obj (classicalPointAt b) :=
  ((CommAlgCat.toReduction k).app _ ≫ eqToHom (classicalPointAt_algebra b).symm).hom.comp
    (vertexClass _)

/-- Every function at a point is the value of a cycle of degree zero. -/
theorem surjective_classicalValue (b : (Prestack.dgPoints (deRham W) : SSet.{u + 1}) _⦋0⦌) :
    Function.Surjective (classicalValue b) :=
  ((ConcreteCategory.bijective_of_isIso (eqToHom (classicalPointAt_algebra b).symm)).2.comp
    Ideal.Quotient.mk_surjective).comp (surjective_piZeroClass _ 0)

/-- The values at the points are natural along edges. -/
theorem classicalValue_naturality {b y : (Prestack.dgPoints (deRham W) : SSet.{u + 1}) _⦋0⦌}
    (g : SSet.Edge b y)
    (a : CommDGAlgCat.zeroCycles
      (algebraOf ((Prestack.dgPoints.algebra (deRham W)).app _ b)).1) :
    (W.p.map (classicalHom g)).hom (classicalValue b a) =
      classicalValue y (CommDGAlgCat.zeroCyclesMap
        (edgeAlgebraMap (g.map (Prestack.dgPoints.algebra (deRham W)))) a) := by
  let e := edgePiZeroMap (g.map (Prestack.dgPoints.algebra (deRham W)))
  have h := map_homEquiv_congr (classicalPoints W) W.p (Prestack.dgPoints.algebra (deRham W))
    (toAnimated k) (animatedAlgebras.piZero k) (CommAlgCat.nilradicalReduction k)
    (isPullback_classicalPoints W).w g (classicalPointAt_algebra b) (classicalPointAt_algebra y)
  have h' : W.p.map (classicalHom g) = eqToHom (classicalPointAt_algebra b) ≫
      (CommAlgCat.nilradicalReduction k).map e ≫ eqToHom (classicalPointAt_algebra y).symm := h
  have hx : ∀ (v : (Prestack.dgPoints (deRham W) : SSet.{u + 1}) _⦋0⦌)
      (c : CommDGAlgCat.zeroCycles
        (algebraOf ((Prestack.dgPoints.algebra (deRham W)).app _ v)).1),
      classicalValue v c = ((CommAlgCat.toReduction k).app _ ≫
        eqToHom (classicalPointAt_algebra v).symm).hom (vertexClass _ c) := fun v c => rfl
  have h2 := toReduction_eqToHom_apply e (classicalPointAt_algebra b) (classicalPointAt_algebra y) h'
    (vertexClass _ a)
  rw [hx, hx]
  refine h2.trans ?_
  rw [edgePiZeroMap_vertexClass]

variable [Algebra ℚ k]

/-- The value at the point of a class in `H₀`. -/
def homologyClassicalValue (b : (Prestack.dgPoints (deRham W) : SSet.{u + 1}) _⦋0⦌) :
    (algebraOf ((Prestack.dgPoints.algebra (deRham W)).app _ b)).1.zeroHomology →ₐ[k]
      W.p.obj (classicalPointAt b) :=
  ((CommAlgCat.toReduction k).app _ ≫ eqToHom (classicalPointAt_algebra b).symm).hom.comp
    (zeroHomologyEquiv ((Prestack.dgPoints.algebra (deRham W)).app _ b) 0).toAlgHom

/-- Only nilpotent classes have vanishing values. -/
theorem isNilpotent_of_homologyClassicalValue_eq_zero
    (b : (Prestack.dgPoints (deRham W) : SSet.{u + 1}) _⦋0⦌)
    (c : (algebraOf ((Prestack.dgPoints.algebra (deRham W)).app _ b)).1.zeroHomology)
    (hc : homologyClassicalValue b c = 0) : IsNilpotent c := by
  have h₁ := (ConcreteCategory.bijective_of_isIso (eqToHom (classicalPointAt_algebra b).symm)).1
    (hc.trans (map_zero (eqToHom (classicalPointAt_algebra b).symm).hom).symm)
  obtain ⟨m, hm⟩ := mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 h₁)
  exact ⟨m, (zeroHomologyEquiv _ 0).injective ((map_pow _ c m).trans (hm.trans (map_zero _).symm))⟩

/-- A class in `H₀` is nilpotent exactly when its value at the point vanishes. -/
theorem isNilpotent_toZeroHomology_iff_classicalValue
    (b : (Prestack.dgPoints (deRham W) : SSet.{u + 1}) _⦋0⦌)
    (a : CommDGAlgCat.zeroCycles
      (algebraOf ((Prestack.dgPoints.algebra (deRham W)).app _ b)).1) :
    IsNilpotent (CommDGAlgCat.toZeroHomology _ a) ↔ classicalValue b a = 0 := by
  have := isReduced_obj_classicalPointAt b
  exact ⟨fun h => (h.map (homologyClassicalValue b)).eq_zero,
    fun h => isNilpotent_of_homologyClassicalValue_eq_zero b _ h⟩

/-- Classes generate the unit ideal of `H₀` exactly when their values at the point do. -/
theorem span_toZeroHomology_eq_top_iff_classicalValue
    (b : (Prestack.dgPoints (deRham W) : SSet.{u + 1}) _⦋0⦌)
    (t : Set (CommDGAlgCat.zeroCycles
      (algebraOf ((Prestack.dgPoints.algebra (deRham W)).app _ b)).1)) :
    Ideal.span (CommDGAlgCat.toZeroHomology _ '' t) = ⊤ ↔
      Ideal.span (classicalValue b '' t) = ⊤ := by
  have e : (homologyClassicalValue b).toRingHom '' (CommDGAlgCat.toZeroHomology _ '' t) =
      classicalValue b '' t := by
    rw [Set.image_image]
    rfl
  refine ⟨fun h => ?_, fun h => span_eq_top_of_span_image_eq_top
    (homologyClassicalValue b).toRingHom ?_ (fun c hc => ?_) (by rw [e]; exact h)⟩
  · rw [← e, ← Ideal.map_span, h, Ideal.map_top]
  · exact ((ConcreteCategory.bijective_of_isIso (eqToHom (classicalPointAt_algebra b).symm)).2.comp
      Ideal.Quotient.mk_surjective).comp (zeroHomologyEquiv _ 0).surjective
  · have := isReduced_obj_classicalPointAt b
    exact isNilpotent_of_homologyClassicalValue_eq_zero b c hc.eq_zero

/-- **Equations of cut-out loci.**  Each dg point of a prestack over `W_dR` has finitely many
cycles of degree zero such that, for every edge out of it, the target lies over `S` exactly when
their images are nilpotent in `H₀`, and over `O` exactly when they generate the unit ideal. -/
theorem CutOut.exists_equations {S O : Set W.obj} (h : CutOut W S O) {U : Prestack k}
    (t : U ⟶ deRham W) (b : (Prestack.dgPoints U : SSet.{u + 1}) _⦋0⦌) :
    ∃ (r : ℕ)
      (f : Fin r → CommDGAlgCat.zeroCycles
        (algebraOf ((Prestack.dgPoints.algebra U).app _ b)).1),
      ∀ (y : (Prestack.dgPoints U : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge b y),
        (y ∈ Prestack.dgPointsIn ((Prestack.Hom.points t).app _ ⁻¹' deRhamSet W S) ↔
          ∀ i, IsNilpotent (CommDGAlgCat.toZeroHomology _ (CommDGAlgCat.zeroCyclesMap
            (edgeAlgebraMap (g.map (Prestack.dgPoints.algebra U))) (f i)))) ∧
        (y ∈ Prestack.dgPointsIn ((Prestack.Hom.points t).app _ ⁻¹' deRhamSet W O) ↔
          Ideal.span (Set.range fun i => CommDGAlgCat.toZeroHomology _
            (CommDGAlgCat.zeroCyclesMap
              (edgeAlgebraMap (g.map (Prestack.dgPoints.algebra U))) (f i))) = ⊤) := by
  suffices H : ∀ b' : (Prestack.dgPoints (deRham W) : SSet.{u + 1}) _⦋0⦌,
      ∃ (r : ℕ)
        (f : Fin r → CommDGAlgCat.zeroCycles
          (algebraOf ((Prestack.dgPoints.algebra (deRham W)).app _ b')).1),
        ∀ (y : (Prestack.dgPoints (deRham W) : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge b' y),
          (y ∈ Prestack.dgPointsIn (deRhamSet W S) ↔
            ∀ i, IsNilpotent (CommDGAlgCat.toZeroHomology _ (CommDGAlgCat.zeroCyclesMap
              (edgeAlgebraMap (g.map (Prestack.dgPoints.algebra (deRham W)))) (f i)))) ∧
          (y ∈ Prestack.dgPointsIn (deRhamSet W O) ↔
            Ideal.span (Set.range fun i => CommDGAlgCat.toZeroHomology _
              (CommDGAlgCat.zeroCyclesMap
                (edgeAlgebraMap (g.map (Prestack.dgPoints.algebra (deRham W)))) (f i))) = ⊤) by
    obtain ⟨r, f, hf⟩ := H ((Prestack.dgPointsMap t).app _ b)
    exact ⟨r, f, fun y g => hf _ (g.map (Prestack.dgPointsMap t))⟩
  intro b'
  classical
  obtain ⟨s, hs⟩ := h (classicalPointAt b') (isReduced_obj_classicalPointAt b')
  choose F hF using surjective_classicalValue b'
  refine ⟨s.card, fun i => F (s.equivFin.symm i).1, fun y g => ?_⟩
  obtain ⟨hS, hO⟩ := hs (classicalPointAt y) (classicalHom g) (isReduced_obj_classicalPointAt y)
  have hval : ∀ i, classicalValue y (CommDGAlgCat.zeroCyclesMap
      (edgeAlgebraMap (g.map (Prestack.dgPoints.algebra (deRham W)))) (F (s.equivFin.symm i).1)) =
      (W.p.map (classicalHom g)).hom (s.equivFin.symm i).1 := fun i => by
    rw [← classicalValue_naturality g, hF]
  constructor
  · refine (show y ∈ Prestack.dgPointsIn (deRhamSet W S) ↔ classicalPointAt y ∈ S from
      Iff.rfl).trans (hS.trans ⟨fun h' i => ?_, fun h' a ha => ?_⟩)
    · rw [isNilpotent_toZeroHomology_iff_classicalValue y, hval]
      exact h' _ (s.equivFin.symm i).2
    · have := (isNilpotent_toZeroHomology_iff_classicalValue y _).1 (h' (s.equivFin ⟨a, ha⟩))
      rw [hval, Equiv.symm_apply_apply] at this
      exact this
  · refine (show y ∈ Prestack.dgPointsIn (deRhamSet W O) ↔ classicalPointAt y ∈ O from
      Iff.rfl).trans (hO.trans ?_)
    have hset : classicalValue y '' (Set.range fun i => CommDGAlgCat.zeroCyclesMap
        (edgeAlgebraMap (g.map (Prestack.dgPoints.algebra (deRham W))))
          (F (s.equivFin.symm i).1)) =
        (W.p.map (classicalHom g)).hom '' (↑s : Set _) := by
      ext c
      simp only [Set.mem_image, Set.exists_range_iff, hval]
      exact ⟨fun ⟨i, e⟩ => ⟨_, (s.equivFin.symm i).2, e⟩,
        fun ⟨a, ha, e⟩ => ⟨s.equivFin ⟨a, ha⟩, by rw [Equiv.symm_apply_apply]; exact e⟩⟩
    rw [Set.range_comp' (CommDGAlgCat.toZeroHomology _),
      span_toZeroHomology_eq_top_iff_classicalValue y, hset]

end LanglandsTheory.Kashiwara
