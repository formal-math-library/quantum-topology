/-
The two models of knots in Euclidean three-space: periodic curves and maps of the circle.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Reparam
import Canon.Topology.Knot.PeriodicCurve

/-!
# Periodic curves and maps of the circle

A knot in `ℝ³` is described in this library in two ways: as a `Knot.Link` with one component, a
smooth `2π`-periodic curve `ℝ → ℝ³`, and as a `ParametrizedKnot`, a map of the unit circle of `ℂ`
into `ℝ³` that is smooth in the angle.  The two are the same data: a map `f` of the circle
gives the curve `t ↦ f (e^{it})`, and a periodic curve `γ` gives the map `z ↦ γ (arg z)`.

This file sets up the dictionary and shows that it respects isotopy.

## Main definitions

* `ParametrizedKnot.toLink`: the periodic curve of a knot given as a map of the circle, inverse
  to the passage `Knot.Link.toParametrizedKnot` from periodic curves to maps of the circle.

## Main statements

* `ParametrizedKnot.toLink_toParametrizedKnot`, `Knot.Link.toParametrizedKnot_toLink`: the two
  passages are inverse to each other.
* `Knot.Link.toParametrizedKnot_isotopic_iff`, `ParametrizedKnot.toLink_isotopicB_iff`: isotopy
  in one model is isotopy in the other.
* `ParametrizedKnot.Isotopic.refl`, `ParametrizedKnot.Isotopic.symm`,
  `ParametrizedKnot.Isotopic.trans`: isotopy of maps of the circle is an equivalence relation.
* `ParametrizedKnot.Reparam.isotopic`: a reparametrization of degree one is an isotopy.
* `OrientedKnot.quot_mk_eq_iff`: two maps of the circle have the same class, modulo the
  reparametrizations of degree one and the isotopies, exactly when they are isotopic.
* `Knot.toParametrizedKnot_unknot`, `Knot.toParametrizedKnot_leftTrefoil`: the standard circle
  and the trefoil of the two models correspond.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

/-- The map of the circle of a periodic curve, at a point of the circle. -/
theorem toParametrizedKnot_apply
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (z : Circle) :
    K.toParametrizedKnot z = K 0 (Complex.arg z) := rfl

/-- The map of the circle of a periodic curve sends `e^{it}` to the point at the parameter
`t`. -/
@[simp] theorem toParametrizedKnot_exp
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    K.toParametrizedKnot (Circle.exp t) = K 0 t :=
  apply_arg_exp (K.periodic 0) t

end Link

end Knot

namespace ParametrizedKnot

/-- The knot `f`, a map of the unit circle of `ℂ` into `ℝ³`, as a `2π`-periodic curve: the
parameter `t` goes to the image of `e^{it}`. -/
noncomputable def toLink (f : ParametrizedKnot) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ t => f (Circle.exp t)) (fun _ => f.contDiff')
    (fun _ t => congrArg f (Circle.periodic_exp t)) (fun _ => f.deriv_ne_zero')
    (fun i j s t h => ⟨Subsingleton.elim i j, by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (f.injective' h)
      exact ⟨m, by linarith⟩⟩)

/-- The periodic curve of a map of the circle, at a parameter. -/
@[simp] theorem toLink_apply (f : ParametrizedKnot) (i : Fin 1) (t : ℝ) :
    f.toLink i t = f (Circle.exp t) := rfl

/-- Passing from a map of the circle to its periodic curve and back gives the map. -/
@[simp] theorem toLink_toParametrizedKnot (f : ParametrizedKnot) :
    f.toLink.toParametrizedKnot = f :=
  DFunLike.ext _ _ fun z => by
    rw [Knot.Link.toParametrizedKnot_apply, toLink_apply, Circle.exp_arg]

end ParametrizedKnot

namespace Knot

namespace Link

/-- Passing from a periodic curve to its map of the circle and back gives the curve. -/
@[simp] theorem toParametrizedKnot_toLink
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.toParametrizedKnot.toLink = K :=
  Link.ext fun i t => by
    rw [ParametrizedKnot.toLink_apply, toParametrizedKnot_exp, Subsingleton.elim i 0]

/-- Distinct periodic curves have distinct maps of the circle. -/
theorem toParametrizedKnot_injective :
    Function.Injective (toParametrizedKnot :
      Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ParametrizedKnot) :=
  Function.LeftInverse.injective toParametrizedKnot_toLink

/-- Every map of the circle is the map of a periodic curve. -/
theorem toParametrizedKnot_surjective :
    Function.Surjective (toParametrizedKnot :
      Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ParametrizedKnot) :=
  fun f => ⟨f.toLink, f.toLink_toParametrizedKnot⟩

/-- **Isotopy in the two models.**  Two periodic curves are isotopic, through a smooth family of
periodic curves, exactly when their maps of the circle are isotopic, through a family of maps of
the circle that is smooth over some interval of parameters. -/
theorem toParametrizedKnot_isotopic_iff
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    K.toParametrizedKnot.Isotopic K'.toParametrizedKnot ↔ K.IsotopicB K' := by
  constructor
  · rintro ⟨H, b, hb, hHb⟩
    have key := isotopic_of_contMDiffOn_family (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (F := fun u => (H.knot u).toLink) H.isSmoothFamily.1 (fun i => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact contMDiffOn_iff_contDiffOn.2 H.isSmoothFamily.2) H.base_mem hb
    have e1 : (H.knot H.base).toLink = K := by
      rw [H.knot_base, toParametrizedKnot_toLink]
    have e2 : (H.knot b).toLink = K' := by
      rw [hHb, toParametrizedKnot_toLink]
    rw [← e1, ← e2]
    exact key
  · rintro ⟨F, hF, h0, h1⟩
    refine ⟨⟨Set.univ, fun u => (F u).toParametrizedKnot, ⟨Set.ordConnected_univ, ?_⟩, 0,
      Set.mem_univ _, congrArg toParametrizedKnot h0⟩, 1, Set.mem_univ _,
      congrArg toParametrizedKnot h1⟩
    have e : (fun p : ℝ × ℝ => (F p.1).toParametrizedKnot (Circle.exp p.2)) =
        fun p : ℝ × ℝ => F p.1 0 p.2 :=
      funext fun p => toParametrizedKnot_exp (F p.1) p.2
    show ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (F p.1).toParametrizedKnot (Circle.exp p.2)) _
    rw [e]
    exact (contMDiff_prod_iff_contDiff.1 (hF 0)).contDiffOn

end Link

end Knot

namespace ParametrizedKnot

/-- Two maps of the circle are isotopic exactly when their periodic curves are. -/
theorem toLink_isotopicB_iff {f g : ParametrizedKnot} :
    f.toLink.IsotopicB g.toLink ↔ f.Isotopic g := by
  rw [← Knot.Link.toParametrizedKnot_isotopic_iff, toLink_toParametrizedKnot,
    toLink_toParametrizedKnot]

/-- Every map of the circle is isotopic to itself. -/
theorem Isotopic.refl (f : ParametrizedKnot) : f.Isotopic f :=
  toLink_isotopicB_iff.1 (Knot.Link.IsotopicB.refl _)

/-- Isotopy of maps of the circle is symmetric. -/
theorem Isotopic.symm {f g : ParametrizedKnot} (h : f.Isotopic g) : g.Isotopic f :=
  toLink_isotopicB_iff.1 (toLink_isotopicB_iff.2 h).symm

/-- Isotopy of maps of the circle is transitive. -/
theorem Isotopic.trans {f g h : ParametrizedKnot} (hfg : f.Isotopic g) (hgh : g.Isotopic h) :
    f.Isotopic h :=
  toLink_isotopicB_iff.1 ((toLink_isotopicB_iff.2 hfg).trans (toLink_isotopicB_iff.2 hgh))

/-- A knot and its reparametrization by a diffeomorphism of the circle of degree one are
isotopic: the change of parameter is joined to the identity. -/
theorem Reparam.isotopic {f g : ParametrizedKnot} (h : Reparam 1 f g) : f.Isotopic g := by
  obtain ⟨φ, ⟨φ', hφ', hpos, hper, hφ⟩, hg⟩ := h
  refine toLink_isotopicB_iff.1 (Knot.Link.isotopic_of_reparam (fun _ => φ') (fun _ => hφ')
    (fun _ t => by simpa using hpos t) (fun _ t => by simpa using hper t) fun i t => ?_)
  rw [toLink_apply, toLink_apply, hg, Function.comp_apply, hφ]

end ParametrizedKnot

namespace OrientedKnot

/-- Two maps of the circle whose classes modulo reparametrization are joined by a chain of
isotopies, each between some representatives, are isotopic. -/
theorem isotopic_of_eqvGen {f g : ParametrizedKnot}
    (h : Relation.EqvGen OrientedKnot.Isotopic (Quot.mk _ f) (Quot.mk _ g)) : f.Isotopic g := by
  have rep : ∀ {f g : ParametrizedKnot},
      (Quot.mk (ParametrizedKnot.Reparam 1) f : OrientedKnot) = Quot.mk _ g → f.Isotopic g := by
    intro f g e
    have key : ∀ a b : ParametrizedKnot, Relation.EqvGen (ParametrizedKnot.Reparam 1) a b →
        a.Isotopic b := by
      intro a b hab
      induction hab with
      | rel a b h => exact h.isotopic
      | refl a => exact ParametrizedKnot.Isotopic.refl a
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
    exact key f g (Quot.eqvGen_exact e)
  have key : ∀ K L : OrientedKnot, Relation.EqvGen OrientedKnot.Isotopic K L →
      ∀ f g : ParametrizedKnot, Quot.mk _ f = K → Quot.mk _ g = L → f.Isotopic g := by
    intro K L hKL
    induction hKL with
    | rel K L h =>
      obtain ⟨f', g', hf', hg', hfg⟩ := h
      intro f g hf hg
      exact ((rep (hf.trans hf'.symm)).trans hfg).trans (rep (hg'.trans hg.symm))
    | refl K =>
      intro f g hf hg
      exact rep (hf.trans hg.symm)
    | symm K L _ ih =>
      intro f g hf hg
      exact (ih g f hg hf).symm
    | trans K L M _ _ ih1 ih2 =>
      intro f g hf hg
      obtain ⟨l, hl⟩ := Quot.exists_rep L
      exact (ih1 f l hf hl).trans (ih2 l g hl hg)
  exact key _ _ h f g rfl rfl

/-- **Isotopy classes of oriented knots.**  Two maps of the circle have the same class in the
quotient of the oriented knots by isotopy exactly when they are isotopic: the relation generated
by the reparametrizations of degree one and the isotopies is isotopy. -/
theorem quot_mk_eq_iff {f g : ParametrizedKnot} :
    (Quot.mk OrientedKnot.Isotopic (Quot.mk (ParametrizedKnot.Reparam 1) f) =
      Quot.mk OrientedKnot.Isotopic (Quot.mk (ParametrizedKnot.Reparam 1) g)) ↔ f.Isotopic g :=
  ⟨fun h => isotopic_of_eqvGen (Quot.eqvGen_exact h), fun h => Quot.sound ⟨f, g, rfl, rfl, h⟩⟩

/-- Two knots given as periodic curves have the same class, in the quotient of the oriented
knots by isotopy, exactly when they are isotopic through periodic curves. -/
theorem quot_mk_toParametrizedKnot_eq_iff
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    (Quot.mk OrientedKnot.Isotopic (Quot.mk (ParametrizedKnot.Reparam 1) K.toParametrizedKnot) =
      Quot.mk OrientedKnot.Isotopic (Quot.mk (ParametrizedKnot.Reparam 1) K'.toParametrizedKnot)) ↔
      K.IsotopicB K' :=
  quot_mk_eq_iff.trans Knot.Link.toParametrizedKnot_isotopic_iff

/-- Every isotopy class of oriented knots is the class of a knot given as a periodic curve. -/
theorem exists_quot_mk_toParametrizedKnot_eq (T : Quot OrientedKnot.Isotopic) :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Quot.mk OrientedKnot.Isotopic (Quot.mk (ParametrizedKnot.Reparam 1) K.toParametrizedKnot) =
        T := by
  obtain ⟨k, rfl⟩ := Quot.exists_rep T
  obtain ⟨f, rfl⟩ := Quot.exists_rep k
  exact ⟨f.toLink, by rw [ParametrizedKnot.toLink_toParametrizedKnot]⟩

end OrientedKnot

namespace Knot

/-- The plane circle of the two models: the map of the circle of `Knot.unknot` is the standard
circle `z ↦ (re z, im z, 0)`. -/
theorem toParametrizedKnot_unknot :
    unknot.toParametrizedKnot = ParametrizedKnot.standardCircle :=
  DFunLike.ext _ _ fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [Link.toParametrizedKnot_exp]
    show unknotCurve t = !₂[((Circle.exp t : Circle) : ℂ).re, ((Circle.exp t : Circle) : ℂ).im, 0]
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rfl

/-- The trefoil of the two models: the map of the circle of `Knot.leftTrefoil` is
`ParametrizedKnot.trefoil`. -/
theorem toParametrizedKnot_leftTrefoil :
    leftTrefoil.toParametrizedKnot = ParametrizedKnot.trefoil :=
  DFunLike.ext _ _ fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [Link.toParametrizedKnot_exp]
    show trefoilCurve t = !₂[(2 + ((Circle.exp t ^ 3 : Circle) : ℂ).re) *
      ((Circle.exp t ^ 2 : Circle) : ℂ).re, (2 + ((Circle.exp t ^ 3 : Circle) : ℂ).re) *
      ((Circle.exp t ^ 2 : Circle) : ℂ).im, ((Circle.exp t ^ 3 : Circle) : ℂ).im]
    simp only [← Circle.exp_nsmul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, nsmul_eq_mul, Nat.cast_ofNat]
    rfl

/-- A map of the circle is an unknot, in the sense of the model of maps of the circle, exactly
when its periodic curve is isotopic to the plane circle. -/
theorem isUnknot_iff_toLink_isotopicB_unknot (f : ParametrizedKnot) :
    f.IsUnknot ↔ f.toLink.IsotopicB unknot := by
  rw [ParametrizedKnot.IsUnknot, ← toParametrizedKnot_unknot,
    ← Link.toParametrizedKnot_isotopic_iff, ParametrizedKnot.toLink_toParametrizedKnot]

end Knot
