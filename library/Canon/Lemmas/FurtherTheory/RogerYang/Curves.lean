/-
The algebra of generalized curves on a punctured surface.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.Heights
import Mathlib.GroupTheory.Congruence.Hom

/-!
# The algebra of curves

A generalized curve on a surface with punctures is a union of immersed loops and of arcs that end
at the punctures.  Up to regular isotopy it is a link of which the heights are forgotten.  The
algebra of curves of Roger and Yang has these curves as generators and union as product, and
satisfies their four relations for curves.  If links over the same curves have one class in the
classical limit, then the classical limit is the algebra of curves, a link going to its projection.

## Main definitions

* `FurtherTheory.RogerYang.HaveSameCurves V x y`: two links lie over the same curves.
* `FurtherTheory.RogerYang.CurveClass V`: generalized curves up to regular isotopy.
* `FurtherTheory.RogerYang.CurveAlgebra o R u`: the algebra of curves.

## Main results

* `FurtherTheory.RogerYang.exists_algEquiv_curveAlgebra`.
* `FurtherTheory.RogerYang.exists_algEquiv_curveAlgebra_of_span`: on a punctured surface.
-/

open scoped Manifold ContDiff
open Set Skein Skein.RogerYang

noncomputable section

universe v

namespace FurtherTheory.RogerYang

attribute [local instance] LinkClass.monoid

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (V : Set Sbar)

/-- The isotopy classes `x` and `y` contain links with vertical framing over the same closed
curves and arcs of the surface, with any heights. -/
def HaveSameCurves (x y : LinkClass V) : Prop :=
  ∃ (L L' : Link V) (p q : ℕ) (c c' : Fin p → ℝ × ℝ → Sbar × ℝ) (a a' : Fin q → ℝ × ℝ → Sbar × ℝ),
    x = LinkClass.mk L ∧ y = LinkClass.mk L' ∧ IsLinkParam V c a ∧ L.1 = bandSystemSet c a ∧
      IsLinkParam V c' a' ∧ L'.1 = bandSystemSet c' a' ∧
      (∀ i s t, |t| ≤ 1 → (c i (s, t)).1 = (c' i (s, 0)).1 ∧ (c' i (s, t)).1 = (c' i (s, 0)).1) ∧
      ∀ i, ∀ z ∈ bandRect, (a i z).1 = (a' i (z.1, 0)).1 ∧ (a' i z).1 = (a' i (z.1, 0)).1

/-- Generalized curves up to regular isotopy, with union as product: links up to isotopy and to
the heights over their curves. -/
abbrev CurveClass : Type _ := (conGen (HaveSameCurves V)).Quotient

variable {V} (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (u : V → Rˣ)

/-- The curve of a link, its projection to the surface, in the monoid algebra. -/
def curve (L : Link V) : MonoidAlgebra R (CurveClass V) :=
  MonoidAlgebra.of R _ ((conGen (HaveSameCurves V)).mk' (LinkClass.mk L))

/-- The four relations of Roger and Yang for curves: a crossing is the sum of its two smoothings,
two ends at a puncture `v` are `v⁻¹` times the sum of the two curves that pass `v` on one side, a
trivial loop is `-2` and a loop around a puncture is `2`. -/
inductive CurveRel : MonoidAlgebra R (CurveClass V) → MonoidAlgebra R (CurveClass V) → Prop
  | crossing {Lp LA LB : Link V} (h : IsCrossingTriple o Lp LA LB) :
      CurveRel (curve R Lp) (curve R LA + curve R LB)
  | puncture (v : V) {Lp Ll Lr : Link V} (h : IsPunctureTriple o v.1 Lp Ll Lr) :
      CurveRel (curve R Lp) (((u v)⁻¹ : Rˣ).val • (curve R Ll + curve R Lr))
  | trivialLoop {L L' : Link V} (h : IsTrivialLoopUnion o L L') :
      CurveRel (curve R L') ((-2 : R) • curve R L)
  | punctureLoop (v : V) {L L' : Link V} (h : IsPunctureLoopUnion o v.1 L L') :
      CurveRel (curve R L') ((2 : R) • curve R L)

/-- The algebra of curves of Roger and Yang: generalized curves up to regular isotopy, with union
as product, modulo the four relations for curves. -/
def CurveAlgebra : Type _ := RingQuot (CurveRel o R u)
deriving Ring, Algebra R

/-- The projection of a link in the algebra of curves. -/
def CurveAlgebra.mk (L : Link V) : CurveAlgebra o R u :=
  RingQuot.mkAlgHom R (CurveRel o R u) (curve R L)

variable {o R u}

/-- **The classical limit is the algebra of curves**, if links over the same curves have the same
class in it; a link goes to its projection. -/
theorem exists_algEquiv_curveAlgebra
    (hV : ∀ L L' : Link V, HaveSameCurves V (LinkClass.mk L) (LinkClass.mk L') →
      ClassicalLimit.mk o R u L = ClassicalLimit.mk o R u L') :
    ∃ e : ClassicalLimit o R u ≃ₐ[R] CurveAlgebra o R u,
      ∀ L, e (ClassicalLimit.mk o R u L) = CurveAlgebra.mk o R u L := by
  let π : MonoidAlgebra R (LinkClass V) →ₐ[R] ClassicalLimit o R u := RingQuot.mkAlgHom R _
  let ρ : MonoidAlgebra R (CurveClass V) →ₐ[R] CurveAlgebra o R u := RingQuot.mkAlgHom R _
  let k := conGen (HaveSameCurves V)
  let F : MonoidAlgebra R (LinkClass V) →ₐ[R] CurveAlgebra o R u :=
    ρ.comp (MonoidAlgebra.mapDomainAlgHom R R k.mk')
  have hF : ∀ L : Link V, F (MonoidAlgebra.of R _ (LinkClass.mk L)) = ρ (curve R L) := fun L => by
    refine congrArg ρ ?_
    simp [curve, MonoidAlgebra.of_apply, k]
  have hπ : ∀ z ∈ relators o R (1 : Rˣ) u, π (MonoidAlgebra.ofCoeff z) = 0 := fun z hz => by
    refine (RingQuot.mkAlgHom_rel R ?_).trans (map_zero π)
    rwa [sub_zero]
  have hm : k ≤ Con.ker (π.toMonoidHom.comp (MonoidAlgebra.of R (LinkClass V))) :=
    Con.conGen_le.2 fun x y h => by
      induction x using Quot.ind with | _ L =>
      induction y using Quot.ind with | _ L' =>
      exact hV L L' h
  let G : MonoidAlgebra R (CurveClass V) →ₐ[R] ClassicalLimit o R u :=
    MonoidAlgebra.lift R _ _ (k.lift _ hm)
  have hG : ∀ L : Link V, G (curve R L) = ClassicalLimit.mk o R u L := fun L =>
    MonoidAlgebra.lift_of _ _
  have hFr : ∀ x y : MonoidAlgebra R (LinkClass V), (x - y).coeff ∈ relators o R (1 : Rˣ) u →
      F x = F y := fun x y h => by
    rw [← sub_eq_zero, ← map_sub]
    obtain ⟨z, hz⟩ : ∃ z, x - y = MonoidAlgebra.ofCoeff z := ⟨_, rfl⟩
    rw [hz] at h ⊢
    have hs : ∀ L : Link V, F (MonoidAlgebra.ofCoeff (Finsupp.single (LinkClass.mk L) 1)) =
        ρ (curve R L) := hF
    have hr : ∀ {x y}, CurveRel o R u x y → ρ x = ρ y := fun h => RingQuot.mkAlgHom_rel R h
    rcases h with ((⟨Lp, LA, LB, h, rfl⟩ | ⟨v, Lp, Ll, Lr, h, rfl⟩) | ⟨L, L', h, rfl⟩) |
      ⟨v, L, L', h, rfl⟩
    all_goals
      simp only [MonoidAlgebra.ofCoeff_sub, MonoidAlgebra.ofCoeff_add, MonoidAlgebra.ofCoeff_smul,
        map_sub, map_add, map_smul, hs]
    · rw [hr (.crossing h)]
      simp
    · rw [hr (.puncture v h)]
      simp [smul_smul]
    · rw [hr (.trivialLoop h)]
      simp [one_add_one_eq_two]
    · rw [hr (.punctureLoop v h)]
      simp [one_add_one_eq_two]
  have hGr : ∀ x y : MonoidAlgebra R (CurveClass V), CurveRel o R u x y → G x = G y := by
    have hs : ∀ L : Link V, π (MonoidAlgebra.ofCoeff (Finsupp.single (LinkClass.mk L) 1)) =
        ClassicalLimit.mk o R u L := fun _ => rfl
    rintro _ _ (⟨h⟩ | ⟨v, h⟩ | ⟨h⟩ | ⟨v, h⟩)
    · have := hπ _ (.inl (.inl (.inl ⟨_, _, _, h, rfl⟩)))
      simp only [inv_one, one_pow, Units.val_one, one_smul, sub_sub, MonoidAlgebra.ofCoeff_sub,
        MonoidAlgebra.ofCoeff_add, map_sub, map_add, hs, sub_eq_zero] at this
      rw [map_add, hG, hG, hG, this]
    · have := hπ _ (.inl (.inl (.inr ⟨v, _, _, _, h, rfl⟩)))
      simp only [inv_one, Units.val_one, one_smul, sub_sub, MonoidAlgebra.ofCoeff_sub,
        MonoidAlgebra.ofCoeff_add, MonoidAlgebra.ofCoeff_smul, map_sub, map_add, map_smul, hs,
        sub_eq_zero] at this
      rw [map_smul, map_add, hG, hG, hG, ← this, smul_smul, Units.inv_mul, one_smul]
    · have := hπ _ (.inl (.inr ⟨_, _, h, rfl⟩))
      simp only [MonoidAlgebra.ofCoeff_add, MonoidAlgebra.ofCoeff_smul, map_add, map_smul, hs,
        inv_one, one_pow, Units.val_one, one_add_one_eq_two] at this
      rw [map_smul, hG, hG, neg_smul, eq_neg_of_add_eq_zero_left this]
    · have := hπ _ (.inr ⟨v, _, _, h, rfl⟩)
      simp only [MonoidAlgebra.ofCoeff_sub, MonoidAlgebra.ofCoeff_smul, map_sub, map_smul, hs,
        inv_one, one_pow, Units.val_one, one_add_one_eq_two, sub_eq_zero] at this
      rw [map_smul, hG, hG, this]
  let A : ClassicalLimit o R u →ₐ[R] CurveAlgebra o R u := RingQuot.liftAlgHom R ⟨F, @hFr⟩
  let B : CurveAlgebra o R u →ₐ[R] ClassicalLimit o R u := RingQuot.liftAlgHom R ⟨G, @hGr⟩
  have hA : ∀ L, A (ClassicalLimit.mk o R u L) = CurveAlgebra.mk o R u L := fun L =>
    (RingQuot.liftAlgHom_mkAlgHom_apply R F _ _).trans (hF L)
  have hB : ∀ L, B (CurveAlgebra.mk o R u L) = ClassicalLimit.mk o R u L := fun L =>
    (RingQuot.liftAlgHom_mkAlgHom_apply R G _ _).trans (hG L)
  have hBA : B.comp A = AlgHom.id R _ := by
    refine RingQuot.ringQuot_ext' R _ _ (MonoidAlgebra.algHom_ext (fun x => ?_)
      (Subsingleton.elim _ _))
    induction x using Quot.ind with | _ L =>
    exact (congrArg B (hA L)).trans (hB L)
  have hAB : A.comp B = AlgHom.id R _ := by
    refine RingQuot.ringQuot_ext' R _ _ (MonoidAlgebra.algHom_ext (fun x => ?_)
      (Subsingleton.elim _ _))
    induction x using Quotient.ind with | _ x =>
    induction x using Quot.ind with | _ L =>
    exact (congrArg A (hB L)).trans (hA L)
  exact ⟨AlgEquiv.ofAlgHom A B hAB hBA, hA⟩

/-- **The classical limit of a punctured surface is the algebra of curves**, on a surface with a
hyperbolic structure whose reduced links span over `ℤ[v^±]`. -/
theorem exists_algEquiv_curveAlgebra_of_span {Sbar : Type v} [TopologicalSpace Sbar]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    (o : Manifold.Orientation (𝓡 2) Sbar) {U : TopologicalSpace.Opens Sbar} {g n : ℕ}
    (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n)
    {w : ↥(range (Subtype.val : U → Sbar))ᶜ →
      (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))ˣ}
    (hw : ∀ v, (w v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))
      (Span.reducedSet (Subtype.val : U → Sbar) o _ 1 w) = ⊤)
    (u : ↥(range (Subtype.val : U → Sbar))ᶜ → Rˣ) :
    ∃ e : ClassicalLimit o R u ≃ₐ[R] CurveAlgebra o R u,
      ∀ L, e (ClassicalLimit.mk o R u L) = CurveAlgebra.mk o R u L := by
  have hmk : ∀ {L L' : Link (range (Subtype.val : U → Sbar))ᶜ}, LinkClass.mk L = LinkClass.mk L' →
      ClassicalLimit.mk o R u L = ClassicalLimit.mk o R u L' := fun h => by
    rw [ClassicalLimit.mk, h, ClassicalLimit.mk]
  refine exists_algEquiv_curveAlgebra ?_
  rintro L₁ L₂ ⟨L, L', p, q, c, c', a, a', h₁, h₂, h, e, h', e', hc, ha⟩
  rw [hmk h₁, hmk h₂]
  exact mk_eq_of_projection_of_span o hU hn hgn hw hspan u h e h' e' hc ha

end FurtherTheory.RogerYang
