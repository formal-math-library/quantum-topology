/-
Commutativity of the classical limit of the skein algebra of arcs and links.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ClassicalMap
import Canon.Lemmas.Skein.RogerYang.Classical.PointValues
import Canon.Lemmas.Skein.RogerYang.ClassicalLimit
import Canon.Lemmas.Skein.RogerYang.Independence.Values
import Canon.Lemmas.Skein.RogerYang.Quantum.Free

/-!
# The classical limit is commutative

On a punctured surface with a hyperbolic structure whose reduced links span the skein module at
`q ^ (1/2) = 1` over `ℤ[v^±]`, the classical limit over that ring embeds into the functions on
decorated Teichmüller space by a ring map with the values of the crossingless links.  The classical
limit over any ring with a unit for each puncture receives the one over `ℤ[v^±]`.  So there
stacking is commutative, and a crossingless link is determined by its projection.  The spanning is
`Skein.RogerYang.Span.span_reduced_of_isPuncturedSurface`, which stands among the proofs.

## Main results

* `FurtherTheory.RogerYang.exists_classicalLimitHom`: change of coefficients.
* `FurtherTheory.RogerYang.exists_classicalLimit_functions`: the embedding into functions.
* `FurtherTheory.RogerYang.classicalLimit_mul_comm_of_span`: commutativity.
* `FurtherTheory.RogerYang.mk_eq_of_cores_eq_of_span`: the projected cores determine the class.
-/

open scoped Manifold ContDiff
open Teichmuller Set Skein.RogerYang

noncomputable section

universe u

namespace FurtherTheory.RogerYang

attribute [local instance] LinkClass.monoid

variable {Sbar : Type u} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (o : Manifold.Orientation (𝓡 2) Sbar)

/-- A change of coefficients that takes the puncture units to the puncture units maps the
classical limit to the classical limit, links to their classes. -/
theorem exists_classicalLimitHom {V : Set Sbar} {R' R : Type*} [CommRing R'] [CommRing R]
    (f : R' →+* R) (u' : V → R'ˣ) (u : V → Rˣ) (hu : ∀ v, f (u' v) = u v) :
    ∃ g : ClassicalLimit o R' u' →+* ClassicalLimit o R u,
      ∀ L, g (ClassicalLimit.mk o R' u' L) = ClassicalLimit.mk o R u L := by
  let m : MonoidAlgebra R' (LinkClass V) →+* MonoidAlgebra R (LinkClass V) :=
    MonoidAlgebra.mapRingHom _ f
  let g₀ : MonoidAlgebra R' (LinkClass V) →+* ClassicalLimit o R u :=
    (RingQuot.mkAlgHom R _).toRingHom.comp m
  have hm : ∀ (q : LinkClass V) (r : R') c,
      f (Finsupp.single q r c) = Finsupp.single q (f r) c := fun q r c =>
    (Finsupp.mapRange_apply (hf := map_zero f)).symm.trans
      (DFunLike.congr_fun Finsupp.mapRange_single c)
  have hrel : ∀ z : LinkClass V →₀ R', z ∈ relators o R' (1 : R'ˣ) u' →
      z.mapRange f (map_zero f) ∈ relators o R (1 : Rˣ) u := by
    rintro z (((⟨Lp, LA, LB, h, rfl⟩ | ⟨v, Lp, Ll, Lr, h, rfl⟩) | ⟨L, L', h, rfl⟩) |
      ⟨v, L, L', h, rfl⟩)
    · exact .inl (.inl (.inl ⟨Lp, LA, LB, h, by ext c; simp [hm]⟩))
    · exact .inl (.inl (.inr ⟨v, Lp, Ll, Lr, h, by ext c; simp [hu, hm]⟩))
    · exact .inl (.inr ⟨L, L', h, by ext c; simp [hm]⟩)
    · exact .inr ⟨v, L, L', h, by ext c; simp [hm]⟩
  have hg : ∀ ⦃x y : MonoidAlgebra R' (LinkClass V)⦄,
      (x - y).coeff ∈ relators o R' (1 : R'ˣ) u' → g₀ x = g₀ y := by
    intro x y h
    refine RingQuot.mkAlgHom_rel R ?_
    show (m x - m y).coeff ∈ _
    rw [← map_sub]
    convert hrel _ h using 1
    ext c
    rw [Finsupp.mapRange_apply]
    exact MonoidAlgebra.coeff_mapRingHom f (x - y) c
  refine ⟨(RingQuot.lift ⟨g₀, hg⟩ : RingQuot _ →+* ClassicalLimit o R u), fun L => ?_⟩
  rw [ClassicalLimit.mk, ClassicalLimit.mk]
  refine (congrArg _ (RingHom.congr_fun (RingQuot.mkAlgHom_coe R' _) _)).trans
    ((RingQuot.lift_mkRingHom_apply g₀ hg _).trans (congrArg (RingQuot.mkAlgHom R _) ?_))
  simp [m, MonoidAlgebra.of_apply]

variable {U : TopologicalSpace.Opens Sbar} {g n : ℕ}

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- The units of the punctures in `ℤ[v^±]`. -/
theorem exists_punctureUnits (V : Set Sbar) :
    ∃ w : V → (AddMonoidAlgebra ℤ (↥V →₀ ℤ))ˣ,
      ∀ v, (w v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1 :=
  ⟨fun v => ⟨AddMonoidAlgebra.single (Finsupp.single v 1) 1,
    AddMonoidAlgebra.single (Finsupp.single v (-1)) 1,
    by simp [AddMonoidAlgebra.one_def], by simp [AddMonoidAlgebra.one_def]⟩, fun _ => rfl⟩

variable {w : ↥(range (Subtype.val : U → Sbar))ᶜ →
    (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))ˣ}
  (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
  (hgn : 2 < 2 * g + n)
  (hw : ∀ v, (w v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1)
  (hspan : Submodule.span (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))
    (Span.reducedSet (Subtype.val : U → Sbar) o _ 1 w) = ⊤)

include hU hn hgn hw hspan in
/-- The classical limit over `ℤ[v^±]` embeds into the functions on decorated Teichmüller space,
with the classical values on the crossingless links. -/
theorem exists_classicalLimit_functions :
    ∃ Ψ : ClassicalLimit o (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)) w →+*
        (DecoratedSpace (Subtype.val : U → Sbar) → ℂ),
      Function.Injective Ψ ∧
      ∀ (L : Link (range (Subtype.val : U → Sbar))ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (d : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c d →
          ∀ x, Ψ (ClassicalLimit.mk o _ w L) x = classicalValue x c d := by
  obtain ⟨Φ, hz, hv, hm, h1, -, hval, -⟩ := exists_classicalMap (o := o) hU (Int.castRingHom ℂ)
    (c₀ := 1) (s := 1) (by simp [AddMonoidAlgebra.one_def]) (by simp) hw
    (fun x => by
      obtain ⟨W, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -⟩ :=
        Skein.RogerYang.Classical.exists_linkValue o hU hn x
      exact ⟨W, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩)
    (Quantum.span_essential_of_span_reduced hspan)
  have hinj := injective_of_span_reduced (Int.castRingHom ℂ) Int.cast_injective hw hspan
    (linearIndependent_values_of_span o hU hn hgn hw
      (fun x => by
        obtain ⟨W, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -⟩ :=
          Skein.RogerYang.Classical.exists_linkValue o hU hn x
        exact ⟨W, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩) hspan)
    Φ hz hv (fun L p q c d h _ => hval L p q c d h)
  obtain ⟨e, he⟩ := ClassicalLimit.exists_linearEquiv_skeinModule o
    (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)) w
  let mul := ((LinearMap.mul (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))
    (ClassicalLimit o _ w)).compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).compr₂ e.toLinearMap
  have hmul := hm mul fun α β => by
    rw [← he, ← he, ← he, ClassicalLimit.mk_stack]
    simp [mul]
  refine ⟨{
    toFun := fun a => Φ (e a)
    map_one' := by rw [← ClassicalLimit.mk_empty o _ w, he, h1]
    map_mul' := fun a b => by rw [← hmul]; simp [mul]
    map_zero' := by simp
    map_add' := fun a b => by simp }, hinj.comp e.injective, fun L p q c d h x => ?_⟩
  show Φ (e _) x = _
  rw [he]
  exact hval L p q c d h x

variable {R : Type*} [CommRing R] (u : ↥(range (Subtype.val : U → Sbar))ᶜ → Rˣ)

include hw in
/-- The classical limit over `ℤ[v^±]` maps to the one over any ring with units for the punctures,
links to their classes. -/
theorem exists_classicalLimitHom_punctures :
    ∃ G : ClassicalLimit o (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)) w →+*
        ClassicalLimit o R u,
      ∀ L, G (ClassicalLimit.mk o _ w L) = ClassicalLimit.mk o R u L := by
  let F : (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ) →+ Additive Rˣ :=
    Finsupp.liftAddHom fun v => zmultiplesHom (Additive Rˣ) (Additive.ofMul (u v))
  let f : AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ) →+* R :=
    (AddMonoidAlgebra.lift ℤ R _
      ((Units.coeHom R).comp (AddMonoidHom.toMultiplicativeLeft F))).toRingHom
  exact exists_classicalLimitHom o f w u fun v => by simp [f, F, hw]

include hU hn hgn hw hspan in
/-- If reduced links span, the classical limit of a punctured surface with a hyperbolic structure
is commutative, over every ring with a unit for each puncture. -/
theorem classicalLimit_mul_comm_of_span (a b : ClassicalLimit o R u) : a * b = b * a := by
  obtain ⟨Ψ, hΨ, -⟩ := exists_classicalLimit_functions o hU hn hgn hw hspan
  obtain ⟨G, hG⟩ := exists_classicalLimitHom_punctures o hw u
  induction a using ClassicalLimit.induction_on with
  | mk α =>
    induction b using ClassicalLimit.induction_on with
    | mk β =>
      rw [← hG, ← hG, ← map_mul, ← map_mul]
      exact congrArg G (hΨ (by rw [map_mul, map_mul, mul_comm]))
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, add_mul, h₁, h₂]
    | smul r y hy => rw [mul_smul_comm, smul_mul_assoc, hy]
  | add x₁ x₂ h₁ h₂ => simp only [mul_add, add_mul, h₁, h₂]
  | smul r x hx => rw [mul_smul_comm, smul_mul_assoc, hx]

include hU hn hgn hw hspan in
/-- If reduced links span, crossingless links with the same projected cores have the same class in
the classical limit, over every ring with a unit for each puncture. -/
theorem mk_eq_of_cores_eq_of_span {L L' : Link (range (Subtype.val : U → Sbar))ᶜ} {p q : ℕ}
    {c c' : Fin p → ℝ × ℝ → Sbar × ℝ} {d d' : Fin q → ℝ × ℝ → Sbar × ℝ}
    (hL : L.IsCrossingless c d) (hL' : L'.IsCrossingless c' d')
    (hc : ∀ i s, (c i (s, 0)).1 = (c' i (s, 0)).1) (hd : ∀ i s, (d i (s, 0)).1 = (d' i (s, 0)).1) :
    ClassicalLimit.mk o R u L = ClassicalLimit.mk o R u L' := by
  obtain ⟨Ψ, hΨ, hval⟩ := exists_classicalLimit_functions o hU hn hgn hw hspan
  obtain ⟨G, hG⟩ := exists_classicalLimitHom_punctures o hw u
  rw [← hG, ← hG]
  refine congrArg G (hΨ (funext fun x => ?_))
  rw [hval L p q c d hL, hval L' p q c' d' hL']
  simp only [classicalValue, hc, hd]

end FurtherTheory.RogerYang
