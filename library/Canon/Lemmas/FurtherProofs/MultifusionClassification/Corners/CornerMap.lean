/-
Weak equivalences of linear Gray monoids give weak equivalences of their corners.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.ReflectContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Scalars
import Canon.Lemmas.ShortProofs.HigherFusion.WittInvertible

/-!
# Weak equivalences and corners

Let `Φ` be a weak equivalence of linear Gray monoids that respects endomorphisms `e i` of the
identities of the units.  It is an equivalence on the 1-morphisms of the corners.  If the `e i` of
the target are orthogonal idempotents and every object of the source lies in some corner of each row
then its values generate the corners: 1-morphisms between different corners of one row are killed.

## Main results

* `Framed.isEquivalence_corners_map`: equivalences on 1-morphisms.
* `Framed.isWeakEquivalence_corners_map`: weak equivalences.
* `ShortProofs.HigherFusion.InvertibleContext.isWeakEquivalence`: strict functors to Morita
  contexts.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion LinearTwoCat Limits TensorCat
open ShortProofs.HigherFusion (InvertibleContext)

namespace FurtherProofs.MultifusionClassification

/-- 1-morphisms between objects of different corners in one row are killed. -/
theorem scaled_eq_zero {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k (Fin 1)}
    {e : ι → (𝟙 (D.unit 0) ⟶ 𝟙 (D.unit 0))} {i j l : ι} (he : e i ≫ e i = e i)
    (h : e j ≫ e l = 0) {x y : D.hom 0 0} (hx : (cornerPart D e).obj (i := i) (j := j) x)
    (hy : (cornerPart D e).obj (i := i) (j := l) y) (f : x ⟶ y) : scaled D (e i) f = 0 := by
  have h₁ : scaled D (e i) f = (λ_ f).inv ≫ coscalar D (e j) x ▷ f ≫ (λ_ f).hom := by
    rw [scaled, cornerPart_obj_iff.1 hx]
  have h₂ : scaled D (e i) f = (λ_ f).inv ≫ coscalar D (e l) x ▷ f ≫ (λ_ f).hom := by
    rw [scaled_eq, cornerPart_obj_iff.1 hy, coscalar_whiskerRight]
  have h₃ : coscalar D (e j) x ≫ coscalar D (e l) x = 0 := by
    rw [← coscalar_comp, h]
    simp [coscalar]
  rw [← scaled_comp_self D he]
  conv_lhs => rw [h₁]; rhs; rw [← h₁, h₂]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, h₃,
    zero_whiskerRight, zero_comp, comp_zero]

section

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {X Y : Framed.{w, u} k ι E} (Φ : X ⟶ Y)

namespace Framed

/-- Faithful morphisms reflect the ideals. -/
theorem mem_ideal_of_map {i j : ι} {x y : X.toCentralCat.toGrayCat.hom 0 0}
    [((Φ.1.functor.fn 0 0).map x y).Faithful] {f g : x ⟶ y} {θ θ' : f ⟶ g}
    (h : ((Φ.1.functor.fn 0 0).map x y).map θ - ((Φ.1.functor.fn 0 0).map x y).map θ' ∈
      (Y.part.ideal i j).mem _ _) : θ - θ' ∈ (X.part.ideal i j).mem f g := by
  have := ((Φ.1.functor.fn 0 0).linear x y).1
  refine (mem_killed _ _).2 (((Φ.1.functor.fn 0 0).map x y).map_injective ?_)
  rw [Functor.map_comp, map_scaled, Functor.map_sub, (mem_killed _ _).1 h, Functor.map_zero]

/-- Equivalences on 1-morphisms give equivalences on the 1-morphisms of the corners. -/
theorem isEquivalence_corners_map (i j : ι) (x y : (corners.obj X).toGrayCat.hom i j)
    (h : ((Φ.1.functor.fn 0 0).map x.1 y.1).IsEquivalence) :
    (((corners.map Φ).functor.fn i j).map x y).IsEquivalence where
  faithful := ⟨by
    rintro (f g : x.1 ⟶ y.1) ⟨θ⟩ ⟨θ'⟩ hθ
    exact (Submodule.Quotient.eq _).2 (mem_ideal_of_map Φ ((Submodule.Quotient.eq _).1 hθ))⟩
  full := ⟨by
    rintro f g ⟨θ⟩
    obtain ⟨κ, hκ⟩ := ((Φ.1.functor.fn 0 0).map x.1 y.1).map_surjective θ
    exact ⟨(X.part.ideal i j).cls (x := x) (y := y) κ, congrArg (Y.part.ideal i j).proj hκ⟩⟩
  essSurj := ⟨fun f => ⟨((Φ.1.functor.fn 0 0).map x.1 y.1).objPreimage f,
    ⟨Y.part.clsIso (x := (corners.map Φ).functor.obj i j x)
      (y := (corners.map Φ).functor.obj i j y)
        (((Φ.1.functor.fn 0 0).map x.1 y.1).objObjPreimageIso f)⟩⟩⟩

/-- **Weak equivalences give weak equivalences of corners** if every object of the source lies in
some corner of each row. -/
theorem isWeakEquivalence_corners_map
    (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ.1.functor)
    (h₁ : ∀ i, Y.frame i ≫ Y.frame i = Y.frame i)
    (h₂ : ∀ i j, i ≠ j → Y.frame i ≫ Y.frame j = 0)
    (h : ∀ (x : X.toCentralCat.toGrayCat.hom 0 0) (i : ι), ∃ j, X.part.obj (i := i) (j := j) x) :
    LinearGrayCat.Functor.IsWeakEquivalence (corners.map Φ).functor where
  isEquivalence i j x y := isEquivalence_corners_map Φ i j x y (hΦ.isEquivalence 0 0 _ _)
  generates i j y := by
    obtain ⟨n, a, f, g, s, r, hsum⟩ := hΦ.generates 0 0 y.1
    choose t ht using fun m => h (a m) i
    classical
    let e := (Fintype.equivFin {m // t m = j}).symm
    let x (l) : (corners.obj X).toGrayCat.hom i j :=
      ⟨a (e l), by have := ht (e l); rwa [(e l).2] at this⟩
    refine ⟨_, x, fun l => f (e l), fun l => g (e l),
      fun l => (Y.part.ideal i j).cls (x := y) (y := y) (s (e l)),
      fun l => (Y.part.ideal i j).cls (x := y) (y := y) (r (e l)), ?_⟩
    let q := ((Y.part.ideal i j).mem (𝟙 y.1) (𝟙 y.1)).mkQ
    have hz (m) (hm : t m ≠ j) : q (s m ≫ r m) = 0 := by
      refine (Submodule.Quotient.mk_eq_zero _).2 ((mem_killed _ _).2 ?_)
      rw [← Category.assoc, scaled_comp, scaled_whiskerRight, scaled_eq_zero (h₁ i) (h₂ _ _ hm.symm)
        y.2 (obj_map Φ _ (ht m)), zero_whiskerRight, comp_zero, zero_comp]
    refine (e.sum_comp fun m => q (s m ≫ r m)).trans (Eq.trans ?_ (congrArg q hsum))
    rw [map_sum, ← Fintype.sum_subtype_add_sum_subtype (t · = j),
      Finset.sum_eq_zero fun (m : {m // t m ≠ j}) _ => hz m m.2, add_zero]

end Framed

end

/-- Strict functors to Morita contexts that are equivalences on 1-morphisms are weak equivalences if
no 2-category of morphisms of the source is zero. -/
theorem _root_.ShortProofs.HigherFusion.InvertibleContext.isWeakEquivalence {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {n : ℕ} {X Y : CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1}
    (hY : InvertibleContext k Y) (Φ : X ⟶ Y)
    (h : ∀ i j (x y : X.toGrayCat.hom i j), ((Φ.functor.fn i j).map x y).IsEquivalence)
    (hX : ∀ i j, ∃ x : X.toGrayCat.hom i j, ¬ IsZero (𝟙 x)) :
    LinearGrayCat.Functor.IsWeakEquivalence Φ.functor where
  isEquivalence := h
  generates i j y := by
    obtain ⟨x, hx⟩ := hX i j
    have := h i j x x
    obtain ⟨m, _, f⟩ := ShortProofs.HigherFusion.WittInvertible.generates_single hY
      (Φ.functor.obj i j x) (fun hx' => hx (isZero_of_isZero_map (Φ.functor.fn i j)
        (hx'.of_iso (eqToIso ((Φ.functor.fn i j).map_id x))))) y
    exact ⟨m, fun _ => x, f⟩

end FurtherProofs.MultifusionClassification
