import Canon.DerivedGeometry.QuotientPrestack
import Canon.Lemmas.AlgebraicGroup.GeneralLinearHopf
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Vanishing
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.FrameTwist
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Basic

/-!
# The action of invertible matrices on a scheme of framed families

Each point of a scheme of framed families has a chosen framed family; changing its frame by an
invertible matrix gives the translate of the point, so `GL_a` acts on the points.

Original citation: Faltings, Stable G-bundles and projective connections.
See more: Wang, The moduli stack of G-bundles, arXiv:1104.4828, Lemma 4.1.11 (after Faltings,
1993).

## Main definitions

* `LanglandsSpectral.FrameScheme.family`, `LanglandsSpectral.FrameScheme.frame`: the chosen framed
  family of a point.
* `LanglandsSpectral.FrameScheme.action`: the acted functor of points.

## Main results

* `LanglandsSpectral.FrameScheme.translate_eq`: the translate is computed by every framed family.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open Module.GeneralLinearBasis (CoordRing groupPointsEquiv groupPointsEquiv_apply points)

namespace LanglandsSpectral.FrameScheme

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ} (Q : FrameScheme C c m a)

/-- The points of the scheme over an algebra. -/
abbrev Point (R : CommAlgCat.{u} k) : Type u :=
  {x : CommAlgCat.of k Q.A ⟶ R // Ideal.span (Set.range fun i ↦ x.hom (Q.f i)) = ⊤}

variable {R S : CommAlgCat.{u} k}

/-- The family of a point. -/
def family (x : Q.Point R) : TwoChartTorsor H C R :=
  (Q.exists_family x.1.hom x.2).choose

/-- The frame of the family of a point. -/
def frame (x : Q.Point R) : Fin a → (Q.family x).P₀.rows c × (Q.family x).P₁.rows c :=
  (Q.exists_family x.1.hom x.2).choose_spec.choose

/-- The family of a point has no first cohomology one twist below. -/
theorem surjective_cech_family (x : Q.Point R) :
    Function.Surjective ((Q.family x).cech c (m - 1)) :=
  (Q.exists_family x.1.hom x.2).choose_spec.choose_spec.1

/-- The frame of a point is a frame. -/
theorem isFrame_frame (x : Q.Point R) : (Q.family x).IsFrame c m (Q.frame x) :=
  (Q.exists_family x.1.hom x.2).choose_spec.choose_spec.2.1

/-- A point is the point of its family. -/
theorem isPoint_frame (x : Q.Point R) : Q.IsPoint x.1.hom (Q.family x) (Q.frame x) :=
  (Q.exists_family x.1.hom x.2).choose_spec.choose_spec.2.2

/-- A change of algebra carries points to points. -/
def pointMap (f : R ⟶ S) (x : Q.Point R) : Q.Point S :=
  ⟨x.1 ≫ f, by
    have h := congrArg (Ideal.map f.hom) x.2
    rw [Ideal.map_top, Ideal.map_span, ← Set.range_comp] at h
    exact h⟩

/-- The frames of a family twisted by an invertible matrix are frames. -/
theorem isFrame_twistFrame {S : Type u} [CommRing S] [Algebra k S] {T : TwoChartTorsor H C S}
    {w : Fin a → T.P₀.rows c × T.P₁.rows c} (hw : T.IsFrame c m w)
    (U : (Matrix (Fin a) (Fin a) S)ˣ) :
    T.IsFrame c m (T.twistFrame c (U : Matrix (Fin a) (Fin a) S) w) :=
  hw.changeFrame U

/-- The translate of a point: the point of its family with the changed frame. -/
def translate (U : (Matrix (Fin a) (Fin a) R)ˣ) (x : Q.Point R) : Q.Point R :=
  ⟨CommAlgCat.ofHom (Q.existsUnique_point (Q.surjective_cech_family x)
      (isFrame_twistFrame (Q.isFrame_frame x) U)).choose,
    Q.span_eq_top (Q.surjective_cech_family x) (isFrame_twistFrame (Q.isFrame_frame x) U)
      (Q.existsUnique_point (Q.surjective_cech_family x)
        (isFrame_twistFrame (Q.isFrame_frame x) U)).choose_spec.1⟩

/-- The translate is the point of the changed frame. -/
theorem isPoint_translate (U : (Matrix (Fin a) (Fin a) R)ˣ) (x : Q.Point R) :
    Q.IsPoint (Q.translate U x).1.hom (Q.family x)
      ((Q.family x).twistFrame c (U : Matrix (Fin a) (Fin a) R) (Q.frame x)) :=
  (Q.existsUnique_point (Q.surjective_cech_family x)
    (isFrame_twistFrame (Q.isFrame_frame x) U)).choose_spec.1

/-- **The translate is computed by every framed family of the point.** -/
theorem translate_eq {x y : Q.Point R} {T : TwoChartTorsor H C R}
    {w : Fin a → T.P₀.rows c × T.P₁.rows c} (hT : Function.Surjective (T.cech c (m - 1)))
    (hw : T.IsFrame c m w) (hx : Q.IsPoint x.1.hom T w) (U : (Matrix (Fin a) (Fin a) R)ˣ)
    (hy : Q.IsPoint y.1.hom T (T.twistFrame c (U : Matrix (Fin a) (Fin a) R) w)) :
    Q.translate U x = y := by
  obtain ⟨h, hh⟩ := Q.exists_hom (AlgHom.id k R) (Q.surjective_cech_family x) (Q.isFrame_frame x)
    (Q.isPoint_frame x) hT hw ((AlgHom.id_comp x.1.hom).symm ▸ hx)
  have h₁ := Q.map h (Q.isPoint_translate U x)
  rw [h.mapPair_twistFrame, show h.mapPair ∘ Q.frame x = w from funext hh,
    show (U : Matrix (Fin a) (Fin a) R).map (AlgHom.id k R) = U from Matrix.map_id _,
    AlgHom.id_comp] at h₁
  exact Subtype.ext (CommAlgCat.hom_ext
    ((Q.existsUnique_point hT (isFrame_twistFrame hw U)).unique h₁ hy))

/-- Translation by the identity. -/
theorem translate_one (x : Q.Point R) : Q.translate 1 x = x :=
  Q.translate_eq (Q.surjective_cech_family x) (Q.isFrame_frame x) (Q.isPoint_frame x) 1
    (by rw [Units.val_one, twistFrame_one]; exact Q.isPoint_frame x)

/-- Translations compose. -/
theorem translate_mul (U V : (Matrix (Fin a) (Fin a) R)ˣ) (x : Q.Point R) :
    Q.translate (U * V) x = Q.translate U (Q.translate V x) :=
  (Q.translate_eq (Q.surjective_cech_family x) (isFrame_twistFrame (Q.isFrame_frame x) V)
    (Q.isPoint_translate V x) U
    (by rw [twistFrame_twistFrame, ← Units.val_mul]; exact Q.isPoint_translate (U * V) x)).symm

/-- The pushed forward point of a translate is the point of the pushed forward frame. -/
theorem isPoint_pointMap_translate (f : R ⟶ S) (U : (Matrix (Fin a) (Fin a) R)ˣ)
    (x : Q.Point R) :
    Q.IsPoint (f.hom.comp (Q.translate U x).1.hom) (Q.family (Q.pointMap f x))
      ((Q.family (Q.pointMap f x)).twistFrame c ((U : Matrix (Fin a) (Fin a) R).map f.hom)
        (Q.frame (Q.pointMap f x))) := by
  obtain ⟨h, hh⟩ := Q.exists_hom f.hom (Q.surjective_cech_family x) (Q.isFrame_frame x)
    (Q.isPoint_frame x) (Q.surjective_cech_family (Q.pointMap f x))
    (Q.isFrame_frame (Q.pointMap f x)) (Q.isPoint_frame (Q.pointMap f x))
  have h₁ := Q.map h (Q.isPoint_translate U x)
  rwa [h.mapPair_twistFrame, show h.mapPair ∘ Q.frame x = Q.frame (Q.pointMap f x) from funext hh]
    at h₁

/-- Translation commutes with change of algebra. -/
theorem pointMap_translate (f : R ⟶ S) (U : (Matrix (Fin a) (Fin a) R)ˣ) (x : Q.Point R) :
    Q.pointMap f (Q.translate U x) =
      Q.translate (Units.map f.hom.toRingHom.mapMatrix.toMonoidHom U) (Q.pointMap f x) := by
  generalize hV : Units.map f.hom.toRingHom.mapMatrix.toMonoidHom U = V
  have hV' : (U : Matrix (Fin a) (Fin a) R).map f.hom = (V : Matrix (Fin a) (Fin a) S) :=
    congrArg Units.val hV
  refine (Q.translate_eq (Q.surjective_cech_family _) (Q.isFrame_frame _) (Q.isPoint_frame _)
    V ?_).symm
  rw [← hV']
  exact Q.isPoint_pointMap_translate f U x

/-- The matrices of the points of `GL_a` are natural. -/
theorem groupPointsEquiv_map (f : R ⟶ S) (g : HopfAlgebra.Points k (CoordRing k a) R) :
    groupPointsEquiv k a S (HopfAlgebra.pointsMap k (CoordRing k a) f.hom g) =
      Units.map f.hom.toRingHom.mapMatrix.toMonoidHom (groupPointsEquiv k a R g) :=
  Units.ext <| Matrix.ext fun i j ↦ by
    rw [groupPointsEquiv_apply, Units.coe_map, groupPointsEquiv_apply]
    rfl

/-- **The points with the action of `GL_a`.** -/
def action : ActedFunctor (affineGroupFunctor k (CoordRing k a)) where
  space :=
    { obj := fun R ↦ Q.Point R
      map := fun f ↦ TypeCat.ofHom (Q.pointMap f)
      map_id := fun R ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (Category.comp_id x.1)
      map_comp := fun f g ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (Category.assoc x.1 f g).symm }
  act R :=
    { toFun := fun g x ↦ Q.translate (groupPointsEquiv k a R g) x
      map_one' := funext fun x ↦
        (congrArg (Q.translate · x) (map_one (groupPointsEquiv k a R))).trans (Q.translate_one x)
      map_mul' := fun g g' ↦ funext fun x ↦
        (congrArg (Q.translate · x) (map_mul (groupPointsEquiv k a R) g g')).trans
          (Q.translate_mul _ _ x) }
  natural {R S} f g x := by
    change Q.pointMap f (Q.translate (groupPointsEquiv k a R g) x) =
      Q.translate (groupPointsEquiv k a S
        (HopfAlgebra.pointsMap k (CoordRing k a) f.hom g)) (Q.pointMap f x)
    exact (Q.pointMap_translate f _ x).trans
      (congrArg (Q.translate · _) (groupPointsEquiv_map f g).symm)

end LanglandsSpectral.FrameScheme

end
