import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilyPrestack
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Action

/-!
# The quotient of a scheme of framed families maps to the families

A point of the quotient by `GL_a` goes to its family and a translation to the map of families
carrying the frame to the changed one; this identifies the quotient with the families that have a
frame.

Original citation: Faltings, Stable G-bundles and projective connections.
See more: Wang, The moduli stack of G-bundles, arXiv:1104.4828, Lemma 4.1.11 (after Faltings,
1993); Gómez, Algebraic stacks, arXiv:math/9911199, Example 2.25.

## Main definitions

* `LanglandsSpectral.FrameScheme.quotientToFamilies`: the functor, `pointFamilies` underneath.

## Main results

* `LanglandsSpectral.FrameScheme.full_pointFamilies`,
  `LanglandsSpectral.FrameScheme.faithful_pointFamilies`: it is fully faithful.
* `LanglandsSpectral.FrameScheme.exists_iso_quotientToFamilies`: its essential image.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open Module.GeneralLinearBasis (CoordRing groupPointsEquiv)

namespace LanglandsSpectral.FrameScheme

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ} (Q : FrameScheme C c m a)

/-- The family of a point of the quotient. -/
abbrev pointFamily (p : ActedFunctor.QuotientPoint Q.action) : ChartFamily H C :=
  ⟨p.base, Q.family p.point⟩

/-- The frame of the family of a point of the quotient. -/
abbrev pointFrame (p : ActedFunctor.QuotientPoint Q.action) :
    Fin a → (Q.pointFamily p).family.P₀.rows c × (Q.pointFamily p).family.P₁.rows c :=
  Q.frame (R := p.base) p.point

variable {Q} {p q : ActedFunctor.QuotientPoint Q.action}

/-- The frame to which the frame of the source goes along a translation. -/
def targetFrame (φ : p ⟶ q) :
    Fin a → (Q.pointFamily q).family.P₀.rows c × (Q.pointFamily q).family.P₁.rows c :=
  (Q.pointFamily q).family.twistFrame c
    (((groupPointsEquiv k a q.base φ.elem)⁻¹ : (Matrix (Fin a) (Fin a) q.base)ˣ) :
      Matrix (Fin a) (Fin a) q.base) (Q.pointFrame q)

/-- Maps of the families of points agree if they do on the base and the frame. -/
theorem hom_ext {f g : Q.pointFamily p ⟶ Q.pointFamily q} (hb : f.base = g.base)
    (hf : ∀ l, f.map.mapPair (Q.pointFrame p l) = g.map.mapPair (Q.pointFrame p l)) : f = g := by
  obtain ⟨fb, fm⟩ := f
  obtain ⟨gb, gm⟩ := g
  subst hb
  exact congrArg (ChartFamily.Map.mk fb)
    (Q.hom_eq (Q.surjective_cech_family _) (Q.isFrame_frame _) fm gm hf)

/-- A translation gives a map of the families. -/
theorem exists_mapPair_eq_targetFrame (φ : p ⟶ q) :
    ∃ h : Hom φ.base.hom (Q.pointFamily p).family (Q.pointFamily q).family,
      ∀ l, h.mapPair (Q.pointFrame p l) = targetFrame φ l := by
  refine Q.exists_hom φ.base.hom (Q.surjective_cech_family _) (Q.isFrame_frame _)
    (Q.isPoint_frame _) (Q.surjective_cech_family _) (isFrame_twistFrame (Q.isFrame_frame _) _) ?_
  have hact : Q.translate (groupPointsEquiv k a q.base φ.elem) (Q.pointMap φ.base p.point) =
      q.point := φ.act_map
  have h := Q.isPoint_translate (groupPointsEquiv k a q.base φ.elem)⁻¹ (R := q.base) q.point
  rwa [show Q.translate (groupPointsEquiv k a q.base φ.elem)⁻¹ q.point =
      Q.pointMap φ.base p.point by
    rw [← hact, ← translate_mul, inv_mul_cancel, translate_one]] at h

variable (Q) in
/-- The map of the families of a translation. -/
def familyMap (φ : p ⟶ q) : Q.pointFamily p ⟶ Q.pointFamily q :=
  ⟨φ.base, (exists_mapPair_eq_targetFrame φ).choose⟩

/-- It carries the frame to the changed frame. -/
theorem familyMap_mapPair (φ : p ⟶ q) (l : Fin a) :
    (Q.familyMap φ).map.mapPair (Q.pointFrame p l) = targetFrame φ l :=
  (exists_mapPair_eq_targetFrame φ).choose_spec l

/-- The inverse matrices of a composite of translations. -/
theorem coe_inv_groupPointsEquiv_mul {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (g : HopfAlgebra.Points k (CoordRing k a) S) (g' : HopfAlgebra.Points k (CoordRing k a) R) :
    (((groupPointsEquiv k a S (g * HopfAlgebra.pointsMap k (CoordRing k a) f.hom g'))⁻¹ :
        (Matrix (Fin a) (Fin a) S)ˣ) : Matrix (Fin a) (Fin a) S) =
      (((groupPointsEquiv k a R g')⁻¹ : (Matrix (Fin a) (Fin a) R)ˣ) :
          Matrix (Fin a) (Fin a) R).map f.hom *
        (((groupPointsEquiv k a S g)⁻¹ : (Matrix (Fin a) (Fin a) S)ˣ) :
          Matrix (Fin a) (Fin a) S) := by
  rw [map_mul, groupPointsEquiv_map, mul_inv_rev, ← map_inv, Units.val_mul]
  rfl

/-- Compositions change the frame successively. -/
theorem mapPair_targetFrame {r : ActedFunctor.QuotientPoint Q.action} (φ : p ⟶ q) (ψ : q ⟶ r)
    (l : Fin a) : (Q.familyMap ψ).map.mapPair (targetFrame φ l) = targetFrame (φ ≫ ψ) l := by
  refine (congrFun ((Q.familyMap ψ).map.mapPair_twistFrame _ (Q.pointFrame q)) l).trans ?_
  rw [show (Q.familyMap ψ).map.mapPair ∘ Q.pointFrame q = targetFrame ψ from
    funext (familyMap_mapPair ψ), targetFrame, twistFrame_twistFrame, targetFrame]
  refine congrArg (fun U ↦ (Q.pointFamily r).family.twistFrame c U (Q.pointFrame r) l) ?_
  exact (coe_inv_groupPointsEquiv_mul ψ.base ψ.elem φ.elem).symm

variable (Q) in
/-- The functor from the points of the quotient to the families, as a plain functor. -/
def pointFamilies : ActedFunctor.QuotientPoint Q.action ⥤ ChartFamily H C where
  obj p := Q.pointFamily p
  map φ := Q.familyMap φ
  map_id p := hom_ext rfl fun l ↦ by
    refine (familyMap_mapPair _ l).trans (Eq.trans ?_
      (congrFun (Hom.mapPair_id (Q.pointFrame p)) l).symm)
    change (Q.pointFamily p).family.twistFrame c
      (((groupPointsEquiv k a p.base 1)⁻¹ : (Matrix (Fin a) (Fin a) p.base)ˣ) :
        Matrix (Fin a) (Fin a) p.base) (Q.pointFrame p) l = _
    rw [map_one, inv_one, Units.val_one, twistFrame_one]
  map_comp {p q r} φ ψ := hom_ext rfl fun l ↦
    (familyMap_mapPair _ l).trans (((congrArg (Q.familyMap ψ).map.mapPair
      (familyMap_mapPair φ l)).trans (mapPair_targetFrame φ ψ l)).symm.trans
        (Hom.mapPair_comp _ _ _).symm)

variable (Q) in
/-- **The functor from the points of the quotient to the families.** -/
def quotientToFamilies :
    (ClassicalPrestack.quotient Q.action).toBasedCategory ⥤ᵇ
      (chartFamilies H C).toBasedCategory where
  toFunctor := Q.pointFamilies
  w := rfl

variable (Q) (hc : FDComod.IsComatrix (k := k) c)

include hc in
/-- **The functor is full.** -/
theorem full_pointFamilies : Q.pointFamilies.Full := by
  refine ⟨fun {p q} (f : Q.pointFamily p ⟶ Q.pointFamily q) ↦ ?_⟩
  have hp := Q.surjective_cech_family (R := p.base) p.point
  have hw := f.map.isFrame hc (surjective_cech_mono hp (by omega))
    (Q.isFrame_frame (R := p.base) p.point)
  obtain ⟨U, hU, -⟩ := (Q.isFrame_frame (R := q.base) q.point).existsUnique_changeFrame hw
  have hU' : (Q.pointFamily q).family.twistFrame c (U : Matrix (Fin a) (Fin a) q.base)
      (Q.pointFrame q) = f.map.mapPair ∘ Q.pointFrame p := funext hU
  have hact : Q.translate U⁻¹ (Q.pointMap f.base p.point) = q.point := by
    refine Q.translate_eq (Q.surjective_cech_family _) hw (Q.map f.map (Q.isPoint_frame _)) U⁻¹ ?_
    rw [← hU', twistFrame_twistFrame, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      twistFrame_one]
    exact Q.isPoint_frame _
  let φ : p ⟶ q :=
    { base := f.base
      elem := (groupPointsEquiv k a q.base).symm U⁻¹
      act_map := (congrArg (Q.translate · _) (MulEquiv.apply_symm_apply _ _)).trans hact }
  refine ⟨φ, hom_ext rfl fun l ↦ (familyMap_mapPair φ l).trans ?_⟩
  change (Q.pointFamily q).family.twistFrame c
    (((groupPointsEquiv k a q.base ((groupPointsEquiv k a q.base).symm U⁻¹))⁻¹ :
      (Matrix (Fin a) (Fin a) q.base)ˣ) : Matrix (Fin a) (Fin a) q.base) (Q.pointFrame q) l = _
  rw [MulEquiv.apply_symm_apply, inv_inv]
  exact hU l

/-- **The functor is faithful.** -/
theorem faithful_pointFamilies : Q.pointFamilies.Faithful := by
  refine ⟨fun {p q} (φ ψ : p ⟶ q) (h : Q.familyMap φ = Q.familyMap ψ) ↦ ?_⟩
  have hb : φ.base = ψ.base := congrArg (fun f ↦ ChartFamily.Map.base f) h
  have ht : targetFrame φ = targetFrame ψ := funext fun l ↦ by
    rw [← familyMap_mapPair, ← familyMap_mapPair, h]
  refine ActedFunctor.QuotientPoint.Hom.ext hb ?_
  have hq := Q.isFrame_frame (R := q.base) q.point
  have hU := (hq.existsUnique_changeFrame (isFrame_twistFrame hq
    (groupPointsEquiv k a q.base ψ.elem)⁻¹)).unique (fun i ↦ congrFun ht i) fun _ ↦ rfl
  exact (groupPointsEquiv k a q.base).injective (inv_injective hU)

/-- **Every family with a frame is isomorphic to the family of a point of the quotient.** -/
theorem exists_iso_quotientToFamilies (b : ChartFamily H C)
    {w : Fin a → b.family.P₀.rows c × b.family.P₁.rows c}
    (hb : Function.Surjective (b.family.cech c (m - 1))) (hw : b.family.IsFrame c m w) :
    ∃ (x : Q.Point b.base) (e : Q.quotientToFamilies.obj
      (⟨b.base, x⟩ : ActedFunctor.QuotientPoint Q.action) ≅ b),
      (chartFamilies H C).p.map e.hom = 𝟙 b.base := by
  obtain ⟨x, hx, -⟩ := Q.existsUnique_point hb hw
  let y : Q.Point b.base := ⟨CommAlgCat.ofHom x, Q.span_eq_top hb hw hx⟩
  obtain ⟨h, -⟩ := Q.exists_hom (AlgHom.id k b.base) (Q.surjective_cech_family y)
    (Q.isFrame_frame y) (Q.isPoint_frame y) hb hw ((AlgHom.id_comp x).symm ▸ hx)
  let f : Q.pointFamily (⟨b.base, y⟩ : ActedFunctor.QuotientPoint Q.action) ⟶ b := ⟨𝟙 _, h⟩
  have hfb : IsIso f.base := inferInstanceAs (IsIso (𝟙 b.base))
  have hf : IsIso f := ChartFamily.isIso_of_isIso_base f
  exact ⟨y, @asIso _ _ _ _ f hf, rfl⟩

end LanglandsSpectral.FrameScheme

end
