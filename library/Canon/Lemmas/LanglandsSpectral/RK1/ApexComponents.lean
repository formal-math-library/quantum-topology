import Canon.Lemmas.DerivedGeometry.Postnikov.SplitComparison
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitCorners
import Canon.Lemmas.HigherCat.ConnectedLegsComponents
import Canon.Lemmas.LanglandsSpectral.LS.SplitTransport

/-!
# Components over the apex of a square along which a left fibration is local

Let a left fibration be local along a cone over a cospan.  Two points over the feet that are
transported to one component over the end come from a point over the apex, and this is unique up
to components where the loops over the end are connected.

## Main results

* `LanglandsSpectral.transports_apex`: existence and uniqueness over the apex.
* `LanglandsSpectral.transports_cone`: the case of a cone of dg algebras.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat MonoidalCategory
open CartesianMonoidalCategory InfinityCat.mapOver HomotopicalAlgebra DerivedGeometry
open SSet (leftFibrations hoObj edgeClass cospanVertex leftLeg rightLeg Subcomplex)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace LanglandsSpectral

section Diagram

variable {B : SSet.{u}} [SSet.Quasicategory B] {W : Over B} {T : SSet.{u}} (d : T ⟶ B)
  (i : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ T) {t : T _⦋0⦌}
  (hW : leftFibrations W.hom)

omit [SSet.Quasicategory B] in
/-- The points over a foot and their values at the end and at the foot. -/
theorem transports_leg {L : (nerve (AsSmall.{u, 0, 0} WalkingCospan)).Subcomplex}
    {P : Set WalkingCospan} (hL : L = objectSubcomplex P)
    {j : WalkingCospan} (e : SSet.Edge.{u} (cospanVertex j) (cospanVertex WalkingCospan.one))
    (v w : (L : SSet.{u}) _⦋0⦌) (hv : v.1 = cospanVertex j)
    (hw : w.1 = cospanVertex WalkingCospan.one)
    (hv' : (L.ι ≫ i ≫ d).app _ v = (i ≫ d).app _ (cospanVertex j))
    (hw' : (L.ι ≫ i ≫ d).app _ w = (i ≫ d).app _ (cospanVertex WalkingCospan.one))
    (z : (mapOver (L.ι ≫ i ≫ d) W.hom) _⦋0⦌) :
    Transports (edgeClass (e.map (i ≫ d))) ((evalTo W.hom hv').app _ z)
      ((evalTo W.hom hw').app _ z) := by
  obtain ⟨a, ha⟩ := exists_edge_objectSubcomplex hL (x := v) (y := w) (e.ofEq hv.symm hw.symm)
  have he : diagramEdge (L.ι ≫ i ≫ d) a hv' hw' = e.map (i ≫ d) :=
    SSet.Edge.ext (congrArg ((i ≫ d).app (op ⦋1⦌)) ha)
  exact he ▸ transports_evalTo (L.ι ≫ i ≫ d) a hv' hw' z

variable (hj : SSet.IsLocalAlong (Over.homMk i : Over.mk (i ≫ d) ⟶ Over.mk d) W)
  (ht : SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u}) ⟶ T))
  (al : SSet.Edge t (i.app _ (cospanVertex WalkingCospan.left)))
  (ar : SSet.Edge t (i.app _ (cospanVertex WalkingCospan.right)))

include hW hj ht in
/-- **The components over the apex and the pairs of components over the feet.** -/
theorem transports_apex :
    (∀ xl xr y, Transports (W := W) (edgeClass (cospanEdgeLeft.map (i ≫ d))) xl y →
        Transports (edgeClass (cospanEdgeRight.map (i ≫ d))) xr y →
        ∃ x, Transports (edgeClass (al.map d)) x xl ∧ Transports (edgeClass (ar.map d)) x xr) ∧
      ((∀ z : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0])
          ((i ≫ d).app _ (cospanVertex WalkingCospan.one))),
          Subsingleton (SSet.π₀ (HigherCat.hoPullback z z))) →
        ∀ x x' xl xr, Transports (W := W) (edgeClass (al.map d)) x xl →
          Transports (edgeClass (ar.map d)) x xr → Transports (edgeClass (al.map d)) x' xl →
          Transports (edgeClass (ar.map d)) x' xr → SSet.π₀.mk x = SSet.π₀.mk x') := by
  let D := i ≫ d
  have := fun {A : SSet.{u}} (g : A ⟶ B) ↦ hW.kanComplex_mapOver g
  have := fun b ↦ InfinityCat.kanComplex_fibre_of_leftFibration hW b
  obtain ⟨⟨vl, hvl, all⟩, ⟨vr, hvr, arr⟩, vo, hvo, ao⟩ := SSet.exists_leg_vertices.{u}
  have hLO : Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _) ≫ leftLeg.ι ≫ D =
      (leftLeg.{u} ⊓ rightLeg).ι ≫ D := by rw [← Category.assoc, Subcomplex.homOfLE_ι]
  have hRO : Subcomplex.homOfLE (inf_le_right : leftLeg.{u} ⊓ rightLeg ≤ _) ≫ rightLeg.ι ≫ D =
      (leftLeg.{u} ⊓ rightLeg).ι ≫ D := by rw [← Category.assoc, Subcomplex.homOfLE_ι]
  let rL := precomp (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _)) hLO W.hom
  let rR := precomp (Subcomplex.homOfLE (inf_le_right : leftLeg.{u} ⊓ rightLeg ≤ _)) hRO W.hom
  let voL := (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _)).app _ vo
  let voR := (Subcomplex.homOfLE (inf_le_right : leftLeg.{u} ⊓ rightLeg ≤ _)).app _ vo
  have hl : (leftLeg.ι ≫ D).app _ vl = D.app _ (cospanVertex WalkingCospan.left) :=
    congrArg (D.app (op ⦋0⦌)) hvl
  have hr : (rightLeg.ι ≫ D).app _ vr = D.app _ (cospanVertex WalkingCospan.right) :=
    congrArg (D.app (op ⦋0⦌)) hvr
  have ho : ((leftLeg.{u} ⊓ rightLeg).ι ≫ D).app _ vo = D.app _ (cospanVertex WalkingCospan.one) :=
    congrArg (D.app (op ⦋0⦌)) hvo
  have hoL : (leftLeg.ι ≫ D).app _ voL = D.app _ (cospanVertex WalkingCospan.one) :=
    congrArg (D.app (op ⦋0⦌)) hvo
  have hoR : (rightLeg.ι ≫ D).app _ voR = D.app _ (cospanVertex WalkingCospan.one) :=
    congrArg (D.app (op ⦋0⦌)) hvo
  let eL := evalTo W.hom hl
  let eR := evalTo W.hom hr
  let eO := evalTo W.hom ho
  have wL := (isWeakEquivalence_evalTo hW hl all).bijective_mapπ₀
  have wR := (isWeakEquivalence_evalTo hW hr arr).bijective_mapπ₀
  have wO := (isWeakEquivalence_evalTo hW ho ao).bijective_mapπ₀
  have eoL : rL ≫ eO = evalTo W.hom hoL := precomp_evalTo W.hom _ hLO (rfl : _ = voL) hoL ho
  have eoR : rR ≫ eO = evalTo W.hom hoR := precomp_evalTo W.hom _ hRO (rfl : _ = voR) hoR ho
  have tL : ∀ a, Transports (edgeClass (cospanEdgeLeft.map D)) (eL.app _ a)
      (eO.app _ (rL.app _ a)) := fun a =>
    (transports_leg d i rfl cospanEdgeLeft vl voL hvl hvo hl hoL a).congr hW rfl
      (congrArg (fun m => SSet.π₀.mk (m.app (op ⦋0⦌) a)) eoL.symm)
  have tR : ∀ a, Transports (edgeClass (cospanEdgeRight.map D)) (eR.app _ a)
      (eO.app _ (rR.app _ a)) := fun a =>
    (transports_leg d i rfl cospanEdgeRight vr voR hvr hvo hr hoR a).congr hW rfl
      (congrArg (fun m => SSet.π₀.mk (m.app (op ⦋0⦌) a)) eoR.symm)
  -- the maps out of the square
  have sq := isPullback_precomp_union W.hom D SSet.leftLeg_sup_rightLeg hLO hRO
  have := hW.fibration_precomp (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _)) hLO
  have hL := HigherCat.isWeakEquivalence_hoPullback_lift_of_fibration_fst sq
  rw [SSet.isLocalAlong_iff_isEquivalence_precomp, SSet.isEquivalence_iff_isWeakEquivalence] at hj
  let P := precomp i (rfl : i ≫ d = D) W.hom ≫ HigherCat.hoPullback.lift sq.w
  have hP : Function.Bijective (SSet.mapπ₀ P) := (hj.comp hL).bijective_mapπ₀
  have hfl : P ≫ HigherCat.hoPullback.fst rL rR ≫ eL =
      evalTo W.hom (rfl : d.app _ (i.app _ (cospanVertex WalkingCospan.left)) = _) := by
    rw [Category.assoc, HigherCat.hoPullback.lift_fst_assoc]
    exact (congrArg (_ ≫ ·) (precomp_evalTo W.hom leftLeg.ι rfl hvl rfl hl)).trans
      (precomp_evalTo W.hom i rfl rfl rfl rfl)
  have hfr : P ≫ HigherCat.hoPullback.snd rL rR ≫ eR =
      evalTo W.hom (rfl : d.app _ (i.app _ (cospanVertex WalkingCospan.right)) = _) := by
    rw [Category.assoc, HigherCat.hoPullback.lift_snd_assoc]
    exact (congrArg (_ ≫ ·) (precomp_evalTo W.hom rightLeg.ι rfl hvr rfl hr)).trans
      (precomp_evalTo W.hom i rfl rfl rfl rfl)
  let star := evalTo W.hom (rfl : d.app _ t = _)
  have hstar := (isWeakEquivalence_evalTo hW (rfl : d.app _ t = _) ht).bijective_mapπ₀
  have tl : ∀ ζ, Transports (edgeClass (al.map d)) (star.app _ ζ)
      (eL.app _ ((P ≫ HigherCat.hoPullback.fst rL rR).app _ ζ)) := fun ζ =>
    (transports_evalTo d al rfl rfl ζ).congr hW rfl
      (congrArg (fun m => SSet.π₀.mk (m.app (op ⦋0⦌) ζ)) hfl.symm)
  have tr : ∀ ζ, Transports (edgeClass (ar.map d)) (star.app _ ζ)
      (eR.app _ ((P ≫ HigherCat.hoPullback.snd rL rR).app _ ζ)) := fun ζ =>
    (transports_evalTo d ar rfl rfl ζ).congr hW rfl
      (congrArg (fun m => SSet.π₀.mk (m.app (op ⦋0⦌) ζ)) hfr.symm)
  refine ⟨fun xl xr y hl' hr' => ?_, fun hloops x x' xl xr h₁ h₂ h₁' h₂' => ?_⟩
  · obtain ⟨a, ha⟩ := wL.2 (SSet.π₀.mk xl)
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b, hb⟩ := wR.2 (SSet.π₀.mk xr)
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    rw [SSet.mapπ₀_mk] at ha hb
    have hab : SSet.π₀.mk (rL.app _ a) = SSet.π₀.mk (rR.app _ b) := wO.1 (by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      exact (((tL a).congr hW ha rfl).π₀_mk_eq hW hl').trans
        (((tR b).congr hW hb rfl).π₀_mk_eq hW hr').symm)
    obtain ⟨m⟩ := π₀_mk_eq_iff_nonempty_hom.1 hab
    obtain ⟨v, hx, hy, -⟩ := HigherCat.exists_pathClass_eq m
    obtain ⟨ζ, hζ⟩ := hP.2 (SSet.π₀.mk v)
    obtain ⟨ζ, rfl⟩ := SSet.π₀.mk_surjective ζ
    rw [SSet.mapπ₀_mk] at hζ
    have e₁ := congrArg (SSet.mapπ₀ (HigherCat.hoPullback.fst rL rR ≫ eL)) hζ
    have e₂ := congrArg (SSet.mapπ₀ (HigherCat.hoPullback.snd rL rR ≫ eR)) hζ
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e₁ e₂
    refine ⟨star.app _ ζ, (tl ζ).congr hW rfl (e₁.trans (Eq.trans ?_ ha)),
      (tr ζ).congr hW rfl (e₂.trans (Eq.trans ?_ hb))⟩
    · exact congrArg (fun z => SSet.π₀.mk (eL.app _ z)) hx
    · exact congrArg (fun z => SSet.π₀.mk (eR.app _ z)) hy
  · obtain ⟨ζ, hζ⟩ := hstar.2 (SSet.π₀.mk x)
    obtain ⟨ζ, rfl⟩ := SSet.π₀.mk_surjective ζ
    obtain ⟨ζ', hζ'⟩ := hstar.2 (SSet.π₀.mk x')
    obtain ⟨ζ', rfl⟩ := SSet.π₀.mk_surjective ζ'
    rw [SSet.mapπ₀_mk] at hζ hζ'
    have hf : SSet.π₀.mk ((HigherCat.hoPullback.fst rL rR).app _ (P.app _ ζ)) =
        SSet.π₀.mk ((HigherCat.hoPullback.fst rL rR).app _ (P.app _ ζ')) := wL.1 (by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      exact (((tl ζ).congr hW hζ rfl).π₀_mk_eq hW h₁).trans
        (((tl ζ').congr hW hζ' rfl).π₀_mk_eq hW h₁').symm)
    have hs : SSet.π₀.mk ((HigherCat.hoPullback.snd rL rR).app _ (P.app _ ζ)) =
        SSet.π₀.mk ((HigherCat.hoPullback.snd rL rR).app _ (P.app _ ζ')) := wR.1 (by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      exact (((tr ζ).congr hW hζ rfl).π₀_mk_eq hW h₂).trans
        (((tr ζ').congr hW hζ' rfl).π₀_mk_eq hW h₂').symm)
    let p := (SSet.const ((HigherCat.hoPullback.fst rL rR).app _ (P.app _ ζ')) : Δ[0] ⟶ _) ≫ rL
    have := HigherCat.kanComplex_stdSimplex_zero.{u}
    have hp : Subsingleton (SSet.π₀ (HigherCat.hoPullback p p)) :=
      have := hloops (p ≫ eO)
      (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
        (HigherCat.isWeakEquivalence_id _) (HigherCat.isWeakEquivalence_id _)
        (isWeakEquivalence_evalTo hW ho ao) (f := p) (g := p) (f' := p ≫ eO) (g' := p ≫ eO)
        (Category.id_comp _).symm (Category.id_comp _).symm).bijective_mapπ₀.1.subsingleton
    have e := HigherCat.π₀_mk_eq_of_legs rL rR hf hs hp
    have e' : SSet.π₀.mk ζ = SSet.π₀.mk ζ' := hP.1 (by rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]; exact e)
    rw [← hζ, ← hζ']
    exact congrArg (SSet.mapπ₀ star) e'

end Diagram

section Cone

variable {k : Type u} [CommRing k] [Algebra ℚ k] {L R O : CommDGAlgCat.{u} k} {f : L ⟶ O}
  {g : R ⟶ O} (c : PullbackCone f g) {W : Over (animatedAlgebras k : SSet.{u + 1})}
  (hW : leftFibrations W.hom) (hloc : SSet.IsLocalAlong (coneInclusion c) W)

include hW hloc in
/-- The two statements for a cone of dg algebras. -/
theorem transports_cone :
    (∀ xl xr y, Transports (W := W) (resolvedClass f) xl y → Transports (resolvedClass g) xr y →
        ∃ x, Transports (resolvedClass c.fst) x xl ∧ Transports (resolvedClass c.snd) x xr) ∧
      ((∀ z : Δ[0] ⟶ algebraFibre W O, Subsingleton (SSet.π₀ (HigherCat.hoPullback z z))) →
        ∀ x x' xl xr, Transports (W := W) (resolvedClass c.fst) x xl →
          Transports (resolvedClass c.snd) x xr → Transports (resolvedClass c.fst) x' xl →
          Transports (resolvedClass c.snd) x' xr → SSet.π₀.mk x = SSet.π₀.mk x') := by
  have := animatedAlgebras.quasicategory k
  let d := resolvedDiagram (coneFunctor c)
  let i := nerveMap (shapeIncl.{u} WalkingCospan)
  have key : ∀ a l r o (_ : d.app _ squareApexVertex = a)
      (_ : d.app _ (i.app _ (cospanVertex WalkingCospan.left)) = l)
      (_ : d.app _ (i.app _ (cospanVertex WalkingCospan.right)) = r)
      (_ : d.app _ (i.app _ (cospanVertex WalkingCospan.one)) = o)
      (cal : hoObj a ⟶ hoObj l) (car : hoObj a ⟶ hoObj r) (cl : hoObj l ⟶ hoObj o)
      (cr : hoObj r ⟶ hoObj o),
      (∃ (p : hoObj (d.app _ squareApexVertex) = hoObj a)
        (q : hoObj l = hoObj (d.app _ (i.app _ (cospanVertex WalkingCospan.left)))),
          edgeClass ((squareApexEdge WalkingCospan.left).map d) = eqToHom p ≫ cal ≫ eqToHom q) →
      (∃ (p : hoObj (d.app _ squareApexVertex) = hoObj a)
        (q : hoObj r = hoObj (d.app _ (i.app _ (cospanVertex WalkingCospan.right)))),
          edgeClass ((squareApexEdge WalkingCospan.right).map d) = eqToHom p ≫ car ≫ eqToHom q) →
      (∃ (p : hoObj (d.app _ (i.app _ (cospanVertex WalkingCospan.left))) = hoObj l)
        (q : hoObj o = hoObj (d.app _ (i.app _ (cospanVertex WalkingCospan.one)))),
          edgeClass (cospanEdgeLeft.map (i ≫ d)) = eqToHom p ≫ cl ≫ eqToHom q) →
      (∃ (p : hoObj (d.app _ (i.app _ (cospanVertex WalkingCospan.right))) = hoObj r)
        (q : hoObj o = hoObj (d.app _ (i.app _ (cospanVertex WalkingCospan.one)))),
          edgeClass (cospanEdgeRight.map (i ≫ d)) = eqToHom p ≫ cr ≫ eqToHom q) →
      (∀ xl xr y, Transports (W := W) cl xl y → Transports cr xr y →
          ∃ x, Transports cal x xl ∧ Transports car x xr) ∧
        ((∀ z : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) o),
            Subsingleton (SSet.π₀ (HigherCat.hoPullback z z))) →
          ∀ x x' xl xr, Transports (W := W) cal x xl → Transports car x xr →
            Transports cal x' xl → Transports car x' xr → SSet.π₀.mk x = SSet.π₀.mk x') := by
    rintro _ _ _ _ rfl rfl rfl rfl cal car cl cr ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ ⟨_, _, h₃⟩ ⟨_, _, h₄⟩
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₁ h₂ h₃ h₄
    subst h₁ h₂ h₃ h₄
    exact transports_apex d i hW hloc (leftAnodyne_const_asSmall WithInitial.starInitial)
      (squareApexEdge WalkingCospan.left) (squareApexEdge WalkingCospan.right)
  have hv : ∀ j : WalkingCospan, d.app _ (i.app _ (cospanVertex j)) =
      resolvedPoint ((cospan f g).obj j) := fun j => by
    change (resolvedDiagram (coneFunctor c)).app _
      ((nerveMap (shapeIncl.{u} WalkingCospan)).app _ _) = _
    rw [nerveMap_app_mk₀]
    erw [resolvedDiagram_app]
    rfl
  obtain ⟨p₁, q₁, h₁⟩ := exists_edgeClass_resolvedDiagram (coneFunctor c)
    (WithInitial.starInitial.to (WithInitial.of WalkingCospan.left))
    (squareApexEdge WalkingCospan.left) rfl
  obtain ⟨p₂, q₂, h₂⟩ := exists_edgeClass_resolvedDiagram (coneFunctor c)
    (WithInitial.starInitial.to (WithInitial.of WalkingCospan.right))
    (squareApexEdge WalkingCospan.right) rfl
  obtain ⟨p₃, q₃, h₃⟩ := exists_edgeClass_resolvedDiagram (coneFunctor c)
    (WithInitial.incl.map WalkingCospan.Hom.inl : WithInitial.of WalkingCospan.left ⟶
      WithInitial.of WalkingCospan.one)
    (cospanEdgeLeft.map i) (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  obtain ⟨p₄, q₄, h₄⟩ := exists_edgeClass_resolvedDiagram (coneFunctor c)
    (WithInitial.incl.map WalkingCospan.Hom.inr : WithInitial.of WalkingCospan.right ⟶
      WithInitial.of WalkingCospan.one)
    (cospanEdgeRight.map i) (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  exact key _ _ _ _ (resolvedDiagram_app _ _) (hv _) (hv _) (hv _)
    (resolvedClass c.fst) (resolvedClass c.snd) (resolvedClass f) (resolvedClass g)
    ⟨p₁, q₁, h₁⟩ ⟨p₂, q₂, h₂⟩ ⟨p₃, q₃, h₃⟩ ⟨p₄, q₄, h₄⟩

end Cone

end LanglandsSpectral

end
