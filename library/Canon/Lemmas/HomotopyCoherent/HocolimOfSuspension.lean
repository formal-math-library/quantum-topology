/-
The homotopy colimit of a diagram of reduced suspensions.
-/
import Canon.Lemmas.HomotopyCoherent.Hocolim
import Canon.Lemmas.Topology.SuspensionHomotopy

/-!
# The homotopy colimit commutes with the reduced suspension

Let `G` and `G'` be homotopy coherent diagrams of pointed spaces on the same category such that
every space of `G'` is the reduced suspension of the space of `G` at the same object, by
homeomorphisms `h` that keep the base points, and such that every map of `G'` is the suspension
of the map of `G` for the same sequence of morphisms and the same parameters. Then the homotopy
colimit of `G'` is the reduced suspension of the homotopy colimit of `G`: the point
`(fₙ, …, f₁; t₁, …, tₙ; h [a, s])` of the first corresponds to the point
`[(fₙ, …, f₁; t₁, …, tₙ; a), s]` of the second.

## Main definitions

* `HomotopyCoherentDiagram.Hocolim.suspensionHomeomorph G G' h hpt hmap`: the homeomorphism
  from the reduced suspension of the homotopy colimit of `G` to the homotopy colimit of `G'`.
-/

universe v u w

open CategoryTheory unitInterval PointedTopCat

namespace HomotopyCoherentDiagram

namespace Hocolim

variable {C : Type u} [Category.{v} C] {X X' : C → Type w} [∀ c, TopologicalSpace (X c)]
  [∀ c, TopologicalSpace (X' c)] {pt : ∀ c, X c} {pt' : ∀ c, X' c}
  (G : HomotopyCoherentDiagram X pt) (G' : HomotopyCoherentDiagram X' pt')
  (h : ∀ c, (suspension.obj (PointedTopCat.of (X c) (pt c))).right ≃ₜ X' c)

section Cylinder

variable (hpt : ∀ c, h c (suspension.obj (PointedTopCat.of (X c) (pt c))).pt = pt' c)
  (hmap : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → I) (a : X x) (s : I),
    G'.map p (t, h x (Quot.mk _ (a, s))) = h y (Quot.mk _ (G.map p (t, a), s)))

omit [Category.{v} C] in
include hpt in
/-- The homeomorphism of an object sends the points over the base point, and the points at the
heights `0` and `1`, to the base point. -/
theorem suspension_apply_mk_eq_pt (c : C) (q : X c × I) (hq : SuspensionCollapsed (pt c) q) :
    h c (Quot.mk _ q) = pt' c := by
  rw [← hpt c]
  exact congrArg (h c)
    ((suspension_mk_eq_pt_iff (PointedTopCat.of (X c) (pt c)) q).2 hq)

include hpt hmap in
/-- The points of the pieces of the homotopy colimit of `G'` over the points of the suspensions
at a fixed height respect the identifications of the homotopy colimit of `G`. -/
theorem cellsLift_suspension_eq_of_hocolimRel (s : I) (c c' : HocolimCells X)
    (hc : HocolimRel G c c') :
    cellsLift (Hocolim G').pt
        (fun ⦃x _⦄ p t a => mk G' p t (h x (Quot.mk _ (a, s)))) c =
      cellsLift (Hocolim G').pt
        (fun ⦃x _⦄ p t a => mk G' p t (h x (Quot.mk _ (a, s)))) c' :=
  cellsLift_eq_of_hocolimRel G (Hocolim G').pt
    (fun ⦃x _⦄ p t a => mk G' p t (h x (Quot.mk _ (a, s))))
    (fun q t _ => mk_id_first G' q t _)
    (fun p f q t _ => mk_id_later G' p f q t _)
    (fun p f q t a ht => (mk_zero G' p f q t _ ht).trans
      (congrArg (mk G' q fun j => t (p.length + 1 + j)) (hmap (p.cons f) _ a s)))
    (fun p f g q t _ ht => mk_one G' p f g q t _ ht)
    (fun p f t _ ht => mk_one_last G' p f t _ ht)
    (fun {x _} p t => (congrArg (mk G' p t)
      (suspension_apply_mk_eq_pt h hpt x (pt x, s) (Or.inl rfl))).trans (mk_base G' p t))
    c c' hc

/-- The map from the cylinder over the homotopy colimit of `G` to the homotopy colimit of `G'`:
the point `((fₙ, …, f₁; t₁, …, tₙ; a), s)` goes to `(fₙ, …, f₁; t₁, …, tₙ; h [a, s])`. -/
def ofCylinder (z : (Hocolim G).right × I) : (Hocolim G').right :=
  lift G (Hocolim G').pt (fun ⦃x _⦄ p t a => mk G' p t (h x (Quot.mk _ (a, z.2))))
    (cellsLift_suspension_eq_of_hocolimRel G G' h hpt hmap z.2) z.1

/-- The map from the cylinder over the homotopy colimit of `G` to the homotopy colimit of `G'`
is continuous. -/
theorem continuous_ofCylinder : Continuous (ofCylinder G G' h hpt hmap) := by
  refine (isQuotientMap_quot_mk (r := HocolimRel G)).continuous_lift_prod_left ?_
  rw [← (Homeomorph.sumProdDistrib (X := PUnit.{max u v w + 1})
    (Y := Σ s : (Σ (x : C) (y : C), Quiver.Path x y), (Fin s.2.2.length → I) × X s.1)
    (Z := I)).symm.comp_continuous_iff']
  refine continuous_sum_dom.2 ⟨continuous_const, ?_⟩
  rw [← (Homeomorph.sigmaProdDistrib
    (X := fun s : (Σ (x : C) (y : C), Quiver.Path x y) => (Fin s.2.2.length → I) × X s.1)
    (Y := I)).symm.comp_continuous_iff']
  refine continuous_sigma fun s => ?_
  obtain ⟨x, y, p⟩ := s
  exact (continuous_mk G' p).comp ((continuous_fst.comp continuous_fst).prodMk
    ((h x).continuous.comp (continuous_quot_mk.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))

/-- The points of the cylinder that are collapsed in the reduced suspension go to the base
point. -/
theorem ofCylinder_eq_pt (z : (Hocolim G).right × I)
    (hz : SuspensionCollapsed (Hocolim G).pt z) :
    ofCylinder G G' h hpt hmap z = (Hocolim G').pt := by
  obtain ⟨w, s⟩ := z
  induction w using induction_on G with
  | base => rfl
  | mk p t a =>
    rcases hz with hz | hz
    · have hz' : mk G p t a = (Hocolim G).pt := hz
      change ofCylinder G G' h hpt hmap (mk G p t a, s) = _
      rw [hz']
      rfl
    · exact (congrArg (mk G' p t)
        (suspension_apply_mk_eq_pt h hpt _ (a, s) (Or.inr hz))).trans (mk_base G' p t)

/-- The map from the reduced suspension of the homotopy colimit of `G` to the homotopy colimit
of `G'`. -/
def ofSuspension : (suspension.obj (Hocolim G)).right → (Hocolim G').right :=
  Quot.lift (ofCylinder G G' h hpt hmap) fun p q hpq =>
    (ofCylinder_eq_pt G G' h hpt hmap p hpq.1).trans
      (ofCylinder_eq_pt G G' h hpt hmap q hpq.2).symm

/-- The map from the reduced suspension of the homotopy colimit of `G` to the homotopy colimit
of `G'` is continuous. -/
theorem continuous_ofSuspension : Continuous (ofSuspension G G' h hpt hmap) :=
  continuous_quot_lift _ (continuous_ofCylinder G G' h hpt hmap)

end Cylinder

/-- The reduced suspension of the inclusion of a piece of the homotopy colimit of `G`, at fixed
parameters: the point `[a, s]` goes to `[(fₙ, …, f₁; t₁, …, tₙ; a), s]`. -/
def suspensionCell ⦃x y : C⦄ (p : Quiver.Path x y) (t : Fin p.length → I) :
    (suspension.obj (PointedTopCat.of (X x) (pt x))).right →
      (suspension.obj (Hocolim G)).right :=
  Quot.lift
    (fun q : X x × I => (Quot.mk _ (mk G p t q.1, q.2) : (suspension.obj (Hocolim G)).right))
    fun q q' hqq' => by
      have key : ∀ r : X x × I, SuspensionCollapsed (pt x) r →
          SuspensionCollapsed (Hocolim G).pt (mk G p t r.1, r.2) := fun r hr =>
        hr.imp (fun e => (congrArg (mk G p t) e).trans (mk_base G p t)) id
      exact Quot.sound ⟨key q hqq'.1, key q' hqq'.2⟩

/-- The suspensions of the inclusions of a piece are continuous in the parameters and the point
together. -/
theorem continuous_suspensionCell ⦃x y : C⦄ (p : Quiver.Path x y) :
    Continuous fun q : (Fin p.length → I) ×
        (suspension.obj (PointedTopCat.of (X x) (pt x))).right =>
      suspensionCell G p q.1 q.2 := by
  obtain ⟨K, hK⟩ := exists_suspension_map (T := Fin p.length → I)
    (PointedTopCat.of (X x) (pt x)) (Hocolim G)
    ⟨fun q => mk G p q.1 q.2, continuous_mk G p⟩ (fun t => mk_base G p t)
  have hKeq : (fun q : (Fin p.length → I) ×
        (suspension.obj (PointedTopCat.of (X x) (pt x))).right =>
      suspensionCell G p q.1 q.2) = K := by
    funext q
    obtain ⟨t, z⟩ := q
    induction z using Quot.ind with
    | mk r => exact (hK t r.1 r.2).symm
  rw [hKeq]
  exact K.continuous

/-- The suspensions of the inclusions of two pieces that agree as maps to the homotopy colimit
agree. -/
theorem suspensionCell_congr {x y y' : C} {p : Quiver.Path x y} {p' : Quiver.Path x y'}
    {t : Fin p.length → I} {t' : Fin p'.length → I}
    (hpp' : ∀ a, mk G p t a = mk G p' t' a)
    (z : (suspension.obj (PointedTopCat.of (X x) (pt x))).right) :
    suspensionCell G p t z = suspensionCell G p' t' z := by
  induction z using Quot.ind with
  | mk r =>
    exact congrArg (fun b => (Quot.mk _ (b, r.2) : (suspension.obj (Hocolim G)).right))
      (hpp' r.1)

variable (hpt : ∀ c, h c (suspension.obj (PointedTopCat.of (X c) (pt c))).pt = pt' c)
  (hmap : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → I) (a : X x) (s : I),
    G'.map p (t, h x (Quot.mk _ (a, s))) = h y (Quot.mk _ (G.map p (t, a), s)))

include hpt hmap in
/-- The suspensions of the inclusions of the pieces of the homotopy colimit of `G`, seen on the
spaces of `G'`, respect the identifications of the homotopy colimit of `G'`. -/
theorem cellsLift_suspensionCell_eq_of_hocolimRel (c c' : HocolimCells X')
    (hc : HocolimRel G' c c') :
    cellsLift (suspension.obj (Hocolim G)).pt
        (fun ⦃x _⦄ p t a' => suspensionCell G p t ((h x).symm a')) c =
      cellsLift (suspension.obj (Hocolim G)).pt
        (fun ⦃x _⦄ p t a' => suspensionCell G p t ((h x).symm a')) c' := by
  refine cellsLift_eq_of_hocolimRel G' (suspension.obj (Hocolim G)).pt
    (fun ⦃x _⦄ p t a' => suspensionCell G p t ((h x).symm a'))
    (fun q t a' => suspensionCell_congr G (fun a => mk_id_first G q t a) _)
    (fun p f q t a' => suspensionCell_congr G (fun a => mk_id_later G p f q t a) _)
    ?_
    (fun p f g q t a' ht => suspensionCell_congr G (fun a => mk_one G p f g q t a ht) _)
    (fun p f t a' ht => suspensionCell_congr G (fun a => mk_one_last G p f t a ht) _)
    ?_ c c' hc
  · intro w x y z p f q t a' ht
    obtain ⟨⟨a, s⟩, has⟩ := Quot.exists_rep ((h w).symm a')
    have ha' : a' = h w (Quot.mk _ (a, s)) := (h w).symm_apply_eq.1 has.symm
    have hmap' : (h y).symm (G'.map (p.cons f) (fun j => t j, a')) =
        Quot.mk _ (G.map (p.cons f) (fun j => t j, a), s) :=
      (h y).symm_apply_eq.2 (by rw [ha']; exact hmap (p.cons f) _ a s)
    rw [← has, hmap']
    exact congrArg (fun b => (Quot.mk _ (b, s) : (suspension.obj (Hocolim G)).right))
      (mk_zero G p f q t a ht)
  · intro x y p t
    have hx : (h x).symm (pt' x) = (suspension.obj (PointedTopCat.of (X x) (pt x))).pt := by
      rw [← hpt x, Homeomorph.symm_apply_apply]
    rw [hx]
    exact congrArg (fun b => (Quot.mk _ (b, (0 : I)) : (suspension.obj (Hocolim G)).right))
      (mk_base G p t)

/-- The map from the homotopy colimit of `G'` to the reduced suspension of the homotopy colimit
of `G`: the point `(fₙ, …, f₁; t₁, …, tₙ; h [a, s])` goes to
`[(fₙ, …, f₁; t₁, …, tₙ; a), s]`. -/
def toSuspension : (Hocolim G').right → (suspension.obj (Hocolim G)).right :=
  lift G' (suspension.obj (Hocolim G)).pt
    (fun ⦃x _⦄ p t a' => suspensionCell G p t ((h x).symm a'))
    (cellsLift_suspensionCell_eq_of_hocolimRel G G' h hpt hmap)

/-- The map from the homotopy colimit of `G'` to the reduced suspension of the homotopy colimit
of `G` is continuous. -/
theorem continuous_toSuspension : Continuous (toSuspension G G' h hpt hmap) :=
  continuous_lift G' _ _ _ fun ⦃x _⦄ p =>
    (continuous_suspensionCell G p).comp
      (continuous_fst.prodMk ((h x).symm.continuous.comp continuous_snd))

/-- Going from the reduced suspension of the homotopy colimit of `G` to the homotopy colimit of
`G'` and back is the identity. -/
theorem toSuspension_ofSuspension (z : (suspension.obj (Hocolim G)).right) :
    toSuspension G G' h hpt hmap (ofSuspension G G' h hpt hmap z) = z := by
  induction z using Quot.ind with
  | mk q =>
    obtain ⟨w, s⟩ := q
    induction w using induction_on G with
    | base => exact Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩
    | mk p t a =>
      exact congrArg (suspensionCell G p t) ((h _).symm_apply_apply (Quot.mk _ (a, s)))

/-- Going from the homotopy colimit of `G'` to the reduced suspension of the homotopy colimit of
`G` and back is the identity. -/
theorem ofSuspension_toSuspension (z : (Hocolim G').right) :
    ofSuspension G G' h hpt hmap (toSuspension G G' h hpt hmap z) = z := by
  induction z using induction_on G' with
  | base => rfl
  | mk p t a' =>
    obtain ⟨⟨a, s⟩, has⟩ := Quot.exists_rep ((h _).symm a')
    have ha' : h _ (Quot.mk _ (a, s)) = a' := ((h _).symm_apply_eq.1 has.symm).symm
    change ofSuspension G G' h hpt hmap (suspensionCell G p t ((h _).symm a')) = _
    rw [← has]
    exact congrArg (mk G' p t) ha'

/-- **The homotopy colimit of a diagram of reduced suspensions is the reduced suspension of the
homotopy colimit.** Let every space of the diagram `G'` be the reduced suspension of the space
of the diagram `G` at the same object, by homeomorphisms `h` that keep the base points, and let
every map of `G'` be the suspension of the map of `G`. Then the reduced suspension of the
homotopy colimit of `G` is homeomorphic to the homotopy colimit of `G'`. -/
def suspensionHomeomorph : (suspension.obj (Hocolim G)).right ≃ₜ (Hocolim G').right where
  toFun := ofSuspension G G' h hpt hmap
  invFun := toSuspension G G' h hpt hmap
  left_inv := toSuspension_ofSuspension G G' h hpt hmap
  right_inv := ofSuspension_toSuspension G G' h hpt hmap
  continuous_toFun := continuous_ofSuspension G G' h hpt hmap
  continuous_invFun := continuous_toSuspension G G' h hpt hmap

end Hocolim

end HomotopyCoherentDiagram
