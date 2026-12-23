import Canon.InfinityCat.StronglyInitial
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.MeetFamiliesMonoidal
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.TruthValuesFibration
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal

/-!
# Unit objects of the model symmetric monoidal infinity-categories

A unit object of a symmetric monoidal infinity-category `q : V ⟶ N(Fin_*)` is the target of a
`q`-coCartesian edge over the map from `{*}` to `{*, 1}`.  For the truth values with
disjunction it is the false proposition, an initial object.  For a partial order with finite
meets, taken with the meet as tensor product, it is the greatest element, which is initial only
if the order has one element.  In both cases the unit objects over all pointed finite sets form
the nerve of a fully faithful functor from pointed finite sets; for the meet this functor is a
left fibration, for the disjunction it is not.

## Main results

* `InfinityCat.isCoCartesianFibration_id`: an identity is a coCartesian fibration.
* `InfinityCat.exists_unit_id`: the trivial symmetric monoidal infinity-category has an initial
  unit object.
* `InfinityCat.IsStronglyInitial.nonempty_edge`: a strongly initial vertex has an edge to every
  vertex.
* `InfinityCat.PropFam.exists_unit`, `InfinityCat.PropFam.unitSection`: the truth values.
* `InfinityCat.MeetFam.exists_unit`, `InfinityCat.MeetFam.unitSection`,
  `InfinityCat.MeetFam.not_isStronglyInitial_of_ne_top`: partial orders with finite meets.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The identity of a simplicial set is a coCartesian fibration. -/
theorem isCoCartesianFibration_id (X : SSet.{u}) : IsCoCartesianFibration (𝟙 X) :=
  ⟨inferInstance, fun _ f hf => ⟨f, hf, rfl, isCoCartesianEdge_id f⟩⟩

/-- A strongly initial vertex has an edge to every vertex. -/
theorem IsStronglyInitial.nonempty_edge {X : SSet.{u}} {x : X _⦋0⦌} (hx : IsStronglyInitial x)
    (y : X _⦋0⦌) : Nonempty (Edge x y) := by
  obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one (X := X) x y
  exact (boundary_one_extension_iff σ).1 (hx 0 σ h₀) |>.map fun E =>
    Edge.mk E.edge (E.src_eq.trans h₀) (E.tgt_eq.trans h₁)

/-- The trivial symmetric monoidal infinity-category, the identity of `N(Fin_*)`, has a unit
object that is an initial object of its underlying infinity-category, a point. -/
theorem exists_unit_id :
    ∃ (e : NFin.{u} _⦋1⦌) (x : (underlying (𝟙 NFin.{u}) : SSet.{u}) _⦋0⦌),
      NatTrans.app (𝟙 NFin.{u}) _ e = (NFin.fold 0).edge ∧ IsCoCartesianEdge (𝟙 NFin.{u}) e ∧
        NFin.{u}.δ 0 e = x.1 ∧ IsStronglyInitial x := by
  have hmem : NFin.pt.{u} 1 ∈ (underlying (𝟙 NFin.{u})).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 rfl
  refine ⟨(NFin.fold 0).edge, ⟨NFin.pt 1, hmem⟩, rfl,
    isCoCartesianEdge_id _, (NFin.fold 0).tgt_eq, fun n σ _ => ?_⟩
  exact ⟨const ⟨NFin.pt 1, hmem⟩,
    hom_ext_ofSimplex_vertex (NFin.pt.{u} 1) (∂Δ[n + 1].ι ≫ const ⟨NFin.pt 1, hmem⟩) σ⟩

namespace PropFam

/-- The morphism from the empty family of propositions to the family of the false
proposition, over the map from `{*}` to `{*, 1}`. -/
def unitHom : (PropFam.of.{u} (fun a : Fin 0 => a.elim0)) ⟶
    PropFam.of (push (FinPtd.fold.{u} 0) fun a : Fin 0 => a.elim0) :=
  toPush (FinPtd.fold.{u} 0) _

/-- The truth values with disjunction have a unit object, the false proposition, that is an
initial object of the underlying infinity-category. -/
theorem exists_unit :
    ∃ (e : (nerve PropFam.{u}) _⦋1⦌) (x : (underlying proj.{u} : SSet.{u}) _⦋0⦌),
      proj.{u}.app _ e = (NFin.fold 0).edge ∧ IsCoCartesianEdge proj.{u} e ∧
        (nerve PropFam.{u}).δ 0 e = x.1 ∧ IsStronglyInitial x := by
  have hmem : (nerve PropFam.{u}).δ 0 (ComposableArrows.mk₁ unitHom.{u}) ∈
      (underlying proj.{u}).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)
  refine ⟨ComposableArrows.mk₁ unitHom, ⟨_, hmem⟩, nerveMap_app_mk₁ index unitHom,
    isCoCartesianEdge_toPush _ _, rfl, ?_⟩
  refine (isThin.isStronglyInitial_iff _).2 ?_
  rintro z ⟨a, b, -, -⟩
  exact b.elim0

/-- In the truth values with disjunction, the target of a coCartesian edge `e` over the map
from `{*}` to `{*, 1}`, a unit object, has an edge to every object `v` of the underlying
infinity-category: the false proposition implies every proposition. -/
theorem exists_edge_of_unit (e : (nerve PropFam.{u}) _⦋1⦌)
    (he : proj.{u}.app _ e = (NFin.fold 0).edge) (hco : IsCoCartesianEdge proj.{u} e)
    (v : (underlying proj.{u} : SSet.{u}) _⦋0⦌) :
    ∃ f : (nerve PropFam.{u}) _⦋1⦌, (nerve PropFam.{u}).δ 1 f = (nerve PropFam.{u}).δ 0 e ∧
      (nerve PropFam.{u}).δ 0 f = v.1 := by
  have hsrc : (nerve PropFam.{u}).δ 1 e ∈ (fibre proj.{u} (NFin.pt 0)).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 ((δ_naturality_apply proj.{u} 1 e).trans
      ((congrArg (NFin.{u}.δ 1) he).trans (NFin.fold 0).src_eq))
  obtain ⟨q₀, hq₀⟩ := exists_nerveEquiv_eq_of ⟨_, hsrc⟩
  have htgt := δ_zero_eq_of_isCoCartesianEdge (FinPtd.fold.{u} 0) q₀ e hq₀ he hco
  obtain ⟨r, hr⟩ := exists_nerveEquiv_eq_of v
  let g : (PropFam.of.{u} (push (FinPtd.fold.{u} 0) q₀)) ⟶ PropFam.of r :=
    ⟨some, fun a _ _ ha => by obtain ⟨c, -, -⟩ := ha; exact c.elim0⟩
  refine ⟨ComposableArrows.mk₁ g, ?_, ?_⟩
  · exact nerveEquiv.injective htgt.symm
  · exact nerveEquiv.injective hr.symm

/-- The implication from the false proposition to the true one, a morphism of families of
one proposition over the identity of `{*, 1}`. -/
def falseToTrue : (PropFam.of.{u} fun _ : Fin 1 => False) ⟶ PropFam.of fun _ : Fin 1 => True :=
  ⟨some, fun _ _ _ h => h.elim⟩

/-- The implication from the false proposition to the true one is an edge of the truth values
that is not coCartesian: the projection to `N(Fin_*)` is not a left fibration. -/
theorem not_isCoCartesianEdge_falseToTrue :
    ¬ IsCoCartesianEdge proj.{u} (ComposableArrows.mk₁ falseToTrue.{u}) := fun h => by
  obtain ⟨_, _, ha⟩ := ((isCoCartesianEdge_iff falseToTrue.{u}).1 h 0).1 trivial
  exact ha

/-- The functor from pointed finite sets to the finite families of propositions that sends
`{*, 1, …, m}` to the family of `m` false propositions, the unit objects for the
disjunction. -/
def unitSection : FinPtd.{u} ⥤ PropFam.{u} where
  obj a := PropFam.of fun _ : Fin a.card => False
  map f := ⟨f, fun _ _ _ h => h⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every edge of the nerve of pointed finite sets is coCartesian for the map to the families
of propositions given by the families of false propositions: this map is the nerve of a fully
faithful functor. -/
theorem isCoCartesianEdge_nerveMap_unitSection (e : NFin.{u} _⦋1⦌) :
    IsCoCartesianEdge (nerveMap unitSection.{u}) e := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact (isCoCartesianEdge_nerveMap_mk₁_iff unitSection.{u} f).2 fun z g w hw =>
    ⟨w.1, ⟨Subtype.ext rfl, congrArg Subtype.val hw⟩, fun h hh => (congrArg Subtype.val hh.1 :)⟩

/-- The families of false propositions are carried to each other by coCartesian edges: the
image of every edge of the nerve of pointed finite sets under the map given by the families of
false propositions is coCartesian over `N(Fin_*)`. -/
theorem isCoCartesianEdge_proj_unitSection (e : NFin.{u} _⦋1⦌) :
    IsCoCartesianEdge proj.{u} ((nerveMap unitSection.{u}).app _ e) := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h : (nerveMap unitSection.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ (unitSection.{u}.map f) := nerveMap_app_mk₁ unitSection.{u} f
  exact h ▸ isCoCartesianEdge_of_forall_mem _ fun _ hb => hb.elim

/-- The implication from the false proposition to the true one, an edge out of the image of
`{*, 1}`, is not the image of an edge of the nerve of pointed finite sets under the map given
by the families of false propositions: this map is not a coCartesian fibration. -/
theorem not_exists_nerveMap_unitSection_app_eq :
    ¬ ∃ e : NFin.{u} _⦋1⦌,
      (nerveMap unitSection.{u}).app _ e = ComposableArrows.mk₁ falseToTrue.{u} := by
  rintro ⟨e, he⟩
  obtain ⟨a, b, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h1 : ComposableArrows.mk₁ (unitSection.{u}.map φ) = ComposableArrows.mk₁ falseToTrue :=
    (nerveMap_app_mk₁ unitSection.{u} φ).symm.trans he
  obtain ⟨-, h₂, -⟩ := (mk₁_eq_mk₁_iff _ _).1 h1
  obtain ⟨_, ha⟩ := (congrArg PropFam.any h₂).mpr ⟨0, trivial⟩
  exact ha

end PropFam

namespace MeetFam

variable (L : Type u) [SemilatticeInf L] [OrderTop L]

/-- A partial order with finite meets, taken with the meet as tensor product, has a unit
object: the target of a coCartesian edge over the map from `{*}` to `{*, 1}`. -/
theorem exists_unit :
    ∃ (e : (nerve (MeetFam L)) _⦋1⦌) (x : (underlying (proj L) : SSet.{u}) _⦋0⦌),
      (proj L).app _ e = (NFin.fold 0).edge ∧ IsCoCartesianEdge (proj L) e ∧
        (nerve (MeetFam L)).δ 0 e = x.1 := by
  have hmem : (nerve (MeetFam L)).δ 0 (ComposableArrows.mk₁
      (toPush (L := L) (FinPtd.fold.{u} 0) fun a : Fin 0 => a.elim0)) ∈
      (underlying (proj L)).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)
  exact ⟨ComposableArrows.mk₁ (toPush (FinPtd.fold.{u} 0) fun a : Fin 0 => a.elim0), ⟨_, hmem⟩,
    nerveMap_app_mk₁ (index L) _, isCoCartesianEdge_toPush _ _, rfl⟩

/-- In a partial order `L` with finite meets and an element other than the greatest one, taken
with the meet as tensor product, no unit object is an initial object of the underlying
infinity-category: the unit is the greatest element, which has no map to a smaller one. -/
theorem not_isStronglyInitial_of_ne_top {y : L} (hy : y ≠ ⊤) (e : (nerve (MeetFam L)) _⦋1⦌)
    (x : (underlying (proj L) : SSet.{u}) _⦋0⦌) (he : (proj L).app _ e = (NFin.fold 0).edge)
    (hex : (nerve (MeetFam L)).δ 0 e = x.1) : ¬ IsStronglyInitial x := fun hx => by
  obtain ⟨W, X, ψ, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hp : ComposableArrows.mk₁ ((index L).map ψ) = ComposableArrows.mk₁ (FinPtd.fold.{u} 0) :=
    (nerveMap_app_mk₁ (index L) ψ).symm.trans he
  obtain ⟨h₁, h₂, -⟩ := (mk₁_eq_mk₁_iff _ _).1 hp
  obtain ⟨n₁, w⟩ := W
  obtain ⟨n₂, x'⟩ := X
  obtain rfl : n₁ = 0 := congrArg ULift.down h₁
  obtain rfl : n₂ = 1 := congrArg ULift.down h₂
  have htop : x' 0 = ⊤ := top_le_iff.1 ((le_push ψ.1 w fun a _ => a.elim0).trans (ψ.2 0))
  have hmem : ComposableArrows.mk₀ (⟨1, fun _ => y⟩ : MeetFam L) ∈
      (underlying (proj L)).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)
  obtain ⟨E⟩ := hx.nonempty_edge ⟨_, hmem⟩
  obtain ⟨a, b, φ, hE⟩ := exists_of_mem_fibre_one E.edge.1 E.edge.2
  have hsrc : (nerve (MeetFam L)).δ 1 E.edge.1 = x.1 := congrArg Subtype.val E.src_eq
  have htgt : (nerve (MeetFam L)).δ 0 E.edge.1 = ComposableArrows.mk₀ ⟨1, fun _ => y⟩ :=
    congrArg Subtype.val E.tgt_eq
  rw [hE] at hsrc htgt
  have ha : (fibreIncl 1).obj a = ⟨1, x'⟩ :=
    congrArg (fun s : ComposableArrows (MeetFam L) 0 => s.obj 0) (hsrc.trans hex.symm)
  have hb : (fibreIncl 1).obj b = ⟨1, fun _ => y⟩ :=
    congrArg (fun s : ComposableArrows (MeetFam L) 0 => s.obj 0) htgt
  have ha' : a.mem = x' := eq_of_heq (MeetFam.mk.inj ha).2
  have hb' : b.mem = fun _ => y := eq_of_heq (MeetFam.mk.inj hb).2
  have hle : a.mem 0 ≤ b.mem 0 := φ.down 0
  rw [ha', hb', htop] at hle
  exact hy (top_le_iff.1 hle)

/-- In a partial order `L` with finite meets, taken with the meet as tensor product, an object
of the underlying infinity-category that receives an edge of that infinity-category from a
unit object is the greatest element. -/
theorem δ_zero_eq_of_unit_edge (e f : (nerve (MeetFam L)) _⦋1⦌)
    (he : (proj L).app _ e = (NFin.fold 0).edge) (hf : f ∈ (underlying (proj L)).obj (op ⦋1⦌))
    (hef : (nerve (MeetFam L)).δ 0 e = (nerve (MeetFam L)).δ 1 f) :
    (nerve (MeetFam L)).δ 0 f = ComposableArrows.mk₀ ⟨1, fun _ => ⊤⟩ := by
  obtain ⟨W, X, ψ, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hp : ComposableArrows.mk₁ ((index L).map ψ) = ComposableArrows.mk₁ (FinPtd.fold.{u} 0) :=
    (nerveMap_app_mk₁ (index L) ψ).symm.trans he
  obtain ⟨h₁, h₂, -⟩ := (mk₁_eq_mk₁_iff _ _).1 hp
  obtain ⟨n₁, w⟩ := W
  obtain ⟨n₂, x'⟩ := X
  obtain rfl : n₁ = 0 := congrArg ULift.down h₁
  obtain rfl : n₂ = 1 := congrArg ULift.down h₂
  have htop : x' 0 = ⊤ := top_le_iff.1 ((le_push ψ.1 w fun a _ => a.elim0).trans (ψ.2 0))
  obtain ⟨a, b, φ, rfl⟩ := exists_of_mem_fibre_one f hf
  have ha : (fibreIncl 1).obj a = ⟨1, x'⟩ :=
    (congrArg (fun s : ComposableArrows (MeetFam L) 0 => s.obj 0) hef).symm
  have ha' : a.mem = x' := eq_of_heq (MeetFam.mk.inj ha).2
  have hle : a.mem 0 ≤ b.mem 0 := φ.down 0
  rw [ha', htop] at hle
  have hb : b.mem = fun _ => ⊤ := funext fun c => by
    obtain rfl : c = 0 := Subsingleton.elim _ _
    exact top_le_iff.1 hle
  exact ComposableArrows.ext₀ (congrArg (MeetFam.mk 1) hb)

/-- The functor from pointed finite sets to the finite families of elements of `L` that sends
`{*, 1, …, m}` to the family of `m` greatest elements, the unit objects for the meet. -/
def unitSection : FinPtd.{u} ⥤ MeetFam L where
  obj a := ⟨a.card, fun _ => ⊤⟩
  map f := ⟨f, fun _ => le_top⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every edge of the nerve of pointed finite sets is coCartesian for the map to the finite
families given by the unit objects: this map is the nerve of a fully faithful functor. -/
theorem isCoCartesianEdge_nerveMap_unitSection (e : NFin.{u} _⦋1⦌) :
    IsCoCartesianEdge (nerveMap (unitSection L)) e := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact (isCoCartesianEdge_nerveMap_mk₁_iff (unitSection L) f).2 fun z g w hw =>
    ⟨w.1, ⟨Subtype.ext rfl, congrArg Subtype.val hw⟩, fun h hh => (congrArg Subtype.val hh.1 :)⟩

/-- The families of greatest elements are carried to each other by coCartesian edges: the
image of every edge of the nerve of pointed finite sets under the map given by the unit
objects is coCartesian over `N(Fin_*)`. -/
theorem isCoCartesianEdge_proj_unitSection (e : NFin.{u} _⦋1⦌) :
    IsCoCartesianEdge (proj L) ((nerveMap (unitSection L)).app _ e) := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h : (nerveMap (unitSection L)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ ((unitSection L).map f) := nerveMap_app_mk₁ (unitSection L) f
  exact h ▸ isCoCartesianEdge_of_le_push _ fun b => le_push _ _ fun _ _ => le_rfl

/-- The map from the nerve of pointed finite sets to the finite families of elements of `L`
given by the unit objects is a coCartesian fibration: a morphism out of a family of greatest
elements ends in a family of greatest elements. -/
theorem isCoCartesianFibration_nerveMap_unitSection :
    IsCoCartesianFibration (nerveMap (unitSection L)) := by
  refine ⟨innerFibration_nerveMap _, fun x f hxf => ?_⟩
  obtain ⟨X, Y, φ, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hX : X = (unitSection L).obj a :=
    congrArg (fun s : ComposableArrows (MeetFam L) 0 => s.obj 0) hxf
  subst hX
  obtain ⟨k, y⟩ := Y
  have hy : y = fun _ => ⊤ := funext fun b =>
    top_le_iff.1 ((le_push φ.1 _ fun _ _ => le_rfl).trans (φ.2 b))
  subst hy
  exact ⟨ComposableArrows.mk₁ (φ.1 : a ⟶ FinPtd.of k), ComposableArrows.ext₀ rfl,
    nerveMap_app_mk₁ (unitSection L) _, isCoCartesianEdge_nerveMap_unitSection L _⟩

end MeetFam

end InfinityCat
