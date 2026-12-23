import Canon.InfinityCat.TensorColimits
import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.JoinFamiliesColimit
import Canon.Lemmas.InfinityCat.MeetFamiliesMonoidal
import Canon.Lemmas.InfinityCat.TensorColimitsComm
import Mathlib.Order.Filter.Cofinite

/-!
# Colimits and the tensor product of finite families in a meet-semilattice

The underlying ∞-category of `MeetFam.proj L`, the fibre over `⟨1⟩`, is the nerve of the
partial order `L`.  So when `L` is a complete lattice it has the colimits of every shape, the
least upper bounds.  The meet with a fixed element `v` of `L` is a tensor product in one
variable, and it preserves the colimit of an increasing sequence only if the meet of `v` with
the least upper bound of the sequence is the least upper bound of the meets.  This fails for
the filters on the natural numbers: the principal filters of the initial segments increase to
the filter of all sets containing every natural number, while the meet of each of them with
the filter of cofinite sets is the least filter.  So the symmetric monoidal ∞-category of
filters with the meet as tensor product has all colimits and is not compatible with the
colimits of the shape of the nerve of the natural numbers.

## Main definitions and results

* `InfinityCat.JoinFam.fibreOneIso`: the nerve of the category of one-member families of
  elements of a preorder is the nerve of the preorder.
* `InfinityCat.MeetFam.underlyingIso`: the underlying ∞-category of `MeetFam.proj L` is the
  nerve of `L`; `InfinityCat.MeetFam.hasColimitsOfShape_underlying`: it has all colimits when
  `L` is a complete lattice.
* `InfinityCat.MeetFam.tensorMap v`, `InfinityCat.MeetFam.isTensorFunctor_tensorMap`: the meet
  with `v` is a tensor product in one variable.
* `InfinityCat.MeetFam.not_isCompatibleWithColimitsOfShape_nerve_nat`: no compatibility with
  the colimits of increasing sequences when some meet does not commute with the least upper
  bound of an increasing sequence;
  `InfinityCat.MeetFam.not_isCompatibleWithColimitsOfShape_nerve_nat_filter`: the case of the
  filters on the natural numbers.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace JoinFam

variable {L : Type w} [Preorder L]

/-- The map given by an assignment of elements of `L` to the vertices sends a vertex to the
one-member family of the element assigned to it. -/
theorem nerveEquiv_liftNerve_app {X : SSet.{w}} (φ : X _⦋0⦌ → L)
    (hφ : ∀ e : X _⦋1⦌, φ (X.δ 1 e) ≤ φ (X.δ 0 e)) (v : X _⦋0⦌) :
    nerveEquiv ((liftNerve φ hφ).app _ v) = ⟨fun _ => φ v⟩ := by
  refine Fibre.ext (funext fun _ => ?_)
  change φ (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v) = φ v
  rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The category of one-member families of elements of a preorder has at most one morphism
between two objects. -/
instance isThin_fibre (n : ℕ) : Quiver.IsThin (Fibre L n) :=
  fun _ _ => inferInstance

/-- Along an edge of the nerve of the category of one-member families, the member of the
source is at most the member of the target. -/
theorem mem_zero_mono (e : (nerve (Fibre L 1)) _⦋1⦌) :
    (nerveEquiv ((nerve (Fibre L 1)).δ 1 e)).mem 0 ≤
      (nerveEquiv ((nerve (Fibre L 1)).δ 0 e)).mem 0 :=
  (e.map (homOfLE (Fin.zero_le 1))).down 0

/-- The map from the nerve of the category of one-member families of elements of a preorder
`L` to the nerve of `L` that takes the member of a family. -/
def fibreOneHom : nerve (Fibre L 1) ⟶ nerve L :=
  nerveHomMk (fun c => (nerveEquiv c).mem 0) mem_zero_mono

/-- The map from the nerve of a preorder `L` to the nerve of the category of one-member
families of elements of `L` that takes an element to the family with this one member. -/
def fibreOneInv : nerve L ⟶ nerve (Fibre L 1) :=
  liftNerve (fun c : (nerve L) _⦋0⦌ => nerveEquiv c)
    (fun e => leOfHom (e.map (homOfLE (Fin.zero_le 1))))

/-- On vertices, the map to the nerve of `L` takes the member of a one-member family. -/
theorem fibreOneHom_app (k : (nerve (Fibre L 1)) _⦋0⦌) :
    (fibreOneHom (L := L)).app (op ⦋0⦌) k = nerveEquiv.symm ((nerveEquiv k).mem 0) :=
  nerveHomMk_app_zero _ _ k

/-- On vertices, the map from the nerve of `L` takes an element to the family with this one
member. -/
theorem nerveEquiv_fibreOneInv_app (k : (nerve L) _⦋0⦌) :
    nerveEquiv ((fibreOneInv (L := L)).app (op ⦋0⦌) k) = ⟨fun _ => nerveEquiv k⟩ :=
  nerveEquiv_liftNerve_app _ _ k

/-- The nerve of the category of one-member families of elements of a preorder `L` is the
nerve of `L`: a chain of one-member families is the chain of their members. -/
def fibreOneIso : nerve (Fibre L 1) ≅ nerve L where
  hom := fibreOneHom
  inv := fibreOneInv
  hom_inv_id := by
    refine nerve_hom_ext_of_isThin fun k => nerveEquiv.injective ?_
    change nerveEquiv (fibreOneInv.app (op ⦋0⦌) (fibreOneHom.app (op ⦋0⦌) k)) = nerveEquiv k
    rw [nerveEquiv_fibreOneInv_app, fibreOneHom_app, Equiv.apply_symm_apply]
    refine Fibre.ext (funext fun a => ?_)
    obtain rfl : a = 0 := Subsingleton.elim _ _
    rfl
  inv_hom_id := by
    refine nerve_hom_ext fun k => ?_
    change fibreOneHom.app (op ⦋0⦌) (fibreOneInv.app (op ⦋0⦌) k) = k
    rw [fibreOneHom_app, nerveEquiv_fibreOneInv_app]
    exact nerveEquiv.symm_apply_apply k

/-- The vertex of the nerve of `L` that corresponds to a one-member family is its member. -/
theorem fibreOneIso_hom_app (x : Fibre L 1) :
    (fibreOneIso (L := L)).hom.app (op ⦋0⦌) (nerveEquiv.symm x) = nerveEquiv.symm (x.mem 0) :=
  (fibreOneHom_app (nerveEquiv.symm x)).trans
    (congrArg (fun y : Fibre L 1 => nerveEquiv.symm (y.mem 0)) (nerveEquiv.apply_symm_apply x))

end JoinFam

namespace MeetFam

section SemilatticeInf

variable {L : Type w} [SemilatticeInf L] [OrderTop L]

/-- The underlying ∞-category of the finite families of elements of `L` with the meet as
tensor product is the nerve of `L`. -/
noncomputable def underlyingIso : (underlying (proj L) : SSet.{w}) ≅ nerve L :=
  (fibreIso 1).symm ≪≫ JoinFam.fibreOneIso

/-- The vertex of the underlying ∞-category that carries the element `v` of `L`. -/
noncomputable def vertex (v : L) : (underlying (proj L) : SSet.{w}) _⦋0⦌ :=
  (fibreIso 1).hom.app _ (nerveEquiv.symm ⟨fun _ => v⟩)

/-- The functor from one-member families to two-member families that adds the element `v` as
second member. -/
def pairFunctor (v : L) : JoinFam.Fibre L 1 ⥤ JoinFam.Fibre L 2 where
  obj x := ⟨![x.mem 0, v]⟩
  map f := ⟨fun a => by
    fin_cases a
    · exact f.down 0
    · exact le_rfl⟩

/-- The pushforward of a family of two elements along the map sending both indices to the one
index is the meet of its two members. -/
theorem push_fold_two (x y : L) (b : Fin 1) : push (FinPtd.fold.{w} 2) ![x, y] b = x ⊓ y := by
  obtain rfl : b = 0 := Subsingleton.elim _ _
  refine le_antisymm (le_inf (push_le _ _ (a := 0) rfl) (push_le _ _ (a := 1) rfl))
    (le_push _ _ fun a _ => ?_)
  fin_cases a
  · exact inf_le_left
  · exact inf_le_right

/-- The meet with the element `v` of `L`, as a map from the underlying ∞-category of the
finite families of elements of `L` to itself: a family with one member `x` is sent to the
pushforward, along the map sending both indices to the one index, of the family `(x, v)`. -/
noncomputable def tensorMap (v : L) :
    (underlying (proj L) : SSet.{w}) ⟶ underlying (proj L) :=
  (fibreIso 1).inv ≫ nerveMap (pairFunctor v ⋙ pushFunctor (FinPtd.fold.{w} 2)) ≫
    (fibreIso 1).hom

omit [OrderTop L] in
/-- The meet with `v` is an increasing map from `L` to itself. -/
theorem monotone_inf_right (v : L) : Monotone fun x : L => x ⊓ v :=
  fun _ _ h => inf_le_inf_right v h

/-- Under the identification of the underlying ∞-category with the nerve of `L`, the map
`tensorMap v` is the nerve of the increasing map `x ↦ x ⊓ v`. -/
theorem tensorMap_eq (v : L) :
    tensorMap v = underlyingIso.hom ≫ nerveMap (monotone_inf_right v).functor ≫
      underlyingIso.inv := by
  have key : nerveMap (pairFunctor v ⋙ pushFunctor (FinPtd.fold.{w} 2)) ≫
      JoinFam.fibreOneIso.hom =
      JoinFam.fibreOneIso.hom ≫ nerveMap (monotone_inf_right v).functor := by
    refine nerve_hom_ext fun k => ?_
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective k
    have h1 : (nerveMap (pairFunctor v ⋙ pushFunctor (FinPtd.fold.{w} 2))).app (op ⦋0⦌)
        (nerveEquiv.symm x) =
        nerveEquiv.symm (⟨push (FinPtd.fold.{w} 2) ![x.mem 0, v]⟩ : JoinFam.Fibre L 1) :=
      nerveMap_app_mk₀ _ x
    have h2 : (nerveMap (monotone_inf_right v).functor).app (op ⦋0⦌)
        (nerveEquiv.symm (x.mem 0)) = nerveEquiv.symm (x.mem 0 ⊓ v) :=
      nerveMap_app_mk₀ (monotone_inf_right v).functor (x.mem 0)
    change JoinFam.fibreOneIso.hom.app (op ⦋0⦌) ((nerveMap _).app (op ⦋0⦌) _) =
      (nerveMap _).app (op ⦋0⦌) (JoinFam.fibreOneIso.hom.app (op ⦋0⦌) _)
    rw [h1, JoinFam.fibreOneIso_hom_app, JoinFam.fibreOneIso_hom_app, h2]
    exact congrArg nerveEquiv.symm (push_fold_two _ _ 0)
  have key' : nerveMap (pairFunctor v ⋙ pushFunctor (FinPtd.fold.{w} 2)) =
      JoinFam.fibreOneIso.hom ≫ nerveMap (monotone_inf_right v).functor ≫
        JoinFam.fibreOneIso.inv := by
    rw [← Category.assoc, ← key, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp [tensorMap, underlyingIso, key']

/-- The meet with `v` is a tensor product of two variables in the first variable, the second
one being fixed at `v`. -/
theorem isTensorFunctor_tensorMap (v : L) :
    IsCompatibleWithColimitsOfShape.IsTensorFunctor (proj L) (NFin.rho 2) (NFin.fold 2) 0
      (fun _ => vertex v) (tensorMap v) := by
  let Λ : (underlying (proj L) : SSet.{w}) ⟶ fibre (proj L) (NFin.pt 2) :=
    (fibreIso 1).inv ≫ nerveMap (pairFunctor v) ≫ (fibreIso 2).hom
  have key : ∀ α : FinPtd.of.{w} 2 ⟶ FinPtd.of 1, Λ ≫ pushMap α =
      (fibreIso 1).inv ≫ nerveMap (pairFunctor v ⋙ pushFunctor α) ≫ (fibreIso 1).hom := by
    intro α
    rw [nerveMap_comp']
    simp [Λ, pushMap]
  have h0 : pairFunctor v ⋙ pushFunctor (FinPtd.rho.{w} 2 0) = 𝟭 (JoinFam.Fibre L 1) := by
    refine CategoryTheory.Functor.ext (fun x => JoinFam.Fibre.ext (funext fun b => ?_))
      (fun _ _ _ => Subsingleton.elim _ _)
    obtain rfl : b = 0 := Subsingleton.elim _ _
    exact push_rho 0 _ 0
  have h1 : pairFunctor v ⋙ pushFunctor (FinPtd.rho.{w} 2 1) =
      (Functor.const (JoinFam.Fibre L 1)).obj ⟨fun _ => v⟩ := by
    refine CategoryTheory.Functor.ext (fun x => JoinFam.Fibre.ext (funext fun b => ?_))
      (fun _ _ _ => Subsingleton.elim _ _)
    exact push_rho 1 _ b
  refine ⟨fun j => pushMap (FinPtd.rho.{w} 2 j), pushMap (FinPtd.fold.{w} 2), Λ,
    fun j => isAssociatedFunctor_pushMap _, isAssociatedFunctor_pushMap _, (key _).symm, ?_,
    fun j => ?_⟩
  · have h : Λ ≫ pushMap (FinPtd.rho.{w} 2 0) = 𝟙 _ := by
      rw [key, h0]
      have h2 : nerveMap (𝟭 (JoinFam.Fibre L 1)) = 𝟙 (nerve (JoinFam.Fibre L 1)) := rfl
      rw [h2, Category.id_comp, Iso.inv_hom_id]
    rw [h]
    exact areNaturallyEquivalent_refl _
  · obtain ⟨j, hj⟩ := j
    obtain rfl : j = 1 := by
      fin_cases j
      · exact absurd rfl hj
      · rfl
    have h : Λ ≫ pushMap (FinPtd.rho.{w} 2 1) = const (vertex v) := by
      rw [key, h1, nerveMap_const]
      exact (congrArg ((fibreIso 1).inv ≫ ·) (const_comp _ _)).trans (comp_const _ _)
    rw [h]
    exact areNaturallyEquivalent_refl _

end SemilatticeInf

section CompleteLattice

variable {L : Type w} [CompleteLattice L]

/-- When `L` is a complete lattice, the underlying ∞-category of the finite families of
elements of `L` with the meet as tensor product has the colimits of every shape: the colimit
of a diagram is the least upper bound of the elements carried by its vertices. -/
theorem hasColimitsOfShape_underlying (K : SSet.{w}) :
    HasColimitsOfShape K (underlying (proj L) : SSet.{w}) :=
  HasColimitsOfShape.of_iso underlyingIso.symm ((hasColimitsOfShape_nerve_iff K).2 fun p =>
    ⟨⨆ k : K _⦋0⦌, nerveEquiv (p.app _ k), isLUB_iSup⟩)

/-- If the meet with `v` does not commute with the least upper bound of an increasing sequence
`s` of elements of a complete lattice `L`, the map `tensorMap v` does not preserve the
colimits of the shape of the nerve of the natural numbers. -/
theorem not_preservesColimitsOfShape_tensorMap {v : L} {s : ℕ → L} (hs : Monotone s)
    (h : (⨆ n, s n) ⊓ v ≠ ⨆ n, s n ⊓ v) :
    ¬ PreservesColimitsOfShape (nerve (ULift.{w} ℕ)) (tensorMap v) := by
  intro hp
  have h1 : PreservesColimitsOfShape (nerve (ULift.{w} ℕ))
      (nerveMap (monotone_inf_right v).functor) := by
    have h2 := hp.iso_comp_iso (underlyingIso (L := L)).symm underlyingIso
    rw [tensorMap_eq] at h2
    simpa using h2
  have hmono : Monotone fun n : ULift.{w} ℕ => s n.down := fun a b hab => hs hab
  have hrange : Set.range (fun k : (nerve (ULift.{w} ℕ)) _⦋0⦌ =>
      nerveEquiv ((nerveMap hmono.functor).app _ k)) = Set.range s := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨(nerveEquiv k).down, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨nerveEquiv.symm ⟨n⟩, rfl⟩
  have hrange' : Set.range (fun k : (nerve (ULift.{w} ℕ)) _⦋0⦌ =>
      nerveEquiv ((nerveMap hmono.functor).app _ k) ⊓ v) = Set.range fun n => s n ⊓ v := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨(nerveEquiv k).down, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨nerveEquiv.symm ⟨n⟩, rfl⟩
  have h3 := (preservesColimitsOfShape_nerveMap_iff _ (monotone_inf_right v) _).1 h1
    (nerveMap hmono.functor) (⨆ n, s n) (by rw [hrange]; exact isLUB_iSup)
  rw [hrange'] at h3
  exact h (h3.unique isLUB_iSup)

/-- If the meet with some element does not commute with the least upper bound of some
increasing sequence of elements of a complete lattice `L`, the finite families of elements of
`L` with the meet as tensor product are not compatible with the colimits of the shape of the
nerve of the natural numbers, although the underlying ∞-category has these colimits. -/
theorem not_isCompatibleWithColimitsOfShape_nerve_nat {v : L} {s : ℕ → L} (hs : Monotone s)
    (h : (⨆ n, s n) ⊓ v ≠ ⨆ n, s n ⊓ v) :
    ¬ IsCompatibleWithColimitsOfShape (nerve (ULift.{w} ℕ)) (𝟙 _) (proj L) :=
  fun hc => not_preservesColimitsOfShape_tensorMap hs h
    (((isCompatibleWithColimitsOfShape_id_iff _ _).1 hc).2 2 0 _ _ (isTensorFunctor_tensorMap v))

end CompleteLattice

/-- For the filters on the natural numbers, the meet with the filter of cofinite sets does not
commute with the least upper bound of the principal filters of the initial segments: these
increase to the filter of the sets containing every natural number, and the meet of each of
them with the filter of cofinite sets is the least filter. -/
theorem iSup_principal_inf_cofinite_ne :
    (⨆ n : ℕ, Filter.principal {m : ULift.{w} ℕ | m.down ≤ n}) ⊓ Filter.cofinite ≠
      ⨆ n : ℕ, Filter.principal {m : ULift.{w} ℕ | m.down ≤ n} ⊓ Filter.cofinite := by
  have h1 : (⨆ n : ℕ, Filter.principal {m : ULift.{w} ℕ | m.down ≤ n}) = ⊤ := by
    rw [Filter.iSup_principal, ← Filter.principal_univ]
    congr 1
    exact Set.eq_univ_of_forall fun m =>
      Set.mem_iUnion.2 ⟨m.down, show m.down ≤ m.down from le_rfl⟩
  have h2 : ∀ n : ℕ, Filter.principal {m : ULift.{w} ℕ | m.down ≤ n} ⊓ Filter.cofinite = ⊥ := by
    intro n
    rw [inf_comm, Filter.inf_principal_eq_bot, Filter.mem_cofinite, compl_compl]
    exact (Set.finite_Iic n).preimage ULift.down_injective.injOn
  rw [h1, top_inf_eq, iSup_congr h2, iSup_bot]
  exact Filter.NeBot.ne inferInstance

/-- The principal filters of the initial segments of the natural numbers increase. -/
theorem monotone_principal_initial :
    Monotone fun n : ℕ => Filter.principal {m : ULift.{w} ℕ | m.down ≤ n} :=
  fun _ _ h => Filter.principal_mono.2 fun m (hm : m.down ≤ _) => le_trans hm h

/-- The filters on the natural numbers, with the meet as tensor product, are not compatible
with the colimits of the shape of the nerve of the natural numbers: the meet with the filter
of cofinite sets does not preserve the least upper bound of the principal filters of the
initial segments. -/
theorem not_isCompatibleWithColimitsOfShape_nerve_nat_filter :
    ¬ IsCompatibleWithColimitsOfShape (nerve (ULift.{w} ℕ)) (𝟙 _)
      (proj (Filter (ULift.{w} ℕ))) :=
  not_isCompatibleWithColimitsOfShape_nerve_nat (v := Filter.cofinite)
    monotone_principal_initial iSup_principal_inf_cofinite_ne

end MeetFam

end InfinityCat
