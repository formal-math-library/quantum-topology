import Canon.Lemmas.InfinityCat.MeetFamiliesColimit
import Canon.Lemmas.InfinityCat.NerveAssociated

/-!
# Tensor products of finite families in a meet-semilattice, and frames

For a partial order `L` with finite meets, the functors associated to the edges of the nerve
of pointed finite sets, for the nerve of finite families of elements of `L`, are unique: they
are the pushforwards.  So every tensor product of `n` variables in one variable, the others
being fixed, is the meet with the meet of the elements carried by the fixed objects.  When `L`
is a frame, a complete lattice in which the meet with a fixed element commutes with all least
upper bounds, these tensor products preserve the colimits of every shape: the symmetric
monoidal ∞-category of `L` with the meet as tensor product is compatible with colimits of
every shape.

## Main definitions and results

* `InfinityCat.MeetFam.eq_pushMap_of_isAssociatedFunctor`: a functor associated to the edge
  of a pointed map is the pushforward along it.
* `InfinityCat.MeetFam.family`, `InfinityCat.MeetFam.val`: the family of elements carried by
  a vertex of a fibre, and the element carried by an object of the underlying ∞-category.
* `InfinityCat.MeetFam.val_app_of_isTensorFunctor`,
  `InfinityCat.MeetFam.eq_of_isTensorFunctor`: a tensor product in one variable is the meet
  with the meet of the fixed elements.
* `InfinityCat.MeetFam.isCompatibleWithColimitsOfShape_of_frame`: for a frame, compatibility
  with the colimits of every shape.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace MeetFam

section SemilatticeInf

variable {L : Type w} [SemilatticeInf L] [OrderTop L]

/-- For the finite families of elements of a partial order with finite meets, the only
functor associated to the edge of a pointed map `α` is the pushforward along `α`. -/
theorem eq_pushMap_of_isAssociatedFunctor {m k : ℕ} (α : FinPtd.of.{w} m ⟶ FinPtd.of k)
    {F : (fibre (proj L) (NFin.pt m) : SSet.{w}) ⟶ fibre (proj L) (NFin.pt k)}
    (hF : IsAssociatedFunctor (proj L) (nerve.edgeMk α) F) : F = pushMap α := by
  obtain ⟨Φ', ⟨e⟩, rfl⟩ := exists_iso_of_isAssociatedFunctor (index L) α (pushFunctor α)
    (pushTransformation α) (fibreIso m) (fibreIso_hom_ι m) (fibreIso k) (fibreIso_hom_ι k)
    (transformationFunctor_pushTransformation_comp_index α)
    (fun x => isCoCartesianEdge_toPush α x.mem) hF
  have h : Φ' = pushFunctor α :=
    CategoryTheory.Functor.ext (fun x => JoinFam.Fibre.ext (funext fun b =>
      le_antisymm ((e.hom.app x).down b) ((e.inv.app x).down b)))
      (fun _ _ _ => Subsingleton.elim _ _)
  rw [h]
  rfl

/-- The family of `n` elements of `L` carried by a vertex of the fibre over `⟨n⟩`. -/
noncomputable def family {n : ℕ} (y : (fibre (proj L) (NFin.pt n) : SSet.{w}) _⦋0⦌) :
    Fin n → L :=
  (nerveEquiv ((fibreIso n).inv.app _ y)).mem

/-- The family carried by the image of a vertex under the pushforward along `α` is the
pushforward of its family. -/
theorem family_pushMap_app {m k : ℕ} (α : Fin m → Option (Fin k))
    (y : (fibre (proj L) (NFin.pt m) : SSet.{w}) _⦋0⦌) :
    family ((pushMap α).app _ y) = push α (family y) := by
  have h1 : (fibreIso k).inv.app (op ⦋0⦌) ((pushMap α).app _ y) =
      (nerveMap (pushFunctor α)).app _ ((fibreIso m).inv.app _ y) :=
    congrArg (fun φ : (fibre (proj L) (NFin.pt m) : SSet.{w}) ⟶ nerve (JoinFam.Fibre L k) =>
      φ.app (op ⦋0⦌) y) (by simp [pushMap] :
        pushMap α ≫ (fibreIso k).inv = (fibreIso m).inv ≫ nerveMap (pushFunctor α))
  have h2 : (nerveMap (pushFunctor α)).app (op ⦋0⦌) ((fibreIso m).inv.app _ y) =
      nerveEquiv.symm ((pushFunctor α).obj (nerveEquiv ((fibreIso m).inv.app _ y))) := by
    conv_lhs => rw [← nerveEquiv.symm_apply_apply ((fibreIso m).inv.app _ y)]
    exact nerveMap_app_mk₀ _ _
  unfold family
  rw [h1, h2, Equiv.apply_symm_apply]
  rfl

/-- The element of `L` carried by an object of the underlying ∞-category. -/
noncomputable def val (c : (underlying (proj L) : SSet.{w}) _⦋0⦌) : L :=
  nerveEquiv (underlyingIso.hom.app _ c)

/-- The element carried by an object of the underlying ∞-category is the one member of its
family. -/
theorem val_eq_family (c : (underlying (proj L) : SSet.{w}) _⦋0⦌) : val c = family c 0 := by
  have h := JoinFam.fibreOneIso_hom_app (L := L)
    (nerveEquiv ((fibreIso 1).inv.app (op ⦋0⦌) c))
  have h' : underlyingIso.hom.app (op ⦋0⦌) c = nerveEquiv.symm (family c 0) := by
    refine Eq.trans ?_ h
    exact congrArg (JoinFam.fibreOneIso.hom.app (op ⦋0⦌))
      (nerveEquiv.symm_apply_apply ((fibreIso 1).inv.app (op ⦋0⦌) c)).symm
  exact (congrArg nerveEquiv h').trans (nerveEquiv.apply_symm_apply _)

/-- The pushforward of a family along the map sending every index to the one index is the
meet of all its members. -/
theorem push_fold (n : ℕ) (x : Fin n → L) (b : Fin 1) :
    push (FinPtd.fold.{w} n) x b = Finset.univ.inf x := by
  obtain rfl : b = 0 := Subsingleton.elim _ _
  exact le_antisymm (Finset.le_inf fun a _ => push_le _ _ (a := a) rfl)
    (le_push _ _ fun a _ => Finset.inf_le (Finset.mem_univ a))

/-- The meet of a finite family is the meet of one member with the meet of the others. -/
theorem inf_univ_eq_inf_inf_ne {n : ℕ} (i : Fin n) (x : Fin n → L) :
    Finset.univ.inf x = x i ⊓ Finset.univ.inf fun j : {j : Fin n // j ≠ i} => x j := by
  refine le_antisymm (le_inf (Finset.inf_le (Finset.mem_univ i))
    (Finset.le_inf fun j _ => Finset.inf_le (Finset.mem_univ j.1))) (Finset.le_inf fun a _ => ?_)
  by_cases h : a = i
  · subst h
    exact inf_le_left
  · exact inf_le_right.trans
      (Finset.inf_le (f := fun j : {j : Fin n // j ≠ i} => x j) (Finset.mem_univ ⟨a, h⟩))

/-- Naturally equivalent maps to the underlying ∞-category of the finite families of elements
of a partial order are equal. -/
theorem eq_of_areNaturallyEquivalent {X : SSet.{w}}
    {f g : X ⟶ (underlying (proj L) : SSet.{w})} (h : AreNaturallyEquivalent f g) : f = g := by
  have h1 := eq_of_areNaturallyEquivalent_nerve
    (fun x y (e : x ≅ y) => le_antisymm (leOfHom e.hom) (leOfHom e.inv))
    (h.comp_right (underlyingIso (L := L)).hom)
  exact (cancel_mono (underlyingIso (L := L)).hom).1 h1

/-- A tensor product of `n` variables in the `i`-th variable, the others being fixed at the
objects `V j`, sends an object carrying `x` to one carrying the meet of `x` with the elements
carried by the `V j`. -/
theorem val_app_of_isTensorFunctor {n : ℕ} {i : Fin n}
    {V : {j : Fin n // j ≠ i} → (underlying (proj L) : SSet.{w}) _⦋0⦌}
    {G : (underlying (proj L) : SSet.{w}) ⟶ underlying (proj L)}
    (hG : IsCompatibleWithColimitsOfShape.IsTensorFunctor (proj L) (NFin.rho n) (NFin.fold n)
      i V G) (c : (underlying (proj L) : SSet.{w}) _⦋0⦌) :
    val (G.app _ c) = val c ⊓ Finset.univ.inf fun j => val (V j) := by
  obtain ⟨F, T, Λ, hF, hT, rfl, hi, hj⟩ := hG
  obtain rfl : T = pushMap (FinPtd.fold.{w} n) := eq_pushMap_of_isAssociatedFunctor _ hT
  have hF' : ∀ j, F j = pushMap (FinPtd.rho.{w} n j) :=
    fun j => eq_pushMap_of_isAssociatedFunctor _ (hF j)
  have ei : family (Λ.app _ c) i = val c := by
    have h := congrArg (fun φ : (underlying (proj L) : SSet.{w}) ⟶ underlying (proj L) =>
      val (φ.app _ c)) (eq_of_areNaturallyEquivalent hi)
    rw [hF' i] at h
    exact ((push_rho i _ 0).symm.trans (congrFun (family_pushMap_app _ _) 0).symm).trans
      ((val_eq_family _).symm.trans h)
  have ej : ∀ j : {j : Fin n // j ≠ i}, family (Λ.app _ c) j = val (V j) := by
    intro j
    have h := congrArg (fun φ : (underlying (proj L) : SSet.{w}) ⟶ underlying (proj L) =>
      val (φ.app _ c)) (eq_of_areNaturallyEquivalent (hj j))
    rw [hF' j] at h
    exact ((push_rho j.1 _ 0).symm.trans (congrFun (family_pushMap_app _ _) 0).symm).trans
      ((val_eq_family _).symm.trans (h.trans (congrArg val (const_app_vertex (V j) c))))
  calc val ((Λ ≫ pushMap (FinPtd.fold.{w} n)).app _ c)
      = family ((pushMap (FinPtd.fold.{w} n)).app _ (Λ.app _ c)) 0 := val_eq_family _
    _ = Finset.univ.inf (family (Λ.app _ c)) :=
        (congrFun (family_pushMap_app _ _) 0).trans (push_fold n _ 0)
    _ = family (Λ.app _ c) i ⊓ Finset.univ.inf fun j : {j : Fin n // j ≠ i} =>
          family (Λ.app _ c) j := inf_univ_eq_inf_inf_ne i _
    _ = val c ⊓ Finset.univ.inf fun j => val (V j) := by
        rw [ei]
        exact congrArg (fun φ => val c ⊓ Finset.univ.inf φ) (funext ej)

/-- A tensor product of `n` variables in one variable, the others being fixed, is, under the
identification of the underlying ∞-category with the nerve of `L`, the nerve of the meet with
a fixed element: the meet of the elements carried by the fixed objects. -/
theorem eq_of_isTensorFunctor {n : ℕ} {i : Fin n}
    {V : {j : Fin n // j ≠ i} → (underlying (proj L) : SSet.{w}) _⦋0⦌}
    {G : (underlying (proj L) : SSet.{w}) ⟶ underlying (proj L)}
    (hG : IsCompatibleWithColimitsOfShape.IsTensorFunctor (proj L) (NFin.rho n) (NFin.fold n)
      i V G) :
    G = underlyingIso.hom ≫
      nerveMap (monotone_inf_right (Finset.univ.inf fun j => val (V j))).functor ≫
        underlyingIso.inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  refine nerve_hom_ext_of_isThin fun c => ?_
  have h1 : (underlyingIso (L := L)).hom.app (op ⦋0⦌) (G.app _ c) =
      nerveEquiv.symm (val (G.app _ c)) := (nerveEquiv.symm_apply_apply _).symm
  have h2 : (underlyingIso (L := L)).hom.app (op ⦋0⦌) c = nerveEquiv.symm (val c) :=
    (nerveEquiv.symm_apply_apply _).symm
  change (underlyingIso (L := L)).hom.app (op ⦋0⦌) (G.app _ c) =
    (nerveMap (monotone_inf_right (Finset.univ.inf fun j => val (V j))).functor).app (op ⦋0⦌)
      ((underlyingIso (L := L)).hom.app (op ⦋0⦌) c)
  rw [h1, h2, val_app_of_isTensorFunctor hG c]
  exact (nerveMap_app_mk₀ (monotone_inf_right (Finset.univ.inf fun j => val (V j))).functor
    (val c)).symm

end SemilatticeInf

section Frame

variable {L : Type w} [Order.Frame L]

/-- When `L` is a frame, the finite families of elements of `L` with the meet as tensor
product are compatible with the colimits of every shape: all least upper bounds exist, and
the meet with a fixed element commutes with them. -/
theorem isCompatibleWithColimitsOfShape_of_frame (K : SSet.{w}) :
    IsCompatibleWithColimitsOfShape K (𝟙 _) (proj L) := by
  refine (isCompatibleWithColimitsOfShape_id_iff K _).2
    ⟨hasColimitsOfShape_underlying K, fun n i V G hG => ?_⟩
  rw [eq_of_isTensorFunctor hG]
  refine PreservesColimitsOfShape.iso_comp_iso underlyingIso underlyingIso.symm
    ((preservesColimitsOfShape_nerveMap_iff _ (monotone_inf_right _) K).2 fun p x hx => ?_)
  obtain rfl : x = ⨆ k : K _⦋0⦌, nerveEquiv (p.app _ k) := hx.unique isLUB_iSup
  rw [iSup_inf_eq]
  exact isLUB_iSup

end Frame

end MeetFam

end InfinityCat
