import Canon.InfinityCat.TensorColimits
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.CountablyAdditive
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.MeetLattice
import Canon.Lemmas.InfinityCat.SumFamilies

/-!
# Preservation of small colimits is more than preservation of countable ones

The sets of points of the real line with one point added, under the operation of
`FoundationalLemmas.TensorPresentable.Countability`, form a symmetric monoidal infinity-category
whose underlying infinity-category is the nerve of a complete lattice with the countable sets as
a small set of `ℵ₁`-compact generators.  Tensoring with an object preserves the colimits of all
diagrams of fewer than `ℵ₁` simplices and not all small colimits.  So, in a definition of
⊗-presentability relative to `ℵ₁`, preservation of the colimits of `ℵ₁`-small diagrams is not
enough.

The statements are about the clauses of presentability and not about the predicates built from
them, so they apply to every variant of those predicates.

## Main results

* `exists_isColimitCocone_underlying`, `exists_small_homSpace_underlying`,
  `exists_generators_underlying`: presentability relative to `ℵ₁`.
* `mapsToColimit_of_hasCardinalLT`: what tensoring preserves.
* `exists_not_preservesSmallColimits`: what it does not.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open scoped Cardinal

noncomputable section

namespace FoundationalLemmas.TensorPresentable

namespace SumTensor

variable {L : Type u} [AddCommMonoid L] [PartialOrder L] [IsOrderedAddMonoid L]

/-- A functor associated to the edge of a pointed map is the pushforward along it. -/
theorem eq_pushMap {m k : ℕ} (α : FinPtd.of.{u} m ⟶ FinPtd.of k)
    {F : (fibre (SumFam.proj L) (NFin.pt m) : SSet.{u}) ⟶ fibre (SumFam.proj L) (NFin.pt k)}
    (hF : IsAssociatedFunctor (SumFam.proj L) (nerve.edgeMk α) F) : F = SumFam.pushMap α := by
  obtain ⟨Φ, ⟨e⟩, rfl⟩ := exists_iso_of_isAssociatedFunctor (SumFam.index L) α
    (SumFam.pushFunctor α) (SumFam.pushTransformation α) (SumFam.fibreIso m)
    (SumFam.fibreIso_hom_ι m) (SumFam.fibreIso k) (SumFam.fibreIso_hom_ι k)
    (SumFam.transformationFunctor_pushTransformation_comp_index α)
    (fun x => (SumFam.isCoCartesianEdge_iff (SumFam.toPush α x.mem)).2 fun _ => le_rfl) hF
  obtain rfl : Φ = SumFam.pushFunctor α :=
    CategoryTheory.Functor.ext (fun x => JoinFam.Fibre.ext (funext fun b =>
      le_antisymm ((e.hom.app x).down b) ((e.inv.app x).down b)))
      (fun _ _ _ => Subsingleton.elim _ _)
  rfl

/-- Adding a fixed element is monotone. -/
theorem monotone_add (v : L) : Monotone fun x : L => v + x := fun _ _ h => add_le_add le_rfl h

/-- The underlying infinity-category is the nerve of the monoid. -/
def underlyingIso : (underlying (SumFam.proj L) : SSet.{u}) ≅ nerve L :=
  (SumFam.fibreIso 1).symm ≪≫ JoinFam.fibreOneIso

/-- The family carried by a vertex of a fibre. -/
def family {n : ℕ} (y : (fibre (SumFam.proj L) (NFin.pt n) : SSet.{u}) _⦋0⦌) : Fin n → L :=
  (nerveEquiv ((SumFam.fibreIso n).inv.app _ y)).mem

/-- The element carried by an object. -/
def val (c : (underlying (SumFam.proj L) : SSet.{u}) _⦋0⦌) : L :=
  nerveEquiv (underlyingIso.hom.app _ c)

/-- The element carried by an object is the one member of its family. -/
theorem val_eq_family (c : (underlying (SumFam.proj L) : SSet.{u}) _⦋0⦌) :
    val c = family c 0 := by
  have h := JoinFam.fibreOneIso_hom_app (L := L)
    (nerveEquiv ((SumFam.fibreIso 1).inv.app (op ⦋0⦌) c))
  have h' : underlyingIso.hom.app (op ⦋0⦌) c = nerveEquiv.symm (family c 0) :=
    (congrArg (JoinFam.fibreOneIso.hom.app (op ⦋0⦌))
      (nerveEquiv.symm_apply_apply ((SumFam.fibreIso 1).inv.app (op ⦋0⦌) c))).symm.trans h
  exact (congrArg nerveEquiv h').trans (nerveEquiv.apply_symm_apply _)

/-- The pushforward map pushes the carried family forward. -/
theorem family_pushMap {m k : ℕ} (α : Fin m → Option (Fin k))
    (y : (fibre (SumFam.proj L) (NFin.pt m) : SSet.{u}) _⦋0⦌) :
    family ((SumFam.pushMap α).app _ y) = SumFam.push α (family y) := by
  have h₁ : (SumFam.fibreIso k).inv.app (op ⦋0⦌) ((SumFam.pushMap α).app _ y) =
      (nerveMap (SumFam.pushFunctor α)).app _ ((SumFam.fibreIso m).inv.app _ y) :=
    congrArg (fun φ : (fibre (SumFam.proj L) (NFin.pt m) : SSet.{u}) ⟶
        nerve (JoinFam.Fibre L k) => φ.app (op ⦋0⦌) y) (by simp [SumFam.pushMap] :
      SumFam.pushMap α ≫ (SumFam.fibreIso k).inv =
        (SumFam.fibreIso m).inv ≫ nerveMap (SumFam.pushFunctor α))
  unfold family
  rw [h₁]
  rfl

/-- Naturally equivalent maps to the underlying infinity-category are equal. -/
theorem eq_of_equivalent {X : SSet.{u}} {f g : X ⟶ (underlying (SumFam.proj L) : SSet.{u})}
    (h : AreNaturallyEquivalent f g) : f = g :=
  (cancel_mono (underlyingIso (L := L)).hom).1 (eq_of_areNaturallyEquivalent_nerve
    (fun _ _ e => le_antisymm (leOfHom e.hom) (leOfHom e.inv))
    (h.comp_right (underlyingIso (L := L)).hom))

/-- The operation with a fixed element, as a map of the underlying infinity-category, is the
only tensor functor with that element fixed. -/
theorem eq_of_isTensorFunctor {V : (underlying (SumFam.proj L) : SSet.{u}) _⦋0⦌}
    {G : (underlying (SumFam.proj L) : SSet.{u}) ⟶ underlying (SumFam.proj L)}
    (hG : IsCompatibleWithColimitsOfShape.IsTensorFunctor (SumFam.proj L) (NFin.rho 2)
      (NFin.fold 2) 1 (fun _ => V) G) :
    G = underlyingIso.hom ≫
      nerveMap (SumTensor.monotone_add (val V)).functor ≫ underlyingIso.inv := by
  obtain ⟨F, T, Λ, hF, hT, rfl, hi, hj⟩ := hG
  obtain rfl : T = SumFam.pushMap (FinPtd.fold.{u} 2) := eq_pushMap _ hT
  have hF' : ∀ j, F j = SumFam.pushMap (FinPtd.rho.{u} 2 j) := fun j => eq_pushMap _ (hF j)
  rw [← Category.assoc, Iso.eq_comp_inv]
  refine nerve_hom_ext_of_isThin fun c => nerveEquiv.injective ?_
  have e₁ : family (Λ.app _ c) 1 = val c := by
    have h := congrArg (fun φ : (underlying (SumFam.proj L) : SSet.{u}) ⟶ underlying _ =>
      val (φ.app _ c)) (eq_of_equivalent hi)
    rw [hF'] at h
    exact ((SumFam.push_rho 1 _ 0).symm.trans (congrFun (family_pushMap _ _) 0).symm).trans
      ((val_eq_family _).symm.trans h)
  have e₀ : family (Λ.app _ c) 0 = val V := by
    have h := congrArg (fun φ : (underlying (SumFam.proj L) : SSet.{u}) ⟶ underlying _ =>
      val (φ.app _ c)) (eq_of_equivalent (hj ⟨0, by decide⟩))
    rw [hF'] at h
    exact ((SumFam.push_rho 0 _ 0).symm.trans (congrFun (family_pushMap _ _) 0).symm).trans
      ((val_eq_family _).symm.trans (h.trans (congrArg val (SSet.const_app_vertex V c))))
  calc val ((Λ ≫ SumFam.pushMap (FinPtd.fold.{u} 2)).app _ c)
      = SumFam.push (FinPtd.fold.{u} 2) (family (Λ.app _ c)) 0 :=
        (val_eq_family _).trans (congrFun (family_pushMap _ _) 0)
    _ = val V + val c := by rw [← e₀, ← e₁]; simp [SumFam.push, FinPtd.fold]
    _ = _ := by
      change val V + val c = nerveEquiv ((nerveMap (monotone_add (val V)).functor).app (op ⦋0⦌)
        ((underlyingIso (L := L)).hom.app (op ⦋0⦌) c))
      rw [show (underlyingIso (L := L)).hom.app (op ⦋0⦌) c = nerveEquiv.symm (val c) from
        (nerveEquiv.symm_apply_apply _).symm]
      exact ((congrArg nerveEquiv (nerveMap_app_mk₀ (SumTensor.monotone_add (val V)).functor
        (val c))).trans (nerveEquiv.apply_symm_apply _)).symm

end SumTensor

namespace Countability

open SumTensor

/-- A countable set is `ℵ₁`-compact. -/
theorem isCardinalCompact_of_countable {s : Countability} (hs : s.points.Countable) :
    IsCardinalCompact.{0} ℵ₁ (X := nerve Countability) (nerveEquiv.symm s) := by
  intro K _ p c hK hc
  obtain ⟨a, α, ha, hα, -⟩ := InfinityCat.exists_legs_of_cocone (coconeCylinder c)
    (ι₀_coconeCylinder c) (coconeApex c) (ι₁_coconeCylinder c)
  have hlub := (isColimitCocone_nerve_iff_isLUB p c).1 hc
  rw [ha, Equiv.apply_symm_apply] at hlub
  refine CommaNerveCat.isWeakEquivalence_fst s (coconeHomotopy c) ?_
    (fun S _ t => hK.exists_homotopy_const Cardinal.aleph0_lt_aleph_one.le S t) p ?_ α
    (fun k => ?_) (fun g => ?_)
    fun k g g' _ => ⟨k, Edge.id k, congrArg (· ≫ _) (Subsingleton.elim g g')⟩
  · rw [coconeHomotopy_eq_braiding_coconeCylinder, ← Category.assoc]
    exact (congrArg (· ≫ coconeCylinder c) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by simp))).trans ((ι₁_coconeCylinder c).trans (congrArg SSet.const ha))
  · rw [coconeHomotopy_eq_braiding_coconeCylinder, ← Category.assoc]
    exact (congrArg (· ≫ coconeCylinder c) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by simp))).trans (ι₀_coconeCylinder c)
  · rw [coconeHomotopy_eq_braiding_coconeCylinder]
    exact hα k
  · have hsub : ∀ x : s.points, ∃ k : K _⦋0⦌, x.1 ∈ (nerveEquiv (p.app _ k)).points := fun x =>
      Set.mem_iUnion.1 (points_eq_iUnion hlub ▸ le_iff.1 (leOfHom g) x.2)
    choose f hf using hsub
    obtain ⟨k, hk⟩ := exists_forall_app_le hK p f
      ((hasCardinalLT_iff_cardinal_mk_lt _ _).2
        ((Cardinal.mk_le_aleph0_iff.2 hs.to_subtype).trans_lt Cardinal.aleph0_lt_aleph_one))
    exact ⟨k, homOfLE (le_iff.2 fun x hx => le_iff.1 (hk ⟨x, hx⟩) (hf ⟨x, hx⟩)),
      Subsingleton.elim _ _⟩

/-- The countable subsets of an element. -/
def countableBelow (s : Countability) : Set Countability :=
  fun a => a.points.Countable ∧ a ≤ s

/-- The countable subsets of an element are the values of an `ℵ₁`-filtered diagram with the
element as least upper bound. -/
theorem exists_countable_diagram (s : Countability) :
    IsCardinalFiltered.{0} ℵ₁ (nerve (countableBelow s)) ∧
      IsLUB (countableBelow s) s := by
  refine ⟨(isCardinalFiltered_nerve_iff_bddAbove _).2 fun S hS => ?_,
    fun a ha => ha.2, fun b hb => le_iff.2 fun x hx => ?_⟩
  · have : Countable S := by
      rw [← Cardinal.mk_le_aleph0_iff]
      rw [hasCardinalLT_iff_cardinal_mk_lt, ← Cardinal.succ_aleph0] at hS
      exact Order.lt_succ_iff.1 hS
    exact ⟨⟨of (⋃ a : S, a.1.1.points), Set.countable_iUnion fun a => a.1.2.1,
      le_iff.2 (Set.iUnion_subset fun a => le_iff.1 a.1.2.2)⟩,
      fun a ha => le_iff.2 (Set.subset_iUnion (fun a : S => a.1.1.points) ⟨a, ha⟩)⟩
  · exact le_iff.1 (hb (show of {x} ∈ _ from
      ⟨Set.countable_singleton x, le_iff.2 (Set.singleton_subset_iff.2 hx)⟩)) rfl

/-- Every small diagram has a colimit. -/
theorem exists_isColimitCocone_underlying (K : SSet.{0}) (hK : ∀ n, Small.{w} (K.obj n))
    (p : K ⟶ (underlying (SumFam.proj Countability) : SSet.{0})) :
    ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c :=
  exists_isColimitCocone_of_iso underlyingIso.symm
    (fun _ _ q => (NerveColimit.exists_isColimitCocone_iff q).2 ⟨_, isLUB_sSup _⟩) K hK p

/-- The mapping spaces are small. -/
theorem exists_small_homSpace_underlying
    (a b : (underlying (SumFam.proj Countability) : SSet.{0}) _⦋0⦌) :
    ∃ (Y : SSet.{0}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace (underlying (SumFam.proj Countability) : SSet.{0}) a b),
        SSet.IsWeakEquivalence f :=
  exists_small_isWeakEquivalence_homSpace_of_iso underlyingIso.symm
    (fun a b => exists_small_isWeakEquivalence_homSpace_nerve a b) a b

/-- The countable sets are a small set of `ℵ₁`-compact generators. -/
theorem exists_generators_underlying :
    ∃ S : Set ((underlying (SumFam.proj Countability) : SSet.{0}) _⦋0⦌), Small.{0} S ∧
      (∀ s ∈ S, SSet.IsCardinalCompact.{0} ℵ₁ s) ∧
      ∀ x : (underlying (SumFam.proj Countability) : SSet.{0}) _⦋0⦌,
        ∃ (K : SSet.{0}) (_ : ∀ n, Small.{0} (K.obj n))
          (p : K ⟶ underlying (SumFam.proj Countability)) (c : (coconeSpace p) _⦋0⦌),
          SSet.IsCardinalFiltered.{0} ℵ₁ K ∧ (∀ k : K _⦋0⦌, p.app _ k ∈ S) ∧
            SSet.IsColimitCocone c ∧ coconeApex c = x := by
  refine exists_generators_of_iso underlyingIso.symm
    ⟨{z | Countability.points (nerveEquiv z) |>.Countable}, inferInstance, fun z hz => ?_,
      fun x => ?_⟩
  · obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective z
    have hz' : (nerveEquiv (nerveEquiv.symm s)).points.Countable := hz
    rw [Equiv.apply_symm_apply] at hz'
    exact isCardinalCompact_of_countable hz'
  · let T := countableBelow (nerveEquiv x)
    let q : nerve T ⟶ nerve Countability :=
      nerveMap (Monotone.functor (f := fun t : T => (t : Countability)) fun _ _ h => h)
    obtain ⟨hfil, hlub⟩ := exists_countable_diagram (nerveEquiv x)
    have hr : (Set.range fun k : (nerve T) _⦋0⦌ => nerveEquiv (q.app _ k)) = T :=
      (nerveEquiv.surjective.range_comp (Subtype.val : T → Countability)).trans Subtype.range_coe
    obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound q (nerveEquiv x)
      fun k => (nerveEquiv k : T).2.2
    exact ⟨nerve T, fun _ => inferInstance, q, c, hfil, fun k => (nerveEquiv k : T).2.1,
      (isColimitCocone_nerve_iff_isLUB q c).2 (by rw [hr, hc]; exact hlub),
      nerveEquiv.injective hc⟩

/-- Tensoring with an object preserves the colimits of diagrams of fewer than `ℵ₁` nondegenerate
simplices. -/
theorem mapsToColimit_of_hasCardinalLT
    {V : (underlying (SumFam.proj Countability) : SSet.{0}) _⦋0⦌}
    {G : (underlying (SumFam.proj Countability) : SSet.{0}) ⟶ underlying (SumFam.proj Countability)}
    (hG : IsCompatibleWithColimitsOfShape.IsTensorFunctor (SumFam.proj Countability) (NFin.rho 2)
      (NFin.fold 2) 1 (fun _ => V) G) {K : SSet.{0}}
    (hK : HasCardinalLT (Σ n : ℕ, K.nonDegenerate n) (ℵ₁ : Cardinal.{0}))
    {p : K ⟶ (underlying (SumFam.proj Countability) : SSet.{0})} {c : (coconeSpace p) _⦋0⦌}
    (hc : SSet.IsColimitCocone c) : MapsToColimit G c := by
  have : Countable (Σ n : ℕ, K.nonDegenerate n) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    rw [hasCardinalLT_iff_cardinal_mk_lt, ← Cardinal.succ_aleph0] at hK
    exact Order.lt_succ_iff.1 hK
  have : Countable (K _⦋0⦌) := Function.Injective.countable
    (f := fun k : K _⦋0⦌ => (⟨0, k, by simp⟩ : Σ n : ℕ, K.nonDegenerate n))
    fun a b h => congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
  rw [SumTensor.eq_of_isTensorFunctor hG]
  refine (mapsToColimit_of_isIso _ hc).comp fun c' hc' => MapsToColimit.comp ?_
    fun c'' hc'' => mapsToColimit_of_isIso _ hc''
  rw [mapsToColimit_nerve_iff_isLUB]
  have h := isLUB_add_of_countable ((isColimitCocone_nerve_iff_isLUB _ c').1 hc') (val V)
  simp only [add_comm _ (val V)] at h
  have hn : ∀ z, nerveEquiv ((nerveMap (SumTensor.monotone_add (val V)).functor).app (op ⦋0⦌) z) =
      val V + nerveEquiv z := fun z => by
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective z
    exact (congrArg nerveEquiv (nerveMap_app_mk₀ _ y)).trans (by simp; rfl)
  rw [hn]
  exact (funext fun k => hn _ : (fun k => nerveEquiv (((p ≫ underlyingIso.hom) ≫
    nerveMap (SumTensor.monotone_add (val V)).functor).app (op ⦋0⦌) k)) = _) ▸ h

/-- Tensoring with the object of all real points does not preserve all small colimits. -/
theorem exists_not_preservesSmallColimits :
    ∃ (V : (underlying (SumFam.proj Countability) : SSet.{0}) _⦋0⦌)
      (G : (underlying (SumFam.proj Countability) : SSet.{0}) ⟶
        underlying (SumFam.proj Countability)),
      IsCompatibleWithColimitsOfShape.IsTensorFunctor (SumFam.proj Countability) (NFin.rho 2)
        (NFin.fold 2) 1 (fun _ => V) G ∧ ¬ SSet.PreservesSmallColimits.{0} G := by
  let e := underlyingIso (L := Countability)
  let V := e.inv.app (op ⦋0⦌) (nerveEquiv.symm reals)
  have hV : val V = reals :=
    (congrArg nerveEquiv ((e.app (op ⦋0⦌)).toEquiv.apply_symm_apply _)).trans
      (nerveEquiv.apply_symm_apply reals)
  obtain ⟨G, hG⟩ := exists_isTensorFunctor (SumFam.proj Countability) 2 1 (fun _ => V)
  refine ⟨V, G, hG, fun hpres => ?_⟩
  let T := countableBelow reals
  let q : nerve T ⟶ nerve Countability :=
    nerveMap (Monotone.functor (f := fun t : T => (t : Countability)) fun _ _ h => h)
  obtain ⟨-, hlub⟩ := exists_countable_diagram reals
  have hr : (Set.range fun k : (nerve T) _⦋0⦌ => nerveEquiv (q.app _ k)) = T :=
    (nerveEquiv.surjective.range_comp (Subtype.val : T → Countability)).trans Subtype.range_coe
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound q reals
    fun k => (nerveEquiv k : T).2.2
  have hcol : SSet.IsColimitCocone c := by
    rw [isColimitCocone_nerve_iff_isLUB, hr, hc]
    exact hlub
  have h1 : MapsToColimit (e.inv ≫ G ≫ e.hom) c :=
    (mapsToColimit_of_isIso e.inv hcol).comp fun c' hc' =>
      MapsToColimit.comp (hpres (nerve T) (fun _ => inferInstance) _ c' hc')
        fun c'' hc'' => mapsToColimit_of_isIso e.hom hc''
  have hFG : e.inv ≫ G ≫ e.hom = nerveMap (SumTensor.monotone_add (val V)).functor := by
    rw [SumTensor.eq_of_isTensorFunctor hG]
    simp [e]
  rw [hFG, mapsToColimit_nerve_iff_isLUB] at h1
  have hb : of ∅ ∈ upperBounds (Set.range fun k : (nerve T) _⦋0⦌ =>
      nerveEquiv ((q ≫ nerveMap (SumTensor.monotone_add (val V)).functor).app _ k)) := by
    rintro _ ⟨k, rfl⟩
    change val V + Subtype.val (nerveEquiv k : T) ≤ of ∅
    rw [hV, add_comm]
    exact le_iff.2 (add_reals_eq_empty (nerveEquiv k : T).2.1
      fun h => le_iff.1 (nerveEquiv k : T).2.2 h rfl).le
  have h2 : val V + nerveEquiv (coconeApex c) ≤ of ∅ := h1.2 hb
  rw [hc, hV] at h2
  exact le_iff.1 h2 reals_add_reals_nonempty

end Countability

end FoundationalLemmas.TensorPresentable
