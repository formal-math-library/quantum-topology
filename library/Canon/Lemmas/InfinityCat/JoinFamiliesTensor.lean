import Canon.InfinityCat.FilteredExtension
import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.InfinityCat.JoinFamiliesColimit
import Canon.Lemmas.InfinityCat.JoinFamiliesMonotone
import Canon.Lemmas.InfinityCat.MeetFamiliesColimit
import Canon.Lemmas.InfinityCat.NerveAssociated
import Canon.Lemmas.InfinityCat.NerveCompact
import Canon.Lemmas.InfinityCat.SymmetricMonoidalOf
import Canon.Lemmas.SSet.MapsToColimitNerve

/-!
# Tensor products of finite families in a join-semilattice

For the finite families of elements of a partial order `L` with finite joins, every tensor
product takes two elements to their join, so it preserves filtered colimits in each variable:
the join with a fixed element commutes with the least upper bounds of nonempty sets.

## Main results

* `InfinityCat.JoinFam.val_app_of_isTensorProduct`: every tensor product is the join.
* `InfinityCat.JoinFam.preservesFilteredColimits_of_isTensorProduct`: it preserves filtered
  colimits in each variable.
* `InfinityCat.JoinFam.fibreMap_nerveMap_mapMonotone`: the underlying functor of the map of
  families of a monotone map is the map of nerves.
-/

universe v w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat.SymmetricMonoidalInfinityCategory

namespace InfinityCat.JoinFam

section

variable {L : Type w} [SemilatticeSup L] [OrderBot L]

/-- The underlying infinity-category is the nerve of `L`. -/
noncomputable def underlyingIso : (underlying (proj L) : SSet.{w}) ≅ nerve L :=
  (fibreIso 1).symm ≪≫ fibreOneIso

omit [OrderBot L] in
/-- The element carried by an object is the vertex of the nerve of `L` corresponding to it. -/
theorem nerveEquiv_underlyingIso_hom (c : (underlying (proj L) : SSet.{w}) _⦋0⦌) :
    nerveEquiv (underlyingIso.hom.app (op ⦋0⦌) c) = val c := by
  change nerveEquiv (fibreOneHom.app (op ⦋0⦌) ((fibreIso 1).inv.app _ c)) = _
  rw [fibreOneHom_app, Equiv.apply_symm_apply]
  rfl

omit [OrderBot L] in
/-- The element carried by the object of a vertex of the nerve of `L` is that vertex. -/
theorem val_underlyingIso_inv (v : (nerve L) _⦋0⦌) :
    val ((underlyingIso (L := L)).inv.app (op ⦋0⦌) v) = nerveEquiv v :=
  (nerveEquiv_underlyingIso_hom _).symm.trans (congrArg nerveEquiv
    (((underlyingIso (L := L)).app (op ⦋0⦌)).toEquiv.apply_symm_apply v))

omit [OrderBot L] in
/-- The element carried by an object determines it. -/
theorem val_injective :
    Function.Injective (val : (underlying (proj L) : SSet.{w}) _⦋0⦌ → L) := fun c d h =>
  ((underlyingIso (L := L)).app (op ⦋0⦌)).toEquiv.injective (nerveEquiv.injective
    ((nerveEquiv_underlyingIso_hom c).trans (h.trans (nerveEquiv_underlyingIso_hom d).symm)))

/-- The family of elements carried by a vertex of the fibre over `⟨n⟩`. -/
noncomputable def family {n : ℕ} (y : (fibre (proj L) (NFin.pt n) : SSet.{w}) _⦋0⦌) :
    Fin n → L :=
  (nerveEquiv ((fibreIso n).inv.app _ y)).mem

/-- The family of the pushforward of a vertex is the pushforward of its family. -/
theorem family_pushMap_app {m k : ℕ} (α : Fin m → Option (Fin k))
    (y : (fibre (proj L) (NFin.pt m) : SSet.{w}) _⦋0⦌) :
    family ((pushMap α).app _ y) = push α (family y) := by
  have h1 : pushMap α ≫ (fibreIso (L := L) k).inv =
      (fibreIso m).inv ≫ nerveMap (pushFunctor α) := by
    simp [pushMap]
  have h2 := congrArg (fun φ => (nerveEquiv (φ.app (op ⦋0⦌) y)).mem) h1
  exact h2

omit [OrderBot L] in
/-- The family of finitely many elements that underlies a vertex of a fibre. -/
theorem nerveEquiv_coe_eq {n : ℕ} (y : (fibre (proj L) (NFin.pt n) : SSet.{w}) _⦋0⦌) :
    nerveEquiv y.1 = (⟨n, family y⟩ : JoinFam L) := by
  have h := congrArg (fun φ => nerveEquiv (φ.app (op ⦋0⦌) ((fibreIso n).inv.app _ y)))
    (fibreIso_hom_ι (L := L) n)
  refine Eq.trans ?_ h
  exact congrArg (fun z : (fibre (proj L) (NFin.pt n) : SSet.{w}) _⦋0⦌ => nerveEquiv z.1)
    (((fibreIso (L := L) n).app (op ⦋0⦌)).toEquiv.apply_symm_apply y).symm

/-- The only functor associated to the edge of a pointed map is the pushforward along it. -/
theorem eq_pushMap_of_isAssociatedFunctor {m k : ℕ} (α : FinPtd.of.{w} m ⟶ FinPtd.of k)
    {F : (fibre (proj L) (NFin.pt m) : SSet.{w}) ⟶ fibre (proj L) (NFin.pt k)}
    (hF : IsAssociatedFunctor (proj L) (nerve.edgeMk α) F) : F = pushMap α := by
  obtain ⟨Φ, ⟨e⟩, rfl⟩ := exists_iso_of_isAssociatedFunctor (index L) α (pushFunctor α)
    (pushTransformation α) (fibreIso m) (fibreIso_hom_ι m) (fibreIso k) (fibreIso_hom_ι k)
    (transformationFunctor_pushTransformation_comp_index α)
    (fun x => isCoCartesianEdge_toPush α x.mem) hF
  obtain rfl : Φ = pushFunctor α :=
    CategoryTheory.Functor.ext (fun x => Fibre.ext (funext fun b =>
      le_antisymm ((e.hom.app x).down b) ((e.inv.app x).down b)))
      (fun _ _ _ => Subsingleton.elim _ _)
  rfl

/-- Every tensor product takes two elements to their join. -/
theorem val_app_of_isTensorProduct
    {T : (underlying (proj L) : SSet.{w}) ⊗ (underlying (proj L) : SSet.{w}) ⟶
      (underlying (proj L) : SSet.{w})}
    (hT : (of (proj L)).IsTensorProduct T) (x y : (underlying (proj L) : SSet.{w}) _⦋0⦌) :
    val (T.app _ (x, y)) = val x ⊔ val y := by
  obtain ⟨F, G, hF, hG, h⟩ := hT
  have hFT : F = CartesianMonoidalCategory.lift (G 0) (G 1) ≫ T :=
    (cancel_mono (underlyingIso (L := L)).hom).1
    (eq_of_areNaturallyEquivalent_nerve
      (fun a b (e : a ≅ b) => le_antisymm (leOfHom e.hom) (leOfHom e.inv))
      (h.comp_right (underlyingIso (L := L)).hom))
  let z := (fibreIso 2).hom.app (op ⦋0⦌)
    (nerveEquiv.symm (⟨![val x, val y]⟩ : Fibre L 2))
  have hz : family z = ![val x, val y] := by
    have h0 : (fibreIso 2).inv.app (op ⦋0⦌) z = nerveEquiv.symm _ :=
      ((fibreIso (L := L) 2).app (op ⦋0⦌)).toEquiv.symm_apply_apply _
    unfold family
    rw [h0, Equiv.apply_symm_apply]
  have hGz : ∀ i, val ((G i).app _ z) = ![val x, val y] i := fun i => by
    rw [eq_pushMap_of_isAssociatedFunctor (FinPtd.rho 2 i) (hG i)]
    change family ((pushMap (FinPtd.rho.{w} 2 i)).app _ z) 0 = _
    rw [family_pushMap_app, hz]
    exact push_rho i _ 0
  have hT' : F.app _ z = T.app _ (x, y) := by
    rw [hFT, ← val_injective (hGz 0 : _ = val x), ← val_injective (hGz 1 : _ = val y)]
    rfl
  rw [← hT', eq_pushMap_of_isAssociatedFunctor (FinPtd.fold 2) hF]
  change family ((pushMap (FinPtd.fold.{w} 2)).app _ z) 0 = _
  rw [family_pushMap_app, hz]
  refine le_antisymm (push_le _ _ fun a _ => ?_)
    (sup_le (le_push (FinPtd.fold.{w} 2) ![val x, val y] (a := 0) (b := 0) rfl)
      (le_push (FinPtd.fold.{w} 2) ![val x, val y] (a := 1) (b := 0) rfl))
  fin_cases a
  exacts [le_sup_left, le_sup_right]

end

variable {L : Type} [SemilatticeSup L] [OrderBot L]

omit [OrderBot L] in
/-- A map taking the join with `a` preserves filtered colimits. -/
theorem preservesFilteredColimits_of_val_eq
    (G : (underlying (proj L) : SSet.{0}) ⟶ (underlying (proj L) : SSet.{0})) (a : L)
    (hG : ∀ c, val (G.app _ c) = a ⊔ val c) : PreservesFilteredColimits.{v} G := by
  intro K _ p c hfil hc
  let e := underlyingIso (L := L)
  rw [show G = e.hom ≫ (e.inv ≫ G ≫ e.hom) ≫ e.inv by simp]
  refine (mapsToColimit_of_isIso e.hom hc).comp fun c' hc' => MapsToColimit.comp ?_
    fun c'' hc'' => mapsToColimit_of_isIso e.inv hc''
  have hv : ∀ v : (nerve L) _⦋0⦌,
      nerveEquiv ((e.inv ≫ G ≫ e.hom).app _ v) = a ⊔ nerveEquiv v := fun v =>
    (nerveEquiv_underlyingIso_hom _).trans
      ((hG _).trans (congrArg (a ⊔ ·) (val_underlyingIso_inv v)))
  have h := (isColimitCocone_nerve_iff_isLUB _ c').1 hc'
  rw [mapsToColimit_nerve_iff_isLUB, hv]
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact (hv _).trans_le (sup_le_sup_left (h.1 ⟨k, rfl⟩) a)
  · obtain ⟨k₀⟩ := NerveCompact.nonempty_vertex hfil
    have hle : ∀ k, a ⊔ nerveEquiv ((p ≫ e.hom).app (op ⦋0⦌) k) ≤ b := fun k =>
      (hv _).symm.trans_le (hb ⟨k, rfl⟩)
    refine sup_le (le_sup_left.trans (hle k₀)) (h.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact le_sup_right.trans (hle k)

/-- Every tensor product preserves filtered colimits in each variable. -/
theorem preservesFilteredColimits_of_isTensorProduct
    {T : (underlying (proj L) : SSet.{0}) ⊗ (underlying (proj L) : SSet.{0}) ⟶
      (underlying (proj L) : SSet.{0})}
    (hT : (of (proj L)).IsTensorProduct T) (a : (underlying (proj L) : SSet.{0}) _⦋0⦌) :
    PreservesFilteredColimits.{v}
        (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const a) ≫ T) ∧
      PreservesFilteredColimits.{v} (CartesianMonoidalCategory.lift (SSet.const a) (𝟙 _) ≫ T) := by
  refine ⟨preservesFilteredColimits_of_val_eq _ (val a) fun c => ?_,
    preservesFilteredColimits_of_val_eq _ (val a) fun c => ?_⟩
  · exact (congrArg (fun v => val (T.app _ (c, v))) (const_app_vertex a c)).trans
      ((val_app_of_isTensorProduct hT c a).trans (sup_comm _ _))
  · exact (congrArg (fun v => val (T.app _ (v, c))) (const_app_vertex a c)).trans
      (val_app_of_isTensorProduct hT a c)

omit [OrderBot L] in
/-- The underlying functor of the map of families of a monotone map is the map of nerves. -/
theorem fibreMap_nerveMap_mapMonotone {L' : Type} [SemilatticeSup L'] (φ : L →o L')
    (h : nerveMap (mapMonotone φ) ≫ proj L' = proj L) :
    (underlyingIso (L := L)).symm.hom ≫ fibreMap (nerveMap (mapMonotone φ)) h (NFin.pt 1) =
      nerveMap φ.monotone.functor ≫ (underlyingIso (L := L')).symm.hom := by
  rw [← cancel_mono (underlyingIso (L := L')).hom]
  simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine nerve_hom_ext fun k => nerveEquiv.injective ?_
  refine (nerveEquiv_underlyingIso_hom _).trans ?_
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective k
  refine Eq.trans ?_ (congrArg φ (val_underlyingIso_inv (nerveEquiv.symm x)))
  let z := (underlyingIso (L := L)).inv.app (op ⦋0⦌) (nerveEquiv.symm x)
  have h₁ := nerveEquiv_coe_eq ((fibreMap (nerveMap (mapMonotone φ)) h (NFin.pt 1)).app _ z)
  have h₂ : (mapMonotone φ).obj (nerveEquiv z.1) =
      (⟨1, fun a => φ (family z a)⟩ : JoinFam L') := by
    rw [nerveEquiv_coe_eq z]
    rfl
  have h₃ := h₁.symm.trans h₂
  injection h₃ with _ h₄
  exact congrFun h₄ 0

end InfinityCat.JoinFam
