import Canon.InfinityCat.FibrewiseIndCompletion
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.BarTransports

/-!
# The bar construction of Ind-completions

Let a monoidal functor `A' ⟶ A` exhibit an Ind-completion of the underlying infinity-category, and
let `M' ⟶ M` and `N' ⟶ N` over it do so for infinity-categories on which `A'` and `A` act from the
right and from the left.  If tensor product and actions of the targets preserve small colimits in
each variable, the two-sided bar construction `M ×_A N` is the fibrewise Ind-completion of
`M' ×_A' N'`: over `[n]` both are products of `n + 2` factors.

See more: Lurie, *Higher algebra*, Proposition 4.8.1.3 and Corollary 4.8.1.14.

## Main results

* `FurtherTheorems.SmallTensor.isIndCompletion_fibreMap_monoidal`: the fibres of a monoidal functor.
* `FurtherTheorems.SmallTensor.isFibrewiseIndCompletion_bar`: the bar construction.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Cardinal Limits
open SSet hiding Homotopy PreservesFilteredColimits fibreMap

namespace FurtherTheorems.SmallTensor

open InfinityCat FoundationalLemmas.MonoidalTensor FurtherTheory.StableRelativeTensor

/-- Every vertex of `N(Δᵒᵖ)` is that of some `[n]`. -/
theorem exists_eq_pt (s : (NDelta.{u} 1) _⦋0⦌) : ∃ n : ℕ, s = NDelta.pt fun _ => ⦋n⦌ :=
  ⟨((nerveEquiv s).unop.shape 0).len, (nerveEquiv.symm_apply_apply _).symm.trans
    (congrArg (fun I => NDelta.pt.{u} I) (funext fun j => by rw [Subsingleton.elim j 0]; rfl))⟩

/-- Every edge of `N(Δᵒᵖ)` is that of a map of the simplex category. -/
theorem exists_eq_edgeOf {m n : ℕ}
    (g : Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋n⦌) (NDelta.pt fun _ : Fin 1 => ⦋m⦌)) :
    ∃ φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌, g = NDelta.edgeOf φ :=
  ⟨(nerve.homEquiv g).unop 0, nerve.homEquiv.injective (by
    refine Eq.trans ?_ (nerve.homEquiv.apply_symm_apply _).symm
    refine Quiver.Hom.unop_inj (funext fun j => ?_)
    rw [Subsingleton.elim j 0]
    rfl)⟩

section Monoidal

variable {A A' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {p' : A' ⟶ NDelta.{u} 1} {a : A' ⟶ A}

/-- A monoidal functor that exhibits an Ind-completion of the underlying infinity-category does so
on every fibre. -/
theorem isIndCompletion_fibreMap_monoidal (hp : IsDeltaMonoidal 1 p) (hp' : IsDeltaMonoidal 1 p')
    (ha : IsMonoidalFunctor p' p a)
    (hA : IsIndCompletion.{w} (fibreMap a ha.1 (NDelta.pt fun _ => ⦋1⦌))) (n : ℕ) :
    IsIndCompletion.{w} (fibreMap a ha.1 (NDelta.pt fun _ => ⦋n⦌)) := by
  obtain ⟨F, hF, hFE⟩ := hp.segal fun _ => ⦋n⦌
  obtain ⟨F', hF', hFE'⟩ := hp'.segal fun _ => ⦋n⦌
  have := hp.isCoCartesianFibration.1
  let a₁ := fun _ : DeltaN.Cell fun _ : Fin 1 => ⦋n⦌ => fibreMap a ha.1 (NDelta.corolla.{u} 1)
  have hprod : IsIndCompletion.{w} (Limits.Pi.map a₁) :=
    IsIndCompletion.fan (productIsProduct _) (productIsProduct _) (fun _ => hA)
      fun j => Pi.map_π a₁ j
  refine isIndCompletion_of_square hprod hFE' hFE ?_
  have e₁ : fibreMap a ha.1 (NDelta.pt fun _ => ⦋n⦌) ≫ Pi.lift F =
      Pi.lift fun j => fibreMap a ha.1 (NDelta.pt fun _ => ⦋n⦌) ≫ F j :=
    Pi.hom_ext _ _ fun j => by simp
  have e₂ : Pi.lift F' ≫ Limits.Pi.map a₁ = Pi.lift fun j => F' j ≫ a₁ j :=
    Pi.hom_ext _ _ fun j => by simp
  rw [e₁, e₂]
  exact AreNaturallyEquivalent.pi_lift fun j => IsAssociatedFunctor.areNaturallyEquivalent_fibreMap
    hp.isCoCartesianFibration a ha.1 ha.2 (hF' j) (hF j)

end Monoidal

/-- Restrictions to fibres of the two ways round a square agree. -/
theorem fibreMap_comp_eq {X Y Y' Z S : SSet.{u}} {pX : X ⟶ S} {pY : Y ⟶ S} {pY' : Y' ⟶ S}
    {pZ : Z ⟶ S} {F : X ⟶ Y} {G : Y ⟶ Z} {F' : X ⟶ Y'} {G' : Y' ⟶ Z} (hF : F ≫ pY = pX)
    (hG : G ≫ pZ = pY) (hF' : F' ≫ pY' = pX) (hG' : G' ≫ pZ = pY') (h : F ≫ G = F' ≫ G')
    (s : S _⦋0⦌) : fibreMap F hF s ≫ fibreMap G hG s = fibreMap F' hF' s ≫ fibreMap G' hG' s := by
  simp only [← cancel_mono (fibre pZ s).ι, fibreMap, Category.assoc, Subcomplex.lift_ι,
    Subcomplex.lift_ι_assoc, h]

section Bar

variable {A A' M M' N N' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {p' : A' ⟶ NDelta.{u} 1} {r : M ⟶ A}
  {l : N ⟶ A} {r' : M' ⟶ A'} {l' : N' ⟶ A'} {a : A' ⟶ A} {m : M' ⟶ M} {n : N' ⟶ N}

/-- The map of bar constructions lies over `N(Δᵒᵖ)`. -/
theorem map_comp_barToBase (ha : a ≫ p = p') (hm : m ≫ r = r' ≫ a) (hn : n ≫ l = l' ≫ a) :
    pullback.map r' l' r l m n a hm.symm hn.symm ≫ barToBase p r l = barToBase p' r' l' := by
  rw [barToBase, barToBase, pullback.lift_fst_assoc, Category.assoc, reassoc_of% hm, ha]

/-- Functors on the underlying infinity-categories that exhibit Ind-completions do so on the fibres
of the bar constructions. -/
theorem isIndCompletion_fibreMap_bar (hr : IsLeftTensored (reversedMonoidal p) r)
    (hl : IsLeftTensored p l) (hr' : IsLeftTensored (reversedMonoidal p') r')
    (hl' : IsLeftTensored p' l') (ha : IsMonoidalFunctor p' p a) (hm : m ≫ r = r' ≫ a)
    (hn : n ≫ l = l' ≫ a) (hm' : m ≫ r ≫ p = r' ≫ p') (hn' : n ≫ l ≫ p = l' ≫ p')
    (hmc : ∀ e : M' _⦋1⦌, IsCoCartesianEdge (r' ≫ p') e → IsCoCartesianEdge (r ≫ p) (m.app _ e))
    (hnc : ∀ e : N' _⦋1⦌, IsCoCartesianEdge (l' ≫ p') e → IsCoCartesianEdge (l ≫ p) (n.app _ e))
    (hA : IsIndCompletion.{w} (fibreMap a ha.1 (NDelta.pt fun _ => ⦋1⦌)))
    (hM : IsIndCompletion.{w} (fibreMap m hm' (NDelta.pt fun _ => ⦋0⦌)))
    (hN : IsIndCompletion.{w} (fibreMap n hn' (NDelta.pt fun _ => ⦋0⦌))) (k : ℕ) :
    IsIndCompletion.{w} (fibreMap (pullback.map r' l' r l m n a hm.symm hn.symm)
      (map_comp_barToBase ha.1 hm hn) (NDelta.pt fun _ => ⦋k⦌)) := by
  have hqr := FurtherTheory.RightTensored.isCoCartesianFibration hr
  have hql := hl.isCoCartesianFibration
  obtain ⟨R, hR⟩ := hqr.exists_isAssociatedFunctor (vertexEdge.{u} k 0)
  obtain ⟨L, hL⟩ := hql.exists_isAssociatedFunctor (vertexEdge.{u} k (Fin.last k))
  obtain ⟨R', hR'⟩ := (FurtherTheory.RightTensored.isCoCartesianFibration hr'
    ).exists_isAssociatedFunctor (vertexEdge.{u} k 0)
  obtain ⟨L', hL'⟩ := hl'.isCoCartesianFibration.exists_isAssociatedFunctor
    (vertexEdge.{u} k (Fin.last k))
  refine isIndCompletion_of_square (isIndCompletion_tensorHom (isIndCompletion_tensorHom
    (isIndCompletion_fibreMap_monoidal hl.isDeltaMonoidal hl'.isDeltaMonoidal ha hA k) hM) hN)
    (isEquivalence_barParts hr' hl' k hR' hL') (isEquivalence_barParts hr hl k hR hL) ?_
  rw [comp_lift, comp_lift, lift_map, lift_map]
  have s₁ : fibreMap (pullback.map r' l' r l m n a hm.symm hn.symm)
      (map_comp_barToBase ha.1 hm hn) (NDelta.pt fun _ => ⦋k⦌) ≫ middlePart p r l k =
        middlePart p' r' l' k ≫ fibreMap a ha.1 (NDelta.pt fun _ => ⦋k⦌) :=
    fibreMap_comp_eq _ (Category.assoc _ _ _) (Category.assoc _ _ _) ha.1
      (by rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, hm]) _
  have s₂ : fibreMap (pullback.map r' l' r l m n a hm.symm hn.symm)
      (map_comp_barToBase ha.1 hm hn) (NDelta.pt fun _ => ⦋k⦌) ≫ rightPart p r l k =
        rightPart p' r' l' k ≫ fibreMap m hm' (NDelta.pt fun _ => ⦋k⦌) :=
    fibreMap_comp_eq _ rfl rfl hm' (pullback.lift_fst _ _ _) _
  have s₃ : fibreMap (pullback.map r' l' r l m n a hm.symm hn.symm)
      (map_comp_barToBase ha.1 hm hn) (NDelta.pt fun _ => ⦋k⦌) ≫ leftPart p r l k =
        leftPart p' r' l' k ≫ fibreMap n hn' (NDelta.pt fun _ => ⦋k⦌) :=
    fibreMap_comp_eq _ (snd_comp_eq_barToBase p r l) (snd_comp_eq_barToBase p' r' l') hn'
      (pullback.lift_snd _ _ _) _
  refine AreNaturallyEquivalent.prod_lift (AreNaturallyEquivalent.prod_lift ?_ ?_) ?_
  · rw [s₁]
    exact areNaturallyEquivalent_refl _
  · rw [reassoc_of% s₂, Category.assoc]
    exact (IsAssociatedFunctor.areNaturallyEquivalent_fibreMap hqr m hm' hmc hR' hR).comp_left _
  · rw [reassoc_of% s₃, Category.assoc]
    exact (IsAssociatedFunctor.areNaturallyEquivalent_fibreMap hql n hn' hnc hL' hL).comp_left _

end Bar

/-- **The bar construction of Ind-completions.**  If tensored infinity-categories with small
colimits, preserved in each variable, are Ind-completions of others, then so is, fibrewise, their
two-sided bar construction. -/
theorem isFibrewiseIndCompletion_bar {A A' M M' N N' : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1}
    {p' : A' ⟶ NDelta.{w + 1} 1} {r : M ⟶ A} {l : N ⟶ A} {r' : M' ⟶ A'} {l' : N' ⟶ A'}
    (hr : FurtherTheory.IsCocontinuouslyTensored.{w} (reversedMonoidal p) r)
    (hl : FurtherTheory.IsCocontinuouslyTensored.{w} p l)
    (hr' : IsLeftTensored (reversedMonoidal p') r') (hl' : IsLeftTensored p' l')
    {a : A' ⟶ A} {m : M' ⟶ M} {n : N' ⟶ N} (ha : IsMonoidalFunctor p' p a)
    (hm : m ≫ r = r' ≫ a) (hn : n ≫ l = l' ≫ a)
    (hmc : ∀ e : M' _⦋1⦌, IsCoCartesianEdge (r' ≫ p') e → IsCoCartesianEdge (r ≫ p) (m.app _ e))
    (hnc : ∀ e : N' _⦋1⦌, IsCoCartesianEdge (l' ≫ p') e → IsCoCartesianEdge (l ≫ p) (n.app _ e))
    (hA : IsIndCompletion.{w} (fibreMap a ha.1 (NDelta.pt fun _ => ⦋1⦌)))
    (hM : IsIndCompletion.{w} (fibreMap (p := r' ≫ p') (q := r ≫ p) m
      (by rw [← Category.assoc, hm, Category.assoc, ha.1]) (NDelta.pt fun _ => ⦋0⦌)))
    (hN : IsIndCompletion.{w} (fibreMap (p := l' ≫ p') (q := l ≫ p) n
      (by rw [← Category.assoc, hn, Category.assoc, ha.1]) (NDelta.pt fun _ => ⦋0⦌))) :
    IsFibrewiseIndCompletion.{w} (barToBase p' r' l') (barToBase p r l)
      (pullback.map r' l' r l m n a hm.symm hn.symm) := by
  obtain ⟨hbar', hcomp'⟩ := isCoCartesianFibration_and_components
    hl'.isDeltaMonoidal.isCoCartesianFibration
    (FurtherTheory.RightTensored.isCoCartesianFibration hr') hl'.isCoCartesianFibration
    (FurtherTheory.RightTensored.isCoCartesianEdge_map hr') hl'.isCoCartesianEdge_map
    hl'.isIsofibration
  have hp := hl.tensored.isDeltaMonoidal.isCoCartesianFibration
  have hlc := hl.tensored.isCoCartesianEdge_map
  have hbar := (isCoCartesianFibration_and_components hp
    (FurtherTheory.RightTensored.isCoCartesianFibration hr.tensored)
    hl.tensored.isCoCartesianFibration
    (FurtherTheory.RightTensored.isCoCartesianEdge_map hr.tensored) hlc
    hl.tensored.isIsofibration).1
  refine ⟨hbar', hbar, fun e he => ?_, ⟨map_comp_barToBase ha.1 hm hn, fun s => ?_⟩,
    fun s t f F hF => ?_⟩
  · have : InnerFibration l := hl.tensored.isIsofibration.2.2.1
    have h₁ : IsCoCartesianEdge (r ≫ p)
        ((pullback.map r' l' r l m n a hm.symm hn.symm ≫ pullback.fst r l).app _ e) := by
      rw [pullback.lift_fst]
      exact hmc _ (hcomp' e he).1
    have h₂ : IsCoCartesianEdge (l ≫ p)
        ((pullback.map r' l' r l m n a hm.symm hn.symm ≫ pullback.snd r l).app _ e) := by
      rw [pullback.lift_snd]
      exact hnc _ (hcomp' e he).2
    exact isCoCartesianEdge_fibreProduct (IsPullback.of_hasPullback r l).flip rfl hp.1 hlc h₂ h₁
  · obtain ⟨k, rfl⟩ := exists_eq_pt s
    exact isIndCompletion_fibreMap_bar hr.tensored hl.tensored hr' hl' ha hm hn _ _ hmc hnc hA hM hN
      k
  · obtain ⟨i, rfl⟩ := exists_eq_pt s
    obtain ⟨j, rfl⟩ := exists_eq_pt t
    obtain ⟨φ, rfl⟩ := exists_eq_edgeOf f
    exact preservesFilteredColimits_bar hr hl φ hF

end FurtherTheorems.SmallTensor
