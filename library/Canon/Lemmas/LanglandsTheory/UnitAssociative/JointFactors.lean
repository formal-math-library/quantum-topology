import Canon.Lemmas.LanglandsTheory.UnitAssociative.HomologyTensorTransfer
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SlotTensor

/-!
# Injectivity of moves that factor through tensor products on homology

Suppose that on classes a map of tuples is a tensor product on homology followed by a map `φ`.
Where `φ` is injective it kills no tuple of non-zero classes, and two such maps into one target are
jointly injective in a degree in which a class of the first meets the image of the second only
when it is zero.  This is how injectivity of sections in the top degree of a push gives the
injectivity of the moves of a perverse family.

## Main results

* `LanglandsTheory.isSlotInjective_of_factor`;
* `LanglandsTheory.isJointlyInjective_of_factors`.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Koszul CommDGAlgCat

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {A A' B B' C Q Q' : ModuleTuple.{u} k}

/-- Over a field a tuple of cycles with zero value under a tensor product on homology has a
boundary among the inputs. -/
theorem IsHomologyTensor.exists_mem_boundaries {F : A ⟶ Q} {q : Fin Q.index.card}
    (hF : IsHomologyTensor F q) (hA : IsField A.alg.zeroHomology)
    {e : Fin A.index.card → ℤ} (x : ∀ c, (A.obj c).cycles (e c))
    (h : classValue F q (fun c => QuotientAddGroup.mk (x c)) = 0) :
    ∃ c ∈ fibre F.indexHom q, (x c).1 ∈ (A.obj c).boundaries (e c) :=
  hF.isSlotInjective hA e x (AddSubgroup.mem_addSubgroupOf.1
    ((QuotientAddGroup.eq_zero_iff _).1 ((classValue_mk F q x).symm.trans h)))

/-- **A move that is a tensor product followed by an injective map is slot injective.** -/
theorem isSlotInjective_of_factor {G : A ⟶ B} {j : Fin B.index.card} {F : A ⟶ Q}
    {q : Fin Q.index.card} (hfib : fibre F.indexHom q = fibre G.indexHom j)
    (hF : IsHomologyTensor F q) (hA : IsField A.alg.zeroHomology)
    (φ : ∀ n, (Q.obj q).homology n →+ (B.obj j).homology n) {e : Fin A.index.card → ℤ}
    (hφ : ∀ ξ : ∀ c, (A.obj c).homology (e c),
      (⟨_, classValue G j ξ⟩ : Σ n, (B.obj j).homology n) = ⟨_, φ _ (classValue F q ξ)⟩)
    (hinj : ∀ u, φ (∑ c ∈ fibre F.indexHom q, e c) u = 0 → u = 0) :
    IsSlotInjective G j e := by
  intro x hx
  have h0 : classValue G j (fun c => QuotientAddGroup.mk (x c)) = 0 := by
    rw [classValue_mk]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 hx)
  have h := (congrArg (fun u : Σ n, (B.obj j).homology n => u.2 = 0) (hφ _)).mp h0
  exact hfib ▸ hF.exists_mem_boundaries hA x (hinj _ h)

/-- **Two moves that are tensor products followed by jointly injective maps are jointly
injective.** -/
theorem isJointlyInjective_of_factors {G : A ⟶ B} {G' : A' ⟶ B'} {R : B ⟶ C} {R' : B' ⟶ C}
    {l : Fin C.index.card} {j : Fin B.index.card} {j' : Fin B'.index.card}
    (hR : fibre R.indexHom l = {j}) (hR' : fibre R'.indexHom l = {j'})
    {F : A ⟶ Q} {q : Fin Q.index.card} {F' : A' ⟶ Q'} {q' : Fin Q'.index.card}
    (hfib : fibre F.indexHom q = fibre G.indexHom j)
    (hF : IsHomologyTensor F q) (hA : IsField A.alg.zeroHomology)
    (φ : ∀ n, (Q.obj q).homology n →+ (C.obj l).homology n)
    (φ' : ∀ n, (Q'.obj q').homology n →+ (C.obj l).homology n)
    {e : Fin A.index.card → ℤ} {e' : Fin A'.index.card → ℤ}
    (hφ : ∀ ξ : ∀ c, (A.obj c).homology (e c),
      (⟨_, unaryClass R l hR _ (classValue G j ξ)⟩ : Σ n, (C.obj l).homology n) =
        ⟨_, φ _ (classValue F q ξ)⟩)
    (hφ' : ∀ ξ : ∀ c, (A'.obj c).homology (e' c),
      (⟨_, unaryClass R' l hR' _ (classValue G' j' ξ)⟩ : Σ n, (C.obj l).homology n) =
        ⟨_, φ' _ (classValue F' q' ξ)⟩)
    (hinj : ∀ u u', φ (∑ c ∈ fibre F.indexHom q, e c) u = φ' _ u' → u = 0) :
    IsJointlyInjective G G' hR hR' e e' := by
  intro x x' hn hx
  have key : ∀ (N : ℤ) (u : (Q.obj q).homology (∑ c ∈ fibre F.indexHom q, e c))
      (u' : (Q'.obj q').homology N),
      (⟨_, φ _ u⟩ : Σ n, (C.obj l).homology n) = ⟨N, φ' N u'⟩ → u = 0 := by
    intro N u u' h
    obtain rfl : N = ∑ c ∈ fibre F.indexHom q, e c := (congrArg Sigma.fst h).symm
    exact hinj u u' (sigma_mk_injective h)
  refine hfib ▸ hF.exists_mem_boundaries hA x (key _ _
    (classValue F' q' fun c => QuotientAddGroup.mk (x' c)) ?_)
  refine ((hφ fun c => QuotientAddGroup.mk (x c)).symm.trans (Eq.trans ?_
    (hφ' fun c => QuotientAddGroup.mk (x' c))))
  rw [classValue_mk, classValue_mk, unaryClass_mk, unaryClass_mk]
  have h : ∀ {D : ModuleTuple.{u} k} (T : D ⟶ C) {i : Fin D.index.card}
      (hi : fibre T.indexHom l = {i}) {n : ℤ} (z : (D.obj i).cycles n),
      (T.maps l).toFun (cycleTuple (singleCycle i z)) = positionHom T hi z.1 :=
    fun T i hi n z => (positionHom_spec T hi _).trans
      (congrArg (positionHom T hi) (by simp [singleCycle]))
  have hmem' : positionHom R' hR' ((G'.maps j').toFun (cycleTuple x')) ∈
      (C.obj l).cycles (∑ c ∈ fibre G.indexHom j, e c) :=
    positionHom_mem_cycles R' hR' (hn.symm ▸ toFun_mem_cycles G' j' x')
  refine ((apply_mk_congr (fun n z => (⟨n, z⟩ : Σ n, (C.obj l).homology n)) rfl
    (h R hR _) _ (positionHom_mem_cycles R hR (toFun_mem_cycles G j x))).trans
    (congrArg (Sigma.mk _) (sub_eq_zero.1 ?_))).trans
      (apply_mk_congr (fun n z => (⟨n, z⟩ : Σ n, (C.obj l).homology n)) hn.symm
        (h R' hR' _) _ hmem').symm
  rw [← QuotientAddGroup.mk_sub]
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 hx)

end LanglandsTheory

end
