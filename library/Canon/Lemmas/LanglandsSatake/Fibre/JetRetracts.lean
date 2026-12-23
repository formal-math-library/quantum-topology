import Canon.Lemmas.LanglandsSatake.Fibre.JetActionClasses

/-!
# Invariance and retracts

An isomorphism `a^* K ≅ p^* K` natural in the endomorphisms of `K` gives one for every retract of
`K`, compatible with the inclusion and with the cocycle of an action when the first has it.  So
invariance on classes holds for `K` when it holds for retracts whose inclusions together reach
every class.

## Main results

* `LanglandsSatake.PullbackSystem.exists_retract_iso`
* `LanglandsSatake.PullbackSystem.actClasses_eq_of_retracts`
-/

noncomputable section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

namespace PullbackSystem

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] (Φ : PullbackSystem M)
  [hc : ∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (K : M W),
    IsIso ((Φ.compMap g f h e).app K)]
  {Z Z₂ X : V} {a p : Z ⟶ X} {K K' : M X} {A B P : Z₂ ⟶ X} {m n q : Z₂ ⟶ Z}
  (hma : m ≫ a = A) (hna : n ≫ a = A) (hnp : n ≫ p = B) (hqa : q ≫ a = B) (hqp : q ≫ p = P)
  (hmp : m ≫ p = P)

include hc in
/-- **A retract of a module with an invariance has one**, compatible with the inclusion and with
the cocycle of an action. -/
theorem exists_retract_iso (i : (Φ.pull a).obj K ≅ (Φ.pull p).obj K) (r : Retract K' K)
    (he : (Φ.pull a).map (r.r ≫ r.i) ≫ i.hom = i.hom ≫ (Φ.pull p).map (r.r ≫ r.i))
    (hcoc : Φ.pulledHom m hma hmp i.hom =
      Φ.pulledHom n hna hnp i.hom ≫ Φ.pulledHom q hqa hqp i.hom) :
    ∃ i' : (Φ.pull a).obj K' ≅ (Φ.pull p).obj K',
      Φ.pulledHom m hma hmp i'.hom =
        Φ.pulledHom n hna hnp i'.hom ≫ Φ.pulledHom q hqa hqp i'.hom ∧
      (Φ.pull a).map r.i ≫ i.hom = i'.hom ≫ (Φ.pull p).map r.i := by
  have he' : i.inv ≫ (Φ.pull a).map (r.r ≫ r.i) = (Φ.pull p).map (r.r ≫ r.i) ≫ i.inv := by
    rw [← cancel_epi i.hom, Iso.hom_inv_id_assoc, ← reassoc_of% he, Iso.hom_inv_id,
      Category.comp_id]
  let i' : (Φ.pull a).obj K' ≅ (Φ.pull p).obj K' :=
    { hom := (Φ.pull a).map r.i ≫ i.hom ≫ (Φ.pull p).map r.r
      inv := (Φ.pull p).map r.i ≫ i.inv ≫ (Φ.pull a).map r.r
      hom_inv_id := by
        simp only [Category.assoc]
        rw [← Functor.map_comp_assoc, ← reassoc_of% he, Iso.hom_inv_id_assoc]
        simp only [← Functor.map_comp, Category.assoc, r.retract, Category.comp_id,
          CategoryTheory.Functor.map_id]
      inv_hom_id := by
        simp only [Category.assoc]
        rw [← Functor.map_comp_assoc, reassoc_of% he', Iso.inv_hom_id_assoc]
        simp only [← Functor.map_comp, Category.assoc, r.retract, Category.comp_id,
          CategoryTheory.Functor.map_id] }
  have hincl : (Φ.pull a).map r.i ≫ i.hom = i'.hom ≫ (Φ.pull p).map r.i := by
    change _ = ((Φ.pull a).map r.i ≫ i.hom ≫ (Φ.pull p).map r.r) ≫ _
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← he, ← Functor.map_comp_assoc,
      r.retract_assoc]
  have hpulled : ∀ {g : Z₂ ⟶ Z} {A B : Z₂ ⟶ X} (hA : g ≫ a = A) (hB : g ≫ p = B),
      Φ.pulledHom g hA hB i'.hom =
        (Φ.pull A).map r.i ≫ Φ.pulledHom g hA hB i.hom ≫ (Φ.pull B).map r.r := by
    intro g A B hA hB
    change Φ.pulledHom g hA hB ((Φ.pull a).map r.i ≫ i.hom ≫ (Φ.pull p).map r.r) = _
    rw [Φ.pulledHom_comp (hB := hA) hB, Φ.pulledHom_comp (hB := hB) hB, pulledHom_map,
      pulledHom_map]
  have hleft : ∀ {g : Z₂ ⟶ Z} {A B : Z₂ ⟶ X} (hA : g ≫ a = A) (hB : g ≫ p = B),
      (Φ.pull A).map r.i ≫ Φ.pulledHom g hA hB i.hom =
        Φ.pulledHom g hA hB i'.hom ≫ (Φ.pull B).map r.i := by
    intro g A B hA hB
    rw [← Φ.pulledHom_map (g := g) (hA' := hA), ← Φ.pulledHom_map (g := g) (hA' := hB),
      ← Φ.pulledHom_comp (hB := hA) hB, ← Φ.pulledHom_comp (hB := hB) hB, hincl]
  refine ⟨i', ?_, hincl⟩
  rw [hpulled hma hmp, hcoc, Category.assoc, reassoc_of% hleft hna hnp, hpulled hqa hqp]

variable [∀ P, HasExt.{w} (M P)] {pt : V} {O : M pt} {t : X ⟶ pt} {tZ : Z ⟶ pt}

omit hc in
/-- **Invariance on classes from retracts.** If invariance holds for the retracts `K' n` and
every class of `K` is the sum of classes coming from them, it holds for `K`. -/
theorem actClasses_eq_of_retracts [∀ P, EnoughInjectives (M P)] (hat : a ≫ t = tZ)
    (hpt : p ≫ t = tZ) (i : (Φ.pull a).obj K ⟶ (Φ.pull p).obj K) {ι : Type*} (s : Finset ι)
    {K' : ι → M X} (r : ∀ n, Retract (K' n) K) (hsum : ∑ n ∈ s, (r n).r ≫ (r n).i = 𝟙 K)
    (i' : ∀ n, (Φ.pull a).obj (K' n) ⟶ (Φ.pull p).obj (K' n))
    (hcomp : ∀ n, (Φ.pull a).map (r n).i ≫ i = i' n ≫ (Φ.pull p).map (r n).i)
    (h : ∀ n (z : ∀ j, Ext.{w} ((Φ.pull t).obj O) (K' n) j),
      Φ.actClasses O a t tZ hat (gradedOf (i' n)) z =
        Φ.actClasses O p t tZ hpt (gradedOf (𝟙 _)) z)
    (y : ∀ j, Ext.{w} ((Φ.pull t).obj O) K j) :
    Φ.actClasses O a t tZ hat (gradedOf i) y = Φ.actClasses O p t tZ hpt (gradedOf (𝟙 _)) y := by
  have hy : y = ∑ n ∈ s, gradedPost (gradedPost y (r n).r) (r n).i := by
    funext j
    simp only [gradedPost_gradedPost, Finset.sum_apply, gradedPost]
    have hmk : ∑ n ∈ s, Ext.mk₀ ((r n).r ≫ (r n).i) = Ext.mk₀ (𝟙 K) :=
      ((map_sum Ext.addEquiv₀.symm (fun n => (r n).r ≫ (r n).i) s).symm).trans
        (congrArg Ext.mk₀ hsum)
    rw [← comp_finset_sum, hmk, Ext.comp_mk₀_id]
  let A : (∀ j, Ext.{w} ((Φ.pull t).obj O) K j) →+ ∀ j, Ext.{w} ((Φ.pull tZ).obj O)
      ((Φ.pull p).obj K) j :=
    AddMonoidHom.mk' (fun z => Φ.actClasses O a t tZ hat (gradedOf i) z -
      Φ.actClasses O p t tZ hpt (gradedOf (𝟙 _)) z) fun z z' => by
      funext j
      simp [actClasses, gradedComp_gradedOf, gradedPost, gradedPre, gradedMap,
        Ext.mapExactFunctor_add]
      abel
  refine sub_eq_zero.1 ?_
  change A y = 0
  rw [hy, map_sum]
  refine Finset.sum_eq_zero fun n _ => sub_eq_zero.2 ?_
  generalize gradedPost y (r n).r = z
  rw [Φ.actClasses_gradedPost, Φ.actClasses_gradedPost, gradedPre_gradedOf, gradedPre_gradedOf,
    hcomp n, Category.comp_id]
  have key : ∀ {u : Z ⟶ X} (hu : u ≫ t = tZ) (f : (Φ.pull u).obj (K' n) ⟶ (Φ.pull p).obj (K' n))
      (z : ∀ j, Ext.{w} ((Φ.pull t).obj O) (K' n) j),
      Φ.actClasses O u t tZ hu (gradedOf (f ≫ (Φ.pull p).map (r n).i)) z =
        gradedPost (Φ.actClasses O u t tZ hu (gradedOf f) z) ((Φ.pull p).map (r n).i) := by
    intro u hu f z
    rw [Φ.gradedPost_actClasses, ← gradedComp_gradedOf, gradedOf_gradedComp, gradedPre_gradedOf]
  rw [key hat, h n, ← key hpt, Category.id_comp]

end PullbackSystem

end LanglandsSatake

end
