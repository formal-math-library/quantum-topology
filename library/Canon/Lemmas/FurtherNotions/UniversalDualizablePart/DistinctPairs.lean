/-
A Γ-set with one element at ⟨1⟩ that is not special.
-/
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.GammaSetMonoid
import Canon.Lemmas.FurtherTheory.FdPartExamples
import Canon.Lemmas.HigherCat.DiscreteObject
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.HigherCat.PiComponents

/-!
# Pairs of different elements

The pairs of different elements of a finite set, with one more element for the pairs that
degenerate, form a `Γ`-set.  Its values at `⟨0⟩` and `⟨1⟩` are points, so that as a `Γ`-object in
(∞,n)-categories it has duals.  Every symmetric monoidal (∞,n)-category has at most one map to it.

## Main definitions

* `FurtherNotions.DistinctPairs.pairs`: this `Γ`-set.

## Main results

* `FurtherNotions.DistinctPairs.hasDuals`
* `FurtherNotions.DistinctPairs.subsingleton_hom`
-/

open CategoryTheory CobordismGeneral HigherCat Limits Opposite Simplicial

namespace FurtherNotions.DistinctPairs

/-- A pair of elements of `⟨m⟩` is degenerate if it contains the base point or if its elements are
equal. -/
abbrev IsDegenerate {m : ℕ} (p : Fin (m + 1) × Fin (m + 1)) : Prop :=
  p.1 = 0 ∨ p.2 = 0 ∨ p.1 = p.2

/-- Pointed maps keep pairs degenerate. -/
theorem IsDegenerate.map {m k : ℕ} {f : Fin (m + 1) → Fin (k + 1)} (hf : f 0 = 0)
    {p : Fin (m + 1) × Fin (m + 1)} (h : IsDegenerate p) : IsDegenerate (Prod.map f f p) :=
  h.imp (fun h => (congrArg f h).trans hf) (.imp (fun h => (congrArg f h).trans hf) (congrArg f))

/-- The degenerate pairs are identified with each other. -/
abbrev rel (m : ℕ) (p q : Fin (m + 1) × Fin (m + 1)) : Prop :=
  IsDegenerate p ∧ IsDegenerate q

/-- The `Γ`-set of the pairs of different elements, and one more element. -/
def pairs : SegalGamma ⥤ Type where
  obj m := Quot (rel m)
  map f := ↾Quot.map (Prod.map f.hom.toFun f.hom.toFun) fun _ _ h =>
    ⟨h.1.map f.hom.map_point, h.2.map f.hom.map_point⟩
  map_id m := by
    ext q
    induction q using Quot.ind with | _ a
    rfl
  map_comp f g := by
    ext q
    induction q using Quot.ind with | _ a
    rfl

/-- Other pairs are not identified. -/
theorem eq_of_mk_eq {m : ℕ} {p q : Fin (m + 1) × Fin (m + 1)} (hp : ¬ IsDegenerate p)
    (h : Quot.mk (rel m) q = Quot.mk (rel m) p) : q = p :=
  (congrArg (Quot.lift (· = p) fun _ _ h => propext
    ⟨fun e => (hp (e ▸ h.1)).elim, fun e => (hp (e ▸ h.2)).elim⟩) h).mpr rfl

/-- There is one element at `⟨0⟩` and at `⟨1⟩`. -/
theorem subsingleton_pairs {m : ℕ} (hm : m ≤ 1) : Subsingleton (pairs.obj m) :=
  ⟨fun p q => Quot.induction_on₂ p q fun a b => Quot.sound (by
    interval_cases m <;> revert a b <;> decide)⟩

/-- Special `Γ`-sets have only the constant map to this one. -/
theorem app_eq {S : SegalGamma ⥤ Type}
    (hS : ∀ m, Function.Bijective (GammaSetMonoid.components S m)) (g : S ⟶ pairs) {m : ℕ}
    (t : S.obj m) : g.app m t = Quot.mk (rel m) (0, 0) := by
  obtain ⟨⟨p, q⟩, hpq⟩ := Quot.exists_rep (g.app m t)
  by_cases hd : IsDegenerate (p, q)
  · exact hpq.symm.trans (Quot.sound ⟨hd, .inl rfl⟩)
  obtain ⟨hp, hq, hne⟩ := not_or.1 hd |>.imp_right not_or.1
  exfalso
  -- the image at `⟨2⟩`
  let φ : @Quiver.Hom SegalGamma _ m (2 : ℕ) := InducedCategory.homMk
    { toFun := fun i => (if i = p then 1 else if i = q then 2 else 0 : Fin 3)
      map_point := (if_neg (Ne.symm hp)).trans (if_neg (Ne.symm hq)) }
  have h2 : g.app (2 : ℕ) (S.map φ t) = Quot.mk (rel 2) (1, 2) := by
    rw [NatTrans.naturality_apply g φ t, ← hpq]
    exact congrArg (Quot.mk (rel 2)) (Prod.ext (if_pos rfl)
      ((if_neg (Ne.symm hne)).trans (if_pos rfl)))
  -- an element at `⟨3⟩` with its second component twice
  let a := GammaSetMonoid.components S 2 (S.map φ t)
  obtain ⟨z, hz⟩ := (hS 3).2 ![a 0, a 1, a 1]
  obtain ⟨⟨u, v⟩, huv⟩ := Quot.exists_rep (g.app (3 : ℕ) z)
  have drop (f : Fin 3 → Fin 3) (k : Fin 2 → Fin 3) (hk : ![a 0, a 1, a 1] ∘ k = a)
      (h : ∀ i j, ((Fin.cases 0 f : Fin 4 → Fin 3) j).val = i.succ.val ↔
        j.val = (k i).succ.val) : (Fin.cases 0 f : Fin 4 → Fin 3) v = 2 := by
    have h3 : S.map (SegalGamma.ofFun f) z = S.map φ t := (hS 2).1 <| funext fun i => by
      refine Eq.trans ?_ ((congrFun hz (k i)).trans (congrFun hk i))
      rw [GammaSetMonoid.components, ← Functor.map_comp_apply]
      exact congrArg (S.map · z) (SegalGamma.hom_ext fun j => if_congr (h i j) rfl rfl)
    rw [← h3, NatTrans.naturality_apply g, ← huv] at h2
    exact congrArg Prod.snd (eq_of_mk_eq (by decide) h2)
  exact (by decide : ∀ v : Fin 4, (Fin.cases 0 ![1, 2, 0] v : Fin 3) = 2 →
    (Fin.cases 0 ![1, 0, 2] v : Fin 3) ≠ 2) v
      (drop ![1, 2, 0] ![0, 1] (funext fun i => by fin_cases i <;> rfl) (by decide))
      (drop ![1, 0, 2] ![0, 2] (funext fun i => by fin_cases i <;> rfl) (by decide))

/-- The components of a finite product are the tuples of components. -/
theorem bijective_mapπ₀_pi {ι : Type} [Finite ι] (F : ι → SSet.{0}) :
    Function.Bijective fun (c : SSet.π₀ (∏ᶜ F)) i => SSet.mapπ₀ (Pi.π F i) c := by
  constructor
  · intro c d h
    obtain ⟨a, rfl⟩ := c.mk_surjective
    obtain ⟨b, rfl⟩ := d.mk_surjective
    exact π₀_mk_eq_of_forall_pi_π (congrFun h)
  · intro c
    choose v hv using fun i => (c i).mk_surjective
    refine ⟨.mk (SSet.yonedaEquiv (Pi.lift fun i => SSet.yonedaEquiv.symm (v i))),
      funext fun i => ?_⟩
    beta_reduce
    rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply, hv]

variable {n : ℕ}

/-- A symmetric monoidal (∞,n)-category has at most one map to the pairs. -/
theorem subsingleton_hom {A : SegalGamma ⥤ InftyNCat.{0} n}
    (hA : IsSymmetricMonoidal (A ⋙ ObjectProperty.ι _)) :
    Subsingleton (A ⟶ pairs ⋙ InftyNCat.discreteObject n) := by
  -- the components of each level form a special `Γ`-set
  let S (K) : SegalGamma ⥤ Type :=
    (A ⋙ ObjectProperty.ι _) ⋙ (evaluation _ _).obj K ⋙ SSet.π₀Functor
  have hS (K) (m : ℕ) : Function.Bijective (GammaSetMonoid.components (S K) m) :=
    (congrArg Function.Bijective (funext₂ fun c i => (SSet.mapπ₀_comp_apply _ _ _).symm.trans
      (congrArg (SSet.mapπ₀ · c) (Pi.lift_π _ i)))).mp
        ((bijective_mapπ₀_pi _).comp (hA.2 m K).bijective_mapπ₀)
  have key (f : A ⟶ pairs ⋙ InftyNCat.discreteObject n) (m : ℕ) (K)
      (c : SSet.π₀ ((A.obj m).obj.obj K)) :
      discreteHomEquiv ((f.app m).hom.app K) c = Quot.mk (rel m) (0, 0) := by
    let g : S K ⟶ pairs :=
      { app := fun m => ↾discreteHomEquiv ((f.app m).hom.app K)
        naturality := fun m k φ => by
          ext c
          obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
          exact congrArg (fun f => (f.hom.app K).app (op ⦋0⦌) x) (f.naturality φ) }
    exact app_eq (hS K) g c
  refine ⟨fun f g => NatTrans.ext (funext fun m => ObjectProperty.hom_ext _
    (NatTrans.ext (funext fun K => discreteHomEquiv.injective (funext fun c => ?_))))⟩
  exact (key f m K c).trans (key g m K c).symm

/-- The pairs have duals: there is one object. -/
theorem hasDuals : HasDuals ((pairs ⋙ InftyNCat.discreteObject n) ⋙ ObjectProperty.ι _) :=
  ⟨FurtherTheory.FdPartExamples.admitsAdjoints_of_degenerate fun _ => ⟨Quot.mk (rel 0) (0, 0),
    (subsingleton_pairs le_rfl).elim _ _⟩, fun _ _ _ =>
      FurtherTheory.FdPartExamples.admitsAdjoints_of_degenerate fun f => ⟨f, rfl⟩⟩

end FurtherNotions.DistinctPairs
