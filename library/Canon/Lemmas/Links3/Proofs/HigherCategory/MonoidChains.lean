/-
The diagram of chains of elements of a commutative monoid.
-/
import Canon.Bridge.Proofs.HigherCat.Duals.CellAdjoints
import Canon.HigherCat.Duals
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.Links3.Proofs.HigherCategory.MonoidGammaObject
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.MonoidDuals

/-!
# Chains of elements of a commutative monoid

The proofs use a diagram over Segal's category whose value at `⟨m⟩` has as simplices the `m`-tuples
of chains of elements of a commutative monoid `M`.  It is the official delooping of the Γ-object of
`M`: an `m`-tuple of chains of length `l` is a tuple of `l m` elements.

## Main results

* `Published3.Links.MonoidChains.gammaPush_smashFun`: the sums over the fibres of a smash product of
  pointed maps are taken in two steps.
* `Published3.Links.MonoidChains.deloopingIso`: the diagram of chains is the delooping.
-/

open CategoryTheory HigherCat HigherCat.Bridge Published2

namespace Published3.Links.MonoidChains

variable {M : Type}

/-- A tuple of `m` tuples of length `l`, as one tuple of length `l m`. -/
def pairs (M : Type) (l m : ℕ) : (Fin m → Fin l → M) ≃ (Fin (l * m) → M) where
  toFun a p := a (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1
  invFun b j i := b (finProdFinEquiv (i, j))
  left_inv a := by simp
  right_inv b := funext fun p => congrArg b (finProdFinEquiv.apply_symm_apply p)

section Smash

variable {l l' m m' : ℕ} (f : @Quiver.Hom SegalGamma _ l l') (g : @Quiver.Hom SegalGamma _ m m')

/-- The smash product of two pointed maps, on points. -/
def smashFun : Fin (l * m + 1) → Fin (l' * m' + 1) :=
  (SegalGamma.smash.map ((f, g) : ((l, m) : SegalGamma × SegalGamma) ⟶ (l', m'))).hom.toFun

private theorem smashFun_eq_iff (i : Fin l) (j : Fin m) (i' : Fin l') (j' : Fin m') :
    smashFun f g (finProdFinEquiv (i, j)).succ = (finProdFinEquiv (i', j')).succ ↔
      f.hom.toFun i.succ = i'.succ ∧ g.hom.toFun j.succ = j'.succ := by
  have h (p : Fin (l * m)) (q : Fin l × Fin m) (hq : finProdFinEquiv.symm p = q) :
      smashFun f g p.succ =
        ((if h : f.hom.toFun q.1.succ = 0 then none else some ((f.hom.toFun q.1.succ).pred h)).bind
          fun x : Fin l' => (if h : g.hom.toFun q.2.succ = 0 then none else
            some ((g.hom.toFun q.2.succ).pred h)).map fun y : Fin m' =>
              finProdFinEquiv (x, y)).elim 0 Fin.succ := by
    subst hq
    rfl
  rw [h _ _ (finProdFinEquiv.symm_apply_apply (i, j))]
  rcases Fin.eq_zero_or_eq_succ (f.hom.toFun i.succ) with h | ⟨x, h⟩
  · simp [h, (Fin.succ_ne_zero _).symm]
  · rcases Fin.eq_zero_or_eq_succ (g.hom.toFun j.succ) with h' | ⟨y, h'⟩
    · simp [h, h', (Fin.succ_ne_zero _).symm]
    · simp [h, h', Fin.succ_ne_zero, Fin.succ_inj]

/-- The sums over the fibres of a smash product are taken in two steps. -/
theorem gammaPush_smashFun [AddCommMonoid M] (a : Fin m → Fin l → M) :
    gammaPush (smashFun f g) (pairs M l m a) =
      pairs M l' m' (gammaPush g.hom.toFun fun j => gammaPush f.hom.toFun (a j)) := by
  have h (i : Fin l) (j : Fin m) : pairs M l m a (finProdFinEquiv (i, j)) = a j i :=
    congrFun (congrFun ((pairs M l m).symm_apply_apply a) j) i
  refine (pairs M l' m').symm_apply_eq.1 (funext fun j' => funext fun i' => ?_)
  have hr : (gammaPush g.hom.toFun fun j => gammaPush f.hom.toFun (a j)) j' i' =
      ∑ j : Fin m, if g.hom.toFun j.succ = j'.succ then gammaPush f.hom.toFun (a j) i' else 0 := by
    rw [gammaPush, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
  refine ((finProdFinEquiv.sum_comp _).symm.trans (Fintype.sum_prod_type_right _)).trans
    (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hr.symm)
  refine (Finset.sum_congr rfl fun i _ =>
    if_congr (smashFun_eq_iff f g i j i' j') (h i j) rfl).trans ?_
  by_cases hj : g.hom.toFun j.succ = j'.succ <;> simp [hj, gammaPush]

variable {f g}

/-- The sums over the fibres of a pointed map are those of the official Γ-set. -/
theorem gammaPush_eq_map [AddCommMonoid M] (f : @Quiver.Hom SegalGamma _ m m') (a : Fin m → M) :
    gammaPush f.hom.toFun a = (GammaMonoid.gammaSet.obj (AddCommMonCat.of M)).map f a :=
  funext fun _ => (Finset.sum_filter _ _).symm

private theorem fibreSum_eq_gammaPush [AddCommMonoid M]
    {F : Canon.SegalGamma.mk l ⟶ Canon.SegalGamma.mk l'} (hF : toCanonGamma.map f = F)
    (a : Fin l → M) : Canon.fibreSum F a = gammaPush f.hom.toFun a := by
  subst hF
  refine (MonoidGammaObject.fibreSum_eq _ a).trans (Eq.trans ?_ (gammaPush_eq_map f a).symm)
  exact congrArg (fun g : @Quiver.Hom SegalGamma _ l l' =>
    (GammaMonoid.gammaSet.obj (AddCommMonCat.of M)).map g a) (fromCanonGamma_map_toCanonGamma f)

private theorem pairs_fibreSum [AddCommMonoid M]
    {F : Canon.SegalGamma.mk l ⟶ Canon.SegalGamma.mk l'} (hF : toCanonGamma.map f = F)
    {G : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk m'} (hG : toCanonGamma.map g = G)
    (a : Fin m → Fin l → M) :
    pairs M l' m' (Canon.fibreSum G fun i => Canon.fibreSum F (a i)) =
      gammaPush (smashFun f g) (pairs M l m a) := by
  rw [gammaPush_smashFun]
  refine congrArg _ ((fibreSum_eq_gammaPush hG _).trans ?_)
  exact congrArg _ (funext fun i => fibreSum_eq_gammaPush hF (a i))

end Smash

/-- **The diagram of chains** of elements of a commutative monoid is the delooping of the Γ-object
of the monoid, by the order of pairs. -/
def deloopingIso (M : Type) [AddCommMonoid M] :
    ofGammaSpace (Canon.MonoidDuals.twoMonoidGammaSpace M) ≅
      delooping ((GammaMonoid.gammaObject 1).obj (AddCommMonCat.of M)) :=
  NatIso.ofComponents
    (fun m => NatIso.ofComponents
      (fun v => (Functor.const SimplexCategoryᵒᵖ).mapIso (pairs M (v.unop 0).len m).toIso)
      fun {v w} φ => NatTrans.ext (funext fun c => by
        ext (a : Fin m → Fin (v.unop 0).len → M)
        exact (pairs_fibreSum (toCanonGamma_map_ofSimplex (φ.unop 0).op) (toCanonGamma.map_id m)
          a).trans (gammaPush_eq_map _ _)))
    fun {m m'} f => NatTrans.ext (funext fun v => NatTrans.ext (funext fun c => by
      ext (a : Fin m → Fin (v.unop 0).len → M)
      exact (pairs_fibreSum (f := 𝟙 (SegalGamma.ofSimplex.obj (.op (v.unop 0))))
        ((congrArg toCanonGamma.map (SegalGamma.ofSimplex.map_id _).symm).trans
          (toCanonGamma_map_ofSimplex (𝟙 (.op (v.unop 0))))) (g := f) rfl a).trans
            (gammaPush_eq_map _ _)))

end Published3.Links.MonoidChains
