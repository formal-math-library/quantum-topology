import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.HigherCat.GammaSmashPair

/-!
# Values of smash products of pointed maps

The value of the smash product of two morphisms of Segal's category `Γ` at a pair `x ∧ y` of
elements other than the base points: it is the pair of the values, and the base point if one of the
values is the base point.  The map from `⟨1⟩ ∧ ⟨m⟩` to `⟨m⟩` that forgets the first member of a pair
is natural.
-/

open CategoryTheory InfinityCat HigherCat HigherCat.SegalGamma

namespace Published2.SegalGamma

variable {a a' b b' : ℕ} (f : @Quiver.Hom SegalGamma _ a a') (g : @Quiver.Hom SegalGamma _ b b')
  (x : Fin a) (y : Fin b)

/-- The pair whose members are two points or the base point, as an element of `⟨a' b'⟩`. -/
private def pairValue (s : Option (Fin a')) (t : Option (Fin b')) : Fin (a' * b' + 1) :=
  (s.bind fun x' => t.map fun y' => finProdFinEquiv (x', y')).elim 0 Fin.succ

theorem smash_map_apply_of_eq_succ {x' : Fin a'} {y' : Fin b'} (hx : f.hom.toFun x.succ = x'.succ)
    (hy : g.hom.toFun y.succ = y'.succ) :
    (HigherCat.SegalGamma.smash.map (X := ((a : ℕ), (b : ℕ))) (Y := ((a' : ℕ), (b' : ℕ)))
      (f, g)).hom.toFun
      (finProdFinEquiv (x, y)).succ = (finProdFinEquiv (x', y')).succ :=
  (smash_map_hom_toFun_succ f g x y).trans (congrArg₂ pairValue
    (FinPtd.ofGamma_map_apply_of_eq_succ f x x' hx) (FinPtd.ofGamma_map_apply_of_eq_succ g y y' hy))

theorem smash_map_apply_of_left_eq_zero (hx : f.hom.toFun x.succ = 0) :
    (HigherCat.SegalGamma.smash.map (X := ((a : ℕ), (b : ℕ))) (Y := ((a' : ℕ), (b' : ℕ)))
      (f, g)).hom.toFun
      (finProdFinEquiv (x, y)).succ = 0 :=
  (smash_map_hom_toFun_succ f g x y).trans (congrArg (pairValue · (FinPtd.ofGamma.{0}.map g y))
    (FinPtd.ofGamma_map_apply_of_eq_zero f x hx))

theorem smash_map_apply_of_right_eq_zero (hy : g.hom.toFun y.succ = 0) :
    (HigherCat.SegalGamma.smash.map (X := ((a : ℕ), (b : ℕ))) (Y := ((a' : ℕ), (b' : ℕ)))
      (f, g)).hom.toFun
      (finProdFinEquiv (x, y)).succ = 0 := by
  refine (smash_map_hom_toFun_succ f g x y).trans ((congrArg
    (pairValue (FinPtd.ofGamma.{0}.map f x) ·)
    (FinPtd.ofGamma_map_apply_of_eq_zero g y hy)).trans ?_)
  change pairValue (b' := b') (FinPtd.ofGamma.{0}.map f x : Option (Fin a')) none = 0
  cases (FinPtd.ofGamma.{0}.map f x : Option (Fin a')) <;> rfl

/-- The maps from `⟨1⟩ ∧ ⟨m⟩` to `⟨m⟩` that forget the first member of a pair are natural. -/
theorem smash_map_id_comp_snd {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) :
    HigherCat.SegalGamma.smash.map (X := ((1 : ℕ), (m : ℕ))) (Y := ((1 : ℕ), (k : ℕ))) (𝟙 _, f) ≫
        ofFun (m := 1 * k) (fun i => (finProdFinEquiv.symm i).2.succ) =
      ofFun (m := 1 * m) (fun i => (finProdFinEquiv.symm i).2.succ) ≫ f := by
  have hp (n : ℕ) (x : Fin 1) (y : Fin n) :
      (ofFun (m := 1 * n) fun i => (finProdFinEquiv.symm i).2.succ).hom.toFun
        (finProdFinEquiv (x, y)).succ = y.succ :=
    congrArg (fun p : Fin 1 × Fin n => p.2.succ) (finProdFinEquiv.symm_apply_apply (x, y))
  refine hom_ext (m := 1 * m) (Fin.cases f.hom.map_point.symm fun i => ?_)
  obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective i
  refine Eq.trans ?_ (congrArg f.hom.toFun (hp m x y)).symm
  by_cases h0 : f.hom.toFun y.succ = 0
  · exact (congrArg (ofFun (m := 1 * k) _).hom.toFun
      (smash_map_apply_of_right_eq_zero _ f x y h0)).trans h0.symm
  · obtain ⟨z, hz⟩ := Fin.exists_succ_eq.mpr h0
    exact ((congrArg (ofFun (m := 1 * k) _).hom.toFun
      (smash_map_apply_of_eq_succ (@CategoryStruct.id SegalGamma _ (1 : ℕ)) f x y rfl
        hz.symm)).trans (hp k x z)).trans hz

end Published2.SegalGamma
