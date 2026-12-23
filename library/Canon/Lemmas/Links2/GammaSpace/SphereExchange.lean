/-
The exchange of two circle factors of a simplicial sphere.
-/
import Canon.Lemmas.HigherCat.GammaSmashSegal
import Canon.Published2.GammaSpace.Value

/-!
# The exchange of two circle factors of a simplicial sphere

The symmetric group acts on the simplicial sphere `S^n` by permutations of the circle factors.  This
file contains the action of one transposition.

## Main definitions

* `InfinityCat.FinPtd.smashExchange a b`: the map of `⟨a⟩ ∧ ⟨b⟩ ∧ ⟨b⟩` that exchanges the last two
  factors.
* `Published2.GammaSpace.sphereExchange n`: the automorphism of `S^n` that exchanges the last two
  circles; the identity for `n ≤ 1`.
-/

open CategoryTheory HigherCat Opposite

namespace InfinityCat.FinPtd

/-- The exchange of the last two factors of `⟨a⟩ ∧ ⟨b⟩ ∧ ⟨b⟩`: the point `(x, y, z)` goes to
`(x, z, y)`. -/
def smashExchange (a b : ℕ) : of.{0} (a * b * b) ⟶ of.{0} (a * b * b) := fun i =>
  let p := finProdFinEquiv.symm (finProdFinEquiv.symm i).1
  some (finProdFinEquiv (finProdFinEquiv (p.1, (finProdFinEquiv.symm i).2), p.2))

/-- The exchange on a point. -/
theorem smashExchange_apply {a b : ℕ} (x : Fin a) (y z : Fin b) :
    smashExchange a b (finProdFinEquiv (finProdFinEquiv (x, y), z)) =
      some (finProdFinEquiv (finProdFinEquiv (x, z), y)) := by
  simp [smashExchange]

/-- The exchange is an involution. -/
theorem smashExchange_comp (a b : ℕ) : smashExchange a b ≫ smashExchange a b = 𝟙 _ := by
  funext i
  obtain ⟨⟨q, z⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective q
  change (smashExchange a b _).bind (smashExchange a b) = some _
  rw [smashExchange_apply, Option.bind_some, smashExchange_apply]

/-- The exchange is natural. -/
theorem smashExchange_naturality {a a' b b' : ℕ} (f : of.{0} a ⟶ of.{0} a')
    (g : of.{0} b ⟶ of.{0} b') :
    smash.{0}.map ((smash.{0}.map ((f, g) : (of a, of b) ⟶ (of a', of b')), g) :
        (of (a * b), of b) ⟶ (of (a' * b'), of b')) ≫ smashExchange a' b' =
      smashExchange a b ≫ smash.{0}.map ((smash.{0}.map
        ((f, g) : (of a, of b) ⟶ (of a', of b')), g) :
          (of (a * b), of b) ⟶ (of (a' * b'), of b')) := by
  let F : Fin a → Option (Fin a') := f
  let G : Fin b → Option (Fin b') := g
  let S : Fin (a * b) → Option (Fin (a' * b')) := fun i =>
    (F (finProdFinEquiv.symm i).1).bind fun x =>
      (G (finProdFinEquiv.symm i).2).map fun y => finProdFinEquiv (x, y)
  let T : Fin (a * b * b) → Option (Fin (a' * b' * b')) := fun i =>
    (S (finProdFinEquiv.symm i).1).bind fun x =>
      (G (finProdFinEquiv.symm i).2).map fun y => finProdFinEquiv (x, y)
  let E (a b : ℕ) : Fin (a * b * b) → Option (Fin (a * b * b)) := smashExchange a b
  have hE {a b : ℕ} (x : Fin a) (y z : Fin b) :
      E a b (finProdFinEquiv (finProdFinEquiv (x, y), z)) =
        some (finProdFinEquiv (finProdFinEquiv (x, z), y)) := smashExchange_apply x y z
  have hT (x : Fin a) (y z : Fin b) : T (finProdFinEquiv (finProdFinEquiv (x, y), z)) =
      (F x).bind fun x => (G y).bind fun y => (G z).map fun z =>
        finProdFinEquiv (finProdFinEquiv (x, y), z) := by
    simp only [T, S, Equiv.symm_apply_apply]
    cases F x <;> cases G y <;> rfl
  funext i
  obtain ⟨⟨q, z⟩, rfl⟩ := (finProdFinEquiv (m := a * b) (n := b)).surjective i
  obtain ⟨⟨x, y⟩, rfl⟩ := (finProdFinEquiv (m := a) (n := b)).surjective q
  change (T _).bind (E a' b') = (E a b _).bind T
  rw [hE, Option.bind_some, hT, hT]
  cases F x <;> cases G y <;> cases G z <;> first | rfl | exact hE _ _ _

end InfinityCat.FinPtd

namespace Published2.GammaSpace

open InfinityCat (FinPtd)

/-- The exchange of the last two circle factors of `S^(n+2)` in degree `k`. -/
def sphereExchangeHom (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    (sphere (n + 2)).obj k ⟶ (sphere (n + 2)).obj k :=
  FinPtd.toGamma.{0}.map (FinPtd.smashExchange (show ℕ from (sphere n).obj k) k.unop.len)

/-- The automorphism of `S^n` that exchanges the last two circle factors.  It is the identity for
`n ≤ 1`. -/
def sphereExchange : ∀ n, sphere n ≅ sphere n
  | 0 => Iso.refl _
  | 1 => Iso.refl _
  | n + 2 =>
    have h k : sphereExchangeHom n k ≫ sphereExchangeHom n k = 𝟙 _ :=
      (FinPtd.toGamma.{0}.map_comp _ _).symm.trans
        ((congrArg _ (FinPtd.smashExchange_comp _ _)).trans (FinPtd.toGamma.{0}.map_id _))
    NatIso.ofComponents (fun k => ⟨sphereExchangeHom n k, sphereExchangeHom n k, h k, h k⟩)
      fun {k l} θ => by
        have h₁ : FinPtd.ofGamma.{0}.map ((sphere (n + 2)).map θ) = _ :=
          FinPtd.ofGamma_map_smash_map ((sphere (n + 1)).map θ) (SegalGamma.ofSimplex.map θ)
        have h₂ : FinPtd.ofGamma.{0}.map ((sphere (n + 1)).map θ) = _ :=
          FinPtd.ofGamma_map_smash_map ((sphere n).map θ) (SegalGamma.ofSimplex.map θ)
        apply FinPtd.ofGamma_map_injective.{0}
        refine ((FinPtd.ofGamma.{0}.map_comp _ _).trans ?_).trans
          (FinPtd.ofGamma.{0}.map_comp _ _).symm
        have h₃ (k) : FinPtd.ofGamma.{0}.map (sphereExchangeHom n k) = _ :=
          FinPtd.ofGamma_map_toGamma_map _
        rw [h₂] at h₁
        refine Eq.trans (congrArg₂ (· ≫ ·) h₁ (h₃ l)) (Eq.trans ?_
          (congrArg₂ (· ≫ ·) (h₃ k) h₁).symm)
        exact FinPtd.smashExchange_naturality _ _

/-- The inclusion of the slice of `S^n ∧ S¹` at a simplex `e` of the interval sends a point `a` to
`(a, b)`, where `b` is the point of the circle given by `e`. -/
theorem sliceMap_succ {n : ℕ} {k : SimplexCategoryᵒᵖ} {e : (SSet.stdSimplex.obj (.mk 1)).obj k}
    {b : Fin k.unop.len}
    (h : cutIndex (SSet.stdSimplex.objEquiv e).toOrderHom 1 = b.succ)
    (a : Fin (show ℕ from (sphere n).obj k)) :
    (CobordismProgram.sliceMap n e).hom.toFun a.succ = (finProdFinEquiv (a, b)).succ := by
  let z : Fin ((show ℕ from (sphere n).obj k) * 1 + 1) := (finProdFinEquiv (a, (0 : Fin 1))).succ
  have hz : (SegalGamma.smashRightOneIso.hom.app ((sphere n).obj k)).hom.toFun z = a.succ :=
    Fin.ext ((SegalGamma.smashRightOneIso_hom_app_hom_toFun_val _ z).trans (by simp [z]))
  rw [← hz]
  change ((SegalGamma.smashRight.map
    (SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv e).op)).app _).hom.toFun
      ((SegalGamma.smashRightOneIso.inv.app _).hom.toFun
        ((SegalGamma.smashRightOneIso.hom.app _).hom.toFun z)) = _
  refine (congrArg _ (congrFun (congrArg (fun f => f.hom.toFun)
    (SegalGamma.smashRightOneIso.hom_inv_id_app ((sphere n).obj k))) z)).trans ?_
  have hg : FinPtd.ofGamma.{0}.map (SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv e).op)
      (0 : Fin 1) = some b :=
    (dif_neg fun h' => Fin.succ_ne_zero b (h.symm.trans h')).trans
      (congrArg some ((Fin.pred_eq_iff_eq_succ _).2 h))
  change ((FinPtd.ofGamma.{0}.map (𝟙 ((sphere n).obj k))
      (finProdFinEquiv.symm (finProdFinEquiv (a, (0 : Fin 1)))).1).bind fun x =>
      (FinPtd.ofGamma.{0}.map (SegalGamma.ofSimplex.map (SSet.stdSimplex.objEquiv e).op)
        (finProdFinEquiv.symm (finProdFinEquiv (a, (0 : Fin 1)))).2).map
          fun y => finProdFinEquiv (x, y)).elim 0 Fin.succ = _
  rw [Equiv.symm_apply_apply, FinPtd.ofGamma.{0}.map_id, hg]
  rfl

end Published2.GammaSpace
