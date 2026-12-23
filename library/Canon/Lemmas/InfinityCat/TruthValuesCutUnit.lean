import Canon.Lemmas.InfinityCat.TruthValuesCut

/-!
# The unit of a pullback of the truth values

In a pullback of the symmetric monoidal infinity-category of truth values, with disjunction
as tensor product, along the nerve of a functor `Φ` to pointed finite sets, the functor
associated to the edge of a morphism is the pushforward of families along its image under
`Φ`.  So a functor associated to the edge of a morphism out of an object that `Φ` sends to
`⟨0⟩` takes only false values, every false vertex of a fibre is a value of a pushforward, and
the fibre over an object that `Φ` sends to `⟨1⟩` has an edge from a false vertex to a true
one.

## Main results

* `InfinityCat.PropFam.not_fibreVal_app_of_card_eq_zero`: the values of a functor associated
  to the edge of a morphism out of an object over `⟨0⟩` are false.
* `InfinityCat.PropFam.exists_pullPushMap_app_eq_of_not_fibreVal`: every false vertex is a
  value of the pushforward along any morphism.
* `InfinityCat.PropFam.exists_edge_not_fibreVal_and_fibreVal`: an edge from a false vertex to
  a true one.
-/

universe w

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace PropFam

variable {B : Type w} [Category.{0} B] {Φ : B ⥤ FinPtd.{w}} {C : SSet.{w}}
  {t : C ⟶ nerve PropFam.{w}} {r : C ⟶ nerve B} (sq : IsPullback t r proj.{w} (baseMap Φ))

include sq in
/-- A functor associated to the edge of a morphism out of an object `b` that `Φ` sends to
`⟨0⟩` takes only false values: the pushforward of the empty family has no true member. -/
theorem not_fibreVal_app_of_card_eq_zero {b b' : B} {f : b ⟶ b'} (hb : (Φ.obj b).card = 0)
    {F : (fibre r (nerveVertex b) : SSet.{w}) ⟶ fibre r (nerveVertex b')}
    (hF : IsAssociatedFunctor r (s := nerveVertex b) (t := nerveVertex b') (nerve.edgeMk f) F)
    (y : (fibre r (nerveVertex b) : SSet.{w}) _⦋0⦌) : ¬ fibreVal t b' (F.app _ y) := by
  obtain ⟨q, rfl⟩ := exists_eq_fibreVertex sq b y
  rw [hF.app_fibreVertex sq q, fibreVal_fibreVertex]
  rintro ⟨-, a, -⟩
  exact (Fin.cast hb a).elim0

/-- Every false vertex of the fibre over `b'` is a value of the pushforward along a morphism
`f` into `b'`: the value at the family whose members are all false. -/
theorem exists_pullPushMap_app_eq_of_not_fibreVal {b b' : B} (f : b ⟶ b')
    {x : (fibre r (nerveVertex b') : SSet.{w}) _⦋0⦌} (hx : ¬ fibreVal t b' x) :
    ∃ y, (pullPushMap sq f).app _ y = x := by
  obtain ⟨q, rfl⟩ := exists_eq_fibreVertex sq b' x
  have hq : q = push (Φ.map f) fun _ => False := funext fun a => propext
    ⟨fun h => absurd ((fibreVal_fibreVertex sq b' q).2 ⟨a, h⟩) hx, fun ⟨_, _, h⟩ => h.elim⟩
  exact ⟨fibreVertex sq b fun _ => False,
    (pullPushMap_app_fibreVertex sq f fun _ => False).trans (congrArg _ hq.symm)⟩

include sq in
/-- The fibre over an object `b₀` that `Φ` sends to `⟨1⟩`, the nerve of the poset of truth
values, has an edge from a false vertex to a true one. -/
theorem exists_edge_not_fibreVal_and_fibreVal (b₀ : B) (h₀ : (Φ.obj b₀).card = 1) :
    ∃ e : (fibre r (nerveVertex b₀) : SSet.{w}) _⦋1⦌,
      ¬ fibreVal t b₀ ((fibre r (nerveVertex b₀) : SSet.{w}).δ 1 e) ∧
        fibreVal t b₀ ((fibre r (nerveVertex b₀) : SSet.{w}).δ 0 e) := by
  obtain ⟨f, hf⟩ := (isThin_fibre sq b₀ h₀).2.2.2 Δ[1] (fun v => stdSimplex.obj₀Equiv v = 1)
    (fun _ => trivial)
    (fun e h => le_antisymm (Fin.le_last _) (h ▸ stdSimplex_δ_one_le_δ_zero e))
  have h1 := δ_naturality_apply f (n := 0) 1 (stdSimplex.edge.{w} 1 0 1 (by decide))
  have h0 := δ_naturality_apply f (n := 0) 0 (stdSimplex.edge.{w} 1 0 1 (by decide))
  have e1 : stdSimplex.obj₀Equiv
      ((Δ[1] : SSet.{w}).δ 1 (stdSimplex.edge.{w} 1 0 1 (by decide))) = 0 := rfl
  have e0 : stdSimplex.obj₀Equiv
      ((Δ[1] : SSet.{w}).δ 0 (stdSimplex.edge.{w} 1 0 1 (by decide))) = 1 := rfl
  refine ⟨f.app _ (stdSimplex.edge 1 0 1 (by decide)), fun h => ?_,
    (congrArg (fibreVal t b₀) h0).mp ((hf _).2 e0)⟩
  have := (hf _).1 ((congrArg (fibreVal t b₀) h1).mpr h)
  rw [e1] at this
  exact absurd this (by decide)

end PropFam

end InfinityCat
