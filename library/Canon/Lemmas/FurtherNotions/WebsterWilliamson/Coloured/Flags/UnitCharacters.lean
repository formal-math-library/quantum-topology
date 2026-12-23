import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.Gerbe
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.FlagTheory

/-!
# Characters that differ by an invertible function

If an invertible function on the space of a quotient stack transforms with the quotient of two
characters, then the characters have the same class. An example is a strand of colour one on both
sides of a vertex of a web.

## Main results

* `WebsterWilliamson.QuotientStack.FlagTheory.mul_eq_mul`
* `WebsterWilliamson.QuotientStack.FlagTheory.mul_strandCharacter_left`
-/

noncomputable section

universe w

namespace WebsterWilliamson.QuotientStack.FlagTheory

variable {k R : Type} [Field k] [CommRing R] (T : FlagTheory.{w} k R)

/-- Characters have the same class if their quotient is that of an invertible function. -/
theorem mul_eq_mul {S : QuotientStack k} {χ χ' : Character S}
    (u : ∀ {A : Type} [CommRing A] [Algebra k A], S.Points A → Aˣ)
    (h : ∀ {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
      (x : S.Points A), u (mapPoint f x) = Units.map f.toRingHom.toMonoidHom (u x))
    (h' : ∀ {A : Type} [CommRing A] [Algebra k A] (g : S.Group A) (x : S.Points A),
      u (g • x) * χ.value A g = χ'.value A g * u x) : T.mul χ = T.mul χ' := by
  have hs (χ : Character S) : (gerbe.splitting χ).IsSmooth :=
    (gerbe.isPuncture_splitting χ).isSmooth
  have hp : (gerbe.projection S).IsSmooth := gerbe.isSmooth_projection S
  have ht : (gerbe.splitting χ).Translation (gerbe.splitting χ') :=
    { elem x := ((1, u x) : S.Group _ × _ˣ)
      elem_mapPoint f x := Prod.ext (map_one (mapGroup f)).symm (h f x)
      elem_smul_onPoints x := one_smul (S.Group _) x
      elem_smul g x := Prod.ext ((one_mul g).trans (mul_one g).symm) (h' g x) }
  have key (χ : Character S) (z : T.H S) : T.pull (hs χ) (T.mul (gerbe.character S) (T.pull hp z)) =
      T.mul χ (T.pull (Map.IsSmooth.comp hp (hs χ)) z) := by
    rw [T.pull_mul (hs χ) (χ := χ) (fun _ _ _ _ ↦ rfl), T.pull_pull]
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨z, rfl⟩ := (T.bijective_pull (gerbe.isAffineBundle_projection_comp_splitting χ)).2 z
  exact (key χ z).symm.trans (((LinearMap.congr_fun (T.pull_eq ht (hs χ) (hs χ')) _)).trans
    (key χ' z))

/-- The classes of a strand of colour one on both sides of a vertex. -/
theorem mul_strandCharacter_left {N : ℕ} {W : Web N} (a : W.Vertex) {c : Fin N}
    (hc : ∀ i, W.vertex a i = W.vertex a c → i = c) :
    T.mul (W.strandCharacter k (W.left a) c fun i h ↦ hc i (W.vertex_eq_of_left a _ _ h)) =
      T.mul (W.strandCharacter k (W.right a) c fun i h ↦ hc i (W.vertex_eq_of_right a _ _ h)) := by
  refine (T.mul_eq_mul (fun {A} _ _ x ↦ blockSubgroup.entry A c hc (W.points A x a))
    (fun f x ↦ Units.ext rfl) fun {A} _ _ g x ↦ ?_).symm
  rw [W.points_smul, map_mul, map_mul, map_inv]
  exact inv_mul_cancel_right _ _

end WebsterWilliamson.QuotientStack.FlagTheory
