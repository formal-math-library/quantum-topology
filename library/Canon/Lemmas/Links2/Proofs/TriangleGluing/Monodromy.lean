import Canon.Lemmas.Links2.Proofs.TriangleGluing.Vertex
import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Cover
import Canon.Published2.Triangulation.Monodromy

/-!
# The modular group acting on the darts of a triangle gluing

The proofs and the official library let the free product of cyclic groups of orders two and three
act on the sides of the triangles of a gluing. The generator of order three turns a triangle
clockwise in the proofs and counterclockwise in the official library, so the actions correspond
under the isomorphism `wordEquiv` that inverts it, and the stabilisers of a side are the same.

## Main results

* `Published2.Links.TriangleGluing.dartHom_wordEquiv`
* `Published2.Links.TriangleGluing.comap_deck`
-/

noncomputable section

open Monoid Canon.ModularWord

namespace Published2.Links.TriangleGluing

/-- Homomorphisms from a cyclic group agree if they agree on the generator. -/
theorem cyclic_hom_ext {M : Type*} [Group M] {n : ℕ} {f g : Multiplicative (ZMod n) →* M}
    (h : f (.ofAdd 1) = g (.ofAdd 1)) : f = g := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
  have hx : x = Multiplicative.ofAdd 1 ^ k := by
    rw [← ofAdd_zsmul, zsmul_one, hk, ofAdd_toAdd]
  rw [hx, map_zpow, map_zpow, h]

/-- The generator of order two is an involution. -/
theorem flipGen_sq : flipGen ^ 2 = 1 :=
  (map_pow _ _ _).symm.trans ((congrArg _ (by decide)).trans (map_one _))

/-- The third power of the generator of order three. -/
theorem rotGen_cube : rotGen ^ 3 = 1 :=
  (map_pow _ _ _).symm.trans ((congrArg _ (by decide)).trans (map_one _))

/-- The homomorphism from the official free product of cyclic groups of orders two and three to the
one of the proofs that inverts the generator of order three. -/
def toWord : Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) →* Canon.ModularWord :=
  Coprod.lift (cyclicHom 2 flipGen flipGen_sq)
    (cyclicHom 3 rotGen⁻¹ (by rw [inv_pow, rotGen_cube, inv_one]))

@[simp] theorem toWord_inl : toWord (.inl (.ofAdd 1)) = flipGen := by simp [toWord]

@[simp] theorem toWord_inr : toWord (.inr (.ofAdd 1)) = rotGen⁻¹ := by simp [toWord]

/-- The homomorphism in the other direction. -/
def ofWord : Canon.ModularWord →* Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) :=
  lift (.inl (.ofAdd 1)) (.inr (.ofAdd 1))⁻¹
    ((map_pow _ _ _).symm.trans ((congrArg _ (by decide)).trans (map_one _)))
    (by rw [inv_pow, inv_eq_one]
        exact (map_pow _ _ _).symm.trans ((congrArg _ (by decide)).trans (map_one _)))

theorem toWord_ofWord_flipGen : toWord (ofWord flipGen) = flipGen := by
  rw [ofWord, lift_flipGen, toWord_inl]

theorem toWord_ofWord_rotGen : toWord (ofWord rotGen) = rotGen := by
  rw [ofWord, lift_rotGen, map_inv, toWord_inr, inv_inv]

/-- The isomorphism from the official free product of cyclic groups of orders two and three to the
one of the proofs that inverts the generator of order three. -/
def wordEquiv : Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) ≃* Canon.ModularWord :=
  MonoidHom.toMulEquiv toWord ofWord
    (Coprod.hom_ext (cyclic_hom_ext (by simp [ofWord])) (cyclic_hom_ext (by simp [ofWord])))
    (CoprodI.ext_hom _ _ fun
      | true => cyclic_hom_ext (n := 3) toWord_ofWord_rotGen
      | false => cyclic_hom_ext (n := 2) toWord_ofWord_flipGen)

variable {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] (G : Canon.TriangleGluing E F)

/-- The other side on the same edge is the official partner of a side. -/
theorem oppDart_eq_dualPairing (p : F × Fin 3) :
    G.oppDart p = (toTriangulation G).dualPairing p := by
  by_cases h : G.oppDart p = p
  · rw [h]
    by_contra hne
    exact hne ((G.oppDart_eq (Triangulation.side_dualPairing (toTriangulation G) p)
      (Ne.symm hne)).symm.trans h).symm
  · exact (Triangulation.dualPairing_eq (toTriangulation G) h (G.side_oppDart p)).symm

/-- The value of the official action at the generator of order two. -/
theorem monodromy_inl (Δ : CombinatorialTriangulation) :
    Triangulation.monodromy Δ (.inl (.ofAdd 1)) =
      (Triangulation.dualPairing_involutive Δ).toPerm := by
  simp [Triangulation.monodromy]

/-- The value of the official action at the generator of order three. -/
theorem monodromy_inr (Δ : CombinatorialTriangulation) :
    Triangulation.monodromy Δ (.inr (.ofAdd 1)) = Δ.dualRotation := by
  simp [Triangulation.monodromy]

/-- **The actions agree**: the free product of the proofs acts on the sides of the triangles of a
gluing by the official monodromy action. -/
theorem dartHom_wordEquiv (w : Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))) :
    G.dartHom (wordEquiv w) = Triangulation.monodromy (toTriangulation G) w := by
  refine DFunLike.congr_fun (f := G.dartHom.comp toWord)
    (g := Triangulation.monodromy (toTriangulation G))
    (Coprod.hom_ext (cyclic_hom_ext ?_) (cyclic_hom_ext ?_)) w
  · refine (congrArg G.dartHom toWord_inl).trans ((lift_flipGen _ _).trans ?_)
    exact (Equiv.ext (oppDart_eq_dualPairing G)).trans (monodromy_inl (toTriangulation G)).symm
  · refine (congrArg G.dartHom toWord_inr).trans ((map_inv _ _).trans ?_)
    refine (congrArg _ (lift_rotGen _ _)).trans
      (Eq.trans ?_ (monodromy_inr (toTriangulation G)).symm)
    exact inv_eq_of_mul_eq_one_right
      (Equiv.ext fun p => Prod.ext rfl (add_sub_cancel_right (p.2 : Fin 3) 1))

/-- **The stabilisers agree**: the deck group of a side in the sense of the proofs is the official
map subgroup. -/
theorem comap_deck (d : F × Fin 3) :
    (G.deck d).comap wordEquiv.toMonoidHom = Triangulation.mapSubgroup (toTriangulation G) d := by
  rw [Canon.TriangleGluing.deck, Subgroup.comap_comap]
  exact congrArg (Subgroup.comap · _) (MonoidHom.ext (dartHom_wordEquiv G))

end Published2.Links.TriangleGluing
