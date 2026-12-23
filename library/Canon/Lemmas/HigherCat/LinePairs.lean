import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.HigherCat.GammaSmashSegal
import Canon.Lemmas.HigherCat.HoCatLineSegal
import Canon.Lemmas.HigherCat.HoCatSegalFunctor
import Canon.Lemmas.HigherCat.LineGammaMonoidal
import Mathlib.Tactic.LinearCombination

/-!
# The `Γ`-object of the pairs of lines

Smashing with `⟨2⟩` turns the `Γ`-object of the even and odd lines into the one of the pairs of
lines: its value at `⟨m⟩` is that of the lines at `⟨2 m⟩`, the `m`-tuples of pairs.  The homotopy
category of its value at `⟨1⟩` has four objects, the pairs of degrees, each with the four pairs of
signs as its automorphisms.  For every tensor product on it that is compared with the span of the
two Segal morphisms and the fold, the signs of a tensor product of morphisms are the sums of the
signs.

## Main definitions and results

* `HigherCat.LinePairs.linePairs`: the `Γ`-object, a symmetric monoidal Segal space
  (`HigherCat.LinePairs.isSymmetricMonoidal_linePairs`).
* `HigherCat.LinePairs.pairSgn i f`: the sign at the entry `i` of a morphism of pairs of lines.
* `HigherCat.LinePairs.pairSgn_tensorHom`: the signs of a tensor product of morphisms.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace HigherCat.LinePairs

open NUpleSimplicialSpace

/-- The `Γ`-object of the pairs of lines: its value at `⟨m⟩` is the value at `⟨2 m⟩` of the
`Γ`-object of the lines. -/
abbrev linePairs : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1) :=
  SegalGamma.smashRight.obj (2 : ℕ) ⋙ lineGamma

/-- The `Γ`-object of the pairs of lines is a symmetric monoidal Segal space. -/
theorem isSymmetricMonoidal_linePairs : IsSymmetricMonoidal linePairs :=
  isSymmetricMonoidal_lineGamma.smashRight_obj_comp (fun _ _ => discrete_kanComplex _) 2

/-- Pushing forward along a map depends on its values away from the base point only. -/
theorem gammaPush_congr {M : Type*} [AddCommMonoid M] {m k : ℕ} {f g : Fin (m + 1) → Fin (k + 1)}
    (h : ∀ x : Fin m, (f x.succ).val = (g x.succ).val) (s : Fin m → M) :
    gammaPush f s = gammaPush g s :=
  funext fun _ => Finset.sum_congr rfl fun i _ => by rw [Fin.ext (h i)]

/-- On two pairs the first Segal morphism takes the first pair, the second one the second pair, and
the fold adds them entry by entry. -/
theorem gammaPush_smash_two {M : Type*} [AddCommMonoid M] (s : Fin 4 → M) :
    gammaPush (m := 4) (k := 2) ((SegalGamma.smashRight.obj (2 : ℕ)).map
        (SegalGamma.segalMorphism 2 0)).hom.toFun s = ![s 0, s 1] ∧
      gammaPush (m := 4) (k := 2) ((SegalGamma.smashRight.obj (2 : ℕ)).map
        (SegalGamma.segalMorphism 2 1)).hom.toFun s = ![s 2, s 3] ∧
      gammaPush (m := 4) (k := 2) ((SegalGamma.smashRight.obj (2 : ℕ)).map
        (SegalGamma.ofFun (m' := 1) ![1, 1])).hom.toFun s = ![s 0 + s 2, s 1 + s 3] := by
  refine ⟨?_, ?_, ?_⟩
  · refine (gammaPush_congr (g := ![0, 1, 2, 0, 0]) (fun x => by fin_cases x <;> rfl) s).trans ?_
    funext j
    fin_cases j <;> simp [gammaPush, Fin.sum_univ_four, Fin.ext_iff]
  · refine (gammaPush_congr (g := ![0, 0, 0, 1, 2]) (fun x => by fin_cases x <;> rfl) s).trans ?_
    funext j
    fin_cases j <;> simp [gammaPush, Fin.sum_univ_four, Fin.ext_iff]
  · refine (gammaPush_congr (g := ![0, 1, 2, 1, 2]) (fun x => by fin_cases x <;> rfl) s).trans ?_
    funext j
    fin_cases j <;> simp [gammaPush, Fin.sum_univ_four, Fin.ext_iff]

/-- The sign at the entry `i` of a morphism of pairs of lines. -/
noncomputable def pairSgn (i : Fin 2) {X Y : hoCat (linePairs.obj (1 : ℕ))} (f : X ⟶ Y) : ZMod 2 :=
  lineSgn (m := 2) i f

/-- The signs of a composite are the sums of the signs. -/
theorem pairSgn_comp (i : Fin 2) {X Y Z : hoCat (linePairs.obj (1 : ℕ))} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pairSgn i (f ≫ g) = pairSgn i f + pairSgn i g :=
  lineSgn_comp (m := 2) i f g

/-- The signs of an identity are `0`. -/
theorem pairSgn_id (i : Fin 2) (X : hoCat (linePairs.obj (1 : ℕ))) : pairSgn i (𝟙 X) = 0 :=
  lineSgn_id (m := 2) i X

/-- The signs of a transport isomorphism are `0`. -/
theorem pairSgn_eqToHom (i : Fin 2) {X Y : hoCat (linePairs.obj (1 : ℕ))} (h : X = Y) :
    pairSgn i (eqToHom h) = 0 :=
  lineSgn_eqToHom (m := 2) i h

/-- Two morphisms of pairs of lines with the same source, target and signs are equal. -/
theorem pairHom_ext {X Y : hoCat (linePairs.obj (1 : ℕ))} {f g : X ⟶ Y}
    (h : ∀ i, pairSgn i f = pairSgn i g) : f = g :=
  lineTuplesHom_ext (m := 2) h

/-- The fold adds the signs. -/
theorem pairSgn_fold (i : Fin 2) {T T' : hoCat (linePairs.obj (2 : ℕ))} (φ : T ⟶ T') :
    pairSgn i ((hoCat.map (linePairs.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).map φ) =
      pairSgn i ((hoCat.map (linePairs.map (SegalGamma.segalMorphism 2 0))).map φ) +
        pairSgn i ((hoCat.map (linePairs.map (SegalGamma.segalMorphism 2 1))).map φ) := by
  obtain ⟨h0, h1, h2⟩ := gammaPush_smash_two fun j => lineSgn (m := 4) j φ
  refine (lineSgn_map (m := 4) (m' := 2) _ i φ).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· + ·) (lineSgn_map (m := 4) (m' := 2) _ i φ)
    (lineSgn_map (m := 4) (m' := 2) _ i φ)).symm
  rw [h0, h1, h2]
  fin_cases i <;> rfl

/-- For every tensor product of pairs of lines that is compared with the span of the two Segal
morphisms and the fold, the signs of a tensor product of morphisms are the sums of the signs. -/
theorem pairSgn_tensorHom [MonoidalCategory (hoCat (linePairs.obj (1 : ℕ)))]
    (τ : (hoCat.map (linePairs.map (SegalGamma.segalMorphism 2 0))).prod'
        (hoCat.map (linePairs.map (SegalGamma.segalMorphism 2 1))) ⋙
      tensor (hoCat (linePairs.obj (1 : ℕ))) ≅
        hoCat.map (linePairs.map (SegalGamma.ofFun ![1, 1]))) (i : Fin 2)
    {X X' Y Y' : hoCat (linePairs.obj (1 : ℕ))} (f : X ⟶ X') (g : Y ⟶ Y') :
    pairSgn i (f ⊗ₘ g) = pairSgn i f + pairSgn i g := by
  obtain ⟨rfl, -⟩ := exists_eq_eqToHom_comp_lineLoops (m := 2) f
  obtain ⟨rfl, -⟩ := exists_eq_eqToHom_comp_lineLoops (m := 2) g
  have hE := isSymmetricMonoidal_linePairs.isEquivalence_hoSegalFunctor 2
  obtain ⟨T, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := hoSegalFunctor linePairs 2) ![X, Y]
  let p : ∀ β : Fin 2, ![X, Y] β ⟶ ![X, Y] β := Fin.cons f (Fin.cons g fun i => i.elim0)
  obtain ⟨φ, hφ⟩ := (hoSegalFunctor linePairs 2).map_surjective (e.hom ≫ p ≫ e.inv)
  let a : (hoCat.map (linePairs.map (SegalGamma.segalMorphism 2 0))).obj T ≅ X := Pi.isoApp e 0
  let b : (hoCat.map (linePairs.map (SegalGamma.segalMorphism 2 1))).obj T ≅ Y := Pi.isoApp e 1
  have h0 : (hoCat.map (linePairs.map (SegalGamma.segalMorphism 2 0))).map φ =
      a.hom ≫ f ≫ a.inv := congrFun hφ 0
  have h1 : (hoCat.map (linePairs.map (SegalGamma.segalMorphism 2 1))).map φ =
      b.hom ≫ g ≫ b.inv := congrFun hφ 1
  have k0 : pairSgn i a.hom + pairSgn i a.inv = 0 := by
    rw [← pairSgn_comp, a.hom_inv_id, pairSgn_id]
  have k1 : pairSgn i b.hom + pairSgn i b.inv = 0 := by
    rw [← pairSgn_comp, b.hom_inv_id, pairSgn_id]
  have kt : pairSgn i (a.hom ⊗ₘ b.hom) + pairSgn i (a.inv ⊗ₘ b.inv) = 0 := by
    rw [← pairSgn_comp, tensorHom_comp_tensorHom, a.hom_inv_id, b.hom_inv_id, id_tensorHom_id,
      pairSgn_id]
  have ht : pairSgn i ((hoCat.map (linePairs.map (SegalGamma.segalMorphism 2 0))).map φ ⊗ₘ
      (hoCat.map (linePairs.map (SegalGamma.segalMorphism 2 1))).map φ) = pairSgn i (f ⊗ₘ g) := by
    rw [h0, h1, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, pairSgn_comp, pairSgn_comp]
    linear_combination kt
  have hl : pairSgn i ((hoCat.map (linePairs.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).map φ) =
      pairSgn i f + pairSgn i g := by
    rw [pairSgn_fold, h0, h1, pairSgn_comp, pairSgn_comp, pairSgn_comp, pairSgn_comp]
    linear_combination k0 + k1
  have hn := congrArg (pairSgn i) (τ.hom.naturality φ)
  rw [pairSgn_comp, pairSgn_comp] at hn
  rw [← ht, ← hl]
  exact add_right_cancel (hn.trans (add_comm _ _))

end HigherCat.LinePairs
