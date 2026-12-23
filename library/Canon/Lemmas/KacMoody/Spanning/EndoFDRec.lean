/-
The finiteness properties of the 2-morphisms to an identity 1-morphism in the 2-category of
Khovanov and Lauda: reduction to the words in which no letter `E` stands before a letter `F`.
-/
import Canon.Lemmas.KacMoody.Spanning.EndoFD
import Canon.Lemmas.Bicategory.GradedIdEndAction

/-!
# Finiteness of the 2-morphisms to an identity 1-morphism: reduction to ordered words

The finiteness properties `KacMoody.U.EndoFD` of the 2-morphisms from an endomorphism word `w`
to the identity 1-morphism hold for every word as soon as they hold for the words `F_b E_x`, in
which no letter `E` stands before a letter `F`: `KacMoody.U.endoFD_of_normallyOrdered`.

A word that is not of this form has two adjacent letters `E_i F_j`. The relations of the
2-category write its identity 2-morphism as a sum of 2-morphisms through the word with `F_j E_i`
in their place and, for `i = j`, through the word without the two letters, the first factors
being homogeneous: the sideways crossing `σ_ij`, and the caps `ε_i` with dots. The finiteness
properties pass along such a decomposition (`Grading.endoFD_of_sum_comp_eq_id`, in any graded
bicategory), and the induction runs on the length of the word and on the number of pairs of a
letter `E` before a letter `F` (`KacMoody.Spanning.orderDefect`).
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace CategoryTheory.Bicategory.Grading

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] {a b : B}

/-- A homogeneous 2-morphism of degree `n` that is a sum of composites `s t ≫ u t`, with every
`s t` homogeneous of degree `d t`, is the sum of the composites of the `s t` with homogeneous
2-morphisms of degree `n - d t`. -/
theorem exists_homogeneous_of_sum_comp_mem {f h : a ⟶ b} {ι : Type*} (T : Finset ι)
    (g : ι → (a ⟶ b)) (d : ι → ℤ) (s : ∀ t, f ⟶ g t) (hs : ∀ t, s t ∈ deg f (g t) (d t))
    (u : ∀ t, g t ⟶ h) {n : ℤ} (hx : ∑ t ∈ T, s t ≫ u t ∈ deg f h n) :
    ∃ y : ∀ t, g t ⟶ h, (∀ t, y t ∈ deg (g t) h (n - d t)) ∧
      ∑ t ∈ T, s t ≫ u t = ∑ t ∈ T, s t ≫ y t := by
  classical
  let : DirectSum.Decomposition (deg f h) := (isInternal f h).chooseDecomposition
  let pr : (f ⟶ h) →+ (f ⟶ h) :=
    { toFun := fun x => (DirectSum.decompose (deg f h) x n : f ⟶ h)
      map_zero' := by rw [DirectSum.decompose_zero]; rfl
      map_add' := fun x y => by rw [DirectSum.decompose_add]; rfl }
  have hpr_same : ∀ x ∈ deg f h n, pr x = x := fun x hx =>
    DirectSum.decompose_of_mem_same _ hx
  have hpr_ne : ∀ j : ℤ, j ≠ n → ∀ x ∈ deg f h j, pr x = 0 := fun j hj x hx =>
    DirectSum.decompose_of_mem_ne _ hx hj
  have h1 : ∀ (t : ι) (u : g t ⟶ h), ∃ y ∈ deg (g t) h (n - d t), pr (s t ≫ u) = s t ≫ y := by
    intro t u
    let : DirectSum.Decomposition (deg (g t) h) := (isInternal (g t) h).chooseDecomposition
    induction u using DirectSum.Decomposition.inductionOn (deg (g t) h) with
    | zero => exact ⟨0, zero_mem _, by rw [Limits.comp_zero, map_zero]⟩
    | @homogeneous j u =>
      by_cases hj : d t + j = n
      · exact ⟨u, mem_of_eq (by omega) u.2, hpr_same _ (mem_of_eq hj (comp_mem (hs t) u.2))⟩
      · exact ⟨0, zero_mem _,
          by rw [hpr_ne (d t + j) hj _ (comp_mem (hs t) u.2), Limits.comp_zero]⟩
    | add u u' hu hu' =>
      obtain ⟨y, hy, e⟩ := hu
      obtain ⟨y', hy', e'⟩ := hu'
      exact ⟨y + y', add_mem hy hy',
        by rw [Preadditive.comp_add, map_add, e, e', Preadditive.comp_add]⟩
  choose y hy hy' using fun t => h1 t (u t)
  refine ⟨y, hy, ?_⟩
  rw [← hpr_same _ hx, map_sum]
  exact Finset.sum_congr rfl fun t _ => hy' t

/-- The two finiteness properties of the 2-morphisms from an endomorphism `w` of an object to
the identity 1-morphism (the degrees are bounded below, and every homogeneous part is finitely
generated modulo the 2-morphisms divisible by an endomorphism of positive degree of the
identity 1-morphism) hold for `w` when the identity 2-morphism of `w` is a finite sum of
2-morphisms `s t ≫ s' t` through 1-morphisms `v t` that have the two properties, with every
`s t` homogeneous. -/
theorem endoFD_of_sum_comp_eq_id {k : Type*} [Semiring k] [∀ a b : B, Linear k (a ⟶ b)]
    {w : a ⟶ a} {ι : Type*} (T : Finset ι) (v : ι → (a ⟶ a)) (d : ι → ℤ)
    (s : ∀ t, w ⟶ v t) (s' : ∀ t, v t ⟶ w) (hs : ∀ t, s t ∈ deg w (v t) (d t))
    (hsum : ∑ t ∈ T, s t ≫ s' t = 𝟙 w)
    (hv : ∀ t, (∃ N : ℤ, ∀ n < N, deg (v t) (𝟙 a) n = ⊥) ∧
      ∀ n : ℤ, ∃ S : Finset (v t ⟶ 𝟙 a), ∀ x ∈ deg (v t) (𝟙 a) n,
        ∃ y ∈ Submodule.span k (S : Set (v t ⟶ 𝟙 a)),
          x - y ∈ AddSubgroup.closure {z : v t ⟶ 𝟙 a | ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a)
            (η : v t ⟶ 𝟙 a), 0 < m ∧ π ∈ deg (𝟙 a) (𝟙 a) m ∧
              z = (λ_ (v t)).inv ≫ π ▷ v t ≫ (λ_ (v t)).hom ≫ η}) :
    (∃ N : ℤ, ∀ n < N, deg w (𝟙 a) n = ⊥) ∧
      ∀ n : ℤ, ∃ S : Finset (w ⟶ 𝟙 a), ∀ x ∈ deg w (𝟙 a) n,
        ∃ y ∈ Submodule.span k (S : Set (w ⟶ 𝟙 a)),
          x - y ∈ AddSubgroup.closure {z : w ⟶ 𝟙 a | ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a)
            (η : w ⟶ 𝟙 a), 0 < m ∧ π ∈ deg (𝟙 a) (𝟙 a) m ∧
              z = (λ_ w).inv ≫ π ▷ w ≫ (λ_ w).hom ≫ η} := by
  classical
  -- every homogeneous 2-morphism is a sum of composites with homogeneous 2-morphisms
  have key : ∀ (n : ℤ) (x : w ⟶ 𝟙 a), x ∈ deg w (𝟙 a) n →
      ∃ y : ∀ t, v t ⟶ 𝟙 a, (∀ t, y t ∈ deg (v t) (𝟙 a) (n - d t)) ∧
        x = ∑ t ∈ T, s t ≫ y t := by
    intro n x hx
    have e : x = ∑ t ∈ T, s t ≫ s' t ≫ x :=
      calc x = 𝟙 w ≫ x := (Category.id_comp x).symm
        _ = (∑ t ∈ T, s t ≫ s' t) ≫ x := by rw [hsum]
        _ = ∑ t ∈ T, s t ≫ s' t ≫ x := by
          rw [Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun t _ => Category.assoc _ _ _
    rw [e] at hx
    obtain ⟨y, hy, e'⟩ := exists_homogeneous_of_sum_comp_mem T v d s hs (fun t => s' t ≫ x) hx
    exact ⟨y, hy, e.trans e'⟩
  choose N hN using fun t => (hv t).1
  refine ⟨?_, fun n => ?_⟩
  · obtain ⟨M, hM⟩ := (T.image fun t => -(N t + d t)).exists_le
    refine ⟨-M, fun n hn => ?_⟩
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := key n x hx
    rw [AddSubgroup.mem_bot]
    refine Finset.sum_eq_zero fun t ht => ?_
    have h1 : -(N t + d t) ≤ M := hM _ (Finset.mem_image_of_mem _ ht)
    have h2 := hy t
    rw [hN t (n - d t) (by omega), AddSubgroup.mem_bot] at h2
    rw [h2, Limits.comp_zero]
  · choose S hS using fun t => (hv t).2 (n - d t)
    refine ⟨T.biUnion fun t => (S t).image fun z => s t ≫ z, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := key n x hx
    choose z hz hz' using fun t => hS t (y t) (hy t)
    refine ⟨∑ t ∈ T, s t ≫ z t, Submodule.sum_mem _ fun t ht => ?_, ?_⟩
    · have h1 : ∀ z ∈ Submodule.span k (S t : Set (v t ⟶ 𝟙 a)),
          s t ≫ z ∈ Submodule.span k
            ((T.biUnion fun t => (S t).image fun z => s t ≫ z : Finset (w ⟶ 𝟙 a)) :
              Set (w ⟶ 𝟙 a)) := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_biUnion.2
            ⟨t, ht, Finset.mem_image_of_mem _ (Finset.mem_coe.1 hz)⟩))
        | zero => rw [Limits.comp_zero]; exact zero_mem _
        | add z z' _ _ ih ih' => rw [Preadditive.comp_add]; exact add_mem ih ih'
        | smul r z _ ih => rw [Linear.comp_smul]; exact Submodule.smul_mem _ r ih
      exact h1 _ (hz t)
    · rw [← Finset.sum_sub_distrib]
      refine sum_mem fun t _ => ?_
      rw [← Preadditive.comp_sub]
      have h2 : ∀ x ∈ AddSubgroup.closure {z : v t ⟶ 𝟙 a | ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a)
          (η : v t ⟶ 𝟙 a), 0 < m ∧ π ∈ deg (𝟙 a) (𝟙 a) m ∧
            z = (λ_ (v t)).inv ≫ π ▷ v t ≫ (λ_ (v t)).hom ≫ η},
          s t ≫ x ∈ AddSubgroup.closure {z : w ⟶ 𝟙 a | ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a)
            (η : w ⟶ 𝟙 a), 0 < m ∧ π ∈ deg (𝟙 a) (𝟙 a) m ∧
              z = (λ_ w).inv ≫ π ▷ w ≫ (λ_ w).hom ≫ η} := by
        intro x hx
        induction hx using AddSubgroup.closure_induction with
        | mem x hx =>
          obtain ⟨m, π, η, hm, hπ, rfl⟩ := hx
          exact AddSubgroup.subset_closure ⟨m, π, s t ≫ η, hm, hπ, comp_idEndAct (s t) π η⟩
        | zero => rw [Limits.comp_zero]; exact zero_mem _
        | add x x' _ _ ih ih' => rw [Preadditive.comp_add]; exact add_mem ih ih'
        | neg x _ ih => rw [Preadditive.comp_neg]; exact neg_mem ih
      exact h2 _ (hz' t)

/-- The two finiteness properties of the 2-morphisms from an endomorphism `w` of an object to
the identity 1-morphism hold for `w` when the identity 2-morphism of `w` is the sum of a
2-morphism `σ ≫ σ'` through a 1-morphism `g` and of finitely many 2-morphisms `s t ≫ s' t`
through a 1-morphism `e`, where `g` and `e` have the two properties and `σ` and the `s t` are
homogeneous. -/
theorem endoFD_of_comp_add_sum_comp_eq_id {k : Type*} [Semiring k]
    [∀ a b : B, Linear k (a ⟶ b)] {w g e : a ⟶ a} (σ : w ⟶ g) (σ' : g ⟶ w) {d₀ : ℤ}
    (hσ : σ ∈ deg w g d₀) {ι : Type*} (T : Finset ι) {d : ι → ℤ} (s : ι → (w ⟶ e))
    (s' : ι → (e ⟶ w)) (hs : ∀ t, s t ∈ deg w e (d t))
    (hsum : σ ≫ σ' + ∑ t ∈ T, s t ≫ s' t = 𝟙 w)
    (hg : (∃ N : ℤ, ∀ n < N, deg g (𝟙 a) n = ⊥) ∧
      ∀ n : ℤ, ∃ S : Finset (g ⟶ 𝟙 a), ∀ x ∈ deg g (𝟙 a) n,
        ∃ y ∈ Submodule.span k (S : Set (g ⟶ 𝟙 a)),
          x - y ∈ AddSubgroup.closure {z : g ⟶ 𝟙 a | ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a)
            (η : g ⟶ 𝟙 a), 0 < m ∧ π ∈ deg (𝟙 a) (𝟙 a) m ∧
              z = (λ_ g).inv ≫ π ▷ g ≫ (λ_ g).hom ≫ η})
    (he : (∃ N : ℤ, ∀ n < N, deg e (𝟙 a) n = ⊥) ∧
      ∀ n : ℤ, ∃ S : Finset (e ⟶ 𝟙 a), ∀ x ∈ deg e (𝟙 a) n,
        ∃ y ∈ Submodule.span k (S : Set (e ⟶ 𝟙 a)),
          x - y ∈ AddSubgroup.closure {z : e ⟶ 𝟙 a | ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a)
            (η : e ⟶ 𝟙 a), 0 < m ∧ π ∈ deg (𝟙 a) (𝟙 a) m ∧
              z = (λ_ e).inv ≫ π ▷ e ≫ (λ_ e).hom ≫ η}) :
    (∃ N : ℤ, ∀ n < N, deg w (𝟙 a) n = ⊥) ∧
      ∀ n : ℤ, ∃ S : Finset (w ⟶ 𝟙 a), ∀ x ∈ deg w (𝟙 a) n,
        ∃ y ∈ Submodule.span k (S : Set (w ⟶ 𝟙 a)),
          x - y ∈ AddSubgroup.closure {z : w ⟶ 𝟙 a | ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a)
            (η : w ⟶ 𝟙 a), 0 < m ∧ π ∈ deg (𝟙 a) (𝟙 a) m ∧
              z = (λ_ w).inv ≫ π ▷ w ≫ (λ_ w).hom ≫ η} :=
  endoFD_of_sum_comp_eq_id (k := k) (Finset.insertNone T) (fun o => o.elim g fun _ => e)
    (fun o => o.elim d₀ d) (fun o => match o with | none => σ | some t => s t)
    (fun o => match o with | none => σ' | some t => s' t)
    (fun o => match o with | none => hσ | some t => hs t)
    (by rw [Finset.sum_insertNone]; exact hsum)
    (fun o => match o with | none => hg | some _ => he)

end CategoryTheory.Bicategory.Grading

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} {α : I → X}
  {h : I → X →+ ℤ}

namespace Spanning

/-- The number of pairs of a letter `E` standing before a letter `F` in a word. -/
def orderDefect : List (Letter I) → ℕ
  | [] => 0
  | l :: w => (if l.1 = 1 then w.countP (fun l' => l'.1 = -1) else 0) + orderDefect w

/-- Exchanging two adjacent letters `E_i F_j` lowers the number of pairs of a letter `E` before
a letter `F` by one. -/
theorem orderDefect_swap (p q : List (Letter I)) (i j : I) :
    orderDefect (p ++ [((1 : ℤˣ), i), (-1, j)] ++ q) =
      orderDefect (p ++ [((-1 : ℤˣ), j), (1, i)] ++ q) + 1 := by
  induction p with
  | nil =>
    simp only [List.nil_append, List.cons_append, orderDefect, ↓reduceIte, decide_true,
      List.countP_cons_of_pos, neg_units_ne_self, zero_add]
    omega
  | cons l p ih =>
    have e : List.countP (fun l' : Letter I => decide (l'.1 = -1))
        (p ++ [((1 : ℤˣ), i), (-1, j)] ++ q) =
        List.countP (fun l' : Letter I => decide (l'.1 = -1))
          (p ++ [((-1 : ℤˣ), j), (1, i)] ++ q) := by
      simp only [List.countP_append, List.countP_cons, List.countP_nil]
      omega
    simp only [List.cons_append, orderDefect, ih, e]
    omega

/-- A word without two adjacent letters `E_i F_j` is a word `F_b E_x`. -/
theorem exists_eq_Fword_append_Eword (w : List (Letter I))
    (hw : ∀ p i j q, w ≠ p ++ [((1 : ℤˣ), i), (-1, j)] ++ q) :
    ∃ b x, w = Fword b ++ Eword x := by
  induction w with
  | nil => exact ⟨[], [], rfl⟩
  | cons l w ih =>
    obtain ⟨b, x, rfl⟩ := ih fun p i j q e => hw (l :: p) i j q (by rw [e]; rfl)
    obtain ⟨ε, i⟩ := l
    rcases Int.units_eq_one_or ε with rfl | rfl
    · cases b with
      | nil => exact ⟨[], i :: x, rfl⟩
      | cons j b => exact absurd rfl (hw [] i j (Fword b ++ Eword x))
    · exact ⟨i :: b, x, rfl⟩

end Spanning

section Reduction

variable [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

variable [Fact (IsBubbleCompatible α h Q c)]

/-- The finiteness properties at a word `p x q` from those at the words `p y q` and `p z q`,
when the relations of `U` write the identity of the word `x`, in the region on the left of `q`,
as `σ ; σ' + ∑ A t ; B t` with spans of diagrams `σ` from `x` to `y` and `A t` from `x` to `z`
that are homogeneous. -/
theorem U.endoFD_of_rel {a : U k α h Q c} (p q : List (Letter I)) {x y z : List (Letter I)}
    (hx : wordAct (act α) (p ++ x ++ q) a.as = a.as)
    (hy : wordAct (act α) (p ++ y ++ q) a.as = a.as)
    (hz : wordAct (act α) (p ++ z ++ q) a.as = a.as)
    {σ σ' : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hσ : σ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (wordAct (act α) q a.as) x y)
    (hσ' : σ' ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (wordAct (act α) q a.as) y x)
    {d₀ : ℤ} (hσd : σ ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) d₀)
    {ι : Type*} (T : Finset ι) {A B : ι → PreCell k (Letter I) (Gen I X (LeftGen I X))}
    {d : ι → ℤ}
    (hA : ∀ t, A t ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (wordAct (act α) q a.as) x z)
    (hB : ∀ t, B t ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (wordAct (act α) q a.as) z x)
    (hAd : ∀ t, A t ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) (d t))
    (hrel : σ * σ' + ∑ t ∈ T, A t * B t - 1 ∈ U.rel α h k Q c (wordAct (act α) q a.as) x x)
    (Hy : U.EndoFD C hα hQ0 hQ (homMk (p ++ y ++ q) hy : a ⟶ a))
    (Hz : U.EndoFD C hα hQ0 hQ (homMk (p ++ z ++ q) hz : a ⟶ a)) :
    U.EndoFD C hα hQ0 hQ (homMk (p ++ x ++ q) hx : a ⟶ a) := by
  set f : a ⟶ a := homMk (p ++ x ++ q) hx
  set g : a ⟶ a := homMk (p ++ y ++ q) hy
  set e : a ⟶ a := homMk (p ++ z ++ q) hz
  have hrel' : whisk k p q σ * whisk k p q σ' +
      ∑ t ∈ T, whisk k p q (A t) * whisk k p q (B t) - 1 ∈
      U.rel α h k Q c a.as (p ++ x ++ q) (p ++ x ++ q) := by
    have e1 := whisk_mem_ideal p q hrel
    simpa only [map_sub, map_add, map_mul, map_sum, map_one] using e1
  have hσσ' := mul_mem_cells (whisk_mem_cells p q hσ) (whisk_mem_cells p q hσ')
  have hAB : ∀ t, whisk k p q (A t) * whisk k p q (B t) ∈ cells k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) a.as (p ++ x ++ q) (p ++ x ++ q) := fun t =>
    mul_mem_cells (whisk_mem_cells p q (hA t)) (whisk_mem_cells p q (hB t))
  have hsAB : ∑ t ∈ T, whisk k p q (A t) * whisk k p q (B t) ∈ cells k (act α)
      (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as (p ++ x ++ q) (p ++ x ++ q) :=
    Submodule.sum_mem _ fun t _ => hAB t
  -- the 2-morphisms
  let S : f ⟶ g := cell f g (whisk k p q σ) (whisk_mem_cells p q hσ)
  let S' : g ⟶ f := cell g f (whisk k p q σ') (whisk_mem_cells p q hσ')
  let P : ι → (f ⟶ e) := fun t => cell f e (whisk k p q (A t)) (whisk_mem_cells p q (hA t))
  let P' : ι → (e ⟶ f) := fun t => cell e f (whisk k p q (B t)) (whisk_mem_cells p q (hB t))
  let SS : f ⟶ f := cell f f _ hσσ'
  let PP : ι → (f ⟶ f) := fun t => cell f f _ (hAB t)
  let sPP : f ⟶ f := cell f f _ hsAB
  have e2 : sPP = ∑ t ∈ T, PP t := cell_sum (f := f) (g := f) T _ hAB
  have e3 : (cell f f _ (add_mem hσσ' hsAB) : f ⟶ f) = 𝟙 f := cell_eq_cell_iff.2 hrel'
  have e4 : (cell f f _ (add_mem hσσ' hsAB) : f ⟶ f) = SS + sPP :=
    cell_add (f := f) (g := f) hσσ' hsAB
  have hsum : S ≫ S' + ∑ t ∈ T, P t ≫ P' t = 𝟙 f :=
    (congrArg (fun z : f ⟶ f => SS + z) e2.symm).trans (e4.symm.trans e3)
  exact @Grading.endoFD_of_comp_add_sum_comp_eq_id _ _ _ (U.grading k α h Q c C hα hQ0 hQ) a k
    _ _ f g e S S' d₀ (mk_mem_grading_deg _ _ _ (whisk_mem_homogeneousPart p q hσd)) ι T d P P'
    (fun t => mk_mem_grading_deg _ _ _ (whisk_mem_homogeneousPart p q (hAd t))) hsum Hy Hz

/-- The finiteness properties at a word with two adjacent letters `E_i F_j`, `i ≠ j`, from those
at the word with the letters `F_j E_i` in their place: the sideways crossings `σ_ij` and
`σ'_ij` are inverse to each other. -/
theorem U.endoFD_of_swap_of_ne {a : U k α h Q c} (p q : List (Letter I)) {i j : I}
    (hij : i ≠ j) (hw : wordAct (act α) (p ++ [(1, i), (-1, j)] ++ q) a.as = a.as)
    (hw' : wordAct (act α) (p ++ [(-1, j), (1, i)] ++ q) a.as = a.as)
    (H : U.EndoFD C hα hQ0 hQ (homMk (p ++ [(-1, j), (1, i)] ++ q) hw' : a ⟶ a)) :
    U.EndoFD C hα hQ0 hQ (homMk (p ++ [(1, i), (-1, j)] ++ q) hw : a ⟶ a) := by
  have hmem : sigma k α (wordAct (act α) q a.as) i j * sigma' k α (wordAct (act α) q a.as) i j -
      1 ∈ extendedRel k α h c (wordAct (act α) q a.as) [(1, i), (-1, j)] [(1, i), (-1, j)] :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩))))))))
  have h3 : sigma k α (wordAct (act α) q a.as) i j * sigma' k α (wordAct (act α) q a.as) i j -
      1 ∈ U.rel α h k Q c (wordAct (act α) q a.as) [(1, i), (-1, j)] [(1, i), (-1, j)] :=
    mem_ideal_of_mem (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c _ _ _ hmem)
  exact U.endoFD_of_rel C hα hQ0 hQ p q hw hw' hw' (sigma_mem_cells _ i j)
    (sigma'_mem_cells _ i j) (sigma_mem_homogeneousPart (leftDeg C h) hα _ i j)
    (∅ : Finset ℕ) (A := fun _ => 0) (B := fun _ => 0) (d := fun _ => 0)
    (fun _ => zero_mem _) (fun _ => zero_mem _) (fun _ => zero_mem _)
    (by rw [Finset.sum_empty, add_zero]; exact h3) H H

/-- The finiteness properties at a word with two adjacent letters `E_i F_i` from those at the
word with the letters `F_i E_i` in their place and at the word without the two letters: the
identity of `E_i F_i 1_λ` is the sum of `-σ_ii ; σ'_ii` and of 2-morphisms through `1_λ`
that begin with a cap `ε_i` with dots. -/
theorem U.endoFD_of_swap_of_eq {a : U k α h Q c} (p q : List (Letter I)) (i : I)
    (hw : wordAct (act α) (p ++ [(1, i), (-1, i)] ++ q) a.as = a.as)
    (hw' : wordAct (act α) (p ++ [(-1, i), (1, i)] ++ q) a.as = a.as)
    (hw'' : wordAct (act α) (p ++ [] ++ q) a.as = a.as)
    (H : U.EndoFD C hα hQ0 hQ (homMk (p ++ [(-1, i), (1, i)] ++ q) hw' : a ⟶ a))
    (H' : U.EndoFD C hα hQ0 hQ (homMk (p ++ [] ++ q) hw'' : a ⟶ a)) :
    U.EndoFD C hα hQ0 hQ (homMk (p ++ [(1, i), (-1, i)] ++ q) hw : a ⟶ a) := by
  set lam : X := wordAct (act α) q a.as
  have hmem : 1 + sigma k α lam i i * sigma' k α lam i i -
      ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
        gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
          ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂) ∈
      extendedRel k α h c lam [(1, i), (-1, i)] [(1, i), (-1, i)] :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))))))
  have h3 := mem_ideal_of_mem
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
    (Set.mem_union_right _ hmem) (extendedRel_subset_cells h c lam _ _ hmem)
  refine U.endoFD_of_rel C hα hQ0 hQ p q hw hw' hw'' (sigma_mem_cells lam i i)
    (neg_mem (sigma'_mem_cells lam i i)) (sigma_mem_homogeneousPart (leftDeg C h) hα lam i i)
    (Finset.range (h i lam).toNat)
    (A := fun t => gen k α lam [] (Gen.dot i) [(-1, i)] ^ t * gen k α lam [] (Gen.counit i) [])
    (B := fun t => ∑ f₂ ∈ Finset.range ((h i lam).toNat - t),
      ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
        gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - t - f₂))
    (fun t => mul_mem_cells (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) t)
      (gen_counit_mem_cells lam [] i []))
    (fun t => Submodule.sum_mem _ fun f₂ _ => mul_mem_cells (mul_mem_cells
      (ccwBubble_mem_cells h c lam i f₂) (gen_lunit_mem_cells lam [] i []))
      (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) _))
    (fun t => mul_mem_homogeneousPart (pow_mem_homogeneousPart
      (gen_dot_mem_homogeneousPart C h (leftDeg C h) lam [] i [(-1, i)]) t)
      (gen_counit_mem_homogeneousPart C h (leftDeg C h) lam [] i [])) ?_ H H'
  have e : sigma k α lam i i * -sigma' k α lam i i +
      ∑ t ∈ Finset.range (h i lam).toNat,
        gen k α lam [] (Gen.dot i) [(-1, i)] ^ t * gen k α lam [] (Gen.counit i) [] *
          ∑ f₂ ∈ Finset.range ((h i lam).toNat - t),
            ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
              gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - t - f₂) - 1 =
      -(1 + sigma k α lam i i * sigma' k α lam i i -
        ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
            ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
            gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂)) := by
    simp only [Finset.mul_sum, ← mul_assoc, mul_neg]
    abel
  rw [e]
  exact neg_mem h3

/-- The finiteness properties `KacMoody.U.EndoFD` hold for every endomorphism word of the
2-category `U` of Khovanov and Lauda as soon as they hold for the words `F_b E_x`, in which no
letter `E` stands before a letter `F`. -/
theorem U.endoFD_of_normallyOrdered
    (H : ∀ (a : U k α h Q c) (br x : List I)
      (hw : wordAct (act α) ((Spanning.Fword br).reverse ++ Spanning.Eword x) a.as = a.as),
      U.EndoFD C hα hQ0 hQ (homMk ((Spanning.Fword br).reverse ++ Spanning.Eword x) hw : a ⟶ a))
    (a : U k α h Q c) (w : a ⟶ a) : U.EndoFD C hα hQ0 hQ w := by
  obtain ⟨w, hw⟩ := w
  suffices key : ∀ (n m : ℕ) (w : List (Letter I)), w.length = n → Spanning.orderDefect w = m →
      ∀ hw : wordAct (act α) w a.as = a.as, U.EndoFD C hα hQ0 hQ (homMk w hw : a ⟶ a) from
    key _ _ w rfl rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro w hn hm hw
  by_cases hex : ∃ p i j q, w = p ++ [((1 : ℤˣ), i), (-1, j)] ++ q
  · obtain ⟨p, i, j, q, rfl⟩ := hex
    have hw' : wordAct (act α) (p ++ [(-1, j), (1, i)] ++ q) a.as = a.as := by
      refine Eq.trans ?_ hw
      simp only [wordAct_append, wordAct_cons, wordAct_nil, act_one, act_neg_one]
      congr 1
      abel
    have H1 := ihm (Spanning.orderDefect (p ++ [((-1 : ℤˣ), j), (1, i)] ++ q))
      (by rw [← hm, Spanning.orderDefect_swap]; omega) (p ++ [(-1, j), (1, i)] ++ q)
      (by rw [← hn]; simp) rfl hw'
    by_cases hij : i = j
    · subst hij
      have hw'' : wordAct (act α) (p ++ [] ++ q) a.as = a.as := by
        refine Eq.trans ?_ hw
        simp only [wordAct_append, wordAct_cons, wordAct_nil, act_one, act_neg_one]
        congr 1
        abel
      exact U.endoFD_of_swap_of_eq C hα hQ0 hQ p q i hw hw' hw'' H1
        (ihn (p ++ [] ++ q).length (by rw [← hn]; simp) _ (p ++ [] ++ q) rfl rfl hw'')
    · exact U.endoFD_of_swap_of_ne C hα hQ0 hQ p q hij hw hw' H1
  · obtain ⟨b, x, rfl⟩ := Spanning.exists_eq_Fword_append_Eword w
      fun p i j q e => hex ⟨p, i, j, q, e⟩
    have e : (Spanning.Fword b.reverse).reverse ++ Spanning.Eword x =
        Spanning.Fword b ++ Spanning.Eword x := by
      rw [← Spanning.Fword_reverse, List.reverse_reverse]
    have key : ∀ (w' : List (Letter I)) (_ : w' = Spanning.Fword b ++ Spanning.Eword x)
        (hw' : wordAct (act α) w' a.as = a.as),
        U.EndoFD C hα hQ0 hQ (homMk w' hw' : a ⟶ a) →
          U.EndoFD C hα hQ0 hQ (homMk (Spanning.Fword b ++ Spanning.Eword x) hw : a ⟶ a) := by
      intro w' e' hw' H'
      subst e'
      exact H'
    exact key _ e (e ▸ hw) (H a b.reverse x (e ▸ hw))

end Reduction

end KacMoody
