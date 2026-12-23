import Canon.Lemmas.FoamCategories.Kirby.DottedTLRelations
import Canon.Lemmas.FoamCategories.Kirby.PolFunctor
import Canon.Lemmas.FoamCategories.Kirby.PolNonzero

/-!
# Values of the polynomial representation on parallel strands

The value of `FoamCat.DottedTL.pol` on `n` parallel strands is the space of functions on subsets
of the strands, the first strand first, and dots, turnbacks, symmetrisers and dotted cups act
there by the formulas of `FoamCat.Kirby.Pol`.

## Main results

* `FoamCat.DottedTL.flat_turn`, `flat_dottedCup`: the values on generators.
* `FoamCat.DottedTL.flat_symmetrizer`: the value on the symmetriser.
-/

noncomputable section

namespace FoamCat.DottedTL

open CategoryTheory PresentedBicategory Kirby

variable {k : Type} [CommRing k]

/-- The two parts of a vector by the state of its first strand. -/
def slice {n : ℕ} (f : (pol k).obj (obj k (n + 1))) : Bool → (pol k).obj (obj k n) := f

/-- A vector is determined by its two parts. -/
theorem slice_ext {n : ℕ} {f g : (pol k).obj (obj k (n + 1))} (h : ∀ b, slice f b = slice g b) :
    f = g :=
  funext h

/-- A generator next to a further strand on its left acts on both parts. -/
theorem slice_gen_succ {n m : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) (hn' : a + 1 + g.dom + b = n + 1) (hm' : a + 1 + g.cod + b = m + 1)
    (f : (pol k).obj (obj k (n + 1))) (s : Bool) :
    slice ((pol k).map (gen g (a + 1) b hn' hm') f) s =
      (pol k).map (gen g a b hn hm) (slice f s) := by
  rw [pol_gen_succ g a b hn hm hn' hm']
  rfl

/-- A dot on the first strand. -/
theorem slice_dot_zero {n : ℕ} (b : ℕ) (hn : 0 + DottedTLGen.dot.dom + b = n + 1)
    (hm : 0 + DottedTLGen.dot.cod + b = n + 1) (f : (pol k).obj (obj k (n + 1))) (s : Bool) :
    slice ((pol k).map (gen .dot 0 b hn hm) f) s = if s then slice f false else 0 := by
  obtain rfl : b = n := by simp [DottedTLGen.dom] at hn; omega
  rw [pol_gen]
  simp only [FunctorModel.evalList, layer, word, source, target, DottedTLGen.dom, DottedTLGen.cod,
    List.replicate, List.nil_append, List.cons_append, ↓reduceDIte]
  cases s <;> rfl

/-- A cup left of all strands. -/
theorem slice_cup_zero (b : ℕ) (hn : 0 + DottedTLGen.cup.dom + b = b)
    (hm : 0 + DottedTLGen.cup.cod + b = b + 1 + 1) (f : (pol k).obj (obj k b)) (s t : Bool) :
    slice (slice ((pol k).map (gen .cup 0 b hn hm) f) s) t = if s = t then 0 else f := by
  rw [pol_gen]
  simp only [FunctorModel.evalList, layer, word, source, target, DottedTLGen.dom, DottedTLGen.cod,
    List.replicate, List.nil_append, List.cons_append, List.append_nil, ↓reduceDIte]
  cases s <;> cases t <;> rfl

/-- A cap on the first two strands. -/
theorem pol_cap_zero (b : ℕ) (hn : 0 + DottedTLGen.cap.dom + b = b + 1 + 1)
    (hm : 0 + DottedTLGen.cap.cod + b = b) (f : (pol k).obj (obj k (b + 1 + 1))) :
    (pol k).map (gen .cap 0 b hn hm) f =
      slice (slice f true) false + slice (slice f false) true := by
  rw [pol_gen]
  simp only [FunctorModel.evalList, layer, word, source, target, DottedTLGen.dom, DottedTLGen.cod,
    List.replicate, List.nil_append, List.cons_append, List.append_nil, ↓reduceDIte]
  rfl

/-- A vector of `n` strands as a function on the subsets of the strands. -/
def flatFun : ∀ n, (pol k).obj (obj k n) → (Fin n → Bool) → k
  | 0, f, _ => f
  | n + 1, f, s => flatFun n (slice f (s 0)) (Fin.tail s)

/-- A vector of `n` strands as a function on the subsets of the strands, linearly. -/
def flat (n : ℕ) : (pol k).obj (obj k n) →ₗ[k] (Fin n → Bool) → k where
  toFun := flatFun n
  map_add' f g := by
    induction n with
    | zero => rfl
    | succ n ih => funext s; exact congrFun (ih (slice f _) (slice g _)) _
  map_smul' c f := by
    induction n with
    | zero => rfl
    | succ n ih => funext s; exact congrFun (ih (slice f _)) _

/-- One more strand. -/
theorem flat_succ (n : ℕ) (f : (pol k).obj (obj k (n + 1))) (s : Fin (n + 1) → Bool) :
    flat (n + 1) f s = flat n (slice f (s 0)) (Fin.tail s) := rfl

/-- Every function on the subsets is attained, once. -/
theorem flat_bijective (n : ℕ) : Function.Bijective (flat (k := k) n) := by
  induction n with
  | zero =>
    refine ⟨fun f g h => congrFun h Fin.elim0, fun F => ⟨F Fin.elim0, funext fun s => ?_⟩⟩
    exact congrArg F (Subsingleton.elim _ _)
  | succ n ih =>
    refine ⟨fun f g h => slice_ext fun b => ih.1 (funext fun t => ?_), fun F => ?_⟩
    · have := congrFun h (Fin.cons b t)
      rwa [flat_succ, flat_succ, Fin.cons_zero, Fin.tail_cons] at this
    · choose G hG using fun b => ih.2 (fun t => F (Fin.cons b t))
      refine ⟨(G : Bool → (pol k).obj (obj k n)), funext fun s => ?_⟩
      refine (congrFun (hG (s 0)) (Fin.tail s)).trans ?_
      rw [Fin.cons_self_tail]

/-- The turnback of two neighbouring strands with `a` strands before them. -/
theorem flat_cap_cup {n m : ℕ} (a b : ℕ) (hn : a + DottedTLGen.cap.dom + b = n)
    (hm : a + DottedTLGen.cap.cod + b = m) (hm' : a + DottedTLGen.cup.dom + b = m)
    (hn' : a + DottedTLGen.cup.cod + b = n) (i j : Fin n) (hi : (i : ℕ) = a)
    (hj : (j : ℕ) = a + 1) (f : (pol k).obj (obj k n)) :
    flat n ((pol k).map (gen .cup a b hm' hn') ((pol k).map (gen .cap a b hn hm) f)) =
      Pol.turn k i j (flat n f) := by
  induction a generalizing n m with
  | zero =>
    have e₁ : b + 1 + 1 = n := by simp [DottedTLGen.dom] at hn; omega
    have e₂ : b = m := by simp [DottedTLGen.cod] at hm; omega
    subst e₁ e₂
    obtain rfl : i = 0 := Fin.ext hi
    obtain rfl : j = (0 : Fin (b + 1)).succ := Fin.ext (by simpa using hj)
    funext s
    have ht : Fin.tail (Fin.tail (s ∘ Equiv.swap 0 (0 : Fin (b + 1)).succ)) =
        Fin.tail (Fin.tail s) := by
      funext l
      simp [Fin.tail, Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]
    have h1 : Fin.tail (s ∘ Equiv.swap 0 (0 : Fin (b + 1)).succ) 0 = s 0 := by simp [Fin.tail]
    have h2 : Fin.tail s 0 = s (0 : Fin (b + 1)).succ := rfl
    rw [Pol.turn_apply]
    simp only [flat_succ, slice_cup_zero, pol_cap_zero, ht, h1, h2, Function.comp_apply,
      Equiv.swap_apply_left]
    cases s 0 <;> cases s (0 : Fin (b + 1)).succ <;> simp [map_add, Pi.add_apply, add_comm]
  | succ a ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [DottedTLGen.dom] at hn; omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp [DottedTLGen.cod] at hm; omega⟩
    induction i using Fin.cases with
    | zero => simp at hi
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at hj
      | succ j =>
        funext s
        rw [flat_succ,
          slice_gen_succ .cup a b (n := m) (m := n) (by simp [DottedTLGen.dom] at hm' ⊢; omega)
            (by simp [DottedTLGen.cod] at hn' ⊢; omega),
          slice_gen_succ .cap a b (n := n) (m := m) (by simp [DottedTLGen.dom] at hn ⊢; omega)
            (by simp [DottedTLGen.cod] at hm ⊢; omega)]
        refine (congrFun (ih _ _ _ _ i j (by simpa using hi) (by simpa using hj) _)
          (Fin.tail s)).trans ?_
        have hcomp : Fin.tail (s ∘ Equiv.swap i.succ j.succ) = Fin.tail s ∘ Equiv.swap i j := by
          funext l
          simp [Fin.tail, (Fin.succ_injective n).swap_apply]
        rw [Pol.turn_apply, Pol.turn_apply, flat_succ, flat_succ, hcomp, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
        rfl

/-- The value of a turnback. -/
theorem flat_turn {n : ℕ} (i : Fin n) (f : (pol k).obj (obj k (n + 1))) :
    flat (n + 1) ((pol k).map (turnback i) f) =
      Pol.turn k i.castSucc i.succ (flat (n + 1) f) := by
  rw [turnback, Functor.map_comp]
  exact flat_cap_cup (i : ℕ) (n - 1 - i) _ _ _ _ i.castSucc i.succ (Fin.val_castSucc i)
    (Fin.val_succ i) f

/-- The strands around a cup on two new last strands. -/
theorem lastCup_strands (n : ℕ) : n + DottedTLGen.cup.dom + 0 = n ∧
    n + DottedTLGen.cup.cod + 0 = n + 1 + 1 := ⟨rfl, rfl⟩

/-- The strands around a dot on the next to last strand. -/
theorem lastDot_strands (n : ℕ) : n + DottedTLGen.dot.dom + 1 = n + 1 + 1 ∧
    n + DottedTLGen.dot.cod + 1 = n + 1 + 1 := ⟨rfl, rfl⟩

/-- The dotted cup on two new last strands. -/
def lastDottedCup (n : ℕ) : obj k n ⟶ obj k (n + 1 + 1) :=
  gen .cup n 0 (lastCup_strands n).1 (lastCup_strands n).2 ≫
    gen .dot n 1 (lastDot_strands n).1 (lastDot_strands n).2

/-- The value of the dotted cup on two new last strands. -/
theorem flat_dottedCup (n : ℕ) (f : (pol k).obj (obj k n)) :
    flat (n + 1 + 1) ((pol k).map (lastDottedCup n) f) = Pol.dottedCup k (flat n f) := by
  induction n with
  | zero =>
    funext s
    rw [lastDottedCup, Functor.map_comp, ConcreteCategory.comp_apply, flat_succ, flat_succ,
      slice_dot_zero]
    change _ = if s (Fin.last 1) && s (Fin.last 0).castSucc then _ else (0 : k)
    have h2 : Fin.tail s 0 = s (Fin.last 1) := rfl
    have h3 : s (Fin.last 0).castSucc = s 0 := rfl
    rw [h2, h3]
    cases s 0 <;> cases s (Fin.last 1)
    · exact congrFun (map_zero (flat (k := k) 0)) _
    · exact congrFun (map_zero (flat (k := k) 0)) _
    · rw [if_pos rfl, slice_cup_zero, if_pos rfl]
      exact congrFun (map_zero (flat (k := k) 0)) _
    · rw [if_pos rfl, slice_cup_zero, if_neg (by decide)]
      exact congrArg (flat 0 f) (Subsingleton.elim _ _)
  | succ n ih =>
    funext s
    rw [lastDottedCup, Functor.map_comp, ConcreteCategory.comp_apply, flat_succ]
    rw [slice_gen_succ .dot n 1 (n := n + 1 + 1) (m := n + 1 + 1)
        (lastDot_strands n).1 (lastDot_strands n).2,
      slice_gen_succ .cup n 0 (n := n) (m := n + 1 + 1) (lastCup_strands n).1
        (lastCup_strands n).2]
    have key := congrFun (ih (slice f (s 0))) (Fin.tail s)
    rw [lastDottedCup, Functor.map_comp, ConcreteCategory.comp_apply] at key
    exact key.trans rfl

section Field

variable {k : Type} [Field k]

/-- The value of the symmetriser is the symmetriser of the polynomial representation. -/
theorem flat_symmetrizer (n : ℕ) (f : (pol k).obj (obj k (n + 1))) :
    flat (n + 1) ((pol k).map ((dottedTLTwo k n).symmetrizer k : End (obj k (n + 1))) f) =
      (dottedTLTwo_pol k n).symmetrizer k (flat (n + 1) f) := by
  have hperm : ∀ (w : Equiv.Perm (Fin (n + 1))) g,
      flat (n + 1)
          ((pol k).map ((dottedTLTwo k n).toTLElements.permHom w : End (obj k (n + 1))) g) =
        (dottedTLTwo_pol k n).toTLElements.permHom w (flat (n + 1) g) := by
    intro w
    have hw : w ∈ Submonoid.closure
        (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top w
    induction hw using Submonoid.closure_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      intro g
      rw [TLElements.permHom_swap, TLElements.permHom_swap, End.one_def, Functor.map_sub,
        CategoryTheory.Functor.map_id]
      exact (map_sub (flat (n + 1)) _ _).trans (congrArg (flat (n + 1) g - ·) (flat_turn i g))
    | one =>
      intro g
      rw [map_one, map_one, End.one_def, CategoryTheory.Functor.map_id]
      rfl
    | mul u v _ _ hu hv =>
      intro g
      rw [map_mul, map_mul, End.mul_def, Functor.map_comp]
      exact (hu _).trans (congrArg _ (hv g))
  rw [TLElements.symmetrizer, TLElements.symmetrizer, Functor.map_smul]
  erw [Functor.map_sum]
  rw [LinearMap.smul_apply, LinearMap.sum_apply]
  refine (map_smul (flat (n + 1)) _ _).trans (congrArg _ ?_)
  rw [ModuleCat.hom_sum, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun w _ => hperm w f

end Field

end FoamCat.DottedTL
