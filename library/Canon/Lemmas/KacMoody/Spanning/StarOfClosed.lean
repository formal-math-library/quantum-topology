/-
The spanning of the 2-morphisms to the empty word from the closure of the normal forms.
-/
import Canon.Lemmas.KacMoody.Spanning.Order
import Canon.Lemmas.KacMoody.Spanning.Caps

/-!
# From the closure of the normal forms to the spanning statement

When the normal forms have the closure properties `KacMoody.Spanning.Closed` at every word and
are stable under the caps `ε'`, every layer that is a diagram maps normal forms to normal forms
(`KacMoody.Spanning.nf_layerOp`), so the family of every diagram to the empty word is a normal
form at the word where the diagram starts (`KacMoody.Spanning.nf_rep_prod`). At a word
`F_b E_x` a normal form is a combination of the families `T (capsOp a b.reverse (B (seed a)))`
(`KacMoody.Spanning.NF.mem_span_base`), which gives the spanning statement
`KacMoody.Spanning.Star` (`KacMoody.Spanning.star_of_closed`).
-/

universe u v w

open PresentedBicategory

namespace KacMoody

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- A word `F_b E_x` determines the two sequences of colours. -/
theorem Fword_reverse_append_Eword_inj {br br' x x' : List I}
    (hw : (Fword br).reverse ++ Eword x = (Fword br').reverse ++ Eword x') :
    br = br' ∧ x = x' := by
  have key : ∀ (b b' y y' : List I) (z : Letter I) (q : List (Letter I)),
      (Fword b).reverse ++ z :: q = (Fword b').reverse → Eword y' = z :: q ++ Eword y → False := by
    intro b b' y y' z q h1 h2
    obtain ⟨s, i⟩ := z
    have hz1 : ((s, i) : Letter I) ∈ Fword b' := by
      rw [← List.mem_reverse, ← h1]
      simp
    have hz2 : ((s, i) : Letter I) ∈ Eword y' := by
      rw [h2]
      simp
    obtain ⟨j, -, hj⟩ := List.mem_map.1 hz1
    obtain ⟨j', -, hj'⟩ := List.mem_map.1 hz2
    exact E_ne_F j' j (hj'.trans hj.symm)
  have hF : (Fword br).reverse = (Fword br').reverse ∧ Eword x = Eword x' := by
    rcases List.append_eq_append_iff.1 hw with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · match a', h1, h2 with
      | [], h1, h2 => exact ⟨by simpa using h1.symm, by simpa using h2⟩
      | z :: q, h1, h2 => exact (key br br' x' x z q h1.symm h2).elim
    · match c', h1, h2 with
      | [], h1, h2 => exact ⟨by simpa using h1, by simpa using h2.symm⟩
      | z :: q, h1, h2 => exact (key br' br x x' z q h1.symm h2).elim
  have hinjF : Function.Injective fun i : I => (((-1 : ℤˣ), i) : Letter I) :=
    fun i j hij => (Prod.mk.inj hij).2
  have hinjE : Function.Injective fun i : I => (((1 : ℤˣ), i) : Letter I) :=
    fun i j hij => (Prod.mk.inj hij).2
  exact ⟨List.map_injective_iff.2 hinjF (List.reverse_injective hF.1),
    List.map_injective_iff.2 hinjE hF.2⟩

/-- The seed is a normal form at the empty word. -/
theorem nf_seed (a : X) : NF a [] (seed k α R a) := by
  have h := NF.base (a := a) (α := α) (R := R) [] [] (P a [] (Eword [])) 1 (PosOp.id [])
    (one_mem _)
  simpa [P_seed] using h

section Closed

variable {a : X} (hall : ∀ w : List (Letter I), Closed k α R a w)
  (hlc : ∀ (ur : List (Letter I)) (i : I) (v : List (Letter I)) (f : UFam k α R a),
    NF a (ur.reverse ++ v) f → NF a (ur.reverse ++ (-1, i) :: (1, i) :: v) (Zlcounit a ur i v f))

include hall hlc in
/-- When the normal forms are closed under the generating 2-morphisms, a layer that is a
diagram maps the normal forms at the word where it ends to normal forms at the word where it
starts. -/
theorem nf_layerOp {l : Layer (Letter I) (Gen I X (LeftGen I X))}
    (hl : IsLayer (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a l)
    {f : UFam k α R a} (hf : NF a (l.1 ++ Gen.cod leftCod l.2.1 ++ l.2.2) f) :
    NF a (l.1 ++ Gen.dom leftDom l.2.1 ++ l.2.2)
      (layerOp k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a l f) := by
  obtain ⟨u, g, v⟩ := l
  have hreg : Gen.reg leftReg g = wordAct (act α) v a := hl.1
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩
  · have hlam : lam = wordAct (act α) v a := hreg
    subst hlam
    have e : layerOp k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (u, Sum.inl (i, wordAct (act α) v a), v) = Zdot a u.reverse i v := by
      rw [Zdot, Zgen, List.reverse_reverse]
      rfl
    rw [e]
    exact ((hall _).dot u.reverse i v rfl f (hf.congr (by simp [Gen.cod]))).congr
      (by simp [Gen.dom])
  · have hlam : lam = wordAct (act α) v a := hreg
    subst hlam
    have e : layerOp k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (u, Sum.inr (Sum.inl (i, j, wordAct (act α) v a)), v) = Zcross a u.reverse i j v := by
      rw [Zcross, Zgen, List.reverse_reverse]
      rfl
    rw [e]
    exact ((hall _).cross u.reverse i j v rfl f (hf.congr (by simp [Gen.cod]))).congr
      (by simp [Gen.dom])
  · have hlam : lam = wordAct (act α) v a := hreg
    subst hlam
    have e : layerOp k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (u, Sum.inr (Sum.inr (Sum.inl (i, wordAct (act α) v a))), v) = Zunit a u.reverse i v := by
      rw [Zunit, Zgen, List.reverse_reverse]
      rfl
    rw [e]
    exact ((hall _).unit u.reverse i v rfl f (hf.congr (by simp [Gen.cod]))).congr
      (by simp [Gen.dom])
  · have hlam : lam = wordAct (act α) v a := hreg
    subst hlam
    have e : layerOp k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (u, Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, wordAct (act α) v a)))), v) =
          Zcounit a u.reverse i v := by
      rw [Zcounit, Zgen, List.reverse_reverse]
      rfl
    rw [e]
    have h1 := NF.cap u.reverse i v 0 f (hf.congr (by simp [Gen.cod]))
    rw [pow_zero, Module.End.one_apply] at h1
    exact h1.congr (by simp [Gen.dom])
  · have hlam : lam = wordAct (act α) v a := hreg
    subst hlam
    have e : layerOp k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (u, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, wordAct (act α) v a))))), v) =
          Zlunit a u.reverse i v := by
      rw [Zlunit, Zgen, List.reverse_reverse]
      rfl
    rw [e]
    exact ((hall _).lunit u.reverse i v rfl f (hf.congr (by simp [Gen.cod, leftCod]))).congr
      (by simp [Gen.dom, leftDom])
  · have hlam : lam = wordAct (act α) v a := hreg
    subst hlam
    have e : layerOp k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (u, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, wordAct (act α) v a))))), v) =
          Zlcounit a u.reverse i v := by
      rw [Zlcounit, Zgen, List.reverse_reverse]
      rfl
    rw [e]
    exact (hlc u.reverse i v f (hf.congr (by simp [Gen.cod, leftCod]))).congr
      (by simp [Gen.dom, leftDom])

include hall hlc in
/-- When the normal forms are closed under the generating 2-morphisms, the family of a diagram
from a word `w` to the empty word is a normal form at `w`, concentrated at `w`. -/
theorem nf_rep_prod {w : List (Letter I)} {d : List (Layer (Letter I) (Gen I X (LeftGen I X)))}
    (hd : IsDiag (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a w [] d) :
    NF a w (rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (d.map (FreeAlgebra.ι k)).prod (seed k α R a)) ∧
      P a [] w (rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (d.map (FreeAlgebra.ι k)).prod (seed k α R a)) =
      rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        (d.map (FreeAlgebra.ι k)).prod (seed k α R a) := by
  induction d generalizing w with
  | nil =>
    rw [isDiag_nil_iff] at hd
    subst hd
    rw [List.map_nil, List.prod_nil, map_one, Module.End.one_apply]
    exact ⟨nf_seed a, P_seed a⟩
  | cons l d ih =>
    obtain ⟨h1, h2, rfl, h4⟩ := hd
    rw [List.map_cons, List.prod_cons, map_mul, rep_ι, Module.End.mul_apply]
    refine ⟨nf_layerOp hall hlc ⟨h1, h2⟩ (ih h4).1, ?_⟩
    rw [P, List.reverse_nil, List.nil_append]
    exact wordProj_layerOp a l _

include hall hlc in
/-- When the normal forms are closed under the generating 2-morphisms, the family of a span of
diagrams from a word `w` to the empty word, projected onto the entries at `w`, is a normal form
at `w`. -/
theorem nf_rep_of_mem_cells {w : List (Letter I)}
    {p : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hp : p ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a w []) :
    NF a w (P a [] w (rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a p
      (seed k α R a))) := by
  refine Submodule.span_induction (p := fun p _ => NF a w (P a [] w
    (rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a p
      (seed k α R a)))) ?_ ?_ ?_ ?_ hp
  · rintro p ⟨d, hd, rfl⟩
    have h := nf_rep_prod hall hlc hd
    rw [h.2]
    exact h.1
  · rw [map_zero, LinearMap.zero_apply, map_zero]
    exact NF.zero _
  · intro p q _ _ ihp ihq
    rw [map_add, LinearMap.add_apply, map_add]
    exact NF.add _ _ _ ihp ihq
  · intro r p _ ih
    rw [map_smul, LinearMap.smul_apply, map_smul]
    exact NF.smul _ r _ ih

end Closed

/-- A normal form at a word `F_b E_x` is a combination of the families
`T (capsOp a b.reverse (B (seed a)))`, with `T` a positive operator from `E_x` to
`E_(b.reverse)` behind `F_b` and `B` a polynomial in the bubbles at the empty word. -/
theorem NF.mem_span_base {a : X} {br x : List I} {f : UFam k α R a}
    (hf : NF a ((Fword br).reverse ++ Eword x) f) :
    f ∈ Submodule.span k {g : UFam k α R a | ∃ T B : Module.End k (UFam k α R a),
      PosOp a (Fword br) x br T ∧ B ∈ Algebra.adjoin k (farBub k α R a) ∧
        g = T (capsOp a br (B (seed k α R a)))} := by
  generalize hw : (Fword br).reverse ++ Eword x = w at hf
  induction hf with
  | base br' x' T B hT hB =>
    obtain ⟨rfl, rfl⟩ := Fword_reverse_append_Eword_inj hw
    exact Submodule.subset_span ⟨T, B, hT, hB, rfl⟩
  | sigma ur i j v f _ _ => exact absurd hw (Fword_append_Eword_ne br x _ i j v)
  | cap ur i v t f _ _ => exact absurd hw (Fword_append_Eword_ne br x _ i i v)
  | add w f g _ _ ihf ihg => exact add_mem (ihf hw) (ihg hw)
  | smul w r f _ ih => exact Submodule.smul_mem _ r (ih hw)
  | zero w => exact zero_mem _

/-- **The spanning statement from the closure of the normal forms**: when the normal forms
have the closure properties `KacMoody.Spanning.Closed` at every word and are stable under the
caps `ε'`, every 2-morphism from a word `F_b E_x` to the empty word is a combination of the
families `T (capsOp a b.reverse (B (seed a)))`. -/
theorem star_of_closed (a : X) (hall : ∀ w : List (Letter I), Closed k α R a w)
    (hlc : ∀ (ur : List (Letter I)) (i : I) (v : List (Letter I)) (f : UFam k α R a),
      NF a (ur.reverse ++ v) f →
        NF a (ur.reverse ++ (-1, i) :: (1, i) :: v) (Zlcounit a ur i v f)) :
    Star k α R a := by
  intro br x p hp
  obtain ⟨n, r, g, hsum⟩ := Submodule.mem_span_set'.1
    (NF.mem_span_base (nf_rep_of_mem_cells hall hlc hp))
  have hg : ∀ j, ∃ T B : Module.End k (UFam k α R a), PosOp a (Fword br) x br T ∧
      B ∈ Algebra.adjoin k (farBub k α R a) ∧
        (g j : UFam k α R a) = T (capsOp a br (B (seed k α R a))) := fun j => (g j).2
  choose T B hT hB hgj using hg
  refine ⟨n, fun j => r j • T j, B, fun j => PosOp.smul _ _ (r j) _ (hT j), hB, ?_⟩
  rw [← hsum]
  exact Finset.sum_congr rfl fun j _ => by rw [hgj j, LinearMap.smul_apply]

end Spanning

end KacMoody
