import Canon.Lemmas.Anyon.MultiplicityFree
import Canon.Published3.FusionCategory.FSymbolSystem
import Canon.Published3.TensorCat.SixjSymbols

/-!
# F-symbols as 6j-symbols without multiplicities

A system of F-symbols over a field is a system of 6j-symbols in which a label splits into two others
in at most one way.
-/

universe v u

namespace Published3.FSymbolSystem

variable {k : Type v} [Field k] {S : Type u} [Fintype S] [DecidableEq S]

/-- A sum over the proofs of a proposition. -/
private theorem sum_plift (p : Prop) [Decidable p] [Fintype (PLift p)] (c : k) :
    ∑ _x : PLift p, c = if p then c else 0 := by
  split_ifs with h
  · have : Unique (PLift p) := ⟨⟨⟨h⟩⟩, fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
  · have : IsEmpty (PLift p) := ⟨fun x => h x.down⟩
    rw [Fintype.sum_empty]

/-- The system of 6j-symbols of a system of F-symbols: the splittings of `c` into `a` and `b` have
one basis vector if the fusion rules allow them, and none if they do not. -/
def sixjSymbols (T : FSymbolSystem k S) : SixjSymbols k S where
  V a b c := PLift (T.N a b c)
  one := T.vacuum
  unitL a := ⟨(T.vacuum_right a a).2 rfl⟩
  unitR a := ⟨(T.vacuum_left a a).2 rfl⟩
  F a b c u l r := T.F a b c u l.1 r.1
  Finv a b c u r l := T.FInv a b c u r.1 l.1
  unitL_unique _ _ := Subsingleton.elim _ _
  unitR_unique _ _ := Subsingleton.elim _ _
  vacuum_right a b x := (T.vacuum_right a b).1 x.down
  vacuum_left a b x := (T.vacuum_left a b).1 x.down
  F_mul_Finv a b c u l l' := by
    rw [Anyon.sum_sigma_plift (fun f => T.N a f u) (fun f => T.N b c f)
      fun f => T.F a b c u l.1 f * T.FInv a b c u f l'.1]
    refine Eq.trans (Finset.sum_congr rfl fun f _ => ?_) ((T.F_mul_FInv a b c u l.1 l'.1).trans
      (if_congr ((and_iff_left ⟨l.2.1.down, l.2.2.down⟩).trans
        (Anyon.sigma_plift_ext_iff l l').symm) rfl rfl))
    split_ifs with h
    · rfl
    · rw [not_not.1 (mt (T.F_support a b c u l.1 f) fun h' => h ⟨h'.2.2.2, h'.2.2.1⟩), zero_mul]
  Finv_mul_F a b c u r r' := by
    rw [Anyon.sum_sigma_plift (fun e => T.N a b e) (fun e => T.N e c u)
      fun e => T.FInv a b c u r.1 e * T.F a b c u e r'.1]
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) ((T.FInv_mul_F a b c u r.1 r'.1).trans
      (if_congr ((and_iff_left ⟨r.2.2.down, r.2.1.down⟩).trans
        (Anyon.sigma_plift_ext_iff r r').symm) rfl rfl))
    split_ifs with h
    · rfl
    · rw [not_not.1 (mt (T.F_support a b c u e r'.1) fun h' => h ⟨h'.1, h'.2.1⟩), mul_zero]
  triangle x w u ψ ψ' := by
    rw [if_pos (Subsingleton.elim _ _)]
    exact T.triangle x w u ψ.down
  pentagon x y z w u p q s t a b c a' b' c' := by
    have h0 : ∀ a b c d e f, ¬(T.N a b e ∧ T.N e c d ∧ T.N b c f ∧ T.N a f d) →
        T.F a b c d e f = 0 := fun a b c d e f hN => not_not.1 (mt (T.F_support a b c d e f) hN)
    change ∑ _g : PLift (T.N p t u), T.F p z w u q t * T.F x y t u p s =
      ∑ r, ∑ _h : PLift (T.N x r q), ∑ _i : PLift (T.N y z r), ∑ _j : PLift (T.N r w s),
        T.F x y z q p r * T.F x r w u q s * T.F y z w s r t
    rw [sum_plift]
    refine Eq.trans ?_ ((T.pentagon x y z w u p q t s).trans
      (Finset.sum_congr rfl fun r _ => ?_))
    · split_ifs with h
      · rfl
      · rw [h0 p z w u q t fun h' => h h'.2.2.2, zero_mul]
    · simp only [sum_plift]
      split_ifs with h1 h2 h3
      · rfl
      · rw [h0 y z w s r t fun h' => h3 h'.2.1, mul_zero]
      · rw [h0 x y z q p r fun h' => h2 h'.2.2.1, zero_mul, zero_mul]
      · rw [h0 x y z q p r fun h' => h1 h'.2.2.2, zero_mul, zero_mul]

end Published3.FSymbolSystem
