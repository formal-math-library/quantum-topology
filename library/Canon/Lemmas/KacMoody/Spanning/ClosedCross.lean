/-
Closure of the normal forms under a crossing of two strands `E`.
-/
import Canon.Lemmas.KacMoody.Spanning.SpanOpAt
import Canon.Lemmas.KacMoody.Brundan.Curl

/-!
# Closure of the normal forms under a crossing of two strands `E`

The step of the induction on words for the crossing `τ_ij : E_i E_j → E_j E_i`: if the normal
forms at every word smaller than `w'` have the closure properties `KacMoody.Spanning.Closed`,
then a crossing that ends at `w'`, followed by a normal form at `w'`, is a normal form
(`KacMoody.Spanning.closed_cross`); the normal forms at the words `F_b E_x` are a hypothesis.

* `KacMoody.Zcross_braid_of_ne`, `KacMoody.Zcross_Zsigma_Zsigma_of_ne`: the braid relation for
  three strands `E_i E_j E_l` with `i ≠ l`, and for two strands `E_i E_j` and a strand `F_l`
  with `l ≠ j`.
* `KacMoody.Spanning.NF.cross_cap`, `KacMoody.Spanning.NF.cross_sigma`: a crossing followed by
  a cap with dots, or by a sideways crossing, on its second strand and the next letter.
-/

universe u v w w'

open PresentedBicategory

namespace KacMoody

section Braid

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- The braid relation for three strands of colours `i`, `j`, `l` with `i ≠ l`. -/
theorem Zcross_braid_of_ne [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) {i l : I}
    (hil : i ≠ l) (j : I) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcross a ur i j ((1, l) :: v) (Zcross a ((1, j) :: ur) i l v
        (Zcross a ur j l ((1, i) :: v) f)) =
      Zcross a ((1, i) :: ur) j l v (Zcross a ur i l ((1, j) :: v)
        (Zcross a ((1, l) :: ur) i j v f)) := by
  have h := P_rep_whisk_coreRel a ur v [(1, i), (1, j), (1, l)] [(1, l), (1, j), (1, i)]
    (ρ := gen k α (wordAct (act α) v a) [] (Gen.cross i j) [(1, l)] *
          gen k α (wordAct (act α) v a) [(1, j)] (Gen.cross i l) [] *
          gen k α (wordAct (act α) v a) [] (Gen.cross j l) [(1, i)] -
        gen k α (wordAct (act α) v a) [(1, i)] (Gen.cross j l) [] *
          gen k α (wordAct (act α) v a) [] (Gen.cross i l) [(1, j)] *
          gen k α (wordAct (act α) v a) [(1, l)] (Gen.cross i j) [])
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, l, hil, rfl, rfl, rfl⟩)))))) f
  simp only [map_sub, map_mul, rep_whisk_gen k α a _ ur.reverse v _ _ _ rfl, Zgen_cross,
    List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    LinearMap.sub_apply, Module.End.mul_apply, sub_eq_zero] at h
  rw [P_Zcross a _ _ _ _ _ _ (by simp), P_Zcross a _ _ _ _ _ _ (by simp)] at h
  exact h

/-- The braid relation for strands `E_i`, `E_j` and a strand `F_l` with `l ≠ j`. -/
theorem Zcross_Zsigma_Zsigma_of_ne [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i : I)
    {j l : I} (hlj : l ≠ j) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcross a ur i j ((-1, l) :: v) (Zsigma a ((1, j) :: ur) i l v
        (Zsigma a ur j l ((1, i) :: v) f)) =
      Zsigma a ((1, i) :: ur) j l v (Zsigma a ur i l ((1, j) :: v)
        (Zcross a ((-1, l) :: ur) i j v f)) := by
  have hb := Zcross_braid_of_ne (Q := Q) a ((-1, l) :: ur) hlj i ((-1, l) :: v)
    (Zcounit a ((1, i) :: (1, j) :: (-1, l) :: ur) l v f)
  rw [Zsigma_Zsigma, ← sw_unit_cross_0, ← hb, sw_cross_counit_0, ← Zsigma_Zsigma]

end Braid

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {c : X → I → kˣ} {Q : I → I → MvPolynomial (Fin 2) k}

/-- A power of a dot on a strand `E_i` passes through a cap with dots on its right. -/
theorem Zdots_Zcap (a : X) (ur : List (Letter I)) (i : I) (q : ℕ) (j : I) (t : ℕ)
    (v : List (Letter I)) (f : UFam k α R a) :
    (Zdot a ur i ((1, j) :: (-1, j) :: v) ^ q) (Zcap a ((1, i) :: ur) j t v f) =
      Zcap a ((1, i) :: ur) j t v ((Zdot a ur i v ^ q) f) := by
  rw [Zcap_apply, Zcap_apply, sw_dots_dots_0, sw_dots_counit_0]

/-- The normal forms at a word with the closure properties are stable under the powers of the
dot on a letter `E_i`. -/
theorem Closed.dots {a : X} {w' : List (Letter I)} (hC : Closed k α R a w')
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) (hw : ur.reverse ++ (1, i) :: v = w')
    (q : ℕ) {f : UFam k α R a} (hf : NF a w' f) : NF a w' ((Zdot a ur i v ^ q) f) := by
  induction q with
  | zero => simpa using hf
  | succ q ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact hC.dot ur i v hw _ ih

/-- A crossing of two strands `E_i E_j` with dots on the strand `E_i`, followed by a cap of
`i` on the right and a normal form, is a normal form: by a pitchfork, it is the sideways
crossing of `E_j` and `F_i` after a cap with dots on the left. -/
theorem NF.dots_cross_counit [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I)) (t : ℕ) {g : UFam k α R a} (hg : NF a (ur.reverse ++ (1, j) :: v) g) :
    NF a (ur.reverse ++ (1, i) :: (1, j) :: (-1, i) :: v)
      ((Zdot a ur i ((1, j) :: (-1, i) :: v) ^ t)
        (Zcross a ur i j ((-1, i) :: v) (Zcounit a ((1, j) :: ur) i v g))) := by
  rw [← Zsigma_Zcounit (Q := Q) a ur j i v g, sw_dots_sigma_0]
  exact NF.sigma' ((1, i) :: ur) j i v ((NF.cap ur i ((1, j) :: v) t g hg).congr (by simp))
    (by simp)

/-- A cap with dots on the right of a strand `E_i` after dots on this strand, applied to a
normal form, is a normal form when the normal forms at the word `ur.reverse ++ E_i ++ v` are
stable under the dot on `E_i`. -/
theorem NF.dots_cap {a : X} (ur : List (Letter I)) (i : I) (q : ℕ) (j : I) (t : ℕ)
    (v : List (Letter I)) (hC : Closed k α R a (ur.reverse ++ (1, i) :: v)) {g : UFam k α R a}
    (hg : NF a (ur.reverse ++ (1, i) :: v) g) :
    NF a (ur.reverse ++ (1, i) :: (1, j) :: (-1, j) :: v)
      ((Zdot a ur i ((1, j) :: (-1, j) :: v) ^ q) (Zcap a ((1, i) :: ur) j t v g)) := by
  rw [Zdots_Zcap]
  exact NF.cap' ((1, i) :: ur) j v t ((hC.dots ur i v rfl q hg).congr (by simp)) (by simp)

/-- A crossing of two strands `E` after a cap with dots that meets it: the case of
`KacMoody.Spanning.closed_cross` of a normal form that starts with a cap on the second strand
of the crossing. -/
theorem NF.cross_cap [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I)) (t : ℕ) (hC : Closed k α R a (ur.reverse ++ (1, j) :: v))
    {g : UFam k α R a} (hg : NF a (ur.reverse ++ (1, j) :: v) g) :
    NF a (ur.reverse ++ (1, i) :: (1, j) :: (-1, i) :: v)
      (Zcross a ur i j ((-1, i) :: v) (Zcap a ((1, j) :: ur) i t v g)) := by
  by_cases hij : i = j
  · subst hij
    have e := Zdots_Zcross (Q := Q) a ur i ((-1, i) :: v) t (Zcounit a ((1, i) :: ur) i v g)
    rw [Zcap_apply, eq_sub_of_add_eq e.symm]
    refine NF.sub (NF.dots_cross_counit (Q := Q) a ur i i v t hg) (NF.sum _ fun s _ => ?_)
    rw [P_Zcounit a _ _ _ _ _ (by simp)]
    exact NF.dots_cap ur i s i (t - 1 - s) v hC hg
  · rw [Zcap_apply, ← Zdots_Zcross_of_ne (Q := Q) a ur hij]
    exact NF.dots_cross_counit (Q := Q) a ur i j v t hg

/-- A crossing of two strands `E` after a sideways crossing that meets it: the case of
`KacMoody.Spanning.closed_cross` of a normal form that starts with the sideways crossing of the
second strand of the crossing and a strand `F_l`. The strand `F_l` is pulled to the left through
both strands by the braid relation; its correction terms, and the caps on the first strand and
`F_l`, are caps with dots on the right of the strand `E_i`. -/
theorem NF.cross_sigma [HasCoreRel α Q R] (hQ0 : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (a : X) (ur : List (Letter I)) (i j l : I) (v : List (Letter I))
    (hC₂ : Closed k α R a (ur.reverse ++ (-1, l) :: (1, j) :: (1, i) :: v))
    (hC₃ : Closed k α R a (ur.reverse ++ (1, i) :: v)) {f : UFam k α R a}
    (hf : NF a (ur.reverse ++ (1, j) :: (-1, l) :: (1, i) :: v) f) :
    NF a (ur.reverse ++ (1, i) :: (1, j) :: (-1, l) :: v)
      (Zcross a ur i j ((-1, l) :: v) (Zsigma a ((1, j) :: ur) i l v f)) := by
  have h1 := NF.nfAt ur j l ((1, i) :: v) hf
  clear hf
  induction h1 with
  | sigma g hg =>
    have hmain : NF a (ur.reverse ++ (1, i) :: (1, j) :: (-1, l) :: v)
        (Zsigma a ((1, i) :: ur) j l v (Zsigma a ur i l ((1, j) :: v)
          (Zcross a ((-1, l) :: ur) i j v g))) :=
      NF.sigma' ((1, i) :: ur) j l v
        ((NF.sigma ur i l ((1, j) :: v) _
          ((hC₂.cross ((-1, l) :: ur) i j v (by simp) g hg).congr (by simp))).congr (by simp))
        (by simp)
    by_cases hlj : l = j
    · obtain rfl := hlj
      rw [Zcross_Zsigma_Zsigma']
      refine NF.sub hmain (NF.sum _ fun m _ => NF.smul _ _ _ (NF.sum _ fun r _ => ?_))
      exact NF.dots_cap ur i (m 1) l (m 0 - 1 - r) v hC₃
        (hC₂.unit ur l ((1, i) :: v) (by simp) _
          (hC₂.dots ((-1, l) :: ur) l ((1, i) :: v) (by simp) r hg))
    · rw [Zcross_Zsigma_Zsigma_of_ne (Q := Q) a ur i hlj]
      exact hmain
  | cap hjl t g hg =>
    obtain rfl := hjl
    by_cases hij : i = j
    · obtain rfl := hij
      rw [Zcap_apply, ← sw_dots_sigma_0, Zsigma_Zcounit (Q := Q), Zdots_Zcross (Q := Q), map_add,
        Zcross_Zcross_self (hQ0 i), zero_add, map_sum]
      refine NF.sum _ fun s _ => ?_
      rw [P_Zcounit a _ _ _ _ _ (by simp), ← Zcap_apply, Zdots_Zcap]
      exact NF.cross_cap (Q := Q) a ur i i v _ hC₃ (hC₃.dots ur i v rfl s hg)
    · rw [Zcap_apply, Zcross_Zsigma_Zdots_Zcounit hQsymm a ur hij v t g]
      exact NF.sum _ fun m _ => NF.smul _ _ _ (NF.dots_cap ur i (m 0) j (t + m 1) v hC₃ hg)
  | add f g _ _ ihf ihg =>
    rw [map_add, map_add]
    exact NF.add _ _ _ ihf ihg
  | smul r f _ ih =>
    rw [map_smul, map_smul]
    exact NF.smul _ r _ ih
  | zero =>
    rw [map_zero, map_zero]
    exact NF.zero _

/-- A sideways crossing or a cap at two letters `E_i' F_l` that meets the two letters
`E_j E_i` of a word stands at the second of them and the next letter. -/
theorem eq_of_meets_EE {ur ur' v v' : List (Letter I)} {i j i' l : I}
    (e : ur.reverse ++ (1, j) :: (1, i) :: v = ur'.reverse ++ (1, i') :: (-1, l) :: v')
    (h1 : ur'.length < ur.length + 2) (h2 : ur.length < ur'.length + 2) :
    ur' = (1, j) :: ur ∧ i' = i ∧ v = (-1, l) :: v' := by
  rcases Nat.le_total ur.length ur'.length with hl | hl
  · obtain ⟨q, hq, hv⟩ := exists_append_of_append_eq e (by simpa using hl)
    have hlen : ur'.length = ur.length + q.length := by simpa using congrArg List.length hq
    match q, hq, hv, hlen with
    | [], _, hv, _ =>
      simp only [List.nil_append, List.cons.injEq] at hv
      exact absurd hv.2.1 (E_ne_F i l)
    | [z], hq, hv, _ =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hv
      obtain ⟨rfl, hi, rfl⟩ := hv
      refine ⟨?_, ((Prod.mk.inj hi).2).symm, rfl⟩
      have := congrArg List.reverse hq
      simpa using this
    | z :: z' :: q, _, _, hlen =>
      simp only [List.length_cons] at hlen
      omega
  · obtain ⟨q, hq, hv⟩ := exists_append_of_append_eq e.symm (by simpa using hl)
    have hlen : ur.length = ur'.length + q.length := by simpa using congrArg List.length hq
    match q, hq, hv, hlen with
    | [], _, hv, _ =>
      simp only [List.nil_append, List.cons.injEq] at hv
      exact absurd hv.2.1.symm (E_ne_F i l)
    | [z], _, hv, _ =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hv
      exact absurd hv.2.1.symm (E_ne_F j l)
    | z :: z' :: q, _, _, hlen =>
      simp only [List.length_cons] at hlen
      omega

/-- Closure of the normal forms under a crossing of two strands `E` that ends at the word `w'`,
given the closure properties at the smaller words and the case of the normal forms at the words
`F_b E_x`. A sideways crossing or a cap of the normal form away from the crossing is moved past
it by the interchange law; one that meets it stands on its second strand and a letter `F_l`, and
is treated by `KacMoody.Spanning.NF.cross_sigma` and `KacMoody.Spanning.NF.cross_cap`. -/
theorem closed_cross [HasCoreRel α Q R] (hQ0 : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i)) (a : X)
    (w' : List (Letter I)) (ih : ∀ w'', Lt w'' w' → Closed k α R a w'')
    (hbase : ∀ (ur : List (Letter I)) (i j : I) (v : List (Letter I)) (br x : List I)
      (T B : Module.End k (UFam k α R a)),
      ur.reverse ++ (1, j) :: (1, i) :: v = (Fword br).reverse ++ Eword x →
      PosOp a (Fword br) x br T → B ∈ Algebra.adjoin k (farBub k α R a) →
      NF a (ur.reverse ++ (1, i) :: (1, j) :: v)
        (Zcross a ur i j v (T (capsOp a br (B (seed k α R a))))))
    (ur : List (Letter I)) (i j : I) (v : List (Letter I))
    (hw : ur.reverse ++ (1, j) :: (1, i) :: v = w') (f : UFam k α R a) (hf : NF a w' f) :
    NF a (ur.reverse ++ (1, i) :: (1, j) :: v) (Zcross a ur i j v f) := by
  refine (NF.of_spanOp_at (isCellOp_cross (α := α) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) (R := R) a i j).isSpanOp w' ?_ ?_ ?_ ?_ ur v (by simpa using hw) f
    hf).congr (by simp)
  · intro ur₁ v₁ g hlt hg
    exact ((ih _ hlt).cross ur₁ i j v₁ (by simp) g hg).congr (by simp)
  · intro ur₁ v₁ br x T B _ e hT hB
    exact (hbase ur₁ i j v₁ br x T B (by simpa using e) hT hB).congr (by simp)
  · intro ur₁ v₁ ur' i' l v' g e₀ e h1 h2 hg
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_meets_EE (by simpa using e) (by simpa using h1) h2
    subst e₀
    have hlt : Lt (ur₁.reverse ++ (-1, l) :: (1, j) :: (1, i') :: v')
        (ur₁.reverse ++ (1, j) :: (1, i') :: (-1, l) :: v') := by
      refine Or.inr ⟨by simp, ?_⟩
      simp only [inv_append, inv_cons_E, inv_cons_F, countF_cons_E, countF_cons_F]
      omega
    exact (NF.cross_sigma hQ0 hQsymm a ur₁ i' j l v' (ih _ (by simpa using hlt))
      (ih _ (Lt.of_length (by simp))) (hg.congr (by simp))).congr (by simp)
  · intro ur₁ v₁ ur' i' v' t g e₀ e h1 h2 hg
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_meets_EE (by simpa using e) (by simpa using h1) h2
    subst e₀
    exact (NF.cross_cap (Q := Q) a ur₁ i' j v' t (ih _ (Lt.of_length (by simp)))
      (hg.congr (by simp))).congr (by simp)

end Spanning

end KacMoody
