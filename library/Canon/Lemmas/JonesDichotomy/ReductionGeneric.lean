import Canon.Lemmas.Braid.PlatAlternating
import Canon.Lemmas.Complexity.NumberField.Interpolation
import Canon.Lemmas.JonesCounting.PlatComponents
import Canon.Lemmas.JonesCounting.PlatQuestion
import Canon.Lemmas.JonesCounting.QueryReducible
import Canon.Lemmas.JonesDichotomy.AlternatingWord
import Canon.Lemmas.JonesDichotomy.NetworkValue
import Canon.Lemmas.JonesDichotomy.QueryProgram
import Canon.Lemmas.JonesDichotomy.SiteWordBound
import Canon.Lemmas.JonesDichotomy.SiteWordPure
import Canon.Lemmas.JonesDichotomy.VerifierCNF
import Canon.Lemmas.LinkPoly.JonesCoordinateLength

/-!
# Counting reduces to the Jones polynomial at every point that is no root of unity

Let `s` be a unit of a number field `K` whose image `z` under a map `φ : K →+* ℂ` is no root of
unity, and `b` a basis of `K` over `ℚ`. Every function in #P is computed in polynomial time
from the answers to a list of questions to an oracle that writes, in the basis `b`, the value
at `t ^ (1 / 2) = s` of the Jones polynomial of an alternating oriented link diagram, given by
its record word followed by the three rows of bits of `LinkPoly.jones_evaluation_dichotomy`.

The function counts the satisfying assignments of formulas `Φ x` in conjunctive normal form,
written in polynomial time (`JonesDichotomy.exists_cnf_of_sharpP`). The network of a formula
is a site word; at the point `k` of a grid and for the index `j` it gives a braid word
`JonesDichotomy.queryWord` whose letters have the sign of the parity of their index, and the
questions are the plat closures of these words. The value of the Jones polynomial of the
question `(k, j)`, times a factor computed in polynomial time
(`JonesDichotomy.fieldPolyTime_queryFactor`), is the value at `(z⁸) ^ j` of a polynomial
`q k` in one variable whose value at `z⁻⁸` is the value at `X v = (z⁴) ^ k v` of a polynomial
`p` in four variables, and the value of `p` at a fixed point is the number of satisfying
assignments (`JonesDichotomy.exists_network_polynomials`). Two nested interpolations, carried
out in the number field in polynomial time (`Complexity.exists_polyTime_post_of_nested`),
recover that number from the answers.

## Main results

* `JonesDichotomy.queryReducible_jones_of_not_root`: the reduction by questions, for any type of
  instances that contains the plat closures of the braid words whose strands come back to their
  positions and whose letters have the sign of the parity of their index.
* `JonesDichotomy.queryReducible_jones_alternating_of_not_root`: the case of the alternating
  diagrams with at least one component and of the field `ℚ(z)`, `z ^ 2 = ω` no root of unity.
-/

namespace JonesDichotomy

open Complexity JonesApproximation JonesCounting JonesRep.Generic LinkPoly IntermediateField

attribute [local instance] Complexity.instPCodeMachineLetter

/-- The powers of a power `u ^ e`, `e ≥ 1`, of a number `u ≠ 0` that is no root of unity are
pairwise different. -/
theorem pow_pow_injective_of_pow_ne_one {K : Type*} [Field K] {u : K} (hu0 : u ≠ 0)
    (hu : ∀ m : ℕ, 0 < m → u ^ m ≠ 1) {e : ℕ} (he : 0 < e) :
    ∀ j k : ℕ, (u ^ e) ^ j = (u ^ e) ^ k → j = k := by
  have key : ∀ j k : ℕ, j ≤ k → (u ^ e) ^ j = (u ^ e) ^ k → j = k := by
    intro j k hjk h
    by_contra hne
    have hlt : j < k := lt_of_le_of_ne hjk hne
    have h0 : (u ^ e) ^ j ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hu0)
    have h1 : (u ^ e) ^ j * (u ^ e) ^ (k - j) = (u ^ e) ^ j * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hjk, mul_one, h]
    have h2 := mul_left_cancel₀ h0 h1
    rw [← pow_mul] at h2
    exact hu _ (Nat.mul_pos he (Nat.sub_pos_of_lt hlt)) h2
  intro j k h
  rcases le_total j k with hjk | hkj
  · exact key j k hjk h
  · exact (key k j hkj h.symm).symm

/-- Two lists with the same images under `e` and `c` have the same images under `o` and `o'`,
when `o a = o' t` for all `a` and `t` with `e a = c t`. -/
theorem map_eq_map_of_map_eq_map {α β γ δ : Type*} {e : α → γ} {c : β → γ} {o : α → δ}
    {o' : β → δ} (H : ∀ a t, e a = c t → o a = o' t) :
    ∀ (l : List α) (L : List β), l.map e = L.map c → l.map o = L.map o'
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: l, t :: L, h => by
    rw [List.map_cons, List.map_cons] at h
    obtain ⟨h₁, h₂⟩ := List.cons.inj h
    rw [List.map_cons, List.map_cons, H a t h₁, map_eq_map_of_map_eq_map H l L h₂]

/-- **Counting reduces by questions to the Jones polynomial at a point that is no root of
unity.** Let `s` be a unit of a field `K` with a finite basis `b` over `ℚ`, whose image under
`φ : K →+* ℂ` is no root of unity. Let the instances `a : α₂` be oriented diagrams `ι a`, among
them the plat closure, with the orientation `Braid.platOrientation`, of every braid word on
`2 m ≥ 2` strands whose strands come back to their positions and whose letters have the sign of
the parity of their index. Then every function in #P is computed by questions to the problem
of writing, in the basis `b`, the value at `t ^ (1 / 2) = s` of the Jones polynomial of the
diagram of an instance, given by its record word followed by its three rows of bits. -/
theorem queryReducible_jones_of_not_root {K : Type} [Field K] [Algebra ℚ K]
    (φ : K →+* ℂ) (s : Kˣ) (hz : ∀ m : ℕ, 0 < m → φ s ^ m ≠ 1) {n : ℕ}
    (b : Module.Basis (Fin n) ℚ K)
    {α₂ : Type} (ι : α₂ → Σ D : Diagram.PD, D.Orientation)
    (hι : ∀ {m : ℕ} (w : List (Fin (2 * m - 1) × Bool))
      (h : Braid.platPerm (w.map fun x => x.1.val) = 1), 1 ≤ m →
      (∀ x ∈ w, x.2 = decide (x.1.val % 2 = 0)) →
      ∃ a, ι a = ⟨Braid.platClosure m w, Braid.platOrientation w h⟩)
    {g : List Bool → ℕ} (hg : SharpP g) :
    QueryReducible g
      (fun a : α₂ => (ι a).1.recordCode (ι a).2 ++
        ((List.ofFn fun c => (ι a).1.isOver ((c, 0) : Fin (ι a).1.numCrossings × ZMod 4)) ++
          (List.ofFn fun c => (ι a).2.out ((c, 0) : Fin (ι a).1.numCrossings × ZMod 4)) ++
          List.ofFn (ι a).2.loopDir).map Computability.Γ'.bit)
      (Complexity.coordinateCode b)
      (fun a : α₂ =>
        LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones (ι a).1 (ι a).2)) := by
  obtain ⟨Φ, V, hΦ, hV, hspec⟩ := exists_cnf_of_sharpP hg
  have hlt : ∀ x, ∀ c ∈ Φ x, ∀ l ∈ c, l.1 < V x := fun x c hc => ((hspec x).2.1 c hc).2
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  have hsK : ∀ m : ℕ, 0 < m → (s : K) ^ m ≠ 1 := fun m hm h =>
    hz m hm (by rw [← map_pow, h, map_one])
  -- the program that recovers the number from the answers
  obtain ⟨P, hP, hPspec⟩ := exists_polyTime_post_of_nested b φ (r := 4)
    (Y := fun _ => (s : K) ^ 4) (fun _ => pow_pow_injective_of_pow_ne_one hs0 hsK (by norm_num))
    (targets (-(s : K) - (s : K)⁻¹)) (D := fun v x => siteDeg v (querySites (V x) (Φ x)))
    (polyTime_siteDeg_querySites hV hΦ) (Y' := (s : K) ^ 8)
    (pow_pow_injective_of_pow_ne_one hs0 hsK (by norm_num)) ((s : K) ^ 8)⁻¹
    (D' := fun x k => queryDeg (V x) (Φ x) k) (polyTime_queryDeg hV hΦ)
    (c := fun x k j => queryFactor (s : K) (V x) (Φ x) k j)
    (fieldPolyTime_queryFactor b (s : K) hV hΦ hlt)
  -- every word of a question is a braid word whose strands come back, with alternating signs
  have hB1 : ∀ x, 1 ≤ 2 * (cnfNet (V x) (Φ x)).1 := fun x => by
    change 1 ≤ 2 * (V x + 2 * (Φ x).flatten.length + (Φ x).length)
    have := (hspec x).1
    omega
  have hexw : ∀ x k j, ∃ w : List (Fin (2 * (2 * (cnfNet (V x) (Φ x)).1) - 1) × Bool),
      natWord w = queryWord (V x) (Φ x) k j ∧
      Braid.platPerm (w.map fun y => y.1.val) = 1 ∧
      ∀ y ∈ w, y.2 = decide (y.1.val % 2 = 0) := fun x k j =>
    exists_natWord_eq_altWordNat (fun a ha => by
        have := JonesRep.Generic.lt_of_mem_realNat_netSites _ (lt_of_mem_cnfNet (hlt x)) _ a ha
        omega)
      (platPerm_realNat_netSites _ _) _
  -- the questions
  have hcode : PolyTime fun q : List ℕ × List Bool =>
      natListCode q.1 ++ q.2.map Computability.Γ'.bit := by
    have hb : PolyTime Computability.Γ'.bit := PolyTime.of_bool _
    have h : PolyTime fun q : List ℕ × List Bool =>
        (q.1.flatMap fun n =>
          (if n = 0 then [Computability.Γ'.bit false]
            else (n.bits.map Computability.Γ'.bit).reverse) ++ [Computability.Γ'.comma]) ++
          q.2.map Computability.Γ'.bit := by
      fun_prop
    exact h
  have hQ := PolyTime.map (g := fun (_ : List Bool) (q : List ℕ × List Bool) =>
    natListCode q.1 ++ q.2.map Computability.Γ'.bit) (hcode.comp PolyTime.snd')
    (polyTime_queryList hV hΦ)
  have hmem : ∀ x, ∀ q ∈ ((gridPoints fun v => siteDeg v (querySites (V x) (Φ x))).flatMap
      fun k => (List.range (queryDeg (V x) (Φ x) k + 1)).map fun j =>
        (platRecordNumbers (2 * (cnfNet (V x) (Φ x)).1) (queryWord (V x) (Φ x) k j),
          platBits (2 * (cnfNet (V x) (Φ x)).1) (queryWord (V x) (Φ x) k j))).map
      (fun q : List ℕ × List Bool => natListCode q.1 ++ q.2.map Computability.Γ'.bit),
      ∃ k j, q = natListCode (platRecordNumbers (2 * (cnfNet (V x) (Φ x)).1)
          (queryWord (V x) (Φ x) k j)) ++
        (platBits (2 * (cnfNet (V x) (Φ x)).1)
          (queryWord (V x) (Φ x) k j)).map Computability.Γ'.bit := fun x q hq => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    obtain ⟨k, -, ht'⟩ := List.mem_flatMap.1 ht
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht'
    exact ⟨k, j, rfl⟩
  -- the word of the plat closure of a braid word, and the instances with that word
  have henc : ∀ {m : ℕ} (w : List (Fin (2 * m - 1) × Bool))
      (h : Braid.platPerm (w.map fun y => y.1.val) = 1),
      (Braid.platClosure m w).recordCode (Braid.platOrientation w h) ++
          ((List.ofFn fun c => (Braid.platClosure m w).isOver
              ((c, 0) : Fin (Braid.platClosure m w).numCrossings × ZMod 4)) ++
            (List.ofFn fun c => (Braid.platOrientation w h).out
              ((c, 0) : Fin (Braid.platClosure m w).numCrossings × ZMod 4)) ++
            List.ofFn (Braid.platOrientation w h).loopDir).map Computability.Γ'.bit =
        natListCode (platRecordNumbers m (natWord w)) ++
          (platBits m (natWord w)).map Computability.Γ'.bit := fun w h =>
    congrArg₂ (· ++ ·) (recordCode_platClosure_eq w h)
      (congrArg (List.map Computability.Γ'.bit) (bitRows_platClosure_eq w h))
  obtain ⟨Bq, hBq⟩ := exists_polynomial_length_coordinateCode_eval₂_jones_le b s
  obtain ⟨qs, hqs⟩ := hQ.size_le
  refine ⟨_, P, Bq.comp (qs.comp (Polynomial.C 2 * Polynomial.X)), hQ, hP,
    fun x q hq => ?_, fun x a ha => ?_, fun x l hl => ?_⟩
  · -- every question is the word of an instance
    obtain ⟨k, j, rfl⟩ := hmem x q hq
    obtain ⟨w, hw, hp, halt⟩ := hexw x k j
    obtain ⟨a, ha⟩ := hι w hp (hB1 x) halt
    refine ⟨a, ?_⟩
    dsimp only
    rw [← hw, ← henc w hp, ha]
  · -- the answers are short: the diagram is no larger than its word
    refine (hBq _ _).trans (Polynomial.eval_le_eval_comp_nat Bq _ ?_)
    have h₁ := hqs x
    rw [size_list_bool] at h₁
    dsimp only at ha
    have h₂ := size_le_of_mem ha
    have h₃ := length_le_size ((ι a).1.recordCode (ι a).2 ++
      ((List.ofFn fun c => (ι a).1.isOver ((c, 0) : Fin (ι a).1.numCrossings × ZMod 4)) ++
        (List.ofFn fun c => (ι a).2.out ((c, 0) : Fin (ι a).1.numCrossings × ZMod 4)) ++
        List.ofFn (ι a).2.loopDir).map Computability.Γ'.bit)
    rw [List.length_append, List.length_map, List.length_append, List.length_append,
      List.length_ofFn, List.length_ofFn, List.length_ofFn] at h₃
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  · -- the answers give the number
    choose w hw hp halt using hexw x
    have hlist : (l.map fun a => coordinateCode b (LaurentPolynomial.eval₂ (Int.castRingHom K) s
        (jones (ι a).1 (ι a).2))) =
        (gridPoints fun v => siteDeg v (querySites (V x) (Φ x))).flatMap fun k =>
          (List.range (queryDeg (V x) (Φ x) k + 1)).map fun j =>
            coordinateCode b (LaurentPolynomial.eval₂ (Int.castRingHom K) s
              (jones (Braid.platClosure (2 * (cnfNet (V x) (Φ x)).1) (w k j))
                (Braid.platOrientation (w k j) (hp k j)))) := by
      rw [List.map_flatMap] at hl
      simp only [List.map_map, Function.comp_def] at hl
      have e₁ : ∀ (F : (Fin 4 → ℕ) → ℕ → List Computability.Γ'),
          ((gridPoints fun v => siteDeg v (querySites (V x) (Φ x))).flatMap fun k =>
            (List.range (queryDeg (V x) (Φ x) k + 1)).map fun j => F k j) =
          ((gridPoints fun v => siteDeg v (querySites (V x) (Φ x))).flatMap fun k =>
            (List.range (queryDeg (V x) (Φ x) k + 1)).map fun j => (k, j)).map
              fun kj : (Fin 4 → ℕ) × ℕ => F kj.1 kj.2 := fun F => by
        rw [List.map_flatMap]
        simp only [List.map_map, Function.comp_def]
      rw [e₁] at hl ⊢
      refine map_eq_map_of_map_eq_map (fun a kj h => ?_) l _ hl
      rw [← hw, ← henc (w kj.1 kj.2) (hp kj.1 kj.2)] at h
      rw [jones_eq_of_markedCode_eq h]
    change P (x, l.map fun a => coordinateCode b (LaurentPolynomial.eval₂ (Int.castRingHom K) s
      (jones (ι a).1 (ι a).2))) = g x
    rw [hlist]
    obtain ⟨p, q, hp₁, hp₂, hq⟩ := exists_network_polynomials φ s hz (hspec x).1 (hlt x)
    refine hPspec x (fun k j => LaurentPolynomial.eval₂ (Int.castRingHom K) s
      (jones (Braid.platClosure (2 * (cnfNet (V x) (Φ x)).1) (w k j))
        (Braid.platOrientation (w k j) (hp k j)))) p q (g x) hp₁ (fun k hk => ?_)
      (by rw [hp₂, (hspec x).2.2])
    obtain ⟨hq₁, hq₂, hq₃⟩ := hq k
    refine ⟨by rw [queryDeg, queryPoint_eq hk]; exact hq₁, hq₂, fun j hj => ?_⟩
    have e := hq₃ j (w k j) (hp k j) ((hw k j).trans (queryWord_eq hk hj))
    rw [hw k j] at e
    rw [queryFactor, queryPoint_eq hk]
    exact e

/-- **Counting reduces by questions to the Jones polynomial at a point that is no root of
unity, on alternating diagrams.** Let `ω` be a complex number that is no root of unity, `z` a
square root of it, `s` the unit of `ℚ(z)` with the value `z` and `b` a basis of `ℚ(z)` over
`ℚ`. Every function in #P is computed by questions to the problem of writing in the basis `b`
the value at `t ^ (1 / 2) = z` of the Jones polynomial of an alternating oriented diagram with
at least one component, given by its record word followed by its three rows of bits. -/
theorem queryReducible_jones_alternating_of_not_root {ω z : ℂ} (hz : z ^ 2 = ω)
    (hroot : ¬ ∃ m : ℕ, 0 < m ∧ ω ^ m = 1)
    (s : (ℚ⟮z⟯)ˣ) (hs : ((s : ℚ⟮z⟯) : ℂ) = z) {n : ℕ} (b : Module.Basis (Fin n) ℚ ℚ⟮z⟯)
    {g : List Bool → ℕ} (hg : SharpP g) :
    QueryReducible g
      (fun x : {x : {x : Σ D : Diagram.PD, D.Orientation // 0 < x.1.numComponentsB} //
          x.1.1.IsAlternating} =>
        x.1.1.1.recordCode x.1.1.2 ++
          ((List.ofFn fun c => x.1.1.1.isOver ((c, 0) : Fin x.1.1.1.numCrossings × ZMod 4)) ++
            (List.ofFn fun c => x.1.1.2.out ((c, 0) : Fin x.1.1.1.numCrossings × ZMod 4)) ++
            List.ofFn x.1.1.2.loopDir).map Computability.Γ'.bit)
      (Complexity.coordinateCode b)
      (fun x => LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟮z⟯) s (jones x.1.1.1 x.1.1.2)) := by
  have hz' : ∀ m : ℕ, 0 < m → (algebraMap ℚ⟮z⟯ ℂ) s ^ m ≠ 1 := by
    intro m hm h
    refine hroot ⟨m, hm, ?_⟩
    have h1 : z ^ m = 1 := by
      rw [← hs]
      exact h
    rw [← hz, ← pow_mul, mul_comm, pow_mul, h1, one_pow]
  exact queryReducible_jones_of_not_root (algebraMap ℚ⟮z⟯ ℂ) s hz' b
    (fun x : {x : {x : Σ D : Diagram.PD, D.Orientation // 0 < x.1.numComponentsB} //
      x.1.1.IsAlternating} => x.1.1)
    (fun w h hm hw => ⟨⟨⟨⟨Braid.platClosure _ w, Braid.platOrientation w h⟩,
      numComponentsB_platClosure_pos hm w⟩, Braid.isAlternating_platClosure w hw⟩, rfl⟩) hg

end JonesDichotomy
