/-
The unzip as a rung passing the splitting of a thick rung.
-/
import Canon.Lemmas.FoamCategories.Bending.CapFoams
import Canon.Lemmas.FoamCategories.Sideways.MergeAdjoint

/-!
# The unzip as a passing rung

A thick rung `a` out of the whole middle upright stands on a rung of label `1` of the right
colour. Splitting the thick rung and letting the thin one rise through the ladder is the same as
an unzip followed by splitting the thick sheet that is left. The proof compares both sides after
a cup: there the difference is one identity between divided differences.

* `FoamCat.risePass`: a rung of the right colour rises through a ladder of the left colour;
  `FoamCat.draws_risePass`: it draws a word to the left.
* `FoamCat.Strands.wordDemazure_right_prod`: the value of a chain on a product of differences.
* `FoamCat.thickSplit_mul_risePass`: the unzip.
-/

universe u v

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra FoamCat.Strands MvPolynomial

noncomputable section

namespace FoamCat

namespace Strands

variable {Λ : Type v} [DecidableEq Λ] {k : Type u} [CommRing k] {v : ℕ → Λ} {N : ℕ}

/-- The product of the differences from one variable to those of a block. -/
def diffPoly (z : Λ) (v : ℕ → Λ) (p r : ℕ) : MvPolynomial Λ k :=
  ∏ j ∈ Finset.range r, (X z - X (v (p + j)))

/-- The differences do not change under an exchange inside the block. -/
theorem rename_swap_diffPoly {z : Λ} {p r a : ℕ}
    (hv : Set.InjOn v (Set.Iio N)) (hN : p + r ≤ N) (hpa : p ≤ a) (ha : a + 1 < p + r)
    (hz : ∀ j < r, z ≠ v (p + j)) :
    rename (Equiv.swap (v a) (v (a + 1))) (diffPoly (k := k) z v p r) = diffPoly z v p r := by
  obtain ⟨i, rfl⟩ : ∃ i, a = p + i := ⟨a - p, by omega⟩
  simp only [diffPoly, map_prod, map_sub, rename_X]
  conv_rhs => rw [← prod_swap_succ _ (show i + 1 < r by omega)]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  simp only [Nat.add_assoc]
  rw [Equiv.swap_apply_of_ne_of_ne (hz i (by omega)) (hz (i + 1) (by omega))]
  congr 2
  rcases eq_or_ne j i with rfl | h1
  · simp
  rcases eq_or_ne j (i + 1) with rfl | h2
  · simp
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
    (fun e => h1 (by have := hv (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) e; omega))
    (fun e => h2 (by have := hv (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) e; omega))]

/-- **A chain takes the product of differences to `1`.** -/
theorem wordDemazure_right_prod (hv : Set.InjOn v (Set.Iio N)) {z : Λ} (p : ℕ) :
    ∀ r, p + r < N → (∀ j ≤ r, z ≠ v (p + j)) →
      wordDemazure v (rightWord p r) (diffPoly (k := k) z v (p + 1) r) = 1
  | 0, _, _ => by simp [rightWord, diffPoly, wordDemazure]
  | r + 1, hN, hz => by
    have ih := wordDemazure_right_prod hv p r (by omega) fun j hj => hz j (by omega)
    rw [diffPoly, Finset.prod_range_succ, mul_comm, rightWord, wordDemazure, LinearMap.comp_apply,
      wordDemazure_invariant_mul (v := v)
        (fun b hb => ne_succ hv (by have := mem_rightWord hb; omega))
        fun b hb => ?_]
    · rw [← diffPoly, ih, mul_one]
      refine Soergel.demazure_eq_of_mul_eq (ne_succ hv (by omega)) ?_
      simp only [map_sub, rename_X, show p + 1 + r = p + r + 1 by omega, mul_one,
        Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne (hz r (by omega))
        (by simpa [Nat.add_assoc] using hz (r + 1) le_rfl)]
      ring
    · have := mem_rightWord hb
      rw [map_sub, rename_swap_X hv (by omega) (by omega) (by omega) (by omega) (by omega),
        rename_X, Equiv.swap_apply_of_ne_of_ne]
      · simpa [show p + (b - p) = b by omega] using hz (b - p) (by omega)
      · simpa [show p + (b + 1 - p) = b + 1 by omega] using hz (b + 1 - p) (by omega)

omit [DecidableEq Λ] in
/-- Equal names give equal staircases. -/
theorem stairPoly_congr {w : ℕ → Λ} : ∀ {r p q : ℕ}, (∀ j < r, w (p + j) = v (q + j)) →
    stairPoly (k := k) w p r = stairPoly v q r
  | 0, _, _, _ => rfl
  | r + 1, p, q, h => by
    rw [stairPoly, stairPoly, show w p = v q from h 0 (by omega),
      stairPoly_congr (p := p + 1) (q := q + 1) fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using h (j + 1) (by omega)]

end Strands

variable (k : Type u) [CommRing k] {n : ℕ} (L : List ℕ) (c : ℕ) (R : List ℕ)

/-- A rung of the right colour rises through a ladder of the left colour. -/
def risePass : ℕ → ℕ → FoamCell k
  | 0, _ => 1
  | r + 1, q => whisk k (eRung L r (1 + q) 1) [] (risePass r (1 + q)) *
      whisk k [] (ladder L 0 r (1 + q)) (crossUpFoam k L r q c R)

variable {k L c R}

/-- The crossings of a rising rung are a foam. -/
theorem risePass_mem : ∀ {r q : ℕ}, c + 1 ≤ n → r + q + 1 ≤ n →
    risePass k L c R r q ∈ foamCells k n (some (eraseZeros (L ++ [r + q, c + 1] ++ R)))
      (ladder L 0 r (1 + q) ++ eRung L (r + q) c 1) (eRung (L ++ [r]) q c 1 ++ ladder L 0 r q)
  | 0, q, hc, hq => one_mem_cells_of_eq _ (by
      simp [ladder, eRung, mergeWord, splitWord, eraseZeros])
  | r + 1, q, hc, hq => by
    have ho : some (eraseZeros (L ++ [r + 1 + q, c + 1] ++ R)) =
        some (eraseZeros (L ++ [r + (1 + q), c + 1] ++ R)) := by rw [Nat.add_assoc]
    have hg := crossUpFoam_mem (k := k) (n := n) L r q c R (by omega) (by omega)
    have hlab : wordAct (webAct n) (ladder L 0 r (1 + q))
        (some (eraseZeros (L ++ [r + 1 + q, c + 1] ++ R))) =
        some (eraseZeros (L ++ [r, q + 1, c + 1] ++ R)) := by
      have h := wordAct_ladder (n := n) (L := L) (A := 0) (R := (c + 1) :: R) (r := r)
        (f := 1 + q) (by omega)
      rw [ho]
      simpa [ladderLabels, eraseZeros, Nat.add_comm 1 q] using h
    refine mul_mem_cells (y := eRung L r (1 + q) 1 ++
        (eRung (L ++ [r]) (1 + q) c 1 ++ ladder L 0 r (1 + q))) ?_
      (whisk_mem _ _ hg hlab (by simp [upWeb, Nat.add_comm q 1]) (by simp [downWeb, ladder]))
    refine whisk_mem _ _ (risePass_mem hc (by omega)) ?_ ?_ (by simp)
    · rw [wordAct_nil, ho]
    · simp [ladder, Nat.add_assoc]

section Draws

variable {Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k} {ν : Multiset (Fin 2)}
  [Fintype (WordOf ν)]
  {a : ℤ × ℤ × ℤ} {hR : ThinRelationsHold k n L R Q} {v : List (Fin 2)}

/-- **A letter `1` moves to the left through letters `0`.** -/
theorem draws_risePass (hv : WordFits n v a) : ∀ {r q : ℕ} {u : List (Fin 2)}
    {y z : WordOf ν}, y.1 = u ++ (List.replicate r 0 ++ 1 :: v) →
    z.1 = u ++ 1 :: (List.replicate r 0 ++ v) →
    a + wordShift v = (((0 : ℕ) : ℤ), ((r + q : ℕ) : ℤ), ((c + 1 : ℕ) : ℤ)) →
    c + 1 ≤ n → r + q + 1 ≤ n →
    IsDrawnAs a hR y z (tauWord Q (leftWord u.length r))
      (whisk k (thinWord n L u ((r : ℤ), ((q + 1 : ℕ) : ℤ), (c : ℤ))) (thinWord n L v a)
        (risePass k L c R r q))
  | 0, q, u, y, z, hy, hz, _, _, _ => by
    obtain rfl : y = z := Subtype.ext (by rw [hy, hz]; rfl)
    rw [leftWord, tauWord_nil, risePass, map_one]
    exact draws_one y
  | r + 1, q, u, y, z, hy, hz, ha, hc, hq => by
    have hU := isUprights_zero (k := k) (n := n) (L := L) (R := R) (c + 1)
    have hz' : z.1 = u ++ 1 :: 0 :: (List.replicate r 0 ++ v) := by
      rw [hz, List.replicate_succ]
      rfl
    let w : WordOf ν := ⟨_, word_swap u 1 0 _ hz'⟩
    have ha' : a + wordShift v =
        (((0 : ℕ) : ℤ), ((r + (1 + q) : ℕ) : ℤ), ((c + 1 : ℕ) : ℤ)) := by
      rw [ha, show r + 1 + q = r + (1 + q) by omega]
    have hs : a + wordShift (List.replicate r 0 ++ v) =
        (((0 + r : ℕ) : ℤ), ((1 + q : ℕ) : ℤ), ((c + 1 : ℕ) : ℤ)) := by
      rw [wordShift_append, add_comm (wordShift (List.replicate r 0)), ← add_assoc, ha',
        hU.shift_replicate]
    have hB : WordFits n (List.replicate r 0 ++ v) a := by
      rw [wordFits_append, ha']
      exact ⟨hv, hU.wordFits_replicate (by omega) (by omega)⟩
    have hd : WordFits n (0 :: 1 :: (List.replicate r 0 ++ v)) a := by
      refine ⟨⟨hB, ?_⟩, ?_⟩
      · rw [hs, RungFits]
        omega
      · rw [wordShift_cons, add_comm (colourShift 1), ← add_assoc, hs]
        simp only [colourShift, RungFits]
        omega
    have hc' : WordFits n (1 :: 0 :: (List.replicate r 0 ++ v)) a := by
      refine ⟨⟨hB, ?_⟩, ?_⟩
      · rw [hs, RungFits]
        omega
      · rw [wordShift_cons, add_comm (colourShift 0), ← add_assoc, hs]
        simp only [colourShift, RungFits]
        omega
    have d₁ := draws_tau (a := a) (hR := hR) (y := w) (z := z) (u := u)
      (v := List.replicate r 0 ++ v) (s := 0) (t := 1) rfl hz' (p := u.length) rfl hd hc'
    have e : a + wordShift (0 :: 1 :: (List.replicate r 0 ++ v)) =
        (((r + 1 : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ), (c : ℤ)) := by
      rw [wordShift_cons, wordShift_cons, add_comm (colourShift 1), add_comm (colourShift 0),
        ← add_assoc, ← add_assoc, hs]
      simp [colourShift]
      omega
    have g : thinGenFoam L R k ((0, some 1) : HalfGen (Fin 2))
        (((0 + r : ℕ) : ℤ), ((1 + q : ℕ) : ℤ), ((c + 1 : ℕ) : ℤ)) =
          crossUpFoam k L r q c R := by
      simp [thinGenFoam, show ((1 : ℤ) + q).toNat - 1 = q by omega]
    rw [e, hs, g, thinWord_append, ha', hU.thinWord_replicate (by omega) (by omega)] at d₁
    have d₂ := draws_risePass hv (r := r) (q := 1 + q) (u := u ++ [0]) (y := y)
      (z := w) (by rw [hy, List.replicate_succ]; simp) (by simp [w]) ha' hc (by omega)
    have e₂ : thinWord n L (u ++ [0]) ((r : ℤ), ((1 + q + 1 : ℕ) : ℤ), (c : ℤ)) =
        thinWord n L u (((r + 1 : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ), (c : ℤ)) ++
          eRung L r (1 + q) 1 := by
      rw [thinWord_append, thinWord_one, thinRung_zero (a := r) (b := 1 + q)
        rfl (by omega) (by omega) (by omega), wordShift_cons, wordShift_nil]
      simp [colourShift, add_comm 1 (q : ℤ)]
    rw [e₂, List.length_append, List.length_singleton] at d₂
    have d := d₂.mul d₁
    rw [leftWord_cons, tauWord_cons]
    simpa [risePass, whisk_whisk, map_mul] using d

end Draws

variable [IsDomain k]

omit [IsDomain k] in
/-- The names of a block of letters `0` before a letter `1`, and of the word with the letter
moved to its front, with the two actions between them. -/
theorem exists_riseNamings (Γ : Quiver.{0} (Fin 2)) (h₁ : Nat.card (Γ.Hom 0 1) = 1)
    (h₀ : Nat.card (Γ.Hom 1 0) = 0) (u : List (Fin 2)) (a : ℕ) {ν : Multiset (Fin 2)}
    (y z : WordOf ν) (hy : y.1 = u ++ (List.replicate a 0 ++ [1]))
    (hz : z.1 = u ++ 1 :: List.replicate a 0) :
    ∃ (col : Fin (Multiset.card ν) → Fin 2) (e e' : Naming ν col)
      (v v' : ℕ → Fin (Multiset.card ν)),
      e.seq = Seq.ofWord y.1 y.2 ∧ e'.seq = Seq.ofWord z.1 z.2 ∧
      (∀ p : Fin (Multiset.card ν), e.name p = v p) ∧
      (∀ p : Fin (Multiset.card ν), e'.name p = v' p) ∧
      (∀ p (hp : p < y.1.length), col (v p) = y.1[p]) ∧
      Set.InjOn v (Set.Iio (u.length + a + 1)) ∧ Set.InjOn v' (Set.Iio (u.length + a + 1)) ∧
      (∀ j < a, v' (u.length + 1 + j) = v (u.length + j)) ∧
      Acts Γ (tauWord (orientedDatum (k := k) Γ) (leftWord u.length a)) e e'
        (fun f => diffPoly (v (u.length + a)) v u.length a * f) ∧
      Acts Γ (tauWord (orientedDatum (k := k) Γ) (rightWord u.length a)) e' e id := by
  have hN : Multiset.card ν = u.length + a + 1 := by
    rw [card_of_word y.2, hy]
    simp [Nat.add_assoc]
  let col : Fin (Multiset.card ν) → Fin 2 := fun p => Seq.ofWord y.1 y.2 p
  let e : Naming ν col := ⟨Equiv.refl _, (Seq.ofWord y.1 y.2).2⟩
  let v : ℕ → Fin (Multiset.card ν) := fun p =>
    ⟨p % Multiset.card ν, Nat.mod_lt _ (by omega)⟩
  have hev : ∀ p : Fin (Multiset.card ν), e.name p = v p := fun p =>
    Fin.ext (Nat.mod_eq_of_lt p.2).symm
  have hcol : ∀ p (hp : p < y.1.length), col (v p) = y.1[p] := fun p hp => by
    have : p % Multiset.card ν = p := Nat.mod_eq_of_lt (by rw [card_of_word y.2]; exact hp)
    simp only [col, v, Seq.ofWord, this]
  have hc₀ : ∀ j < a, col (v (u.length + j)) = 0 := fun j hj => by
    rw [hcol _ (by simp [hy]; omega)]
    simp [hy, hj]
  have hc₁ : col (v (u.length + a)) = 1 := by
    rw [hcol _ (by simp [hy])]
    simp [hy]
  have hv : Set.InjOn v (Set.Iio (u.length + a + 1)) := fun i hi j hj h => by
    have := congrArg Fin.val h
    rw [← hN] at hi hj
    simpa [v, Nat.mod_eq_of_lt (Set.mem_Iio.1 hi), Nat.mod_eq_of_lt (Set.mem_Iio.1 hj)] using this
  have hne : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨e', h1u, h1v, h1o, h1a⟩ := acts_moveLeft_of_ne (k := k) (Γ := Γ) hne a u.length e
    (by omega) (v (u.length + a)) (fun j => v (u.length + j)) (hev _) hc₁ (fun j _ => hev _) hc₀
  obtain ⟨e'', h2u, h2v, h2o, h2a⟩ :=
    acts_moveRight_of_ne (k := k) (Γ := Γ) hne.symm a u.length e'
    (by omega) (v (u.length + a)) (fun j => v (u.length + j)) h1u hc₁ h1v hc₀
  obtain rfl : e = e'' := Eq.symm <| Naming.ext' fun p => by
    rw [hev]
    rcases Nat.lt_or_ge p.1 u.length with h | h
    · rw [h2o p (Or.inl h), h1o p (Or.inl h), hev]
    rcases Nat.lt_or_ge p.1 (u.length + a) with h' | h'
    · rw [show p = ⟨u.length + (p.1 - u.length), by omega⟩ from Fin.ext (by simp; omega),
        h2v _ (by omega)]
    · rw [show p = ⟨u.length + a, by omega⟩ from Fin.ext (by simp; omega), h2u]
  let v' : ℕ → Fin (Multiset.card ν) := fun p => e'.name (v p)
  have hv' : ∀ p : Fin (Multiset.card ν), e'.name p = v' p := fun p =>
    congrArg e'.name (Fin.ext (Nat.mod_eq_of_lt p.2).symm)
  have hv'' : ∀ p (hp : p < Multiset.card ν), v' p = e'.name ⟨p, hp⟩ := fun p hp =>
    (hv' ⟨p, hp⟩).symm
  refine ⟨col, e, e', v, v', rfl, ?_, hev, hv', hcol, hv,
    fun i hi j hj h => hv hi hj (e'.name_injective h),
    fun j hj => (hv'' _ (by omega)).trans (h1v j hj),
    h1a.congr fun f => ?_, h2a.congr fun f => ?_⟩
  · refine Subtype.ext (funext fun p => ?_)
    show col (e'.name p) = z.1[p.1]'_
    rcases Nat.lt_or_ge p.1 u.length with h | h
    · rw [h1o p (Or.inl h), hev, hcol _ (by simp [hy]; omega)]
      simp [hy, hz, h]
    rcases h.eq_or_lt with h' | h'
    · rw [show p = ⟨u.length, by omega⟩ from Fin.ext h'.symm, h1u, hc₁]
      simp [hz]
    · rw [show p = ⟨u.length + 1 + (p.1 - u.length - 1), by omega⟩ from
          Fin.ext (by simp; omega),
        h1v _ (by omega), hc₀ _ (by omega)]
      simp only [hz]
      rw [List.getElem_append_right (by omega), List.getElem_cons, dif_neg (by omega),
        List.getElem_replicate]
  · simp [diffPoly, crossFactor_forward (k := k) (Γ := Γ) (0 : Fin 2) 1 h₁]
  · simp [crossFactor_backward (k := k) (Γ := Γ) (0 : Fin 2) 1 h₀]

/-- **The ladder over the rising rung is symmetric.** -/
theorem rise_symmetric (a : ℕ) (hc : c + 1 ≤ n) (ha : a + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, c + 1] ++ R)))
      (ladder L 0 a 1 ++ eRung L a c 1) (eRung (L ++ [a]) 0 c 1 ++ ladder L 0 a 0)
      (whisk k [] (eRung L a c 1) (longCross k L 0 (c :: R) a 1) * risePass k L c R a 0 *
        whisk k (eRung (L ++ [a]) 0 c 1) []
          (ladderStair k L 0 ((c + 1) :: R) a 0 * longCross k L 0 ((c + 1) :: R) a 0))
      (whisk k [] (eRung L a c 1) (longCross k L 0 (c :: R) a 1) * risePass k L c R a 0) := by
  classical
  obtain ⟨Γ, h₁, h₀, hG⟩ := exists_thinRelationsHold k n
  let ν : Multiset (Fin 2) := (List.replicate a 0 ++ [1] : List (Fin 2))
  let y : WordOf ν := ⟨List.replicate a 0 ++ [1], rfl⟩
  let z : WordOf ν := ⟨1 :: List.replicate a 0,
    Multiset.coe_eq_coe.2 (List.perm_append_singleton 1 _).symm⟩
  have : Fintype (WordOf ν) := Fintype.ofEquiv _ seqEquivWord
  let hR := hG L R
  let a₀ : ℤ × ℤ × ℤ := (((0 : ℕ) : ℤ), ((a : ℕ) : ℤ), ((c + 1 : ℕ) : ℤ))
  obtain ⟨col, e, e', v, v', he, he', hev, hev', hcol, hv, hv', hvv, hP, -⟩ :=
    exists_riseNamings (k := k) Γ h₁ h₀ [] a y z rfl rfl
  have hY : IsBlockAt k n L R a₀ 0 L (c :: R) (fun A g => ((A : ℤ), ((g : ℤ), (c : ℤ)))) y.1 [] a
      [1] 0 1 :=
    ⟨isUprights_zero c, by simp [y], by simp [a₀, wordShift_cons, colourShift],
      ⟨trivial, by simp [a₀, RungFits]; omega⟩, by omega, by omega⟩
  have hZ : IsBlockAt k n L R a₀ 0 L ((c + 1) :: R)
      (fun A g => ((A : ℤ), ((g : ℤ), ((c + 1 : ℕ) : ℤ)))) z.1 [1] a [] 0 0 :=
    ⟨isUprights_zero (c + 1), by simp [z], by simp [a₀], trivial, by omega, by omega⟩
  have hbot : thinWord n L [(1 : Fin 2)] a₀ = eRung L a c 1 := by
    rw [thinWord_one, thinRung_one (x := 0) (b := a) (c := c) (by simp) rfl (by simp)
      (by omega) (by omega)]
    simp [eRung, mergeWord, splitWord, eraseZeros]
  have htop : thinWord n L [(1 : Fin 2)] ((a : ℤ), (0 : ℤ), (c : ℤ) + 1) =
      eRung (L ++ [a]) 0 c 1 := by
    rw [thinWord_one, thinRung_one (x := a) (b := 0) (c := c) (by simp) Nat.cast_zero.symm rfl
      (by omega) (by omega)]
  obtain ⟨δ, hδ, hδ'⟩ := IsBlockAt.exists_draws_stair (hR := hR) e' he' hev' hZ
  have dl := hY.draws_longCross (hR := hR)
  have dl' := hZ.draws_longCross (hR := hR)
  have dP := draws_risePass (k := k) (L := L) (R := R) (c := c) (a := a₀) (hR := hR)
    (v := []) trivial (r := a) (q := 0) (u := []) (y := y) (z := z) (by simp [y]) (by simp [z])
    (by simp [a₀]) hc (by omega)
  have long : Acts Γ (tauWord (orientedDatum (k := k) Γ) (ν := ν) (longWord 0 a)) e e
      (wordDemazure v (longWord 0 a)) := acts_tauWord_same hev fun b hb => by
    have := mem_longWord hb
    rw [card_of_word y.2, hcol _ (by simp [y]; omega), hcol _ (by simp [y]; omega)]
    simp [y, show b < a by omega, show b + 1 < a by omega]
  have long' : Acts Γ (tauWord (orientedDatum (k := k) Γ) (ν := ν) (longWord 1 a)) e' e'
      (wordDemazure v' (longWord 1 a)) := acts_tauWord_same hev' fun b hb => by
    obtain ⟨h, h'⟩ := mem_longWord hb
    obtain ⟨i, rfl⟩ : ∃ i, b = 1 + i := ⟨b - 1, by omega⟩
    have e₁ := hvv i (by omega)
    have e₂ := hvv (i + 1) (by omega)
    simp only [List.length_nil, Nat.zero_add] at e₁ e₂
    rw [card_of_word y.2, Nat.add_assoc 1 i, e₁, e₂, hcol _ (by simp [y]; omega),
      hcol _ (by simp [y]; omega)]
    simp [y, show i < a by omega, show i + 1 < a by omega]
    omega
  simp only [blockFoam, hbot, List.length_nil, List.length_singleton, Nat.zero_add]
    at dl dl' dP hδ hδ' hP
  have key : tauWord (orientedDatum (k := k) Γ) (longWord 1 a) *
        (δ * (tauWord _ (leftWord 0 a) * tauWord _ (longWord 0 a))) *
        idem (orientedDatum Γ) e.seq =
      tauWord _ (leftWord 0 a) * tauWord _ (longWord 0 a) * idem (orientedDatum Γ) e.seq := by
    refine mul_idem_eq_of_acts (((long.mul hP).mul hδ').mul long') (long.mul hP) fun f => ?_
    rw [mul_comm, wordDemazure_invariant_mul (v := v')
      (fun b hb => ne_succ hv' (by have := mem_longWord hb; simp; omega)) (fun b hb => ?_),
      wordDemazure_long_stair hv' (by simp; omega), mul_one]
    obtain ⟨h, h'⟩ := mem_longWord hb
    obtain ⟨i, rfl⟩ : ∃ i, b = 1 + i := ⟨b - 1, by omega⟩
    have e₁ := hvv i (by omega)
    have e₂ := hvv (i + 1) (by omega)
    simp only [List.length_nil, Nat.zero_add, ← Nat.add_assoc] at e₁ e₂
    rw [e₁, e₂, map_mul, rename_swap_diffPoly hv (by simp) (by omega) (by omega)
      (fun j hj h => by
        have := hv (Set.mem_Iio.2 (by simp)) (Set.mem_Iio.2 (by simp; omega)) h
        omega),
      show rename (Equiv.swap (v i) (v (i + 1))) (wordDemazure v (longWord 0 a) f) =
          wordDemazure v (longWord 0 a) f from swapHom_eq_of_demazure_eq_zero
            (demazure_wordDemazure_long hv (by simp) (Nat.zero_le i) (by omega) f)]
  rw [he, ← wordIdem_of_eq y.2] at key
  have d := ((dl.mul dP).mul (hδ.mul dl')).foamEq (dl.mul dP) (by simpa [mul_assoc] using key)
  have e₁ : thinLabels L R a₀ = some (eraseZeros (L ++ [a, c + 1] ++ R)) := by
    simp [thinLabels, a₀, eraseZeros]
  rw [e₁, hY.thinWord_eq, hZ.thinWord_eq] at d
  simpa [hbot, htop, mul_assoc] using d

/-- **Splitting, rising and falling back.** On the ladder of `a + 1` rungs it is the identity
between two symmetrisations. -/
theorem long_rise_stair_fall (a : ℕ) (hc : c + 1 ≤ n) (ha : a + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, c + 1] ++ R)))
      (ladder L 0 (a + 1) 0 ++ eRung L a c 1) (ladder L 0 (a + 1) 0 ++ eRung L a c 1)
      (whisk k [] (eRung L a c 1) (longCross k L 0 (c :: R) (a + 1) 0) *
          whisk k (eRung L a 0 1) [] (risePass k L c R a 0) *
          whisk k (eRung L a 0 1 ++ eRung (L ++ [a]) 0 c 1) []
            (ladderStair k L 0 ((c + 1) :: R) a 0) *
          whisk k (eRung L a 0 1) [] (crossDownPass k L c R a 0) *
        whisk k [] (eRung L a c 1) (longCross k L 0 (c :: R) (a + 1) 0))
      (whisk k [] (eRung L a c 1) (longCross k L 0 (c :: R) (a + 1) 0)) := by
  classical
  obtain ⟨Γ, h₁, h₀, hG⟩ := exists_thinRelationsHold k n
  let ν : Multiset (Fin 2) := (List.replicate (a + 1) 0 ++ [1] : List (Fin 2))
  let y : WordOf ν := ⟨List.replicate (a + 1) 0 ++ [1], rfl⟩
  let z : WordOf ν := ⟨0 :: 1 :: List.replicate a 0, Multiset.coe_eq_coe.2
    ((List.perm_append_singleton 1 _).symm.cons 0)⟩
  have : Fintype (WordOf ν) := Fintype.ofEquiv _ seqEquivWord
  let hR := hG L R
  let a₀ : ℤ × ℤ × ℤ := (((0 : ℕ) : ℤ), ((a : ℕ) : ℤ), ((c + 1 : ℕ) : ℤ))
  obtain ⟨col, e, e', v, v', he, he', hev, hev', hcol, hv, hv', hvv, hP, hD⟩ :=
    exists_riseNamings (k := k) Γ h₁ h₀ [0] a y z rfl rfl
  have hY : IsBlockAt k n L R a₀ 0 L (c :: R) (fun A g => ((A : ℤ), ((g : ℤ), (c : ℤ)))) y.1 []
      (a + 1) [1] 0 0 :=
    ⟨isUprights_zero c, by simp [y], by simp [a₀, wordShift_cons, colourShift],
      ⟨trivial, by simp [a₀, RungFits]; omega⟩, by omega, by omega⟩
  have hZ : IsBlockAt k n L R a₀ 0 L ((c + 1) :: R)
      (fun A g => ((A : ℤ), ((g : ℤ), ((c + 1 : ℕ) : ℤ)))) z.1 [0, 1] a [] 0 0 :=
    ⟨isUprights_zero (c + 1), by simp [z], by simp [a₀], trivial, by omega, by omega⟩
  have hbot : thinWord n L [(1 : Fin 2)] a₀ = eRung L a c 1 := by
    rw [thinWord_one, thinRung_one (x := 0) (b := a) (c := c) (by simp) rfl (by simp)
      (by omega) (by omega)]
    simp [eRung, mergeWord, splitWord, eraseZeros]
  have hMw : thinWord n L [(0 : Fin 2)] ((a : ℤ), ((0 + 1 : ℕ) : ℤ), (c : ℤ)) =
      eRung L a 0 1 := by
    rw [thinWord_one, thinRung_zero (a := a) (b := 0) rfl (by simp) (by omega) (by omega)]
  have htop : thinWord n L [(0 : Fin 2), 1] ((a : ℤ), (0 : ℤ), (c : ℤ) + 1) =
      eRung L a 0 1 ++ eRung (L ++ [a]) 0 c 1 := by
    rw [thinWord_two, thinRung_zero (a := a) (b := 0) (by simp [colourShift])
      (by simp [colourShift]) (by omega) (by omega),
      thinRung_one (x := a) (b := 0) (c := c) (by simp) Nat.cast_zero.symm rfl
        (by omega) (by omega)]
  obtain ⟨δ, hδ, hδ'⟩ := IsBlockAt.exists_draws_stair (hR := hR) e' he' hev' hZ
  have dl := hY.draws_longCross (hR := hR)
  have dP := draws_risePass (k := k) (L := L) (R := R) (c := c) (a := a₀) (hR := hR)
    (v := []) trivial (r := a) (q := 0) (u := [0]) (y := y) (z := z)
    (by simp [y, List.replicate_succ])
    (by simp [z]) (by simp [a₀]) hc (by omega)
  have dD := draws_crossDownPass (k := k) (L := L) (R := R) (c := c) (a := a₀) (hR := hR)
    (v := []) trivial (r := a) (q := 0) (u := [0]) (y := z) (z := y) (by simp [z])
    (by simp [y, List.replicate_succ]) (by simp [a₀]) hc (by omega)
  have long : Acts Γ (tauWord (orientedDatum (k := k) Γ) (ν := ν) (longWord 0 (a + 1))) e e
      (wordDemazure v (longWord 0 (a + 1))) := acts_tauWord_same hev fun b hb => by
    have := mem_longWord hb
    have e₁ : ∀ p < a + 1, col (v p) = 0 := fun p hp => by
      rw [hcol _ (by simp [y]; omega)]
      simp [y, List.getElem_append_left, hp]
    exact ⟨by rw [card_of_word y.2]; simp [y]; omega,
      by rw [e₁ b (by omega), e₁ _ (by omega)]⟩
  simp only [blockFoam, hbot, hMw, List.length_nil, List.length_cons, Nat.zero_add]
    at dl dP dD hδ hδ' hP hD
  have key : tauWord (orientedDatum (k := k) Γ) (longWord 0 (a + 1)) *
        (tauWord _ (rightWord 1 a) * (δ * (tauWord _ (leftWord 1 a) *
          tauWord _ (longWord 0 (a + 1))))) * idem (orientedDatum Γ) e.seq =
      tauWord _ (longWord 0 (a + 1)) * idem (orientedDatum Γ) e.seq := by
    refine mul_idem_eq_of_acts ((((long.mul hP).mul hδ').mul hD).mul long) long fun f => ?_
    simp only [id]
    rw [stairPoly_congr (v := v) (q := 1) (fun j hj => by
      simpa [Nat.add_assoc] using hvv j hj), ← mul_assoc,
      wordDemazure_long_mul_long hv (by simp)]
    have hsym : ∀ b ∈ longWord 1 a, rename (Equiv.swap (v b) (v (b + 1)))
        (diffPoly (k := k) (v (1 + a)) v 1 a) = diffPoly (v (1 + a)) v 1 a := fun b hb => by
      have := mem_longWord hb
      refine rename_swap_diffPoly hv (by simp) this.1 this.2 fun j hj h => ?_
      have := hv (Set.mem_Iio.2 (by simp)) (Set.mem_Iio.2 (by simp; omega)) h
      omega
    rw [← wordDemazure_right_long hv (by simp), mul_comm (stairPoly v 1 a),
      wordDemazure_invariant_mul (v := v)
        (fun b hb => ne_succ hv (by have := mem_longWord hb; simp; omega)) hsym,
      wordDemazure_long_stair hv (by simp), mul_one,
      wordDemazure_right_prod hv 0 a (by simp) (fun j hj h => ?_), one_mul]
    have := hv (Set.mem_Iio.2 (by simp)) (Set.mem_Iio.2 (by simp; omega)) h
    omega
  rw [he, ← wordIdem_of_eq y.2] at key
  have d := ((((dl.mul dP).mul hδ).mul dD).mul dl).foamEq dl (by simpa [mul_assoc] using key)
  have e₁ : thinLabels L R a₀ = some (eraseZeros (L ++ [a, c + 1] ++ R)) := by
    simp [thinLabels, a₀, eraseZeros]
  rw [e₁, hY.thinWord_eq] at d
  simpa [hbot, htop, mul_assoc] using d

namespace FoamEq

variable {o : Option (List ℕ)} {x y z : List WebStep} {p t m : FoamCell k}

omit [IsDomain k] in
/-- A foam that is split off by a retraction may be cancelled. -/
theorem retract_cancel (hp : p ∈ foamCells k n o x y) (ht : t ∈ foamCells k n o y y)
    (h : FoamEq k n o x x (p * t * m) 1) {X X' : FoamCell k} (hX : X ∈ foamCells k n o x z)
    (hX' : X' ∈ foamCells k n o x z) (e : FoamEq k n o y z (m * X) (m * X')) :
    FoamEq k n o x z X X' := by
  have a₁ := h.mul_right hX
  have a₂ := FoamEq.mul_left (mul_mem_cells hp ht) e
  have a₃ := h.mul_right hX'
  simp only [one_mul, mul_assoc] at a₁ a₂ a₃ ⊢
  exact a₁.symm.trans (a₂.trans a₃)

omit [IsDomain k] in
/-- A foam fixed between two symmetrisations is the identity between the retraction. -/
theorem retract_sandwich (hp : p ∈ foamCells k n o x y) (ht : t ∈ foamCells k n o y y)
    (hm : m ∈ foamCells k n o y x) (h : FoamEq k n o x x (p * t * m) 1) {l Q : FoamCell k}
    (hQ : Q ∈ foamCells k n o y y) (hl : FoamEq k n o y y (m * p) l)
    (e : FoamEq k n o y y (l * Q * l) l) : FoamEq k n o x x (p * Q * m) 1 := by
  have hl' := hl.mem_cells (mul_mem_cells hm hp)
  refine retract_cancel hp ht h (mul_mem_cells (mul_mem_cells hp hQ) hm) (one_mem_cells _ _) ?_
  have a₁ := hl.mul_right (mul_mem_cells hQ hm)
  have a₂ := FoamEq.mul_left (mul_mem_cells hl' hQ) (FoamEq.mul_left hm h).symm
  have a₃ := FoamEq.mul_left (mul_mem_cells hl' hQ) (hl.mul_right (mul_mem_cells ht hm))
  have a₄ := e.mul_right (mul_mem_cells ht hm)
  have a₅ := hl.mul_right (mul_mem_cells ht hm)
  have a₆ := FoamEq.mul_left hm h
  simp only [mul_one, mul_assoc] at a₁ a₂ a₃ a₄ a₅ a₆ ⊢
  exact a₁.trans (a₂.trans (a₃.trans (a₄.trans (a₅.symm.trans a₆))))

end FoamEq

omit [IsDomain k] in
/-- A seam crossing of merges with an erased first strand is the identity. -/
theorem mergeAssoc_erased (L : List ℕ) (a : ℕ) (R : List ℕ) (h : a + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, 1] ++ R))) (mergeWord L a 1) (mergeWord L a 1)
      (mergeAssoc k L 0 a 1 R) 1 := by
  have z := (isWebAdjoint_split (k := k) (n := n) L a 1 R h).zigzag_right
  have u₁ : ∀ A S, pieceCell k A (.cup 0 a) S = 1 := fun A S =>
    pieceCell_eq_one A S (by simp [FoamPiece.labels])
  have u₂ : ∀ A S, pieceCell k A (.assoc 0 a 1) S = 1 := fun A S =>
    pieceCell_eq_one A S (by simp [FoamPiece.labels])
  have u₃ : ∀ A b S, pieceCell k A (.unzip 0 b) S = 1 := fun A b S =>
    pieceCell_eq_one A S (by simp [FoamPiece.labels])
  have e₀ : ∀ π S, pieceCell k (L ++ [0]) π S = pieceCell k L π S := fun π S =>
    pieceCell_congr π (by simp [eraseZeros]) rfl
  have e₁ : mergeWord (L ++ [0]) a 1 = mergeWord L a 1 := by simp [mergeWord, eraseZeros]
  simpa [mergeAssoc, placed, mergeLeft, mergeRight, e₀, e₁, u₁, u₂, u₃, mergeWord_eq_nil,
    whisk_whisk] using z

omit [IsDomain k] in
/-- With nothing to the left and to the right, splitting a rung `1` off a thick one is the cup of
their digon, and merging it back is the cap. -/
theorem rungs_erased (L : List ℕ) (a : ℕ) (R : List ℕ) (h : a + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a + 1] ++ R))) []
        (mergeWord L a 1 ++ splitWord L a 1) (rungsSplit k L 0 a 0 R)
        (pieceCell k L (.cup a 1) R) ∧
      FoamEq k n (some (eraseZeros (L ++ [a + 1] ++ R))) (mergeWord L a 1 ++ splitWord L a 1) []
        (rungsMerge k L 0 a 1 0 R) (pieceCell k L (.cap a 1) R) := by
  have u₁ : ∀ A S, pieceCell k A (.assoc a 1 0) S = 1 := fun A S =>
    pieceCell_eq_one A S (by simp [FoamPiece.labels])
  have u₂ : ∀ A S, pieceCell k A (.coassoc a 1 0) S = 1 := fun A S =>
    pieceCell_eq_one A S (by simp [FoamPiece.labels])
  have u₃ : ∀ A v S, pieceCell k A (.interchange (.merge 0 a) [] v) S = 1 := fun A v S =>
    pieceCell_eq_one A S (by simp [FoamPiece.labels, Vertex.labels])
  have e₀ : ∀ π, pieceCell k (L ++ [0]) π (0 :: R) = pieceCell k L π R := fun π =>
    pieceCell_congr π (by simp [eraseZeros]) (by simp [eraseZeros])
  have e₁ : splitWord (L ++ [0]) a 1 = splitWord L a 1 := by simp [splitWord, eraseZeros]
  refine ⟨?_, ?_⟩
  · have e := FoamEq.mul_left (pieceCell_cup_mem (k := k) (n := n) L a 1 R h)
      (((mergeAssoc_erased (k := k) (n := n) L a (0 :: R) h).whisk
        (o := some (eraseZeros (L ++ [a + 1] ++ R))) [] (splitWord L a 1)
        ((wordAct_splitWord L a 1 R).trans (by simp [eraseZeros, List.filter_cons]))
        (X := mergeWord L a 1 ++ splitWord L a 1) (Y := mergeWord L a 1 ++ splitWord L a 1)
        (by simp) (by simp)))
    simpa [rungsSplit, rungsFromDigon, swapDown, splitRight, mergeRight, placed, u₁, u₃, e₀,
      e₁, mergeWord_eq_nil, splitWord_eq_nil, whisk_whisk] using e
  · have e := rungsMerge_zero (k := k) (n := n) L a 1 0 R (by omega)
    have e₂ : pieceCell k L (.cap a 1) (0 :: R) = pieceCell k L (.cap a 1) R := by
      simp [pieceCell, eraseZeros]
    simpa [digonSeam, eRung, splitRight, u₂, e₂, mergeWord_eq_nil,
      splitWord_eq_nil, whisk_nil] using e

/-- **Splitting a thick rung and letting the rung below it rise is an unzip.** -/
theorem thickSplit_mul_risePass (a : ℕ) (hc : c + 1 ≤ n) (ha : a + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, c + 1] ++ R)))
      (eRung L 0 1 a ++ eRung L a c 1) (eRung (L ++ [a]) 0 c 1 ++ ladder L 0 a 0)
      (whisk k [] (eRung L a c 1) (thickSplit k L 0 (c :: R) a 1) * risePass k L c R a 0)
      (whisk k [] (splitWord (L ++ [a]) 1 c) (pieceCell k L (.unzip a 1) (c :: R)) *
        whisk k (eRung (L ++ [a]) 0 c 1) [] (thickSplit k L 0 ((c + 1) :: R) a 0)) := by
  obtain rfl | ⟨r, rfl⟩ : a = 0 ∨ ∃ r, a = r + 1 := by
    rcases a with _ | r
    · exact Or.inl rfl
    · exact Or.inr ⟨r, rfl⟩
  · have u₁ : pieceCell k L (.unzip 0 1) (c :: R) = 1 :=
      pieceCell_eq_one L (c :: R) (by simp [FoamPiece.labels])
    exact .of_eq (by simp [thickSplit, risePass, u₁])
  set o := some (eraseZeros (L ++ [r + 1, c + 1] ++ R)) with ho
  set bot := eRung L (r + 1) c 1 with hbot
  set Mw := mergeWord L (r + 1) 1 with hMw
  set Sp := splitWord L (r + 1) 1 with hSp
  set Sc := splitWord (L ++ [r + 1]) 1 c with hSc
  set top := eRung (L ++ [r + 1]) 0 c 1 with htop
  have etop : top = Sc := by simp [top, Sc, eRung, mergeWord_eq_nil, splitWord, eraseZeros]
  have ebot : bot = Mw ++ Sc := rfl
  have eMw : eRung L (r + 1) 0 1 = Mw := by simp [Mw, eRung, splitWord_eq_nil]
  have eSp : eRung L 0 1 (r + 1) = Sp := eRung_empty L 1 (r + 1)
  have eNil : ∀ s, eRung L 0 0 s = [] := fun s => by
    simp [eRung_empty, splitWord_eq_nil]
  -- labels
  have hbot' : wordAct (webAct n) bot o = some (eraseZeros (L ++ [r + 1 + 1, c] ++ R)) := by
    have h := wordAct_eRung (n := n) L (r + 1) c 1 R (by omega)
    rwa [Nat.add_comm 1 c] at h
  have hS : wordAct (webAct n) (Sp ++ bot) o = some (eraseZeros (L ++ [r + 1, 1, c] ++ R)) := by
    rw [wordAct_append, hbot', hSp, wordAct_splitWord' L (r + 1) 1 (c :: R) (by simp)]
    simp
  have hc' : wordAct (webAct n) Sc o = some (eraseZeros (L ++ [r + 1, 1, c] ++ R)) := by
    rw [hSc, wordAct_splitWord' (L ++ [r + 1]) 1 c R (by simp [ho, Nat.add_comm 1 c])]
    simp
  have l₁ : wordAct (webAct n) bot o = ladderLabels L 0 (r + 1) 1 (c :: R) := by
    rw [hbot', ladderLabels]
    simp [eraseZeros]
  have l₂ : wordAct (webAct n) bot o = ladderLabels L 0 (r + 1 + 1) 0 (c :: R) :=
    l₁.trans (ladderLabels_succ (r + 1) 0).symm
  have l₀ : wordAct (webAct n) [] o = ladderLabels L 0 (r + 1) 0 ((c + 1) :: R) := by
    simp [ladderLabels, ho, eraseZeros]
  -- the foams
  set P := risePass k L c R (r + 1) 0 with hP
  set D := crossDownPass k L c R (r + 1) 0 with hD
  set p₁ := whisk k [] bot (thickSplit k L 0 (c :: R) (r + 1) 1) with hp₁
  set t₁ := whisk k [] bot (ladderStair k L 0 (c :: R) (r + 1) 1) with ht₁
  set m₁ := whisk k [] bot (thickMerge k L 0 (c :: R) (r + 1) 1) with hm₁
  set s₀ := whisk k top [] (thickSplit k L 0 ((c + 1) :: R) (r + 1) 0) with hs₀
  set t₀ := whisk k top [] (ladderStair k L 0 ((c + 1) :: R) (r + 1) 0) with ht₀
  set m₀ := whisk k top [] (thickMerge k L 0 ((c + 1) :: R) (r + 1) 0) with hm₀
  set B := ladder L 0 (r + 1) 1 ++ bot with hB
  set T := top ++ ladder L 0 (r + 1) 0 with hT
  have mP : P ∈ foamCells k n o B T := by
    simpa [P, B, T, ho, bot, top] using
      risePass_mem (k := k) (n := n) (L := L) (R := R) (r := r + 1) (q := 0) hc (by omega)
  have mD : D ∈ foamCells k n o T B := by
    simpa [D, B, T, ho, bot, top] using
      crossDownPass_mem (k := k) (n := n) (L := L) (R := R) (r := r + 1) (q := 0) hc (by omega)
  have mp₁ : p₁ ∈ foamCells k n o (Sp ++ bot) B :=
    whisk_mem _ _ (thickSplit_mem (by omega) (by omega)) l₁ (by simp [eSp]) (by simp [B])
  have mt₁ : t₁ ∈ foamCells k n o B B :=
    whisk_mem _ _ (ladderStair_mem (by omega)) l₁ (by simp [B]) (by simp [B])
  have mm₁ : m₁ ∈ foamCells k n o B (Sp ++ bot) :=
    whisk_mem _ _ (thickMerge_mem (by omega) (by omega)) l₁ (by simp [B]) (by simp [eSp])
  have ms₀ : s₀ ∈ foamCells k n o top T :=
    whisk_mem _ _ (thickSplit_mem (by omega) (by omega)) l₀ (by simp [eNil]) (by simp [T])
  have mt₀ : t₀ ∈ foamCells k n o T T :=
    whisk_mem _ _ (ladderStair_mem (by omega)) l₀ (by simp [T]) (by simp [T])
  have mm₀ : m₀ ∈ foamCells k n o T top :=
    whisk_mem _ _ (thickMerge_mem (by omega) (by omega)) l₀ (by simp [T]) (by simp [eNil])
  have id₁ : FoamEq k n o (Sp ++ bot) (Sp ++ bot) (p₁ * t₁ * m₁) 1 := by
    simpa [p₁, t₁, m₁] using (thickSplit_mul_stair_mul_thickMerge (k := k) (n := n) (L := L)
      (A := 0) (R := c :: R) (r := r + 1) (f := 1) (by omega) (by omega)).whisk [] bot l₁
        (X := Sp ++ bot) (Y := Sp ++ bot) (by simp [eSp]) (by simp [eSp])
  have id₀ : FoamEq k n o top top (s₀ * t₀ * m₀) 1 := by
    simpa [s₀, t₀, m₀] using (thickSplit_mul_stair_mul_thickMerge (k := k) (n := n) (L := L)
      (A := 0) (R := (c + 1) :: R) (r := r + 1) (f := 0) (by omega) (by omega)).whisk top [] l₀
        (X := top) (Y := top) (by simp [eNil]) (by simp [eNil])
  -- what follows the rising rung is symmetric
  set X := p₁ * P * t₀ * m₀ with hX
  have mX : X ∈ foamCells k n o (Sp ++ bot) top :=
    mul_mem_cells (mul_mem_cells (mul_mem_cells mp₁ mP) mt₀) mm₀
  have first : FoamEq k n o (Sp ++ bot) T (p₁ * P) (X * s₀) := by
    have lg₁ : FoamEq k n o B B (m₁ * p₁)
        (whisk k [] bot (longCross k L 0 (c :: R) (r + 1) 1)) := by
      rw [hm₁, hp₁, ← map_mul]
      exact (thickMerge_mul_thickSplit (by omega) (by omega)).whisk [] bot l₁ (by simp [B])
        (by simp [B])
    have lg₀ : FoamEq k n o T T (m₀ * s₀)
        (whisk k top [] (longCross k L 0 ((c + 1) :: R) (r + 1) 0)) := by
      rw [hm₀, hs₀, ← map_mul]
      exact (thickMerge_mul_thickSplit (by omega) (by omega)).whisk top [] l₀ (by simp [T])
        (by simp [T])
    have key : FoamEq k n o B T
        (whisk k [] bot (longCross k L 0 (c :: R) (r + 1) 1) * P *
          (t₀ * whisk k top [] (longCross k L 0 ((c + 1) :: R) (r + 1) 0)))
        (whisk k [] bot (longCross k L 0 (c :: R) (r + 1) 1) * P) := by
      simpa [ho, B, T, bot, top, P, t₀] using
        rise_symmetric (k := k) (n := n) (L := L) (c := c) (R := R) (r + 1) hc ha
    have ml₁ := lg₁.mem_cells (mul_mem_cells mm₁ mp₁)
    have a₁ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells ml₁ mP) mt₀) lg₀
    have a₂ := lg₁.mul_right (mul_mem_cells mP (mul_mem_cells mt₀ (mul_mem_cells mm₀ ms₀)))
    have a₃ := lg₁.mul_right mP
    simp only [mul_assoc] at a₁ a₂ a₃ key
    have a₄ : FoamEq k n o B T (m₁ * (X * s₀)) (m₁ * (p₁ * P)) := by
      simp only [X, mul_assoc]
      exact (a₂.trans (a₁.trans key)).trans a₃.symm
    exact FoamEq.retract_cancel mp₁ mt₁ id₁ (mul_mem_cells mp₁ mP) (mul_mem_cells mX ms₀) a₄.symm
  -- a zip and a cap
  set zp := whisk k [] Sc (pieceCell k L (.zip (r + 1) 1) (c :: R)) with hzp
  set cap := whisk k [] bot (pieceCell k L (.cap (r + 1) 1) (c :: R)) with hcap
  set cup := whisk k [] bot (pieceCell k L (.cup (r + 1) 1) (c :: R)) with hcup
  set uz := whisk k [] Sc (pieceCell k L (.unzip (r + 1) 1) (c :: R)) with huz
  have hS' : (wordAct (webAct n) bot o) = some (eraseZeros (L ++ [r + 1 + 1] ++ c :: R)) := by
    rw [hbot']
    simp
  have hc'' : wordAct (webAct n) Sc o = some (eraseZeros (L ++ [r + 1, 1] ++ c :: R)) := by
    rw [hc']
    simp
  have mzp : zp ∈ foamCells k n o Sc (Sp ++ bot) :=
    whisk_mem _ _ (pieceCell_zip_mem L (r + 1) 1 (c :: R) (by omega)) hc'' (by simp)
      (by simp [ebot, Sp, Mw])
  have muz : uz ∈ foamCells k n o (Sp ++ bot) Sc :=
    whisk_mem _ _ (pieceCell_unzip_mem L (r + 1) 1 (c :: R) (by omega)) hc''
      (by simp [ebot, Sp, Mw]) (by simp)
  have mcup : cup ∈ foamCells k n o bot (Mw ++ (Sp ++ bot)) :=
    whisk_mem _ _ (pieceCell_cup_mem L (r + 1) 1 (c :: R) (by omega)) hS' (by simp)
      (by simp [Sp, Mw])
  have mcap : cap ∈ foamCells k n o (Mw ++ (Sp ++ bot)) bot :=
    whisk_mem _ _ (pieceCell_cap_mem L (r + 1) 1 (c :: R) (by omega)) hS'
      (by simp [Sp, Mw]) (by simp)
  set φ : FoamCell k →ₐ[k] FoamCell k := whisk k Mw [] with hφ
  have hφm : ∀ {x y : List WebStep} {m : FoamCell k}, m ∈ foamCells k n o x y →
      φ m ∈ foamCells k n o (Mw ++ x) (Mw ++ y) := fun hm =>
    whisk_mem _ _ hm rfl (by simp) (by simp)
  have hφe : ∀ {x y : List WebStep} {m m' : FoamCell k}, FoamEq k n o x y m m' →
      FoamEq k n o (Mw ++ x) (Mw ++ y) (φ m) (φ m') := fun hm =>
    hm.whisk _ _ rfl (by simp) (by simp)
  have rev : FoamEq k n o bot bot (φ zp * cap) 1 := by
    have h := (isWebAdjoint_merge (k := k) (n := n) L (r + 1) 1 (c :: R) (by omega)).zigzag_left
    simpa [φ, zp, cap, whisk_whisk, ebot, Mw] using
      h.whisk (o := o) [] Sc hc'' (X := bot) (Y := bot) (by simp [ebot, Mw]) (by simp [ebot, Mw])
  have z₂ : FoamEq k n o T (Sp ++ bot) (m₀ * zp) (D * m₁) := by
    have h := thickMerge_mul_thickDown (k := k) (n := n) (L := L) (c := c) (R := R) (r := r)
      (q := 0) hc (by omega)
    have ed : FoamEq k n o Sc (Sp ++ bot) (thickDown k L (r + 1) 0 c R) zp := by
      rw [thickDown_zero]
      exact (squareToI_zero (k := k) (n := n) (L := L) (R := c :: R) (by omega)).whisk (o := o)
        [] Sc hc'' (X := Sc) (Y := Sp ++ bot) (by simp) (by simp [ebot, Sp, Mw])
    have h' := FoamEq.mul_left mm₀
      (show FoamEq k n o top (Sp ++ bot) (thickDown k L (r + 1) 0 c R) zp by rw [etop]; exact ed)
    refine h'.symm.trans ?_
    simpa [ho, m₀, m₁, D, T, B, bot, top, eSp, ← etop] using h
  have z₃ : FoamEq k n o Sc (Sp ++ bot) zp (s₀ * t₀ * D * m₁) := by
    have a₁ := id₀.mul_right (show zp ∈ foamCells k n o top (Sp ++ bot) by rw [etop]; exact mzp)
    have a₂ := FoamEq.mul_left (mul_mem_cells ms₀ mt₀) z₂
    simp only [one_mul, mul_assoc] at a₁ a₂ ⊢
    rw [← etop]
    exact a₁.symm.trans a₂
  -- under a cup
  set Φ := cup * φ X with hΦ
  have mφX : φ X ∈ foamCells k n o (Mw ++ (Sp ++ bot)) bot := by
    simpa [etop, ← ebot] using hφm mX
  have mΦ : Φ ∈ foamCells k n o bot bot := mul_mem_cells mcup mφX
  set Y := ladder L 0 (r + 1 + 1) 0 ++ bot with hY
  have eY : Y = Mw ++ B := by
    rw [hY, ladder, hB, ← List.append_assoc]
    simp [Mw, eRung, splitWord_eq_nil, Nat.add_comm 1 0]
  set S₂ := whisk k [] bot (thickSplit k L 0 (c :: R) (r + 1 + 1) 0) with hS₂
  set T₂ := whisk k [] bot (ladderStair k L 0 (c :: R) (r + 1 + 1) 0) with hT₂
  set M₂ := whisk k [] bot (thickMerge k L 0 (c :: R) (r + 1 + 1) 0) with hM₂
  have mS₂ : S₂ ∈ foamCells k n o bot Y :=
    whisk_mem _ _ (thickSplit_mem (by omega) (by omega)) l₂ (by simp [eNil]) (by simp [Y])
  have mT₂ : T₂ ∈ foamCells k n o Y Y :=
    whisk_mem _ _ (ladderStair_mem (by omega)) l₂ (by simp [Y]) (by simp [Y])
  have mM₂ : M₂ ∈ foamCells k n o Y bot :=
    whisk_mem _ _ (thickMerge_mem (by omega) (by omega)) l₂ (by simp [Y]) (by simp [eNil])
  have id₂ : FoamEq k n o bot bot (S₂ * T₂ * M₂) 1 := by
    simpa [S₂, T₂, M₂] using (thickSplit_mul_stair_mul_thickMerge (k := k) (n := n) (L := L)
      (A := 0) (R := c :: R) (r := r + 1 + 1) (f := 0) (by omega) (by omega)).whisk [] bot l₂
        (X := bot) (Y := bot) (by simp [eNil]) (by simp [eNil])
  have es : FoamEq k n o bot Y S₂ (cup * φ p₁) := by
    have e := ((rungs_erased (k := k) (n := n) L (r + 1) (c :: R) (by omega)).1.whisk (o := o)
      [] bot hS' (X := bot) (Y := Mw ++ (Sp ++ bot)) (by simp) (by simp [Mw, Sp])).mul_right
        (show φ p₁ ∈ foamCells k n o (Mw ++ (Sp ++ bot)) Y by rw [eY]; exact hφm mp₁)
    simpa [S₂, thickSplit, cup, φ, p₁, eMw, map_mul, whisk_whisk] using e
  have em : FoamEq k n o Y bot (φ m₁ * cap) M₂ := by
    have e := FoamEq.mul_left
      (show φ m₁ ∈ foamCells k n o Y (Mw ++ (Sp ++ bot)) by rw [eY]; exact hφm mm₁)
      ((rungs_erased (k := k) (n := n) L (r + 1) (c :: R) (by omega)).2.whisk (o := o)
        [] bot hS' (X := Mw ++ (Sp ++ bot)) (Y := bot) (by simp [Mw, Sp]) (by simp))
    simpa [M₂, thickMerge, cap, φ, m₁, eMw, map_mul, whisk_whisk] using e.symm
  have cupped : FoamEq k n o bot bot Φ 1 := by
    -- the rung falls back
    have a₁ : FoamEq k n o bot bot (Φ * (φ zp * cap)) (S₂ * φ (P * t₀ * D) * M₂) := by
      have b₁ := z₃
      rw [← etop] at b₁
      have b₂ := FoamEq.mul_left mX b₁
      have b₃ := first.symm.mul_right (mul_mem_cells mt₀ (mul_mem_cells mD mm₁))
      simp only [mul_assoc] at b₂ b₃
      have b₄ := hφe (b₂.trans b₃)
      have b₅ := (FoamEq.mul_left mcup b₄).mul_right mcap
      have mQ' : φ (P * t₀ * D) ∈ foamCells k n o Y Y := by
        rw [eY]
        exact hφm (mul_mem_cells (mul_mem_cells mP mt₀) mD)
      have b₆ := es.symm.mul_right (mul_mem_cells mQ' mM₂)
      have b₇ := FoamEq.mul_left (es.mem_cells mS₂) (FoamEq.mul_left mQ' em)
      simp only [Φ, map_mul, mul_assoc] at b₅ b₆ b₇ ⊢
      exact b₅.trans (b₇.trans b₆)
    set Q := φ (P * t₀ * D) with hQ
    have mQ : Q ∈ foamCells k n o Y Y := by
      rw [eY]
      exact hφm (mul_mem_cells (mul_mem_cells mP mt₀) mD)
    have lg : FoamEq k n o Y Y (M₂ * S₂)
        (whisk k [] bot (longCross k L 0 (c :: R) (r + 1 + 1) 0)) := by
      rw [hM₂, hS₂, ← map_mul]
      exact (thickMerge_mul_thickSplit (by omega) (by omega)).whisk [] bot l₂ (by simp [Y])
        (by simp [Y])
    have key : FoamEq k n o Y Y
        (whisk k [] bot (longCross k L 0 (c :: R) (r + 1 + 1) 0) * Q *
          whisk k [] bot (longCross k L 0 (c :: R) (r + 1 + 1) 0))
        (whisk k [] bot (longCross k L 0 (c :: R) (r + 1 + 1) 0)) := by
      simpa [ho, Y, bot, top, P, D, t₀, Q, φ, eMw, map_mul, whisk_whisk, mul_assoc] using
        long_rise_stair_fall (k := k) (n := n) (L := L) (c := c) (R := R) (r + 1) hc ha
    have a₂ := FoamEq.retract_sandwich mS₂ mT₂ mM₂ id₂ mQ lg key
    have a₃ := FoamEq.mul_left mΦ rev
    rw [mul_one] at a₃
    exact a₃.symm.trans (a₁.trans a₂)
  -- a zigzag
  have hz : FoamEq k n o (Sp ++ bot) (Sp ++ bot)
      (whisk k Sp [] cup * whisk k [] (Sp ++ bot) (pieceCell k L (.unzip (r + 1) 1) (c :: R)))
        1 := by
    have h := (isWebAdjoint_split (k := k) (n := n) L (r + 1) 1 (c :: R) (by omega)).zigzag_left
    simpa [cup, whisk_whisk] using h.whisk (o := o) [] bot hS' (X := Sp ++ bot) (Y := Sp ++ bot)
      (by simp [Sp]) (by simp [Sp])
  have mu₀ : pieceCell k L (.unzip (r + 1) 1) (c :: R) ∈
      foamCells k n (some (eraseZeros (L ++ [r + 1, 1, c] ++ R))) (Sp ++ Mw) [] := by
    simpa [Sp, Mw] using pieceCell_unzip_mem (k := k) (n := n) L (r + 1) 1 (c :: R) (by omega)
  have ex : FoamEq k n o ((Sp ++ Mw) ++ (Sp ++ bot)) ([] ++ top)
      (whisk k [] (Sp ++ bot) (pieceCell k L (.unzip (r + 1) 1) (c :: R)) * whisk k [] [] X)
      (whisk k (Sp ++ Mw) [] X * whisk k [] top (pieceCell k L (.unzip (r + 1) 1) (c :: R))) :=
    FoamEq.exchange mX hS mu₀
  have c₁ := hz.mul_right mX
  have c₂ := FoamEq.mul_left (whisk_mem (k := k) Sp [] mcup rfl (X := Sp ++ bot)
    (Y := Sp ++ Mw ++ (Sp ++ bot)) (by simp) (by simp)) ex
  have c₃ :=
    (cupped.whisk Sp [] rfl (X := Sp ++ bot) (Y := Sp ++ bot) (by simp) (by simp)).mul_right muz
  simp only [Φ, φ, uz, etop, map_mul, map_one, whisk_whisk, whisk_nil, List.append_nil,
    List.nil_append, one_mul, mul_assoc] at c₁ c₂ c₃
  have unzip : FoamEq k n o (Sp ++ bot) Sc X uz := c₁.symm.trans (c₂.trans c₃)
  have fin := first.trans (unzip.mul_right (show s₀ ∈ foamCells k n o Sc T by
    rw [← etop]; exact ms₀))
  simpa [p₁, P, s₀, uz, bot, top, Sc, T, eSp] using fin

end FoamCat
