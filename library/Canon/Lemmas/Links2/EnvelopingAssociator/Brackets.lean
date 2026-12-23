/-
The braid relations for the exchanges of factors of a tensor power with brackets.
-/
import Canon.Lemmas.Links2.EnvelopingAssociator.QuasitriangularPair
import Canon.Lemmas.StrandChord.LieWeight.TwistPower
import Canon.Published2.EnvelopingAssociator.Brackets

/-!
# The braid group action of a quasitriangular pair

For invertible series `R` and `Φ` that are the R-matrix and the associator of a quasitriangular
quasi-Hopf structure on `U(g)[[ℏ]]`, the exchanges of neighbouring factors satisfy the relations of
the braid group. The elements live in the semidirect product of the invertible series in
`U(g)^{⊗ n}[[ℏ]]` with the permutations of the factors.

## Main results

* `Published2.EnvelopingAssociator.generator_eq`: the generator is a braiding conjugated by `Φ`.
* `Published2.EnvelopingAssociator.generator_comm` and
  `Published2.EnvelopingAssociator.IsQuasitriangularPair.generator_braid`: the braid relations.
* `Published2.EnvelopingAssociator.twistPower_succ_eq`: the iterated twist is the twist of the word
  with all brackets on the left.
* `Published2.EnvelopingAssociator.conj_wordTwist_generator`: this twist turns the generators into
  R-matrices.
-/

open scoped TensorProduct

namespace Published2.EnvelopingAssociator

open UniversalEnvelopingAlgebra SemidirectProduct Braid.BraidGroup StrandChord.BraidRep

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {R F : (PowerSeries (⨂[k] _ : Fin 2, UniversalEnvelopingAlgebra k g))ˣ}
  {Φ : (PowerSeries (⨂[k] _ : Fin 3, UniversalEnvelopingAlgebra k g))ˣ} {n : ℕ}

/-! ### The twist of the words with all brackets on the left -/

/-- The word with `m + 1` letters and all brackets on the left. -/
def leftWord : ℕ → FreeMagma Unit
  | 0 => .of ()
  | m + 1 => leftWord m * .of ()

theorem length_leftWord (m : ℕ) : (leftWord m).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (· + 1) ih

/-- The twist of a word with one letter more and all brackets on the left. -/
theorem wordTwist_leftWord_succ (F : (PowerSeries (⨂[k] _ : Fin 2,
    UniversalEnvelopingAlgebra k g))ˣ) (n m : ℕ) :
    wordTwist F n 0 (leftWord (m + 1)) =
      wordTwist F n 0 (leftWord m) * seriesPullU k g (nest n (m + 1)) F := by
  have h : twoWords n 0 (leftWord m).length 1 = nest n (m + 1) := by
    funext c
    unfold twoWords nest
    rw [length_leftWord]
    split_ifs <;> first | omega | rfl
  rw [← h]
  exact congrArg (· * _) (mul_one _)

/-- The iterated twist is the twist of the word with all brackets on the left, up to the counit of
`F` in its first factor. -/
theorem twistPower_succ_eq (F : (PowerSeries (⨂[k] _ : Fin 2, UniversalEnvelopingAlgebra k g))ˣ)
    (n m : ℕ) : twistPower k g F n (m + 1) =
      seriesPullU k g (nest n 0) F * wordTwist F n 0 (leftWord m) := by
  induction m with
  | zero => exact (one_mul _).trans (mul_one _).symm
  | succ m ih => rw [wordTwist_leftWord_succ, ← mul_assoc, ← ih, twistPower]

/-! ### The generators of the braid group -/

variable (R Φ n) in
/-- The operator of the generator `σ_i`: the series of the exchange, then the exchange of the
factors `i` and `i + 1`. -/
noncomputable def generator (i : Fin (n - 1)) :
    (PowerSeries (⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k g))ˣ
      ⋊[seriesPermAut k g (Fin n)] Equiv.Perm (Fin n) :=
  inr (adjSwap n i) * inl (exchange R Φ n i)

/-- The generator is the braiding of the factors `i` and `i + 1`, conjugated by `Φ`. -/
theorem generator_eq (i : Fin (n - 1)) :
    generator R Φ n i = (inl (seriesPullU k g (cab n i) Φ))⁻¹ *
      (inr (adjSwap n i) * inl (seriesPullU k g (pair n i) R)) *
        inl (seriesPullU k g (cab n i) Φ) := by
  have h1 : seriesPermAut k g (Fin n) (adjSwap n i)
      (seriesPullU k g (cab n i) (seriesPullU k g ![some 0, some 2, some 1] Φ)) =
        seriesPullU k g (cab n i) Φ := by
    rw [seriesPullU_seriesPullU k g _ _ (fun _ => rfl)]
    refine seriesPermAut_seriesPullU k g _ _ _ (fun a => ?_) Φ
    have h := adjSwap_symm_apply n i a
    unfold cab
    rw [h]
    split_ifs <;> first | omega | rfl
  have h2 : seriesPullU k g (cab n i) (seriesPullU k g ![none, some 0, some 1] R) =
      seriesPullU k g (pair n i) R :=
    seriesPullU_seriesPullU k g _ _ (fun a => by
      unfold cab pair; split_ifs <;> first | omega | rfl) R
  rw [generator, exchange, map_mul, map_mul, map_mul, map_mul, h2, ← mul_assoc, ← mul_assoc,
    StrandChord.inr_mul_inl, map_inv, map_inv, h1, map_inv, mul_assoc (inl _)⁻¹]

section Relations

private theorem commute_inr_inl {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N} {a : G}
    {x : N} (h : φ a x = x) : Commute (inr a : N ⋊[φ] G) (inl x) := by
  rw [Commute, SemiconjBy, StrandChord.inr_mul_inl, h]

/-- The generators of distant pairs of factors commute. -/
theorem generator_comm (hR : ∀ d, PowerSeries.coeff d R.val ∈ invariants k g 2)
    (hΦ : ∀ d, PowerSeries.coeff d Φ.val ∈ invariants k g 3) (i j : Fin (n - 1))
    (hij : i.val + 2 ≤ j.val) :
    Commute (generator R Φ n i) (generator R Φ n j) := by
  have hXX : Commute (seriesPullU k g (cab n i) Φ) (seriesPullU k g (cab n j) Φ) :=
    (commute_seriesPullU_of_fibre k g _ _ 0 (cab_eq_some_zero_of_cab_ne_none n i j hij) Φ hΦ).symm
  have hXr : Commute (seriesPullU k g (cab n i) Φ) (seriesPullU k g (pair n j) R) :=
    commute_seriesPullU_of_disjoint k g _ _ (cab_eq_none_or_pair_eq_none n i j hij) Φ R
  have hrX : Commute (seriesPullU k g (pair n i) R) (seriesPullU k g (cab n j) Φ) :=
    (commute_seriesPullU_of_fibre k g _ _ 0 (cab_eq_some_zero_of_pair_ne_none n i j hij) Φ hR).symm
  have hrr : Commute (seriesPullU k g (pair n i) R) (seriesPullU k g (pair n j) R) :=
    commute_seriesPullU_of_disjoint k g _ _ (pair_eq_none_or_pair_eq_none n i j hij) R R
  have sX := commute_inr_inl (seriesPermAut_seriesPullU k g (adjSwap n j) _ _
    (cab_adjSwap_of_lt n i j hij) Φ)
  have sr := commute_inr_inl (seriesPermAut_seriesPullU k g (adjSwap n j) _ _
    (pair_adjSwap_of_lt n i j hij) R)
  have sX' := commute_inr_inl (seriesPermAut_seriesPullU k g (adjSwap n i) _ _
    (cab_adjSwap_of_gt n i j hij) Φ)
  have sr' := commute_inr_inl (seriesPermAut_seriesPullU k g (adjSwap n i) _ _
    (pair_adjSwap_of_gt n i j hij) R)
  have ss : Commute (inr (adjSwap n i) : (PowerSeries (⨂[k] _ : Fin n,
      UniversalEnvelopingAlgebra k g))ˣ ⋊[seriesPermAut k g (Fin n)] Equiv.Perm (Fin n))
      (inr (adjSwap n j)) := (show Commute _ _ from adjSwap_comm n i j hij).map inr
  have cXY := sX.symm.mul_right (hXr.map inl)
  have cYX := sX'.mul_left (hrX.map inl)
  have cYY := (ss.mul_right sr').mul_left (sr.symm.mul_right (hrr.map inl))
  have h1 := ((hXX.map inl).inv_right.mul_right cXY).mul_right (hXX.map inl)
  have h2 := (cYX.inv_right.mul_right cYY).mul_right cYX
  rw [generator_eq, generator_eq]
  exact (h1.inv_left.mul_left h2).mul_left h1

private theorem inl_mul_inr {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N} {a : G}
    {x y : N} (h : φ a x = y) : (inl y * inr a : N ⋊[φ] G) = inr a * inl x := by
  rw [StrandChord.inr_mul_inl, h]

private theorem hexagon_semidirect {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N} {s t : G}
    {u u' u'' r r' q c : N} (h1 : φ s r' = r) (h2 : φ s u' = u) (h3 : φ (t * s) u'' = u)
    (h : u''⁻¹ * r' * u' * q = c * u) :
    (inl u)⁻¹ * (inr t * inl r) * inl u * (inr s * inl q) =
      (inr (t * s) * inl c * inl u : N ⋊[φ] G) := by
  calc (inl u)⁻¹ * (inr t * inl r) * inl u * (inr s * inl q) =
      (inl u)⁻¹ * inr t * (inl (r * u) * inr s) * inl q := by rw [map_mul inl]; group
    _ = inl u⁻¹ * inr (t * s) * inl (r' * u' * q) := by
      rw [inl_mul_inr (x := r' * u') (by rw [map_mul, h1, h2]), map_inv inl, map_mul inr,
        map_mul inl (r' * u')]
      group
    _ = inr (t * s) * inl (u''⁻¹ * r' * u' * q) := by
      rw [inl_mul_inr (x := u''⁻¹) (by rw [map_inv, h3]), mul_assoc (inr _), ← map_mul inl,
        mul_assoc, mul_assoc, mul_assoc]
    _ = _ := by rw [h, map_mul inl, mul_assoc]

private theorem naturality_semidirect {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    {s t : G} {c r q : N} (h1 : φ t c = c) (h2 : φ (t * s) r = q) (hc : Commute c r)
    (hst : t * s * t = s * t * s) :
    inr (t * s) * inl c * (inr t * inl r) = (inr s * inl q * (inr (t * s) * inl c) : N ⋊[φ] G) := by
  calc inr (t * s) * inl c * (inr t * inl r) = inr (t * s) * (inl c * inr t) * inl r := by group
    _ = inr (t * s * t) * inl (c * r) := by
      rw [← (commute_inr_inl h1).eq]; simp only [map_mul, mul_assoc]
    _ = inr s * (inr (t * s) * inl r) * inl c := by
      rw [hst, hc.eq]; simp only [map_mul, mul_assoc]
    _ = _ := by rw [← inl_mul_inr h2]; group

/-- A permutation of the factors that lies over a permutation of the strands. -/
private theorem permAut_of_comp {l : ℕ} {p : Fin n → Option (Fin l)} {s : Equiv.Perm (Fin n)}
    {τ : Fin l → Fin l} (hs : ∀ c, p (s.symm c) = (p c).map τ) {m : ℕ}
    {f f' : Fin l → Option (Fin m)} (hf : ∀ c, f (τ c) = f' c)
    (z : (PowerSeries (⨂[k] _ : Fin m, UniversalEnvelopingAlgebra k g))ˣ) :
    seriesPermAut k g (Fin n) s (seriesPullU k g p (seriesPullU k g f z)) =
      seriesPullU k g p (seriesPullU k g f' z) := by
  rw [seriesPullU_seriesPullU k g f p (fun _ => rfl), seriesPullU_seriesPullU k g f' p
    (fun _ => rfl)]
  refine seriesPermAut_seriesPullU k g s _ _ (fun a => ?_) z
  rw [hs]
  cases p a with
  | none => rfl
  | some c => exact hf c

/-- The pentagon relation with cabling maps. -/
theorem IsQuasitriangularPair.pentagon_pull (h : IsQuasitriangularPair k g R Φ) :
    seriesPullU k g ![some 0, some 1, some 2, some 2] Φ *
        seriesPullU k g ![some 0, some 0, some 1, some 2] Φ =
      seriesPullU k g ![none, some 0, some 1, some 2] Φ *
        seriesPullU k g ![some 0, some 1, some 1, some 2] Φ *
          seriesPullU k g ![some 0, some 1, some 2, none] Φ := by
  have h1 := h.pentagon
  rw [legs_succEmb_three, comulAt_one_three, legs_castSuccEmb_three, comulAt_two_three,
    comulAt_zero_three] at h1
  exact Units.ext h1.symm

/-- The hexagon relation for `(id ⊗ Δ)(R)` with cabling maps. -/
theorem IsQuasitriangularPair.hexagon_pull (h : IsQuasitriangularPair k g R Φ) :
    (seriesPullU k g ![some 2, some 0, some 1] Φ)⁻¹ * seriesPullU k g ![some 0, none, some 1] R *
        seriesPullU k g ![some 1, some 0, some 2] Φ * seriesPullU k g ![some 0, some 1, none] R =
      seriesPullU k g ![some 0, some 1, some 1] R * Φ := by
  have h1 := h.hexagon_right
  rw [legs_eq_pull k g (finRotate 3).toEmbedding ![some 2, some 0, some 1] (by decide),
    legs_eq_pull k g (Equiv.swap (0 : Fin 3) 1).toEmbedding ![some 1, some 0, some 2] (by decide),
    legs_succAboveEmb_one_two, legs_castSuccEmb_two, comulAt_one_two] at h1
  have h2 : seriesPullU k g ![some 0, some 1, some 1] R =
      (seriesPullU k g ![some 2, some 0, some 1] Φ)⁻¹ * seriesPullU k g ![some 0, none, some 1] R *
        seriesPullU k g ![some 1, some 0, some 2] Φ * seriesPullU k g ![some 0, some 1, none] R *
          Φ⁻¹ := by
    rw [← map_inv]
    exact Units.ext h1
  rw [h2, inv_mul_cancel_right]

/-- The braid relation on four factors that lie below the factors of a tensor power. -/
theorem IsQuasitriangularPair.braid_of_place (h : IsQuasitriangularPair k g R Φ)
    {p : Fin n → Option (Fin 4)} {s t : Equiv.Perm (Fin n)}
    (hs : ∀ c, p (s.symm c) = (p c).map (Equiv.swap 1 2))
    (ht : ∀ c, p (t.symm c) = (p c).map (Equiv.swap 2 3)) (hst : t * s * t = s * t * s)
    {a b x y : (PowerSeries (⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k g))ˣ
      ⋊[seriesPermAut k g (Fin n)] Equiv.Perm (Fin n)}
    (ha : a = inl (seriesPullU k g p (seriesPullU k g ![some 0, some 1, some 2, none] Φ)))
    (hb : b = inl (seriesPullU k g p (seriesPullU k g ![some 0, some 0, some 1, some 2] Φ)))
    (hx : x = inr s * inl (seriesPullU k g p (seriesPullU k g ![none, some 0, some 1, none] R)))
    (hy : y = inr t * inl (seriesPullU k g p (seriesPullU k g ![none, none, some 0, some 1] R))) :
    (a⁻¹ * x * a) * (b⁻¹ * y * b) * (a⁻¹ * x * a) =
      (b⁻¹ * y * b) * (a⁻¹ * x * a) * (b⁻¹ * y * b) := by
  have cs : ∀ {m : ℕ} {f f' : Fin 4 → Option (Fin m)} (_ : ∀ c, f (Equiv.swap 1 2 c) = f' c)
      (z : (PowerSeries (⨂[k] _ : Fin m, UniversalEnvelopingAlgebra k g))ˣ),
      seriesPermAut k g (Fin n) s (seriesPullU k g p (seriesPullU k g f z)) =
        seriesPullU k g p (seriesPullU k g f' z) := permAut_of_comp hs
  have ct : ∀ {m : ℕ} {f f' : Fin 4 → Option (Fin m)} (_ : ∀ c, f (Equiv.swap 2 3 c) = f' c)
      (z : (PowerSeries (⨂[k] _ : Fin m, UniversalEnvelopingAlgebra k g))ˣ),
      seriesPermAut k g (Fin n) t (seriesPullU k g p (seriesPullU k g f z)) =
        seriesPullU k g p (seriesPullU k g f' z) := permAut_of_comp ht
  have cc : ∀ {m : ℕ} {f : Fin 4 → Option (Fin m)} {e : Fin 4 → Option (Fin 2)} (j : Fin m)
      (_ : ∀ a, e a ≠ none → f a = some j)
      (z : (PowerSeries (⨂[k] _ : Fin m, UniversalEnvelopingAlgebra k g))ˣ),
      Commute (seriesPullU k g p (seriesPullU k g f z)) (seriesPullU k g p (seriesPullU k g e R)) :=
    fun j hf z => (commute_seriesPullU_of_fibre k g _ _ j hf z h.invariant_rMatrix).map _
  refine StrandChord.braid_of_pentagon_hexagon
    (w₁ := inl (seriesPullU k g p (seriesPullU k g ![some 0, some 1, some 1, some 2] Φ)))
    (w₂ := inl (seriesPullU k g p (seriesPullU k g ![some 0, some 1, some 2, some 2] Φ)))
    (u := inl (seriesPullU k g p (seriesPullU k g ![none, some 0, some 1, some 2] Φ)))
    (c := inr (t * s) * inl (seriesPullU k g p
      (seriesPullU k g ![none, some 0, some 1, some 1] R))) ?_ ?_ ?_ ?_ ?_
  · rw [ha, hb]
    simp only [← map_mul]
    rw [h.pentagon_pull]
  · rw [hx]
    exact (commute_inr_inl (cs (by decide) Φ)).symm.mul_right ((cc 1 (by decide) Φ).map inl)
  · rw [hy]
    exact (commute_inr_inl (ct (by decide) Φ)).symm.mul_right ((cc 2 (by decide) Φ).map inl)
  · rw [hx, hy]
    refine hexagon_semidirect
      (r' := seriesPullU k g p (seriesPullU k g ![none, some 0, none, some 1] R))
      (u' := seriesPullU k g p (seriesPullU k g ![none, some 1, some 0, some 2] Φ))
      (u'' := seriesPullU k g p (seriesPullU k g ![none, some 2, some 0, some 1] Φ))
      (cs (by decide) R) (cs (by decide) Φ) ?_ ?_
    · rw [map_mul, MulAut.mul_apply, cs (f' := ![none, some 0, some 2, some 1]) (by decide)]
      exact ct (by decide) Φ
    · have key := congrArg (seriesPullU k g ![none, some 0, some 1, some 2]) h.hexagon_pull
      simp only [map_mul, map_inv] at key
      rw [seriesPullU_seriesPullU k g _ _ (c := ![none, some 2, some 0, some 1]) (by decide),
        seriesPullU_seriesPullU k g _ _ (c := ![none, some 0, none, some 1]) (by decide),
        seriesPullU_seriesPullU k g _ _ (c := ![none, some 1, some 0, some 2]) (by decide),
        seriesPullU_seriesPullU k g _ _ (c := ![none, some 0, some 1, none]) (by decide),
        seriesPullU_seriesPullU k g _ _ (c := ![none, some 0, some 1, some 1]) (by decide)] at key
      simpa only [map_mul, map_inv] using congrArg (seriesPullU k g p) key
  · rw [hx, hy]
    refine naturality_semidirect (ct (by decide) R) ?_ (cc 1 (by decide) R) hst
    rw [map_mul, MulAut.mul_apply, cs (f' := ![none, some 0, none, some 1]) (by decide)]
    exact ct (by decide) R

/-- The generators of neighbouring pairs of factors satisfy the braid relation. -/
theorem IsQuasitriangularPair.generator_braid (h : IsQuasitriangularPair k g R Φ)
    (i j : Fin (n - 1)) (hij : i.val + 1 = j.val) :
    generator R Φ n i * generator R Φ n j * generator R Φ n i =
      generator R Φ n j * generator R Φ n i * generator R Φ n j := by
  rw [generator_eq, generator_eq]
  refine h.braid_of_place (p := place n i.val) (s := adjSwap n i) (t := adjSwap n j)
    (place_adjSwap n i) (place_adjSwap_succ n i j hij) (adjSwap_braid n i j hij).symm ?_ ?_ ?_ ?_
  · rw [seriesPullU_seriesPullU k g _ _ (place_bind_cab n i.val)]
  · rw [seriesPullU_seriesPullU k g _ _ (place_bind_cab_succ n i.val), hij]
  · rw [seriesPullU_seriesPullU k g _ _ (place_bind_pair n i.val)]
  · rw [seriesPullU_seriesPullU k g _ _ (place_bind_pair_succ n i.val), hij]

end Relations

/-- **A twist turns the generators into R-matrices.** If the twist by `F` carries `Φ` to `1`, the
series of `F` for the word with all brackets on the left conjugates the generator `σ_i` of `E` and
`Φ` to the R-matrix `F₂₁ E F⁻¹` on the factors `i` and `i + 1`, followed by their exchange. -/
theorem conj_wordTwist_generator {m : ℕ}
    {E : (PowerSeries (⨂[k] _ : Fin 2, UniversalEnvelopingAlgebra k g))ˣ}
    (hF : seriesPullU k g (![some 1] : Fin 1 → Option (Fin 2)) F = 1)
    (hJ : twistedAssociator k g F⁻¹ Φ.val = 1)
    (hΦ : ∀ d, PowerSeries.coeff d Φ.val ∈ invariants k g 3)
    (hE : ∀ d, PowerSeries.coeff d E.val ∈ invariants k g 2)
    (hEsymm : seriesPullU k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) E = E)
    (i : Fin (m + 1 - 1)) :
    inl (wordTwist F (m + 1) 0 (leftWord m)) * generator E Φ (m + 1) i *
        (inl (wordTwist F (m + 1) 0 (leftWord m)))⁻¹ =
      inr (adjSwap (m + 1) i) * inl (seriesPullU k g (pair (m + 1) i)
        (seriesPullU k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) F * E * F⁻¹)) := by
  have h1 : seriesPullU k g (nest (m + 1) 0) F = 1 := by
    rw [← seriesPullU_seriesPullU k g ![some 1]
      (fun a : Fin (m + 1) => if a.val = 0 then some (0 : Fin 1) else none) (fun a => by
        unfold nest; split_ifs <;> first | omega | rfl) F, hF, map_one]
  have h2 : wordTwist F (m + 1) 0 (leftWord m) = twistPower k g F (m + 1) (m + 1) := by
    rw [twistPower_succ_eq, h1, one_mul]
  have h3 : seriesPermAut k g (Fin (m + 1)) (adjSwap (m + 1) i)
      (seriesPullU k g (pair (m + 1) i) E) = seriesPullU k g (pair (m + 1) i) E := by
    conv_rhs => rw [← hEsymm]
    rw [seriesPermAut_seriesPullU k g _ _ _ (pair_adjSwap (m + 1) i) E,
      seriesPullU_seriesPullU k g _ _ (fun a => rfl)]
  rw [generator_eq, StrandChord.inr_mul_inl, h3, h2]
  exact conj_twistPower_gen hJ hΦ hE hEsymm i (by omega)

end Published2.EnvelopingAssociator
