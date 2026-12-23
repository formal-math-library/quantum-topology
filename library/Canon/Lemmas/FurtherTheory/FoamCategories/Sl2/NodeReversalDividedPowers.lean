/-
Divided powers with the nodes of sl_m counted from the other end.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.NodeReversalWords

/-!
# Divided powers under the symmetry of `U̇_Q(sl_m)`

The idempotent of a divided power has as many dots as crossings, so the symmetry that counts the
nodes from the other end keeps it.

* `FurtherTheory.NodeReversal.uReverse_seqIdem`: the idempotents of divided powers.
-/

open CategoryTheory Bicategory PresentedBicategory FoamCat FoamCat.Sl2 KacMoody

noncomputable section

namespace FurtherTheory.NodeReversal

variable {m : ℕ} (lam : Fin (m - 1) → ℤ) (u v : List (Letter (Fin (m - 1)))) (i : Fin (m - 1))

/-- A generator beside words. -/
theorem uReverse_gen' (g : (Fin (m - 1) → ℤ) → SlGen m) (g' : (Fin (m - 1) → ℤ) → SlGen m) (s : ℤˣ)
    (h : ∀ mu, uReverseGen (g mu) = g' (mu ∘ Fin.rev) ∧ uSign (g mu) = s) :
    uReverse (gen ℤ (slRoot m) lam u g v) =
      (s : ℤ) • gen ℤ (slRoot m) (lam ∘ Fin.rev) (u.map letter) g' (v.map letter) := by
  rw [gen, gen, uReverse_ι, wordAct_letter, (h _).1, (h _).2]

/-- A dot on a strand of either direction changes its sign. -/
theorem uReverse_strandDot (ε : ℤˣ) : uReverse (strandDot ℤ (slRoot m) lam ε i u v) =
    -strandDot ℤ (slRoot m) (lam ∘ Fin.rev) ε i.rev (u.map letter) (v.map letter) := by
  have hd := fun u v => uReverse_gen' lam u v (Gen.dot i) (Gen.dot i.rev) (-1) fun _ => ⟨rfl, rfl⟩
  have hu := fun u v => uReverse_gen' lam u v (Gen.unit i) (Gen.unit i.rev) 1 fun _ => ⟨rfl, rfl⟩
  have hc := fun u v =>
    uReverse_gen' lam u v (Gen.counit i) (Gen.counit i.rev) 1 fun _ => ⟨rfl, rfl⟩
  unfold strandDot
  split_ifs with h
  · rw [hd]
    exact neg_one_smul ..
  · rw [map_mul, map_mul, hu, hd, hc]
    simp [letter]

/-- A crossing of two strands of one colour and direction changes its sign. -/
theorem uReverse_strandCross (ε : ℤˣ) : uReverse (strandCross ℤ (slRoot m) lam ε i u v) =
    -strandCross ℤ (slRoot m) (lam ∘ Fin.rev) ε i.rev (u.map letter) (v.map letter) := by
  have hd := fun u v =>
    uReverse_gen' lam u v (Gen.cross i i) (Gen.cross i.rev i.rev) (-1) fun _ => ⟨rfl, if_pos rfl⟩
  have hu := fun u v => uReverse_gen' lam u v (Gen.unit i) (Gen.unit i.rev) 1 fun _ => ⟨rfl, rfl⟩
  have hc := fun u v =>
    uReverse_gen' lam u v (Gen.counit i) (Gen.counit i.rev) 1 fun _ => ⟨rfl, rfl⟩
  unfold strandCross
  split_ifs with h
  · rw [hd]
    exact neg_one_smul ..
  · simp only [map_mul, hu, hd, hc]
    simp [letter]

/-- A product of elements with signs. -/
theorem map_prod_eq_smul {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) {ι : Type*} (l : List ι)
    (f : ι → A) (g : ι → B) (s : ι → ℤ) (h : ∀ j ∈ l, φ (f j) = s j • g j) :
    φ (l.map f).prod = (l.map s).prod • (l.map g).prod := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, h j List.mem_cons_self,
      ih fun j' hj' => h j' (List.mem_cons_of_mem _ hj'), smul_mul_smul_comm, List.map_cons,
      List.prod_cons, List.map_cons, List.prod_cons]

/-- The staircase of dots gets a sign for every dot. -/
theorem uReverse_stairDots (ε : ℤˣ) (r : ℕ) : uReverse (stairDots ℤ (slRoot m) lam ε i r u v) =
    ((List.range r).map fun j => (-1 : ℤ) ^ (r - 1 - j)).prod •
      stairDots ℤ (slRoot m) (lam ∘ Fin.rev) ε i.rev r (u.map letter) (v.map letter) := by
  refine map_prod_eq_smul (uReverse (m := m)).toRingHom _ _ _ _ fun j _ => ?_
  change uReverse (_ ^ _) = _
  rw [map_pow, uReverse_strandDot, List.map_append, List.map_append, List.map_replicate,
    List.map_replicate, ← neg_one_zsmul, smul_pow]
  rfl

/-- The crossing of all strands gets a sign for every crossing. -/
theorem uReverse_longCross (ε : ℤˣ) (r : ℕ) : uReverse (longCross ℤ (slRoot m) lam ε i r u v) =
    ((List.range r).reverse.map fun j => (-1 : ℤ) ^ j).prod •
      longCross ℤ (slRoot m) (lam ∘ Fin.rev) ε i.rev r (u.map letter) (v.map letter) := by
  refine map_prod_eq_smul (uReverse (m := m)).toRingHom _ _ _ _ fun j _ => ?_
  have h := map_prod_eq_smul (uReverse (m := m)).toRingHom (List.range j)
    (fun p => strandCross ℤ (slRoot m) lam ε i (u ++ List.replicate p (ε, i))
      (List.replicate (r - 2 - p) (ε, i) ++ v))
    (fun p => strandCross ℤ (slRoot m) (lam ∘ Fin.rev) ε i.rev
      (u.map letter ++ List.replicate p (ε, i.rev))
      (List.replicate (r - 2 - p) (ε, i.rev) ++ v.map letter)) (fun _ => -1) fun p _ => by
    change uReverse _ = _
    rw [uReverse_strandCross, List.map_append, List.map_append, List.map_replicate,
      List.map_replicate, neg_one_zsmul]
    rfl
  refine h.trans (congrArg (· • _) ?_)
  simp

/-- The signs of the dots and of the crossings cancel. -/
theorem prod_sign_mul_prod_sign (r : ℕ) :
    ((List.range r).reverse.map fun j => (-1 : ℤ) ^ j).prod *
      ((List.range r).map fun j => (-1 : ℤ) ^ (r - 1 - j)).prod = 1 := by
  have h : ∀ f : ℕ → ℤ, ((List.range r).map f).prod = ∏ j ∈ Finset.range r, f j := fun f => rfl
  rw [List.map_reverse, List.prod_reverse, h, h, Finset.prod_range_reflect (fun j => (-1 : ℤ) ^ j),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => by rw [← mul_pow]; simp

/-- The idempotent of a divided power. -/
theorem uReverse_blockIdem (ε : ℤˣ) (r : ℕ) : uReverse (blockIdem ℤ (slRoot m) lam ε i r u v) =
    blockIdem ℤ (slRoot m) (lam ∘ Fin.rev) ε i.rev r (u.map letter) (v.map letter) := by
  rw [blockIdem, map_smul, map_mul, uReverse_longCross, uReverse_stairDots, smul_mul_smul_comm,
    prod_sign_mul_prod_sign, one_smul, blockIdem]
  rfl

/-- The idempotent of a divided power from the other end. -/
theorem uReverse_seqIdem (ε : ℤˣ) (r : ℕ) : uReverse (seqIdem ℤ (slRoot m) lam [(ε, i, r)] []) =
    seqIdem ℤ (slRoot m) (lam ∘ Fin.rev) [(ε, i.rev, r)] [] := by
  rw [seqIdem, map_mul, uReverse_blockIdem, seqIdem, map_one]
  rfl

end FurtherTheory.NodeReversal
