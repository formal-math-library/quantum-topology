import Canon.Lemmas.LieSuper.StateSum
import Canon.Lemmas.LieSuper.SuperMatrix
import Canon.Lemmas.Jacobi.SO3Weight
import Canon.Lemmas.Jacobi.Product
import Canon.Jacobi.TangleLift
import Mathlib.Data.List.NodupEquivFin

/-!
# The state sum of a Jacobi diagram with its legs in a row

The signed state sum of a Jacobi diagram whose legs are listed in a row, with a factor that
depends on the labels of the legs in the order of the row, does not depend on the numbering of
the trivalent vertices, changes sign under AS, satisfies IHX, and turns the exchange of two
neighbouring legs that are joined by a trivalent vertex into the contraction of the factor with
the constants of the vertex (STU). For a closed diagram the row is the list of the legs on the
Wilson loop from the base point.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {R : Type*} [CommRing R] {ι : Type*} {H : Type*} [Fintype H]

/-- An element of `Fin 2` is `0` or `1`. -/
theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  revert i
  decide

omit [Fintype H] in
/-- The order edge by edge of matched points lies below twice a bound of the row. -/
theorem edgeRank_lt {r : H → ℕ} {N : ℕ} (hN : ∀ x, r x < N) (π : H → H) (x : H) :
    edgeRank r π x < 2 * N := by
  unfold edgeRank
  have h1 := hN x
  have h2 := hN (π x)
  split_ifs <;> omega

/-- The weight of a labelling of matched points to which one more edge is added at the end of the
row: the weight of the labelling of the old points times the coefficient of the new edge. -/
theorem edgeWeight_sum_fin_two (p : ι → ZMod 2) (Ω : ι → ι → R) {r : H → ℕ} {N : ℕ}
    (hN : ∀ x, r x < N) (π : Equiv.Perm H) (l : H → ι) (t : Fin 2 → ι) :
    edgeWeight p Ω (Sum.elim r fun i : Fin 2 => N + (i : ℕ)) (Equiv.sumCongr π (Equiv.swap 0 1))
      (Sum.elim l t) = edgeWeight p Ω r π l * Ω (t 0) (t 1) := by
  have he : ∀ u : H, edgeRank (Sum.elim r fun i : Fin 2 => N + (i : ℕ))
      (Equiv.sumCongr π (Equiv.swap 0 1)) (Sum.inl u) = edgeRank r π u := by
    intro u
    simp [edgeRank]
  have he0 : edgeRank (Sum.elim r fun i : Fin 2 => N + (i : ℕ))
      (Equiv.sumCongr π (Equiv.swap (0 : Fin 2) 1)) (Sum.inr 0) = 2 * N := by
    simp [edgeRank]
  have he1 : edgeRank (Sum.elim r fun i : Fin 2 => N + (i : ℕ))
      (Equiv.sumCongr π (Equiv.swap (0 : Fin 2) 1)) (Sum.inr 1) = 2 * N + 1 := by
    simp [edgeRank]
  have hk : koszul R (edgeRank (Sum.elim r fun i : Fin 2 => N + (i : ℕ))
      (Equiv.sumCongr π (Equiv.swap 0 1))) (Sum.elim r fun i : Fin 2 => N + (i : ℕ))
      (fun x => p (Sum.elim l t x)) = koszul R (edgeRank r π) r (fun x => p (l x)) := by
    unfold koszul
    rw [Fintype.prod_sum_type]
    have h2 : (∏ i : Fin 2, ∏ v : H ⊕ Fin 2,
        if edgeRank (Sum.elim r fun i : Fin 2 => N + (i : ℕ))
            (Equiv.sumCongr π (Equiv.swap 0 1)) (Sum.inr i) <
            edgeRank (Sum.elim r fun i : Fin 2 => N + (i : ℕ))
              (Equiv.sumCongr π (Equiv.swap 0 1)) v ∧
          Sum.elim r (fun i : Fin 2 => N + (i : ℕ)) v <
            Sum.elim r (fun i : Fin 2 => N + (i : ℕ)) (Sum.inr i) ∧
          p (Sum.elim l t (Sum.inr i)) = 1 ∧ p (Sum.elim l t v) = 1 then (-1 : R) else 1) = 1 := by
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun v _ => if_neg ?_
      rintro ⟨h1, h2, -⟩
      rcases v with v | j
      · rw [he] at h1
        have h3 := edgeRank_lt hN π v
        rcases fin_two_cases i with rfl | rfl
        · rw [he0] at h1; omega
        · rw [he1] at h1; omega
      · rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
        · simp at h2
        · simp at h2
        · rw [he1, he0] at h1; omega
        · simp at h2
    rw [h2, mul_one]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [Fintype.prod_sum_type]
    have h3 : (∏ j : Fin 2,
        if edgeRank (Sum.elim r fun i : Fin 2 => N + (i : ℕ))
            (Equiv.sumCongr π (Equiv.swap 0 1)) (Sum.inl u) <
            edgeRank (Sum.elim r fun i : Fin 2 => N + (i : ℕ))
              (Equiv.sumCongr π (Equiv.swap 0 1)) (Sum.inr j) ∧
          Sum.elim r (fun i : Fin 2 => N + (i : ℕ)) (Sum.inr j) <
            Sum.elim r (fun i : Fin 2 => N + (i : ℕ)) (Sum.inl u) ∧
          p (Sum.elim l t (Sum.inl u)) = 1 ∧ p (Sum.elim l t (Sum.inr j)) = 1
        then (-1 : R) else 1) = 1 := by
      refine Finset.prod_eq_one fun j _ => if_neg ?_
      rintro ⟨-, h2, -⟩
      have h4 := hN u
      simp only [Sum.elim_inr, Sum.elim_inl] at h2
      omega
    rw [h3, mul_one]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [he, he]
    rfl
  unfold edgeWeight
  rw [hk, Fintype.prod_sum_type, Fin.prod_univ_two, mul_assoc]
  simp

/-- The Koszul sign between two rows of matched points with one more edge: in the first row the
new edge comes at the end; in the second row two neighbouring old points `xp`, `xq` are exchanged,
the first end of the new edge comes just before them and its second end just after them. The
two ends of the new edge have the same degree. -/
theorem koszul_fuse_row [DecidableEq H] {r : H → ℕ} (hr : Function.Injective r) {N N₀ : ℕ}
    (hN : ∀ x, r x < N) {xp xq : H} (hp : r xp = N₀) (hq : r xq = N₀ + 1) {r' : H ⊕ Fin 2 → ℕ}
    (hl : ∀ x, r' (Sum.inl x) = if r x < N₀ then r x else if r x = N₀ then N₀ + 2
      else if r x = N₀ + 1 then N₀ + 1 else r x + 2)
    (h0 : r' (Sum.inr 0) = N₀) (h1 : r' (Sum.inr 1) = N₀ + 3) (Q : H ⊕ Fin 2 → ZMod 2)
    (hQ : Q (Sum.inr 1) = Q (Sum.inr 0)) :
    koszul R (Sum.elim r fun i : Fin 2 => N + (i : ℕ)) r' Q =
      ksgn R (Q (Sum.inl xp)) (Q (Sum.inl xq)) * (ksgn R (Q (Sum.inr 0)) (Q (Sum.inl xp)) *
        ksgn R (Q (Sum.inr 0)) (Q (Sum.inl xq))) := by
  have hpq : xp ≠ xq := fun e => by rw [e] at hp; omega
  unfold koszul
  rw [Fintype.prod_sum_type]
  have hB : (∏ i : Fin 2, ∏ v : H ⊕ Fin 2,
      if Sum.elim r (fun i : Fin 2 => N + (i : ℕ)) (Sum.inr i) <
          Sum.elim r (fun i : Fin 2 => N + (i : ℕ)) v ∧ r' v < r' (Sum.inr i) ∧
          Q (Sum.inr i) = 1 ∧ Q v = 1 then (-1 : R) else 1) = 1 := by
    refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun v _ => if_neg ?_
    rintro ⟨h2, h3, -⟩
    rcases v with v | j
    · have h4 := hN v
      simp only [Sum.elim_inr, Sum.elim_inl] at h2
      omega
    · rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
      · simp at h2
      · rw [h0, h1] at h3; omega
      · simp at h2
      · simp at h2
  rw [hB, mul_one]
  simp only [Fintype.prod_sum_type, Fin.prod_univ_two]
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_eq_single xp, Finset.prod_eq_single xq]
    · have e1 : Sum.elim r (fun i : Fin 2 => N + (i : ℕ)) (Sum.inl xp) <
          Sum.elim r (fun i : Fin 2 => N + (i : ℕ)) (Sum.inl xq) := by
        simp only [Sum.elim_inl]; omega
      have e2 : r' (Sum.inl xq) < r' (Sum.inl xp) := by
        rw [hl xq, hl xp, hp, hq]
        simp
      unfold ksgn
      simp only [e1, e2, true_and]
    · intro v _ hv
      refine if_neg ?_
      rintro ⟨h2, h3, -⟩
      have hv' : r v ≠ N₀ + 1 := fun e => hv (hr (e.trans hq.symm))
      simp only [Sum.elim_inl] at h2
      rw [hl v, hl xp, hp] at h3
      split_ifs at h3 <;> omega
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu
      refine Finset.prod_eq_one fun v _ => if_neg ?_
      rintro ⟨h2, h3, -⟩
      have hu' : r u ≠ N₀ := fun e => hu (hr (e.trans hp.symm))
      simp only [Sum.elim_inl] at h2
      rw [hl v, hl u] at h3
      split_ifs at h3 <;> omega
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.prod_eq_mul xp xq hpq]
    · have e1 : Sum.elim r (fun i : Fin 2 => N + (i : ℕ)) (Sum.inl xp) <
          Sum.elim r (fun i : Fin 2 => N + (i : ℕ)) (Sum.inr 0) := by
        have := hN xp
        simp only [Sum.elim_inl, Sum.elim_inr]; omega
      have e2 : Sum.elim r (fun i : Fin 2 => N + (i : ℕ)) (Sum.inl xq) <
          Sum.elim r (fun i : Fin 2 => N + (i : ℕ)) (Sum.inr 0) := by
        have := hN xq
        simp only [Sum.elim_inl, Sum.elim_inr]; omega
      have e3 : r' (Sum.inr 0) < r' (Sum.inl xp) := by
        rw [h0, hl xp, hp]; simp
      have e4 : r' (Sum.inr 0) < r' (Sum.inl xq) := by
        rw [h0, hl xq, hq]; simp
      have e5 : ¬ r' (Sum.inr 1) < r' (Sum.inl xp) := by
        rw [h1, hl xp, hp]; simp
      have e6 : ¬ r' (Sum.inr 1) < r' (Sum.inl xq) := by
        rw [h1, hl xq, hq]; simp
      unfold ksgn
      simp only [e1, e2, e3, e4, e5, e6, true_and, false_and, if_false, mul_one, and_comm]
    · intro u _ hu
      have hu1 : r u ≠ N₀ := fun e => hu.1 (hr (e.trans hp.symm))
      have hu2 : r u ≠ N₀ + 1 := fun e => hu.2 (hr (e.trans hq.symm))
      have hNu := hN u
      by_cases hlt : r u < N₀
      · rw [if_neg, if_neg, mul_one]
        · rintro ⟨-, h3, -⟩
          rw [h1, hl u, if_pos hlt] at h3; omega
        · rintro ⟨-, h3, -⟩
          rw [h0, hl u, if_pos hlt] at h3; omega
      · have e1 : Sum.elim r (fun i : Fin 2 => N + (i : ℕ)) (Sum.inl u) <
            Sum.elim r (fun i : Fin 2 => N + (i : ℕ)) (Sum.inr 0) := by
          simp only [Sum.elim_inl, Sum.elim_inr]; omega
        have e2 : Sum.elim r (fun i : Fin 2 => N + (i : ℕ)) (Sum.inl u) <
            Sum.elim r (fun i : Fin 2 => N + (i : ℕ)) (Sum.inr 1) := by
          simp only [Sum.elim_inl, Sum.elim_inr]; omega
        have e3 : r' (Sum.inr 0) < r' (Sum.inl u) := by
          rw [h0, hl u, if_neg hlt, if_neg hu1, if_neg hu2]; omega
        have e4 : r' (Sum.inr 1) < r' (Sum.inl u) := by
          rw [h1, hl u, if_neg hlt, if_neg hu1, if_neg hu2]; omega
        simp only [e1, e2, e3, e4, true_and, hQ]
        exact ite_neg_one_mul_self _
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h

end Diagram

/-- The place of the image of an element in the image of a list under an injective map. -/
theorem idxOf_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β] {g : α → β}
    (hg : Function.Injective g) (l : α) (ls : List α) : (ls.map g).idxOf (g l) = ls.idxOf l := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    by_cases h : a = l
    · subst h; simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (fun e => h (hg e)), List.idxOf_cons_ne _ h, ih]

namespace Diagram

section Loop

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {V L : Type*} [DecidableEq L] {n : ℕ}

/-- The place of a half-edge in the row of a diagram whose trivalent vertices are numbered by `e`
and whose legs are taken in the order of the list `ls`: first the half-edges of the vertices,
vertex by vertex, then the legs. -/
def listRank (e : V ≃ Fin n) (ls : List L) : HalfEdge V L → ℕ
  | Sum.inl (v, i) => 3 * (e v : ℕ) + (i : ℕ)
  | Sum.inr l => 3 * n + ls.idxOf l

/-- The places in the row are distinct when the list contains all legs. -/
theorem listRank_injective (e : V ≃ Fin n) {ls : List L} (hc : ∀ l, l ∈ ls) :
    Function.Injective (listRank e ls) := by
  rintro (⟨v, i⟩ | l) (⟨w, j⟩ | k) h <;> simp only [listRank] at h
  · have hv : e v = e w := Fin.ext (by omega)
    have hi : i = j := Fin.ext (by omega)
    rw [e.injective hv, hi]
  · have := (e v).isLt
    omega
  · have := (e w).isLt
    omega
  · have h' : ls.idxOf l = ls.idxOf k := by omega
    rw [(List.idxOf_inj (hc l)).mp h']

/-- The places in the row are bounded. -/
theorem listRank_lt (e : V ≃ Fin n) {ls : List L} (hc : ∀ l, l ∈ ls) (x : HalfEdge V L) :
    listRank e ls x < 3 * n + ls.length := by
  rcases x with ⟨v, i⟩ | l <;> simp only [listRank]
  · have := (e v).isLt
    omega
  · have := List.idxOf_lt_length_of_mem (hc l)
    omega

/-- The row of a diagram whose vertices and legs are renamed. -/
theorem listRank_map {V' L' : Type*} [DecidableEq L'] (f : V ≃ V') (g : L ≃ L') (e' : V' ≃ Fin n)
    (ls : List L) :
    listRank e' (ls.map g) ∘ Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g =
      listRank (f.trans e') ls := by
  funext x
  rcases x with ⟨v, i⟩ | l
  · rfl
  · simp only [Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inr, listRank]
    rw [idxOf_map_of_injective g.injective]

/-- On numbered vertices and legs the row is the standard one. -/
theorem listRank_refl_finRange (n m : ℕ) :
    listRank (Equiv.refl (Fin n)) (List.finRange m) = rank := by
  funext x
  rcases x with ⟨v, i⟩ | l
  · rfl
  · simp [listRank, rank]

variable [Fintype V] [Fintype L] [DecidableEq V]

/-- The state sum of a diagram whose legs lie on a loop in the order of the list `ls`: the sum,
over the labellings of all half-edges, of the weight of the labelling of the edges, the constants
`F` at the trivalent vertices and the factor `w` of the list of the labels of the legs along the
loop. -/
def loopSum (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R) (w : List ι → R)
    (G : Diagram V L) (e : V ≃ Fin n) (ls : List L) : R :=
  ∑ l : HalfEdge V L → ι, edgeWeight p Ω (listRank e ls) G.pair l *
    (∏ v : V, F (l (Sum.inl (v, 0))) (l (Sum.inl (v, 1))) (l (Sum.inl (v, 2)))) *
      w (ls.map fun x => l (Sum.inr x))

/-- The state sum on a loop of a diagram whose vertices and legs are renamed. -/
theorem loopSum_map {V' L' : Type*} [DecidableEq L'] [DecidableEq V'] [Fintype V'] [Fintype L']
    (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R) (w : List ι → R) (G : Diagram V L)
    (f : V ≃ V') (g : L ≃ L') (e' : V' ≃ Fin n) (ls : List L) :
    loopSum p Ω F w (G.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)) e'
      (ls.map g) = loopSum p Ω F w G (f.trans e') ls := by
  unfold loopSum
  rw [← Equiv.sum_comp
    ((Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g).arrowCongr (Equiv.refl ι))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [edgeWeight_map, listRank_map]
  have h1 : ((Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g).arrowCongr
      (Equiv.refl ι) l) ∘ (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g) = l := by
    funext x
    rcases x with ⟨v, i⟩ | x <;> simp [Equiv.arrowCongr]
  rw [h1, ← Equiv.prod_comp f]
  have h2 : ∀ (v : V) (i : Fin 3),
      (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g).arrowCongr (Equiv.refl ι) l
        (Sum.inl (f v, i)) = l (Sum.inl (v, i)) := by
    intro v i
    simp [Equiv.arrowCongr]
  have h3 : (ls.map g).map (fun x =>
      (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g).arrowCongr (Equiv.refl ι) l
        (Sum.inr x)) = ls.map fun x => l (Sum.inr x) := by
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp [Equiv.arrowCongr]
  simp only [h2, h3]

/-- The sum over the labellings of the legs of the state sums of a diagram on numbered vertices
and legs, with the factor of the list of the labels, is the state sum on a loop. -/
theorem sum_superStateSum_mul (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R)
    (w : List ι → R) {m : ℕ} (D : Diagram (Fin n) (Fin m)) :
    ∑ a : Fin m → ι, superStateSum p Ω F D a * w (List.ofFn a) =
      loopSum p Ω F w D (Equiv.refl (Fin n)) (List.finRange m) := by
  unfold loopSum superStateSum
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin n × Fin 3) (Fin m) ι).symm,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [listRank_refl_finRange, List.ofFn_eq_map]
  rfl

omit [DecidableEq V] in
/-- The Koszul sign of moving the first leg of the loop to the end: a factor for every other leg,
when both have odd degree. -/
theorem koszul_listRank_rotate (e : V ≃ Fin n) {x : L} {ls : List L} (hnd : (x :: ls).Nodup)
    (hc : ∀ l, l ∈ x :: ls) (Q : HalfEdge V L → ZMod 2) :
    koszul R (listRank e (x :: ls)) (listRank e (ls ++ [x])) Q =
      (ls.map fun y => ksgn R (Q (Sum.inr x)) (Q (Sum.inr y))).prod := by
  have hx : x ∉ ls := (List.nodup_cons.mp hnd).1
  have hmem : ∀ z : L, z ≠ x → z ∈ ls := fun z hz => by
    rcases List.mem_cons.mp (hc z) with h | h
    · exact absurd h hz
    · exact h
  have i1 : ∀ z : L, z ≠ x → (x :: ls).idxOf z = ls.idxOf z + 1 := fun z hz =>
    List.idxOf_cons_ne _ (Ne.symm hz)
  have i2 : ∀ z : L, z ≠ x → (ls ++ [x]).idxOf z = ls.idxOf z := fun z hz =>
    List.idxOf_append_of_mem (hmem z hz)
  have i3 : (ls ++ [x]).idxOf x = ls.length := by
    rw [List.idxOf_append_of_notMem hx]
    simp
  have i4 : ∀ z : L, z ≠ x → ls.idxOf z < ls.length := fun z hz =>
    List.idxOf_lt_length_of_mem (hmem z hz)
  unfold koszul
  rw [Fintype.prod_sum_type]
  have hA : (∏ u : V × Fin 3, ∏ v : HalfEdge V L,
      if listRank e (x :: ls) (Sum.inl u) < listRank e (x :: ls) v ∧
          listRank e (ls ++ [x]) v < listRank e (ls ++ [x]) (Sum.inl u) ∧
          Q (Sum.inl u) = 1 ∧ Q v = 1 then (-1 : R) else 1) = 1 := by
    refine Finset.prod_eq_one fun u _ => Finset.prod_eq_one fun v _ => if_neg ?_
    rintro ⟨h1, h2, -⟩
    obtain ⟨u, i⟩ := u
    rcases v with ⟨v, j⟩ | z
    · simp only [listRank] at h1 h2
      omega
    · have := (e u).isLt
      simp only [listRank] at h1 h2
      omega
  rw [hA, one_mul, Finset.prod_eq_single x]
  · rw [Fintype.prod_sum_type]
    have hB : (∏ v : V × Fin 3,
        if listRank e (x :: ls) (Sum.inr x) < listRank e (x :: ls) (Sum.inl v) ∧
            listRank e (ls ++ [x]) (Sum.inl v) < listRank e (ls ++ [x]) (Sum.inr x) ∧
            Q (Sum.inr x) = 1 ∧ Q (Sum.inl v) = 1 then (-1 : R) else 1) = 1 := by
      refine Finset.prod_eq_one fun v _ => if_neg ?_
      rintro ⟨h1, -⟩
      obtain ⟨v, j⟩ := v
      have := (e v).isLt
      simp only [listRank] at h1
      omega
    rw [hB, one_mul]
    have hC : ∀ z : L, (if listRank e (x :: ls) (Sum.inr x) < listRank e (x :: ls) (Sum.inr z) ∧
        listRank e (ls ++ [x]) (Sum.inr z) < listRank e (ls ++ [x]) (Sum.inr x) ∧
        Q (Sum.inr x) = 1 ∧ Q (Sum.inr z) = 1 then (-1 : R) else 1) =
        if z = x then 1 else ksgn R (Q (Sum.inr x)) (Q (Sum.inr z)) := by
      intro z
      by_cases hz : z = x
      · rw [if_pos hz, if_neg]
        rintro ⟨h1, -⟩
        rw [hz] at h1
        exact lt_irrefl _ h1
      · rw [if_neg hz]
        have h1 : listRank e (x :: ls) (Sum.inr x) < listRank e (x :: ls) (Sum.inr z) := by
          simp only [listRank, i1 z hz, List.idxOf_cons_self]
          omega
        have h2 : listRank e (ls ++ [x]) (Sum.inr z) < listRank e (ls ++ [x]) (Sum.inr x) := by
          have := i4 z hz
          simp only [listRank, i2 z hz, i3]
          omega
        unfold ksgn
        simp only [h1, h2, true_and]
    simp_rw [hC]
    have hfin : (Finset.univ : Finset L) = (x :: ls).toFinset := by
      ext z
      simpa using hc z
    rw [hfin, List.prod_toFinset _ hnd, List.map_cons, List.prod_cons, if_pos rfl, one_mul]
    congr 1
    refine List.map_congr_left fun z hz => ?_
    rw [if_neg]
    rintro rfl
    exact hx hz
  · intro y _ hy
    refine Finset.prod_eq_one fun v _ => if_neg ?_
    rintro ⟨h1, h2, -⟩
    rcases v with ⟨v, j⟩ | z
    · have := (e v).isLt
      simp only [listRank] at h1
      omega
    · by_cases hz : z = x
      · rw [hz] at h1
        simp only [listRank, i1 y hy, List.idxOf_cons_self] at h1
        omega
      · simp only [listRank, i1 y hy, i1 z hz, i2 y hy, i2 z hz] at h1 h2
        omega
  · intro h
    exact absurd (Finset.mem_univ _) h

end Loop

end Diagram

/-- The place of an element in a list that begins with another element. -/
theorem idxOf_cons_of_ne {α : Type*} [DecidableEq α] {a b : α} (l : List α) (h : b ≠ a) :
    (b :: l).idxOf a = l.idxOf a + 1 :=
  List.idxOf_cons_ne l h

/-- The place of an element at the head of a list. -/
theorem idxOf_cons_head {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    (a :: l).idxOf a = 0 :=
  List.idxOf_cons_self

/-- The place of an element other than `q` in a list without `q`, after the elements are made
elements of the subtype of those different from `q`. -/
theorem idxOf_filterMap_ne {α : Type*} [DecidableEq α] (q : α) [DecidableEq {a : α // a ≠ q}]
    {ls : List α} (hq : q ∉ ls) {x : α} (hx : x ≠ q) :
    @List.idxOf {a : α // a ≠ q} instBEqOfDecidableEq ⟨x, hx⟩
      (ls.filterMap fun a => if h : a ≠ q then some (⟨a, h⟩ : {a : α // a ≠ q}) else none) =
      ls.idxOf x := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    have ha : a ≠ q := fun e => hq (e ▸ List.mem_cons_self)
    have hq' : q ∉ ls := fun h => hq (List.mem_cons_of_mem _ h)
    rw [List.filterMap_cons_some (b := ⟨a, ha⟩) (by simp [ha])]
    by_cases hax : a = x
    · subst hax
      rw [idxOf_cons_head, idxOf_cons_head]
    · rw [idxOf_cons_of_ne _ hax, idxOf_cons_of_ne _ (fun e => hax (congrArg Subtype.val e)),
        ih hq']

namespace Diagram

section Fuse

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {V L : Type*} [DecidableEq L]
  [DecidableEq V] [Fintype V] [Fintype L] {n : ℕ}

/-- **STU for the state sum on a loop.** For two legs `p`, `q` that come first on the loop, the
state sum of the diagram in which they are merged at a new trivalent vertex is the difference of
the state sums of the diagram and of the diagram with `p` and `q` exchanged, when the factor `w`
turns the exchange of two neighbouring labels into the contraction with the constants; this is
asked of `w` only on lists with as many further labels as there are further legs. -/
theorem loopSum_fuse (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R) (w : List ι → R)
    (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (hΩ : ∀ i j, Ω j i = ksgn R (p i) (p j) * Ω i j)
    (G : Diagram V L) (e : V ≃ Fin n) (e' : Option V ≃ Fin (n + 1))
    (he'n : ((e' none : Fin (n + 1)) : ℕ) = n)
    (he's : ∀ v, ((e' (some v) : Fin (n + 1)) : ℕ) = e v)
    {pl ql : L} (hpq : pl ≠ ql) {l₂ : List L} (hnd : (pl :: ql :: l₂).Nodup)
    (hc : ∀ l, l ∈ pl :: ql :: l₂)
    (hstu : ∀ (x y : ι) (m : List ι), m.length = l₂.length →
      ∑ i, ∑ j, ksgn R (p x) (p y) * (ksgn R (p i) (p x) * ksgn R (p i) (p y)) * Ω i j *
        F i y x * w (j :: m) = w (x :: y :: m) - ksgn R (p x) (p y) * w (y :: x :: m))
    (hp : ∀ a, Equiv.sumCongr G.pair (Equiv.swap (0 : Fin 2) 1)
      (Equiv.sumCongr G.pair (Equiv.swap (0 : Fin 2) 1) a) = a)
    (hp' : ∀ a, Equiv.sumCongr G.pair (Equiv.swap (0 : Fin 2) 1) a ≠ a) :
    loopSum p Ω F w (ofPerm (fuseEquiv pl ql hpq) (Equiv.sumCongr G.pair (Equiv.swap 0 1)) hp hp')
        e' ((pl :: ql :: l₂).filterMap fun l => if h : l ≠ ql then some ⟨l, h⟩ else none) =
      loopSum p Ω F w G e (pl :: ql :: l₂) - loopSum p Ω F w G e (ql :: pl :: l₂) := by
  classical
  -- the lists
  have hp1 : pl ∉ l₂ := fun h => by
    have := (List.nodup_cons.mp hnd).1
    exact this (List.mem_cons_of_mem _ h)
  have hq1 : ql ∉ l₂ := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  have hmem : ∀ z : L, z ≠ pl → z ≠ ql → z ∈ l₂ := fun z h1 h2 => by
    rcases List.mem_cons.mp (hc z) with h | h
    · exact absurd h h1
    · rcases List.mem_cons.mp h with h | h
      · exact absurd h h2
      · exact h
  set φ : L → Option {l : L // l ≠ ql} := fun l => if h : l ≠ ql then some ⟨l, h⟩ else none
    with hφ
  have hls' : (pl :: ql :: l₂).filterMap φ = ⟨pl, hpq⟩ :: l₂.filterMap φ := by
    rw [List.filterMap_cons_some (b := ⟨pl, hpq⟩) (by simp [hφ, hpq]),
      List.filterMap_cons_none (by simp [hφ])]
  have hc' : ∀ l, l ∈ (pl :: ql :: l₂).filterMap φ := by
    rintro ⟨l, hl⟩
    exact List.mem_filterMap.mpr ⟨l, hc l, by simp [hφ, hl]⟩
  have hcs : ∀ l, l ∈ ql :: pl :: l₂ := fun l => by
    have := hc l
    simp only [List.mem_cons] at this ⊢
    tauto
  set fe := fuseEquiv (V := V) pl ql hpq with hfe
  set r := listRank e (pl :: ql :: l₂) with hr_def
  set N := 3 * n + (pl :: ql :: l₂).length with hN_def
  have hN : ∀ x, r x < N := listRank_lt e hc
  have hr : Function.Injective r := listRank_injective e hc
  set r' : HalfEdge V L ⊕ Fin 2 → ℕ := listRank e' ((pl :: ql :: l₂).filterMap φ) ∘ fe with hr'_def
  have hr' : Function.Injective r' := (listRank_injective e' hc').comp fe.injective
  have hr'' : Function.Injective (Sum.elim r fun i : Fin 2 => N + (i : ℕ)) := by
    refine Function.Injective.sumElim hr ?_ ?_
    · intro i j hij
      exact Fin.ext (by simpa using hij)
    · intro a b
      have := hN a
      omega
  have rp : r (Sum.inr pl) = 3 * n := by simp [hr_def, listRank]
  have rq : r (Sum.inr ql) = 3 * n + 1 := by
    simp [hr_def, listRank, List.idxOf_cons_ne _ hpq]
  have hl : ∀ x, r' (Sum.inl x) = if r x < 3 * n then r x else if r x = 3 * n then 3 * n + 2
      else if r x = 3 * n + 1 then 3 * n + 1 else r x + 2 := by
    intro x
    rcases x with ⟨v, i⟩ | z
    · have h1 : r (Sum.inl (v, i)) = 3 * (e v : ℕ) + i := rfl
      have h2 : r' (Sum.inl (Sum.inl (v, i))) = 3 * (e v : ℕ) + i := by
        simp only [hr'_def, Function.comp_apply, hfe, fuseEquiv_inl_inl, listRank, he's]
      have := (e v).isLt
      have := i.isLt
      rw [h2, h1, if_pos (by omega)]
    · by_cases hzq : z = ql
      · subst hzq
        have h2 : r' (Sum.inl (Sum.inr z)) = 3 * n + 1 := by
          simp only [hr'_def, Function.comp_apply, hfe, fuseEquiv_inl_inr_right, listRank, he'n]
          rfl
        rw [h2, rq]
        simp
      · by_cases hzp : z = pl
        · subst hzp
          have h2 : r' (Sum.inl (Sum.inr z)) = 3 * n + 2 := by
            simp only [hr'_def, Function.comp_apply, hfe, fuseEquiv_inl_inr_left, listRank, he'n]
            rfl
          rw [h2, rp]
          simp
        · have h1 : r (Sum.inr z) = 3 * n + 2 + l₂.idxOf z := by
            simp only [hr_def, listRank, List.idxOf_cons_ne _ (Ne.symm hzp),
              List.idxOf_cons_ne _ (Ne.symm hzq)]
            omega
          have h2 : r' (Sum.inl (Sum.inr z)) = 3 * n + 4 + l₂.idxOf z := by
            simp only [hr'_def, Function.comp_apply, hfe, fuseEquiv_inl_inr_of_ne pl ql hpq hzq hzp,
              listRank, hls']
            rw [idxOf_cons_of_ne _ (fun e => hzp (congrArg Subtype.val e).symm),
              idxOf_filterMap_ne ql hq1 hzq]
            omega
          rw [h2, h1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          omega
  have h0 : r' (Sum.inr 0) = 3 * n := by
    simp only [hr'_def, Function.comp_apply, hfe, fuseEquiv_inr_zero, listRank, he'n]
    rfl
  have h1 : r' (Sum.inr 1) = 3 * n + 3 := by
    simp only [hr'_def, Function.comp_apply, hfe, fuseEquiv_inr_one, listRank, hls']
    rw [idxOf_cons_head]
    omega
  -- the state sum of the merged diagram as a sum over the labellings of the diagram and of the
  -- two ends of the new edge
  have e3 : loopSum p Ω F w
      (ofPerm (fuseEquiv pl ql hpq) (Equiv.sumCongr G.pair (Equiv.swap 0 1)) hp hp') e'
      ((pl :: ql :: l₂).filterMap φ) = ∑ l : HalfEdge V L → ι, ∑ t : Fin 2 → ι,
        koszul R (Sum.elim r fun i : Fin 2 => N + (i : ℕ)) r' (fun x => p (Sum.elim l t x)) *
          (edgeWeight p Ω r G.pair l * Ω (t 0) (t 1)) *
          (F (t 0) (l (Sum.inr ql)) (l (Sum.inr pl)) *
            ∏ v : V, F (l (Sum.inl (v, 0))) (l (Sum.inl (v, 1))) (l (Sum.inl (v, 2)))) *
          w (t 1 :: l₂.map fun x => l (Sum.inr x)) := by
    unfold loopSum
    rw [← Equiv.sum_comp (fe.arrowCongr (Equiv.refl ι)),
      ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (HalfEdge V L) (Fin 2) ι).symm,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => ?_
    have hlt : (Equiv.sumArrowEquivProdArrow (HalfEdge V L) (Fin 2) ι).symm (l, t) =
        Sum.elim l t := rfl
    rw [hlt]
    set l' := fe.arrowCongr (Equiv.refl ι) (Sum.elim l t) with hl'
    have hl'a : ∀ z, l' z = Sum.elim l t (fe.symm z) := fun z => rfl
    have hcomp : l' ∘ fe = Sum.elim l t := by
      funext z
      rw [Function.comp_apply, hl'a, Equiv.symm_apply_apply]
    have hpair : fe.symm ∘ (ofPerm fe (Equiv.sumCongr G.pair (Equiv.swap 0 1)) hp hp').pair ∘ fe =
        Equiv.sumCongr G.pair (Equiv.swap 0 1) := by
      funext z
      simp [ofPerm]
    have hW : edgeWeight p Ω (listRank e' ((pl :: ql :: l₂).filterMap φ))
        (ofPerm fe (Equiv.sumCongr G.pair (Equiv.swap 0 1)) hp hp').pair l' =
        koszul R (Sum.elim r fun i : Fin 2 => N + (i : ℕ)) r' (fun x => p (Sum.elim l t x)) *
          (edgeWeight p Ω r G.pair l * Ω (t 0) (t 1)) := by
      rw [← edgeWeight_comp fe p Ω (listRank e' ((pl :: ql :: l₂).filterMap φ))
        (ofPerm fe (Equiv.sumCongr G.pair (Equiv.swap 0 1)) hp hp').pair l', hpair, hcomp,
        edgeWeight_reorder hr'' hr' (Equiv.sumCongr G.pair (Equiv.swap 0 1)) hp hp' p Ω hΩ0 hΩ,
        edgeWeight_sum_fin_two p Ω hN G.pair l t]
    have hP : (∏ v : Option V, F (l' (Sum.inl (v, 0))) (l' (Sum.inl (v, 1)))
        (l' (Sum.inl (v, 2)))) = F (t 0) (l (Sum.inr ql)) (l (Sum.inr pl)) *
        ∏ v : V, F (l (Sum.inl (v, 0))) (l (Sum.inl (v, 1))) (l (Sum.inl (v, 2))) := by
      rw [Fintype.prod_option]
      simp only [hl'a, hfe, fuseEquiv_symm_none_zero, fuseEquiv_symm_none_one,
        fuseEquiv_symm_none_two, fuseEquiv_symm_some, Sum.elim_inl, Sum.elim_inr]
    have hL : ((pl :: ql :: l₂).filterMap φ).map (fun x => l' (Sum.inr x)) =
        t 1 :: l₂.map fun x => l (Sum.inr x) := by
      rw [hls', List.map_cons]
      congr 1
      · rw [hl'a, hfe, fuseEquiv_symm_leg]
        rfl
      · have h5 := map_filterMap_ne ql (fun a => if a = pl then t 1 else l (Sum.inr a)) l₂
        have h6 : (l₂.filterMap φ).map (fun x => l' (Sum.inr x)) =
            (l₂.filterMap φ).map (fun a => if a.1 = pl then t 1 else l (Sum.inr a.1)) := by
          refine List.map_congr_left fun a ha => ?_
          obtain ⟨a, haq⟩ := a
          obtain ⟨a', ha', hφa⟩ := List.mem_filterMap.mp ha
          have haa : a' = a := by
            by_cases h : a' ≠ ql
            · simp only [hφ, dif_pos h, Option.some.injEq, Subtype.mk.injEq] at hφa
              exact hφa
            · simp [hφ, h] at hφa
          have hap : a ≠ pl := fun e => hp1 (by rw [← e, ← haa]; exact ha')
          rw [hl'a, hfe, fuseEquiv_symm_leg_of_ne pl ql hpq haq hap, if_neg hap]
          rfl
        rw [h6, h5, List.filter_eq_self.mpr (fun a ha => by
          have : a ≠ ql := fun e => hq1 (e ▸ ha)
          simpa using this)]
        refine List.map_congr_left fun a ha => ?_
        have hap : a ≠ pl := fun e => hp1 (by rw [← e]; exact ha)
        rw [if_neg hap]
    rw [hW, hP, hL]
  -- the exchanged legs
  have hswap : listRank e (ql :: pl :: l₂) = r ∘ Equiv.swap (Sum.inr pl) (Sum.inr ql) := by
    funext x
    rcases x with ⟨v, i⟩ | z
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      rfl
    · by_cases hzq : z = ql
      · subst hzq
        rw [Function.comp_apply, Equiv.swap_apply_right, rp]
        simp [listRank]
      · by_cases hzp : z = pl
        · subst hzp
          rw [Function.comp_apply, Equiv.swap_apply_left, rq]
          simp [listRank, List.idxOf_cons_ne _ (Ne.symm hpq)]
        · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simpa using hzp)
            (by simpa using hzq)]
          simp only [hr_def, listRank, List.idxOf_cons_ne _ (Ne.symm hzp),
            List.idxOf_cons_ne _ (Ne.symm hzq)]
  rw [e3]
  unfold loopSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hswap, edgeWeight_swap_adjacent hr G.pair G.pair_pair G.pair_ne p Ω hΩ0 hΩ l
    (x := Sum.inr pl) (y := Sum.inr ql) (by rw [rq, rp]),
    ← Equiv.sum_comp (finTwoArrowEquiv ι).symm, Fintype.sum_prod_type]
  have hterm : ∀ i j : ι,
      koszul R (Sum.elim r fun i : Fin 2 => N + (i : ℕ)) r'
          (fun x => p (Sum.elim l ((finTwoArrowEquiv ι).symm (i, j)) x)) *
        (edgeWeight p Ω r G.pair l * Ω ((finTwoArrowEquiv ι).symm (i, j) 0)
          ((finTwoArrowEquiv ι).symm (i, j) 1)) *
        (F ((finTwoArrowEquiv ι).symm (i, j) 0) (l (Sum.inr ql)) (l (Sum.inr pl)) *
          ∏ v : V, F (l (Sum.inl (v, 0))) (l (Sum.inl (v, 1))) (l (Sum.inl (v, 2)))) *
        w ((finTwoArrowEquiv ι).symm (i, j) 1 :: l₂.map fun x => l (Sum.inr x)) =
      edgeWeight p Ω r G.pair l *
        (∏ v : V, F (l (Sum.inl (v, 0))) (l (Sum.inl (v, 1))) (l (Sum.inl (v, 2)))) *
        (ksgn R (p (l (Sum.inr pl))) (p (l (Sum.inr ql))) *
          (ksgn R (p i) (p (l (Sum.inr pl))) * ksgn R (p i) (p (l (Sum.inr ql)))) * Ω i j *
          F i (l (Sum.inr ql)) (l (Sum.inr pl)) * w (j :: l₂.map fun x => l (Sum.inr x))) := by
    intro i j
    have t0 : (finTwoArrowEquiv ι).symm (i, j) 0 = i := rfl
    have t1 : (finTwoArrowEquiv ι).symm (i, j) 1 = j := rfl
    rw [t0, t1]
    by_cases hij : p i = p j
    · rw [koszul_fuse_row hr hN rp rq hl h0 h1 _ (by
        simp only [Sum.elim_inr, t0, t1]
        exact hij.symm)]
      simp only [Sum.elim_inl, Sum.elim_inr, t0]
      ring
    · rw [hΩ0 i j hij]
      ring
  simp_rw [hterm]
  simp_rw [← Finset.mul_sum]
  rw [hstu _ _ _ (List.length_map _)]
  simp only [List.map_cons]
  ring

end Fuse

end Diagram

/-- The places of the elements of a list without repetitions that contains every element. -/
theorem map_getEquivOfForallMemList_symm {α : Type*} [DecidableEq α] (ls : List α)
    (hnd : ls.Nodup) (hc : ∀ x, x ∈ ls) :
    ls.map (List.Nodup.getEquivOfForallMemList ls hnd hc).symm = List.finRange ls.length := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_finRange]
  have h3 : i < ls.length := by simpa using h1
  have h4 : ls[i] = List.Nodup.getEquivOfForallMemList ls hnd hc ⟨i, h3⟩ := rfl
  rw [h4, Equiv.symm_apply_apply]
  rfl

namespace Diagram

section Numbered

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {V L : Type*} [DecidableEq L]
  [DecidableEq V] [Fintype V] [Fintype L] {n : ℕ}
  (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R) (w : List ι → R)

/-- The state sum on a loop, in terms of the state sums of the diagram with numbered vertices and
legs. -/
theorem loopSum_eq_sum_superStateSum (G : Diagram V L) (e : V ≃ Fin n) {ls : List L}
    (hnd : ls.Nodup) (hc : ∀ l, l ∈ ls) :
    loopSum p Ω F w G e ls = ∑ a : Fin ls.length → ι,
      superStateSum p Ω F (G.map (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3)))
        (List.Nodup.getEquivOfForallMemList ls hnd hc).symm)) a * w (List.ofFn a) := by
  rw [sum_superStateSum_mul, ← map_getEquivOfForallMemList_symm ls hnd hc, loopSum_map,
    Equiv.trans_refl]

variable (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (hΩ : ∀ i j, Ω j i = ksgn R (p i) (p j) * Ω i j)
  (hF0 : ∀ i j k, p i + p j + p k ≠ 0 → F i j k = 0)
  (hF01 : ∀ i j k, F j i k = -(ksgn R (p i) (p j) * F i j k))
  (hF12 : ∀ i j k, F i k j = -(ksgn R (p j) (p k) * F i j k))

include hΩ0 hΩ hF0 in
/-- The state sum on a loop does not depend on the numbering of the trivalent vertices. -/
theorem loopSum_numbering (G : Diagram V L) (e : V ≃ Fin n) {n' : ℕ} (e' : V ≃ Fin n')
    {ls : List L} (hnd : ls.Nodup) (hc : ∀ l, l ∈ ls) :
    loopSum p Ω F w G e ls = loopSum p Ω F w G e' ls := by
  have hn : n = n' := by
    have h1 := Fintype.card_congr e
    have h2 := Fintype.card_congr e'
    rw [Fintype.card_fin] at h1 h2
    rw [← h1, ← h2]
  subst hn
  rw [loopSum_eq_sum_superStateSum p Ω F w G e hnd hc,
    loopSum_eq_sum_superStateSum p Ω F w G e' hnd hc]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : G.map (Equiv.sumCongr (Equiv.prodCongr e' (Equiv.refl (Fin 3)))
      (List.Nodup.getEquivOfForallMemList ls hnd hc).symm) =
      (G.map (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3)))
        (List.Nodup.getEquivOfForallMemList ls hnd hc).symm)).relabel (e.symm.trans e') := by
    rw [relabel, map_map]
    congr 1
    ext x
    rcases x with ⟨v, i⟩ | l <;> simp [vertexEquiv]
  rw [h, superStateSum_relabel p Ω F hΩ0 hΩ hF0]

include hΩ0 hΩ hF01 hF12 in
/-- AS for the state sum on a loop. -/
theorem loopSum_swap_slots (G : Diagram V L) (e : V ≃ Fin n) {ls : List L} (hnd : ls.Nodup)
    (hc : ∀ l, l ∈ ls) (v : V) {i j : Fin 3} (hij : i ≠ j) :
    loopSum p Ω F w (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) e ls =
      -loopSum p Ω F w G e ls := by
  rw [loopSum_eq_sum_superStateSum p Ω F w _ e hnd hc,
    loopSum_eq_sum_superStateSum p Ω F w G e hnd hc, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_conj_swap]
  exact (congrArg (· * w (List.ofFn a))
    (superStateSum_swap_slots p Ω F hΩ0 hΩ hF01 hF12 _ (e v) hij a)).trans (neg_mul _ _)

include hΩ0 hΩ hF0 in
/-- IHX for the state sum on a loop. -/
theorem loopSum_ihx
    (hJ : ∀ i j k l : ι, ∑ a : ι, ∑ b : ι, ksgn R (p a) (p i) * ksgn R (p a) (p j) * Ω a b *
      (F a i j * F b k l -
        ksgn R (p j) (p b) * ksgn R (p j) (p k) * ksgn R (p b) (p k) * (F a i k * F b j l) -
        ksgn R (p j) (p b) * (ksgn R (p j) (p k) * ksgn R (p j) (p l) * ksgn R (p k) (p l)) *
          ksgn R (p b) (p l) * (F a i l * F b k j)) = 0)
    (G : Diagram V L) (e : V ≃ Fin n) {ls : List L} (hnd : ls.Nodup)
    (hc : ∀ l, l ∈ ls) {v v' : V} (hvw : v ≠ v')
    (hD : G.pair (Sum.inl (v, 0)) = Sum.inl (v', 0)) :
    loopSum p Ω F w G e ls =
      loopSum p Ω F w (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (v', 1)))) e ls +
        loopSum p Ω F w (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (v', 2)))) e ls := by
  rw [loopSum_eq_sum_superStateSum p Ω F w G e hnd hc,
    loopSum_eq_sum_superStateSum p Ω F w _ e hnd hc,
    loopSum_eq_sum_superStateSum p Ω F w _ e hnd hc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_conj_swap, map_conj_swap, ← add_mul]
  congr 1
  refine superStateSum_ihx p Ω F hΩ0 hΩ hF0 hJ _ (v := e v) (w := e v')
    (fun h => hvw (e.injective h)) ?_ a
  have h1 := map_pair_apply (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3)))
    (List.Nodup.getEquivOfForallMemList ls hnd hc).symm) G (Sum.inl (v, 0))
  rw [hD] at h1
  exact h1

end Numbered

end Diagram

namespace TangleDiagram

open Diagram

section Closed

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
  (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R) (w : List ι → R)

/-- The state sum of a closed diagram: the state sum on the loop with the legs in their order on
the Wilson loop, for a numbering of the trivalent vertices. -/
def closedSum (D : TangleDiagram Unit) : R :=
  loopSum p Ω F w D.graph (Fintype.equivFin D.V) (D.legs ())

variable (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (hΩ : ∀ i j, Ω j i = ksgn R (p i) (p j) * Ω i j)
  (hF0 : ∀ i j k, p i + p j + p k ≠ 0 → F i j k = 0)
  (hF01 : ∀ i j k, F j i k = -(ksgn R (p i) (p j) * F i j k))
  (hF12 : ∀ i j k, F i k j = -(ksgn R (p j) (p k) * F i j k))
  (hJ : ∀ i j k l : ι, ∑ a : ι, ∑ b : ι, ksgn R (p a) (p i) * ksgn R (p a) (p j) * Ω a b *
      (F a i j * F b k l -
        ksgn R (p j) (p b) * ksgn R (p j) (p k) * ksgn R (p b) (p k) * (F a i k * F b j l) -
        ksgn R (p j) (p b) * (ksgn R (p j) (p k) * ksgn R (p j) (p l) * ksgn R (p k) (p l)) *
          ksgn R (p b) (p l) * (F a i l * F b k j)) = 0)

include hΩ0 hΩ hF0 in
/-- The state sum of a closed diagram in terms of the state sums of the diagram with numbered
vertices and legs, the legs being numbered along the Wilson loop. -/
theorem closedSum_eq_sum_superStateSum (D : TangleDiagram Unit) {n : ℕ} (e : D.V ≃ Fin n) :
    closedSum p Ω F w D = ∑ a : Fin (D.legs ()).length → ι,
      superStateSum p Ω F (D.graph.map (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3)))
        (List.Nodup.getEquivOfForallMemList (D.legs ()) (D.legs_nodup ())
          D.mem_legs_unit).symm)) a * w (List.ofFn a) := by
  unfold closedSum
  rw [loopSum_numbering p Ω F w hΩ0 hΩ hF0 D.graph _ e (D.legs_nodup ()) D.mem_legs_unit,
    loopSum_eq_sum_superStateSum p Ω F w D.graph e (D.legs_nodup ()) D.mem_legs_unit]

include hΩ0 hΩ hF01 hF12 in
/-- AS for the state sum of a closed diagram. -/
theorem closedSum_swapSlots (D : TangleDiagram Unit) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    closedSum p Ω F w (D.swapSlots v i j) = -closedSum p Ω F w D :=
  loopSum_swap_slots p Ω F w hΩ0 hΩ hF01 hF12 D.graph _ (D.legs_nodup ()) D.mem_legs_unit v hij

include hΩ0 hΩ hF0 hJ in
/-- IHX for the state sum of a closed diagram. -/
theorem closedSum_ihx (D : TangleDiagram Unit) {v v' : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (v', 0)) (hvw : v ≠ v') :
    closedSum p Ω F w D = closedSum p Ω F w (D.ihxSwap v v' 1 hD (by decide)) +
      closedSum p Ω F w (D.ihxSwap v v' 2 hD (by decide)) :=
  loopSum_ihx p Ω F w hΩ0 hΩ hF0 hJ D.graph _ (D.legs_nodup ()) D.mem_legs_unit hvw hD

end Closed

end TangleDiagram

end Jacobi

namespace LieSuperalgebraB

open Jacobi.Diagram

variable {R : Type*} [CommRing R]

/-- The signs in the contraction of the Casimir tensor with a bracket cancel. -/
theorem ksgn_contract (a c : ZMod 2) :
    ksgn R (c + a) a * ksgn R (c + a) c * ksgn R (c + a) (c + a) = 1 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h c with rfl | rfl <;> simp [ksgn]

end LieSuperalgebraB
