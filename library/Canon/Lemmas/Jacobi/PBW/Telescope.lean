import Canon.Jacobi.Telescoping
import Canon.Lemmas.Jacobi.PBW.Section

/-!
# Linear maps on the telescoping sums of a diagram

Let `σ` be a linear map on the formal combinations of the diagrams with at most `n` external
vertices that vanishes on the relations between diagrams on a directed line (AS, IHX, STU and the
identification of isomorphic diagrams) in which no diagram has more than `n` external vertices.
For a diagram `D` with `n + 1` external vertices the value of `σ` on the telescoping sum of a
word in the exchanges of neighbours depends only on the permutation that the word presents. This
is the lemma by which Bar-Natan's inverse of the Poincaré–Birkhoff–Witt map is well defined; the
proof goes through the potential of the values of `σ` on the diagrams with two neighbours merged
(`Jacobi.TangleSpace.RespectsBelow.exists_isPotential`).

## Main statements

* `Jacobi.apply_telescope`: the value on the telescoping sum of a word is the difference of the
  values of a potential at the list of legs of `D` and at its image under the word.
* `Jacobi.apply_telescope_eq_of_placePerm_eq`: two words that present the same permutation give
  the same value.
* `Jacobi.sum_apply_telescope_swapAt`: the sum of the values over the words of all the
  permutations, for a diagram and for the diagram with two neighbours exchanged.
* `Jacobi.apply_actWord_of_stu`: a map that satisfies the STU relation between the diagrams with
  `n + 1` legs changes along a word by the value on the telescoping sum.
-/

noncomputable section

namespace Jacobi

open TangleDiagram TangleSpace Finsupp

namespace TangleDiagram

/-- The renamed list of legs of a diagram with one site is a reordering of the list. -/
theorem map_legs_perm (D : TangleDiagram Unit) (τ : Equiv.Perm D.L) :
    ((D.legs ()).map τ).Perm (D.legs ()) :=
  (List.perm_ext_iff_of_nodup ((D.legs_nodup ()).map τ.injective) (D.legs_nodup ())).mpr
    fun x => ⟨fun _ => D.mem_legs_unit x,
      fun _ => List.mem_map.mpr ⟨τ.symm x, D.mem_legs_unit _, τ.apply_symm_apply x⟩⟩

/-- Renaming the legs of a diagram with one site is reordering its list of legs. -/
theorem permLegs_eq_setLegs (D : TangleDiagram Unit) (τ : Equiv.Perm D.L) :
    D.permLegs τ = D.setLegs () ((D.legs ()).map τ) := by
  refine mk_legs_congr _ (funext fun t => ?_) ..
  change (D.legs t).map τ = Function.update D.legs () (D.reorder () ((D.legs ()).map τ)) t
  rw [Function.update_self, D.reorder_of_perm (D.map_legs_perm τ)]

/-- Merging the legs at the places `i` and `i + 1` is merging the two legs that the list of legs
has at these places. -/
theorem fuseAt_eq_fuse (E : TangleDiagram Unit) {u v : List E.L} {p q : E.L}
    (hE : E.legs () = u ++ p :: q :: v) (hpq : p ≠ q) : E.fuseAt u.length = E.fuse p q hpq := by
  have h : u.length + 1 < (E.legs ()).length := by
    rw [hE, List.length_append, List.length_cons, List.length_cons]
    omega
  have key : ∀ (a b : E.L) (hab : a ≠ b), a = p → b = q → E.fuse a b hab = E.fuse p q hpq := by
    rintro a b hab rfl rfl
    rfl
  rw [fuseAt_of_lt E h]
  refine key _ _ _ ?_ ?_
  · simp [hE]
  · simp [hE]

/-- The renaming by which a word acts depends only on the permutation of the places that the
word presents. -/
theorem legPerm_eq_of_placePerm_eq (D : TangleDiagram Unit) {n : ℕ}
    (hD : D.numLegs () = n + 1) (w w' : List (Fin n)) (h : placePerm w = placePerm w') :
    D.legPerm (w.map Fin.val) = D.legPerm (w'.map Fin.val) := by
  ext x
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (D.mem_legs_unit x)
  have hj' : j < n + 1 := hD ▸ hj
  exact (legPerm_getElem D hD w ⟨j, hj'⟩).trans
    ((congrArg (fun π : Equiv.Perm (Fin (n + 1)) =>
      (D.legs ())[((π⁻¹ ⟨j, hj'⟩ : Fin (n + 1)) : ℕ)]'
        (lt_of_lt_of_eq (π⁻¹ ⟨j, hj'⟩).2 hD.symm)) h).trans
      (legPerm_getElem D hD w' ⟨j, hj'⟩).symm)

end TangleDiagram

variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M] {n : ℕ}

/-- A diagram with at most `n` legs lies in the subspace of index `n`. -/
theorem single_mem_formalLegsLE {D : TangleDiagram Unit} (h : D.numLegs () ≤ n) :
    single D (1 : k) ∈ formalLegsLE k n :=
  Submodule.subset_span ⟨D, h, rfl⟩

/-- Every diagram that occurs in a combination of the subspace of index `n` has at most `n`
legs. -/
theorem numLegs_le_of_mem_support {x : TangleDiagram Unit →₀ k} (hx : x ∈ formalLegsLE k n)
    {E : TangleDiagram Unit} (hE : E ∈ x.support) : E.numLegs () ≤ n := by
  have hle : formalLegsLE k n ≤ Finsupp.supported k k {D | D.numLegs () ≤ n} :=
    Submodule.span_le.mpr (by
      rintro _ ⟨D, hD, rfl⟩
      exact Finsupp.single_mem_supported k 1 hD)
  exact (Finsupp.mem_supported k x).mp (hle hx) hE

/-- Merging two neighbouring legs of a diagram with `n + 1` legs leaves at most `n` legs. -/
theorem numLegs_fuseAt_le {D : TangleDiagram Unit} (hD : D.numLegs () = n + 1) (i : Fin n) :
    (D.fuseAt i).numLegs () ≤ n :=
  Nat.le_of_eq (Nat.succ_injective
    ((D.numLegs_fuseAt (lt_of_lt_of_eq (Nat.succ_lt_succ i.2) hD.symm)).trans hD))

/-- The function on diagrams given by a linear map on the formal combinations of the diagrams
with at most `n` legs: its value on such a diagram, and zero on a diagram with more legs. -/
def externalValue (σ : formalLegsLE k n →ₗ[k] M) (D : TangleDiagram Unit) : M :=
  if h : D.numLegs () ≤ n then σ ⟨single D 1, single_mem_formalLegsLE h⟩ else 0

/-- The value of the function on a diagram with at most `n` legs. -/
theorem externalValue_of_le (σ : formalLegsLE k n →ₗ[k] M) {D : TangleDiagram Unit}
    (h : D.numLegs () ≤ n) :
    externalValue σ D = σ ⟨single D 1, single_mem_formalLegsLE h⟩ :=
  dif_pos h

/-- A linear map on the combinations of the diagrams with at most `n` legs that vanishes on the
relations between diagrams on a directed line lying in this subspace gives a function on
diagrams that respects the relations on the diagrams with at most `n` legs. -/
theorem respectsBelow_externalValue (σ : formalLegsLE k n →ₗ[k] M)
    (hσ : ∀ x (hx : x ∈ formalLegsLE k n),
      x ∈ TangleSpace.relators k (fun _ : Unit => SiteKind.interval) → σ ⟨x, hx⟩ = 0) :
    RespectsBelow (fun _ : Unit => SiteKind.interval) () (n + 1) (externalValue σ) where
  iso := fun D E hD hDE => by
    have hD' : D.numLegs () ≤ n := Nat.lt_succ_iff.mp hD
    have hE' : E.numLegs () ≤ n := by
      have ⟨_, g, _, hl⟩ := hDE
      have h1 : E.legs () = (D.legs ()).map g := hl ()
      change (E.legs ()).length ≤ n
      rw [h1, List.length_map]
      exact hD'
    rw [externalValue_of_le σ hD', externalValue_of_le σ hE', ← sub_eq_zero, ← map_sub]
    exact hσ _ (Submodule.sub_mem _ (single_mem_formalLegsLE hE')
      (single_mem_formalLegsLE hD')) (Or.inl (Or.inl (Or.inl (Or.inl ⟨D, E, hDE, rfl⟩))))
  swapSlots := fun D v i j hD hij => by
    have hD' : D.numLegs () ≤ n := Nat.lt_succ_iff.mp hD
    have hE' : (D.swapSlots v i j).numLegs () ≤ n := hD'
    rw [externalValue_of_le σ hD', externalValue_of_le σ hE', eq_neg_iff_add_eq_zero, ← map_add]
    exact hσ _ (Submodule.add_mem _ (single_mem_formalLegsLE hE')
      (single_mem_formalLegsLE hD'))
      (Or.inl (Or.inl (Or.inl (Or.inr ⟨D, v, i, j, hij, rfl⟩))))
  ihx := fun D v w hg hD hvw => by
    have hD' : D.numLegs () ≤ n := Nat.lt_succ_iff.mp hD
    have h1 : (D.ihxSwap v w 1 hg (by decide)).numLegs () ≤ n := hD'
    have h2 : (D.ihxSwap v w 2 hg (by decide)).numLegs () ≤ n := hD'
    rw [externalValue_of_le σ hD', externalValue_of_le σ h1, externalValue_of_le σ h2,
      ← sub_eq_zero, ← sub_sub, ← map_sub, ← map_sub]
    exact hσ _ (Submodule.sub_mem _ (Submodule.sub_mem _ (single_mem_formalLegsLE hD')
      (single_mem_formalLegsLE h1)) (single_mem_formalLegsLE h2))
      (Or.inl (Or.inl (Or.inr ⟨D, v, w, hg, hvw, rfl⟩)))
  stu := fun D t l₁ l₂ p q hpq hD ht hl => by
    cases t
    have hD' : D.numLegs () ≤ n := Nat.lt_succ_iff.mp hD
    have hq : q ∈ D.legs () := D.mem_legs_unit q
    have h1 : (D.fuse p q hpq).numLegs () ≤ n :=
      (Nat.le_succ _).trans ((numLegs_fuse_add_one D p q hpq hq).le.trans hD')
    have h2 : (D.permLegs (Equiv.swap p q)).numLegs () ≤ n :=
      (List.length_map (as := D.legs ()) _).le.trans hD'
    rw [externalValue_of_le σ hD', externalValue_of_le σ h1, externalValue_of_le σ h2,
      eq_sub_iff_add_eq, ← sub_eq_zero, ← map_add, ← map_sub]
    have h := hσ _ (Submodule.add_mem _ (Submodule.sub_mem _ (single_mem_formalLegsLE h1)
      (single_mem_formalLegsLE hD')) (single_mem_formalLegsLE h2))
      (Or.inl (Or.inr ⟨D, (), l₁, l₂, p, q, hpq, ht, hl, rfl⟩))
    refine Eq.trans (congrArg σ (Subtype.ext ?_)) h
    change single (D.fuse p q hpq) (1 : k) + single (D.permLegs (Equiv.swap p q)) 1 - single D 1 =
      single (D.fuse p q hpq) 1 - single D 1 + single (D.permLegs (Equiv.swap p q)) 1
    abel

/-- For a potential `Φ` of the values of a function `G` on the diagrams with two neighbours
merged, the value of `G` on the diagram `S_i (τ D)`, in which the legs at the places `i` and
`i + 1` of the renamed diagram `τ D` are merged, is the difference of the values of `Φ` at the
renamed list of legs and at the list renamed after these two legs are exchanged. -/
theorem apply_fuseAt_permLegs (G : TangleDiagram Unit → M) (D : TangleDiagram Unit)
    {Φ : List D.L → M} (hΦ : IsPotential (fuseTerm G () D) (D.legs ()) Φ) (τ : Equiv.Perm D.L)
    {i : ℕ} (h : i + 1 < (D.legs ()).length) :
    G ((D.permLegs τ).fuseAt i) = Φ ((D.legs ()).map τ) -
      Φ ((D.legs ()).map (τ * Equiv.swap ((D.legs ())[i]) ((D.legs ())[i + 1]))) := by
  set x := (D.legs ())[i] with hx
  set y := (D.legs ())[i + 1] with hy
  set u := ((D.legs ()).take i).map τ with hu
  set v := ((D.legs ()).drop (i + 1 + 1)).map τ with hv
  have hnd := D.legs_nodup ()
  have hlegs : D.legs () = (D.legs ()).take i ++ x :: y :: (D.legs ()).drop (i + 1 + 1) :=
    D.legs_eq_append h
  have hnd' : ((D.legs ()).take i ++ x :: y :: (D.legs ()).drop (i + 1 + 1)).Nodup :=
    hlegs ▸ hnd
  have h1 : (D.legs ()).map τ = u ++ τ x :: τ y :: v := by
    conv_lhs => rw [hlegs]
    rw [List.map_append, List.map_cons, List.map_cons]
  have hxy : x ≠ y := D.getElem_legs_ne h
  have ha : ∀ z ∈ (D.legs ()).take i, Equiv.swap x y z = z := by
    intro z hz
    exact Equiv.swap_apply_of_ne_of_ne
      (fun e => (List.nodup_append.mp hnd').2.2 z hz x (by simp) e)
      (fun e => (List.nodup_append.mp hnd').2.2 z hz y (by simp) e)
  have hb : ∀ z ∈ (D.legs ()).drop (i + 1 + 1), Equiv.swap x y z = z := by
    intro z hz
    have hnd'' := (List.nodup_append.mp hnd').2.1
    rw [List.nodup_cons, List.nodup_cons] at hnd''
    exact Equiv.swap_apply_of_ne_of_ne
      (fun e => hnd''.1 (List.mem_cons_of_mem _ (e ▸ hz)))
      (fun e => hnd''.2.1 (e ▸ hz))
  have h2 : (D.legs ()).map (τ * Equiv.swap x y) = u ++ τ y :: τ x :: v := by
    conv_lhs => rw [hlegs]
    rw [List.map_append, List.map_cons, List.map_cons, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    congr 1
    · exact List.map_congr_left fun z hz => by rw [Equiv.Perm.mul_apply, ha z hz]
    · congr 2
      exact List.map_congr_left fun z hz => by rw [Equiv.Perm.mul_apply, hb z hz]
  have hperm : (u ++ τ x :: τ y :: v).Perm (D.legs ()) := h1 ▸ D.map_legs_perm τ
  have hne : τ x ≠ τ y := fun e => hxy (τ.injective e)
  have hlen : u.length = i := by
    rw [hu, List.length_map, List.length_take, Nat.min_eq_left (by omega)]
  have e1 : (D.permLegs τ).fuseAt i =
      (D.setLegs () (u ++ τ x :: τ y :: v)).fuse (τ x) (τ y) hne := by
    rw [permLegs_eq_setLegs, h1, ← hlen]
    exact fuseAt_eq_fuse _ (setLegs_legs_self D hperm) hne
  rw [e1, ← fuseTerm_of_ne G () D u v hne, hΦ u (τ x) (τ y) v hperm, h1, h2]

/-- The value on the telescoping sum of a word, for a linear map that vanishes on the relations
between diagrams with at most `n` legs on a directed line: the difference of the values of a
potential at the list of legs of the diagram and at its image under the word. -/
theorem apply_telescope (σ : formalLegsLE k n →ₗ[k] M) (D : TangleDiagram Unit)
    (hD : D.numLegs () = n + 1) {Φ : List D.L → M}
    (hΦ : IsPotential (fuseTerm (externalValue σ) () D) (D.legs ()) Φ) (w : List (Fin n)) :
    σ ⟨telescope k D (w.map Fin.val), telescope_mem k D hD w⟩ =
      Φ (D.legs ()) - Φ ((D.legs ()).map (D.legPerm (w.map Fin.val))) := by
  induction w with
  | nil =>
    have h0 : (⟨telescope k D (([] : List (Fin n)).map Fin.val),
        telescope_mem k D hD []⟩ : formalLegsLE k n) = 0 := rfl
    have h1 : (D.legs ()).map (D.legPerm (([] : List (Fin n)).map Fin.val)) = D.legs () :=
      List.map_id _
    rw [h0, map_zero, h1, sub_self]
  | cons i w ih =>
    have hn : (D.actWord (w.map Fin.val)).numLegs () = n + 1 :=
      (D.numLegs_actWord _).trans hD
    have hi : (i : ℕ) + 1 < (D.legs ()).length := lt_of_lt_of_eq (Nat.succ_lt_succ i.2) hD.symm
    have hle : ((D.actWord (w.map Fin.val)).fuseAt i).numLegs () ≤ n :=
      Nat.le_of_eq (Nat.succ_injective
        (((D.actWord (w.map Fin.val)).numLegs_fuseAt (hn ▸ Nat.succ_lt_succ i.2)).trans hn))
    have hsplit : (⟨telescope k D ((i :: w).map Fin.val), telescope_mem k D hD (i :: w)⟩ :
        formalLegsLE k n) =
        ⟨single ((D.actWord (w.map Fin.val)).fuseAt i) 1, single_mem_formalLegsLE hle⟩ +
          ⟨telescope k D (w.map Fin.val), telescope_mem k D hD w⟩ := rfl
    rw [hsplit, map_add, ih, ← externalValue_of_le σ hle, actWord_eq_permLegs,
      apply_fuseAt_permLegs (externalValue σ) D hΦ _ hi, List.map_cons, legPerm, dif_pos hi]
    abel

/-- For a linear map that vanishes on the relations between diagrams with at most `n` legs on a
directed line, the value on the telescoping sum of a word, for a diagram with `n + 1` legs,
depends only on the permutation of the places that the word presents. -/
theorem apply_telescope_eq_of_placePerm_eq (σ : formalLegsLE k n →ₗ[k] M)
    (hσ : ∀ x (hx : x ∈ formalLegsLE k n),
      x ∈ TangleSpace.relators k (fun _ : Unit => SiteKind.interval) → σ ⟨x, hx⟩ = 0)
    (D : TangleDiagram Unit) (hD : D.numLegs () = n + 1) (w w' : List (Fin n))
    (h : placePerm w = placePerm w') :
    σ ⟨telescope k D (w.map Fin.val), telescope_mem k D hD w⟩ =
      σ ⟨telescope k D (w'.map Fin.val), telescope_mem k D hD w'⟩ := by
  obtain ⟨Φ, hΦ⟩ := (respectsBelow_externalValue σ hσ).exists_isPotential rfl D hD.le
  rw [apply_telescope σ D hD hΦ w, apply_telescope σ D hD hΦ w',
    D.legPerm_eq_of_placePerm_eq hD w w' h]

/-- The telescoping sum of a word followed by one letter `i`: the sum of the word for the
diagram with the legs at the places `i` and `i + 1` exchanged, plus the diagram in which these
two legs are merged. -/
theorem telescope_append_singleton (k : Type*) [Field k] (D : TangleDiagram Unit) (u : List ℕ)
    (i : ℕ) :
    telescope k D (u ++ [i]) = telescope k (D.swapAt i) u + single (D.fuseAt i) 1 := by
  induction u with
  | nil => exact (add_zero _).trans (zero_add _).symm
  | cons j u ih =>
    rw [List.cons_append, telescope, ih, actWord_append, telescope, add_assoc]
    rfl

/-- The product of the transpositions of a word followed by one letter. -/
theorem placePerm_append_singleton (w : List (Fin n)) (i : Fin n) :
    placePerm (w ++ [i]) = placePerm w * Equiv.swap i.castSucc i.succ := by
  rw [placePerm, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
  rfl

/-- For a linear map `σ` that vanishes on the relations between diagrams with at most `n` legs
on a directed line, a diagram `D` with `n + 1` legs and words `U π`, `U' π` that present the
permutations `π` of the places: the sum over `π` of the values of `σ` on the telescoping sums of
the words `U' π` for the diagram `U_i D`, with two neighbours exchanged, is the same sum for `D`
and the words `U π`, minus `(n + 1)!` times the value of `σ` on the diagram `S_i D` with the two
neighbours merged. -/
theorem sum_apply_telescope_swapAt (σ : formalLegsLE k n →ₗ[k] M)
    (hσ : ∀ x (hx : x ∈ formalLegsLE k n),
      x ∈ TangleSpace.relators k (fun _ : Unit => SiteKind.interval) → σ ⟨x, hx⟩ = 0)
    (D : TangleDiagram Unit) (hD : D.numLegs () = n + 1) (i : Fin n)
    (U U' : Equiv.Perm (Fin (n + 1)) → List (Fin n)) (hU : ∀ π, placePerm (U π) = π)
    (hU' : ∀ π, placePerm (U' π) = π) :
    ∑ π, σ ⟨telescope k (D.swapAt i) ((U' π).map Fin.val),
        telescope_mem k (D.swapAt i) ((D.numLegs_swapAt i).trans hD) (U' π)⟩ =
      ∑ π, σ ⟨telescope k D ((U π).map Fin.val), telescope_mem k D hD (U π)⟩ -
        (n + 1).factorial •
          σ ⟨single (D.fuseAt i) 1, single_mem_formalLegsLE (numLegs_fuseAt_le hD i)⟩ := by
  have step : ∀ π, σ ⟨telescope k (D.swapAt i) ((U' π).map Fin.val),
      telescope_mem k (D.swapAt i) ((D.numLegs_swapAt i).trans hD) (U' π)⟩ =
      σ ⟨telescope k D ((U (π * Equiv.swap i.castSucc i.succ)).map Fin.val),
        telescope_mem k D hD (U (π * Equiv.swap i.castSucc i.succ))⟩ -
        σ ⟨single (D.fuseAt i) 1, single_mem_formalLegsLE (numLegs_fuseAt_le hD i)⟩ := by
    intro π
    have e : telescope k D ((U' π ++ [i]).map Fin.val) =
        telescope k (D.swapAt i) ((U' π).map Fin.val) + single (D.fuseAt i) 1 := by
      rw [List.map_append]
      exact telescope_append_singleton k D _ _
    have h1 := apply_telescope_eq_of_placePerm_eq σ hσ D hD (U' π ++ [i])
      (U (π * Equiv.swap i.castSucc i.succ))
      (by rw [placePerm_append_singleton, hU', hU])
    rw [eq_sub_iff_add_eq, ← map_add, ← h1]
    exact congrArg σ (Subtype.ext e.symm)
  rw [Finset.sum_congr rfl fun π _ => step π, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i.castSucc i.succ)) _ _ fun π => rfl

/-- Let `τ` be a linear map on the combinations of the diagrams with at most `n + 1` legs that
satisfies the STU relation between diagrams with `n + 1` legs with respect to `σ`: the values of
`τ` on a diagram and on the diagram with two neighbours exchanged differ by the value of `σ` on
the diagram with the two neighbours merged. Then the value of `τ` on the image of a diagram `D`
under a word is its value on `D` minus the value of `σ` on the telescoping sum of the word. -/
theorem apply_actWord_of_stu (σ : formalLegsLE k n →ₗ[k] M)
    (τ : formalLegsLE k (n + 1) →ₗ[k] M)
    (hτ : ∀ (D : TangleDiagram Unit) (h : D.numLegs () = n + 1) (i : Fin n),
      τ ⟨single D 1, single_mem_formalLegsLE h.le⟩ -
          τ ⟨single (D.swapAt i) 1,
            single_mem_formalLegsLE ((D.numLegs_swapAt i).trans h).le⟩ =
        σ ⟨single (D.fuseAt i) 1, single_mem_formalLegsLE (numLegs_fuseAt_le h i)⟩)
    (D : TangleDiagram Unit) (h : D.numLegs () = n + 1) (w : List (Fin n)) :
    τ ⟨single (D.actWord (w.map Fin.val)) 1,
        single_mem_formalLegsLE ((D.numLegs_actWord _).trans h).le⟩ =
      τ ⟨single D 1, single_mem_formalLegsLE h.le⟩ -
        σ ⟨telescope k D (w.map Fin.val), telescope_mem k D h w⟩ := by
  induction w with
  | nil =>
    have h0 : (⟨telescope k D (([] : List (Fin n)).map Fin.val),
        telescope_mem k D h []⟩ : formalLegsLE k n) = 0 := rfl
    rw [h0, map_zero, sub_zero]
    rfl
  | cons i w ih =>
    have hw : (D.actWord (w.map Fin.val)).numLegs () = n + 1 := (D.numLegs_actWord _).trans h
    have hstu := hτ (D.actWord (w.map Fin.val)) hw i
    have hsplit : (⟨telescope k D ((i :: w).map Fin.val), telescope_mem k D h (i :: w)⟩ :
        formalLegsLE k n) =
        ⟨single ((D.actWord (w.map Fin.val)).fuseAt i) 1,
          single_mem_formalLegsLE (numLegs_fuseAt_le hw i)⟩ +
          ⟨telescope k D (w.map Fin.val), telescope_mem k D h w⟩ := rfl
    rw [hsplit, map_add, ← hstu, ih]
    change τ ⟨single ((D.actWord (w.map Fin.val)).swapAt i) 1, _⟩ = _
    abel

end Jacobi

end
