/-
Simplicial groups fill horns, and their universal spaces fill boundaries.
-/
import Canon.Lemmas.HigherCat.Equivariant
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Boundary fillers in the universal space of a simplicial group

A horn in a simplicial group has a filler (Moore's theorem), found by correcting a simplex one
face at a time with degenerate simplices. An entry of a simplex of the universal space is
prescribed by the boundary on all faces but one, so every boundary in the universal space has a
filler.

* `HigherCat.exists_horn_filler_of_grpObj`: horn fillers in a simplicial group.
* `HigherCat.exists_universalSpace_boundary_filler`: boundary fillers in its universal space.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace HigherCat

open homotopyFixedPoints (universalSpace)

variable (G : SSet.{u}) [GrpObj G]

/-- Simplicial operators preserve products of simplices of a simplicial monoid. -/
theorem map_mulApp {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (a b : G.obj n) :
    G.map θ (mulApp G a b) = mulApp G (G.map θ a) (G.map θ b) :=
  (congrArg (fun f => f (a, b)) ((MonObj.mul (X := G)).naturality θ)).symm

/-- The collapse of two adjacent values followed by the face missing one of them fixes every
other value, and fixes the one that the face does not miss. -/
theorem succAbove_predAbove_eq_self {n : ℕ} (m : Fin (n + 1)) {k x : Fin (n + 2)}
    (hk : k = m.castSucc ∨ k = m.succ) (hx : x ≠ k) : k.succAbove (m.predAbove x) = x := by
  rcases hk with rfl | rfl
  · rcases lt_or_gt_of_ne hx with h | h
    · rw [Fin.predAbove_of_le_castSucc _ _ h.le, Fin.succAbove_of_castSucc_lt] <;> simp [h]
    · rw [Fin.predAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_le_castSucc] <;>
        simp only [Fin.succ_pred, Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_pred] at h ⊢
      omega
  · rcases lt_or_gt_of_ne hx with h | h
    · rw [Fin.predAbove_of_le_castSucc _ _ (Fin.le_castSucc_iff.2 h),
        Fin.succAbove_of_castSucc_lt] <;> simp [h]
    · rw [Fin.predAbove_of_castSucc_lt _ _ (m.castSucc_lt_succ.trans h),
        Fin.succAbove_of_le_castSucc] <;>
        simp only [Fin.succ_pred, Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_pred,
          Fin.val_succ] at h ⊢
      omega

variable {n : ℕ} {i : Fin (n + 2)} (y : Fin (n + 2) → G _⦋n⦌)
  (hy : ∀ j k : Fin (n + 2), j ≠ i → k ≠ i → ∀ (p : ℕ) (a b : ⦋p⦌ ⟶ ⦋n⦌),
    a ≫ SimplexCategory.δ j = b ≫ SimplexCategory.δ k →
      (∃ t, (a ≫ SimplexCategory.δ j).toOrderHom t = i) → G.map a.op (y j) = G.map b.op (y k))

include hy in
/-- One step of Moore's filler: a simplex with the prescribed faces on a set `S` is corrected by
a degenerate simplex so that one more face is prescribed. -/
theorem exists_horn_filler_step {S : Set (Fin (n + 2))} (hS : ∀ j ∈ S, j ≠ i) {w : G _⦋n + 1⦌}
    (hw : ∀ j ∈ S, G.map (SimplexCategory.δ j).op w = y j) {k : Fin (n + 2)} (hki : k ≠ i)
    (m : Fin (n + 1)) (hk : k = m.castSucc ∨ k = m.succ)
    (hm : ∀ j ∈ S, j ≠ m.castSucc ∧ j ≠ m.succ) :
    ∃ w' : G _⦋n + 1⦌, G.map (SimplexCategory.δ k).op w' = y k ∧
      ∀ j ∈ S, G.map (SimplexCategory.δ j).op w' = y j := by
  let z : G _⦋n⦌ := mulApp G (invApp G (G.map (SimplexCategory.δ k).op w)) (y k)
  refine ⟨mulApp G w (G.map (SimplexCategory.σ m).op z), ?_, fun j hj => ?_⟩
  · have hid : SimplexCategory.δ k ≫ SimplexCategory.σ m = 𝟙 _ := by
      rcases hk with rfl | rfl
      · exact SimplexCategory.δ_comp_σ_self
      · exact SimplexCategory.δ_comp_σ_succ
    rw [map_mulApp, ← Functor.map_comp_apply, ← op_comp, hid, op_id, Functor.map_id_apply,
      ← mulApp_assoc, mulApp_invApp, oneApp_mulApp]
  · let e : ⦋n⦌ ⟶ ⦋n⦌ := SimplexCategory.δ j ≫ SimplexCategory.σ m
    -- the composite with the face `k` moves only the value that `k` misses, so avoids `j`
    have hv : ∀ t, (e ≫ SimplexCategory.δ k).toOrderHom t =
        k.succAbove (m.predAbove (j.succAbove t)) := fun _ => rfl
    have hne : ∀ t, (e ≫ SimplexCategory.δ k).toOrderHom t ≠ j := fun t => by
      rw [hv]
      by_cases h : j.succAbove t = k
      · intro hc
        rw [h] at hc
        rcases hk with rfl | rfl
        · rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self] at hc
          exact (hm j hj).2 hc.symm
        · rw [Fin.predAbove_succ_self, Fin.succAbove_succ_self] at hc
          exact (hm j hj).1 hc.symm
      · rw [succAbove_predAbove_eq_self m hk h]
        exact Fin.succAbove_ne _ _
    obtain ⟨b, hb⟩ := SimplexCategory.eq_comp_δ_of_not_surjective'
      (e ≫ SimplexCategory.δ k) j hne
    obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq (hS j hj).symm
    have hi : ∃ t, (e ≫ SimplexCategory.δ k).toOrderHom t = i :=
      ⟨t, by rw [hv, ht, succAbove_predAbove_eq_self m hk hki.symm]⟩
    have hface : G.map e.op (G.map (SimplexCategory.δ k).op w) = G.map e.op (y k) := by
      rw [← Functor.map_comp_apply, ← op_comp, hb, op_comp, Functor.map_comp_apply, hw j hj]
      exact (hy k j hki (hS j hj) n e b hb hi).symm
    have hz : G.map e.op z = oneApp G _ := by
      rw [map_mulApp, map_invApp, hface, invApp_mulApp]
    rw [map_mulApp, ← Functor.map_comp_apply, ← op_comp, hz, mulApp_oneApp, hw j hj]

include hy in
/-- **Moore's theorem**: a horn in a simplicial group has a filler. The horn is given by its
faces, required to agree on the simplices through the vertex `i` opposite the missing face. -/
theorem exists_horn_filler_of_grpObj :
    ∃ w : G _⦋n + 1⦌, ∀ j, j ≠ i → G.map (SimplexCategory.δ j).op w = y j := by
  -- the faces before `i`, in increasing order
  have low : ∀ t : ℕ, t ≤ i.val → ∃ w : G _⦋n + 1⦌, ∀ j : Fin (n + 2), j.val < t →
      G.map (SimplexCategory.δ j).op w = y j := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨oneApp G _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro ht
      obtain ⟨w, hw⟩ := ih (by omega)
      have ht' : t < n + 1 := by omega
      obtain ⟨w', hk, hS⟩ := exists_horn_filler_step G y hy
        (S := {j | j.val < t}) (fun j (hj : j.val < t) h => by subst h; omega) hw
        (k := ⟨t, by omega⟩) (fun h => by have := congrArg Fin.val h; simp only at this; omega)
        ⟨t, ht'⟩ (Or.inl rfl)
        (fun j (hj : j.val < t) => by constructor <;> intro h <;> subst h <;> simp at hj)
      exact ⟨w', fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (hS j) fun h => by
        have hj' : j = ⟨t, by omega⟩ := Fin.ext h
        exact hj' ▸ hk⟩
  -- the faces after `i`, in decreasing order
  have high : ∀ d : ℕ, d + i.val ≤ n + 1 → ∃ w : G _⦋n + 1⦌, ∀ j : Fin (n + 2),
      (j.val < i.val ∨ n + 2 ≤ j.val + d) → G.map (SimplexCategory.δ j).op w = y j := by
    intro d
    induction d with
    | zero =>
      intro _
      obtain ⟨w, hw⟩ := low i.val le_rfl
      exact ⟨w, fun j hj => hw j (hj.resolve_right (by omega))⟩
    | succ d ih =>
      intro hd
      obtain ⟨w, hw⟩ := ih (by omega)
      obtain ⟨w', hk, hS⟩ := exists_horn_filler_step G y hy
        (S := {j | j.val < i.val ∨ n + 2 ≤ j.val + d})
        (fun j (hj : j.val < i.val ∨ n + 2 ≤ j.val + d) h => by subst h; omega) hw
        (k := ⟨n + 1 - d, by omega⟩)
        (fun h => by have := congrArg Fin.val h; simp only at this; omega)
        ⟨n - d, by omega⟩ (Or.inr (Fin.ext (by simp only [Fin.succ_mk]; omega)))
        (fun j (hj : j.val < i.val ∨ n + 2 ≤ j.val + d) => by
          constructor <;> intro h <;> subst h <;>
            simp only [Fin.castSucc_mk, Fin.succ_mk] at hj <;> omega)
      refine ⟨w', fun j hj => ?_⟩
      by_cases h : j.val = n + 1 - d
      · have hj' : j = ⟨n + 1 - d, by omega⟩ := Fin.ext h
        exact hj' ▸ hk
      · exact hS j (hj.imp id fun h' => by omega)
  obtain ⟨w, hw⟩ := high (n + 1 - i.val) (by omega)
  refine ⟨w, fun j hj => hw j ?_⟩
  have : j.val ≠ i.val := fun h => hj (Fin.ext h)
  omega

/-- Every boundary of a simplex in the universal space of a simplicial group has a filler. -/
theorem exists_universalSpace_boundary_filler (n : ℕ)
    (f : (∂Δ[n] : SSet.{u}) ⟶ universalSpace G) :
    ∃ g : Δ[n] ⟶ universalSpace G, ∂Δ[n].ι ≫ g = f := by
  obtain _ | n := n
  · refine ⟨SSet.yonedaEquiv.symm fun _ => oneApp G _, ?_⟩
    refine NatTrans.ext (funext fun c => ?_)
    ext s
    have hs := s.2
    simp only [SSet.boundary_zero] at hs
    exact hs.elim
  let x : Fin (n + 2) → (universalSpace G) _⦋n⦌ := fun j =>
    SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)
  have hx : ∀ (j k : Fin (n + 2)) (p : ℕ) (a b : ⦋p⦌ ⟶ ⦋n⦌),
      a ≫ SimplexCategory.δ j = b ≫ SimplexCategory.δ k →
        (universalSpace G).map a.op (x j) = (universalSpace G).map b.op (x k) := by
    intro j k p a b h
    have hf : SSet.stdSimplex.map a ≫ SSet.boundary.ι.{u} j =
        SSet.stdSimplex.map b ≫ SSet.boundary.ι.{u} k := by
      rw [← cancel_mono (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι, Category.assoc,
        Category.assoc, SSet.boundary.ι_ι, SSet.boundary.ι_ι]
      exact (SSet.stdSimplex.{u}.map_comp _ _).symm.trans
        ((congrArg (SSet.stdSimplex.{u}.map) h).trans (SSet.stdSimplex.{u}.map_comp _ _))
    have hc := congrArg (fun φ => SSet.yonedaEquiv (φ ≫ f)) hf
    simpa only [x, Category.assoc, SSet.yonedaEquiv_naturality] using hc
  -- the entry at the vertex `v` of the `k`-th prescribed face, for `k ≠ v`
  have hentry : ∀ v : Fin (n + 2), ∃ w : G _⦋n + 1⦌, ∀ (k : Fin (n + 2)) (t : Fin (n + 1)),
      k.succAbove t = v → G.map (SimplexCategory.δ k).op w = x k t := by
    intro v
    let y : Fin (n + 2) → G _⦋n⦌ := fun k =>
      if h : v ≠ k then x k (Fin.exists_succAbove_eq h).choose else oneApp G _
    have hyt : ∀ k t, k.succAbove t = v → y k = x k t := fun k t ht => by
      have h : v ≠ k := ht ▸ Fin.succAbove_ne k t
      simp only [y, dif_pos h]
      exact congrArg (x k) (Fin.succAbove_right_injective
        ((Fin.exists_succAbove_eq h).choose_spec.trans ht.symm))
    obtain ⟨w, hw⟩ := exists_horn_filler_of_grpObj G (i := v) y (by
      rintro j k - - p a b h ⟨t, ht⟩
      rw [hyt j (a.toOrderHom t) ht,
        hyt k (b.toOrderHom t) ((congrArg (fun φ => φ.toOrderHom t) h).symm.trans ht)]
      exact congrFun (hx j k p a b h) t)
    exact ⟨w, fun k t ht => (hw k (ht ▸ (Fin.succAbove_ne k t).symm)).trans (hyt k t ht)⟩
  choose w hw using hentry
  let w' : (universalSpace G) _⦋n + 1⦌ := w
  refine ⟨SSet.yonedaEquiv.symm w', SSet.boundary.hom_ext fun k => ?_⟩
  apply SSet.yonedaEquiv.injective
  refine Eq.trans ?_ (funext fun t => hw (k.succAbove t) k t rfl :
    (universalSpace G).map (SimplexCategory.δ k).op w' = x k)
  rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp]
  exact congrArg _ (Equiv.apply_symm_apply _ w')

end HigherCat
