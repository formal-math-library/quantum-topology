import Canon.Lemmas.TensorCat.JordanHolderSeries

/-!
# Continuing a Jordan–Hölder series by one step

Let `i : Y ⟶ X` be a subobject with simple quotient `X / Y`. A Jordan–Hölder series of `Y`, followed
by `X`, is a Jordan–Hölder series of `X`; its quotients are those of the series of `Y` and `X / Y`.

## Main definitions and results

* `Published3.JordanHolder.snoc i t`: the series `t` of `Y` followed by `X`.
* `Published3.JordanHolder.nonempty_snoc_last`: its last quotient is `X / Y`.
* `Published3.JordanHolder.nonempty_snoc_castSucc`: the others are those of `t`.
-/

namespace Published3.JordanHolder

open CategoryTheory CategoryTheory.Limits TensorCat

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : C}

/-- For subobjects `A' ≤ B'` of a subobject `i : Y ⟶ X` the quotient `B' / A'` is the same in `Y`
and in `X`. -/
theorem nonempty_cokernel_iso (i : Y ⟶ X) [Mono i] {A B : Subobject X} (h : A ≤ B)
    {A' B' : Subobject Y} (h' : A' ≤ B') (hA : A = Subobject.mk (A'.arrow ≫ i))
    (hB : B = Subobject.mk (B'.arrow ≫ i)) :
    Nonempty (cokernel (Subobject.ofLE A B h) ≅ cokernel (Subobject.ofLE A' B' h')) := by
  subst hA hB
  refine ⟨cokernel.mapIso _ _ (Subobject.underlyingIso _) (Subobject.underlyingIso _) ?_⟩
  rw [← cancel_mono (B'.arrow ≫ i)]
  simp

/-- The quotient of `X` by the subobject `i : Y ⟶ X` is the cokernel of `i`. -/
theorem nonempty_cokernel_iso_top (i : Y ⟶ X) [Mono i] {A B : Subobject X} (h : A ≤ B)
    (hA : A = Subobject.mk ((⊤ : Subobject Y).arrow ≫ i)) (hB : B = ⊤) :
    Nonempty (cokernel (Subobject.ofLE A B h) ≅ cokernel i) := by
  have hA' : A = Subobject.mk i :=
    hA.trans (Subobject.mk_eq_mk_of_comm _ _ (asIso (⊤ : Subobject Y).arrow) rfl)
  subst hA' hB
  exact ⟨cokernel.mapIso _ _ (Subobject.underlyingIso _) (asIso (⊤ : Subobject X).arrow) (by simp)⟩

/-- A series of a subobject `i : Y ⟶ X` with simple quotient `X / Y`, continued by `X`. -/
noncomputable def snoc (i : Y ⟶ X) [Mono i] [Simple (cokernel i)] (t : JordanHolderSeries Y) :
    JordanHolderSeries X where
  length := t.length + 1
  sub := Fin.snoc (α := fun _ => Subobject X) (fun j => Subobject.mk ((t.sub j).arrow ≫ i)) ⊤
  sub_zero := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc, t.sub_zero]
    exact (Subobject.mk_eq_bot_iff_zero).2 (by simp)
  sub_last := Fin.snoc_last _ _
  le_succ j := by
    induction j using Fin.lastCases with
    | last => rw [Fin.succ_last, Fin.snoc_last]; exact le_top
    | cast j =>
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact Subobject.mk_le_mk_of_comm (Subobject.ofLE _ _ (t.le_succ j)) (by simp)
  simple_cokernel j := by
    induction j using Fin.lastCases with
    | last =>
      refine Simple.of_iso (nonempty_cokernel_iso_top i _ ?_ ?_).some
      · rw [Fin.snoc_castSucc, t.sub_last]
      · rw [Fin.succ_last, Fin.snoc_last]
    | cast j =>
      have := t.simple_cokernel j
      refine Simple.of_iso (nonempty_cokernel_iso i _ (t.le_succ j) ?_ ?_).some
      · rw [Fin.snoc_castSucc]
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc]

/-- The continued series has the same subobjects below `X`. -/
theorem snoc_sub_castSucc (i : Y ⟶ X) [Mono i] [Simple (cokernel i)] (t : JordanHolderSeries Y)
    (j : Fin (t.length + 1)) :
    (snoc i t).sub j.castSucc = Subobject.mk ((t.sub j).arrow ≫ i) :=
  Fin.snoc_castSucc (α := fun _ => Subobject X) ⊤ (fun j => Subobject.mk ((t.sub j).arrow ≫ i)) j

/-- The last quotient of the continued series is `X / Y`. -/
theorem nonempty_snoc_last (i : Y ⟶ X) [Mono i] [Simple (cokernel i)] (t : JordanHolderSeries Y)
    (k : Fin (t.length + 1)) (hk : k = Fin.last t.length) :
    Nonempty (cokernel (Subobject.ofLE _ _ ((snoc i t).le_succ k)) ≅ cokernel i) := by
  subst hk
  exact nonempty_cokernel_iso_top i _ ((snoc_sub_castSucc i t _).trans (by rw [t.sub_last]))
    (snoc i t).sub_last

/-- The other quotients of the continued series are those of the series of `Y`. -/
theorem nonempty_snoc_castSucc (i : Y ⟶ X) [Mono i] [Simple (cokernel i)] (t : JordanHolderSeries Y)
    (k : Fin (t.length + 1)) (j : Fin t.length) (hk : k = j.castSucc) :
    Nonempty (cokernel (Subobject.ofLE _ _ ((snoc i t).le_succ k)) ≅
      cokernel (Subobject.ofLE _ _ (t.le_succ j))) := by
  subst hk
  exact nonempty_cokernel_iso i _ (t.le_succ j) (snoc_sub_castSucc i t j.castSucc)
    (snoc_sub_castSucc i t j.succ)

end Published3.JordanHolder
