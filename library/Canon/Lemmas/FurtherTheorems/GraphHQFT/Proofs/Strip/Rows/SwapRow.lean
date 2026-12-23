/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.IsRowWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Numbers

/-!
# The other diagonal on both sides of a strip

Two triangles of a row make a quadrilateral, on both sides of a strip.  An invariant weight of rows
gives the same state sum with the other diagonals.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.swapRow`: the region with the other diagonals.

## Main results

* `FurtherTheorems.GraphHQFT.Region.isRegular_swapRow`: it is regular.
* `FurtherTheorems.GraphHQFT.Region.sum_swapRow`: its state sum.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT.StateSum DefectTQFT
  FieldTheoryResults.DeltaSurface
open FurtherTheory.GraphHQFT (Step IsRowWeight)

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

section

variable {J H : Type*} {row : H → List (Bool × (Bool → J))} {h : H}
  {l l' : List (Bool × (Bool → J))} {i j : Bool → J} {b b' : Bool} (hr : IsRows row)
  (e : row h = l ++ (b, i) :: (b', j) :: l')

include hr e

/-- The triangles of a quadrilateral are different, on both sides of a strip. -/
theorem IsRows.pair_ne : i true ≠ i false ∧ j true ≠ j false ∧ ∀ o o', i o ≠ j o' := by
  have H := hr.nodup h
  rw [e, List.flatMap_append, List.flatMap_cons, List.flatMap_cons] at H
  have H := (List.nodup_append.1 H).2.1
  simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or] at H
  refine ⟨H.1.1, H.2.2.1.1, ?_⟩
  rintro (_ | _) (_ | _)
  exacts [H.2.1.2.1, H.2.1.1, H.1.2.2.1, H.1.2.1]

/-- The other triangles of the rows are not in the quadrilateral. -/
theorem IsRows.ne_pair {h' : H} {t : Bool × (Bool → J)} (ht : t ∈ row h')
    (ht' : h' = h → t ∈ l ∨ t ∈ l') (o o' : Bool) : t.2 o ≠ i o' ∧ t.2 o ≠ j o' := by
  by_cases hh : h' = h
  · subst hh
    have H := hr.nodup h'
    rw [e, List.flatMap_append, List.flatMap_cons, List.flatMap_cons] at H
    have mem : ∀ o (t : Bool × (Bool → J)), t.2 o ∈ [t.2 true, t.2 false] := by
      rintro (_ | _) t <;> simp
    rcases ht' rfl with ht' | ht'
    · have H := (List.nodup_append.1 H).2.2 _ (List.mem_flatMap.2 ⟨t, ht', mem o t⟩)
      exact ⟨H _ (List.mem_append_left _ (mem o' (b, i))),
        H _ (List.mem_append_right _ (List.mem_append_left _ (mem o' (b', j))))⟩
    · have H := (List.nodup_append.1 H).2.1
      have hm : t.2 o ∈ l'.flatMap fun t => [t.2 true, t.2 false] :=
        List.mem_flatMap.2 ⟨t, ht', mem o t⟩
      exact ⟨((List.nodup_append.1 H).2.2 _ (mem o' (b, i)) _ (List.mem_append_right _ hm)).symm,
        ((List.nodup_append.1 (List.nodup_append.1 H).2.1).2.2 _ (mem o' (b', j)) _ hm).symm⟩
  · exact ⟨hr.ne hh t ht (b, i) (by simp [e]) o o', hr.ne hh t ht (b', j) (by simp [e]) o o'⟩

end

namespace Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {H : Type*} {row : H → List (Bool × (Bool → P.Index))}
  {h : H} {l l' : List (Bool × (Bool → P.Index))} {i j : Bool → P.Index} {w : Bool → Slant}
  {flat : Bool → C(stdSimplex ℝ (Fin 4), P.around.W)}

variable (P) in
/-- **The region with the other diagonal on both sides** of a strip. -/
def swapRow (i j : Bool → P.Index) (flat : Bool → C(stdSimplex ℝ (Fin 4), P.around.W)) :
    Region X x :=
  (P.swap (i true) (j true) (flat true)).swap (i false) (j false) (flat false)

section

variable (hP : P.IsRegular) (hr : IsRows row) (e : row h = l ++ (true, i) :: (false, j) :: l')
  (hf : ∀ o, P.IsFlatOn (w o) (flat o) (i o) (j o))

include hr e hf in
/-- The quadrilateral on the other side stays. -/
theorem isFlatOn_swap : (P.swap (i true) (j true) (flat true)).IsFlatOn (w false) (flat false)
    (i false) (j false) := by
  obtain ⟨h₁, h₂, h₃⟩ := hr.pair_ne e
  exact ⟨(hf false).pos_iff, (hf false).flat_eq_iff,
    (swap_of_ne h₁.symm (h₃ _ _)).trans (hf false).face_fst,
    (swap_of_ne (h₃ _ _).symm h₂.symm).trans (hf false).face_snd⟩

include hP hr e hf

theorem isRegular_swapRow : (P.swapRow i j flat).IsRegular :=
  isRegular_swap (isRegular_swap hP (hf true)) (isFlatOn_swap hr e hf)

/-- The triangles of the rows keep their signs. -/
theorem isOutgoing_swapRow (hb : ∀ h, ∀ t ∈ row h, ∀ o, P.IsOutgoing φ (t.2 o) !o) :
    ∀ h, ∀ t ∈ row h, ∀ o, (P.swapRow i j flat).IsOutgoing φ (t.2 o) !o := by
  obtain ⟨h₁, h₂, h₃⟩ := hr.pair_ne e
  have hi : ∀ o, P.IsOutgoing φ (i o) !o := hb h (true, i) (by simp [e])
  have hP₁ := isRegular_swap hP (hf true)
  have hf₁ := isFlatOn_swap hr e hf
  have ht := isOutgoing_swap hP (hf true) (hi true)
  have ht' := isOutgoing_swap hP₁ hf₁
    (isOutgoing_swap_of_ne hP (hf true) h₁.symm (h₃ _ _) (hi false))
  intro h' t hm o
  by_cases hh : h' = h → t ∈ l ∨ t ∈ l'
  · have hn := hr.ne_pair e hm hh o
    exact isOutgoing_swap_of_ne hP₁ hf₁ (hn false).1 (hn false).2
      (isOutgoing_swap_of_ne hP (hf true) (hn true).1 (hn true).2 (hb h' t hm o))
  · obtain ⟨rfl, hl⟩ := Classical.not_imp.1 hh
    rw [e, List.mem_append, List.mem_cons, List.mem_cons] at hm
    have hm : t = (true, i) ∨ t = (false, j) := by tauto
    rcases hm with rfl | rfl <;> cases o
    exacts [ht'.1, isOutgoing_swap_of_ne hP₁ hf₁ h₁ (h₃ _ _) ht.1, ht'.2,
      isOutgoing_swap_of_ne hP₁ hf₁ (h₃ _ _).symm h₂ ht.2]

end

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ}

open scoped Classical in
/-- **The value before an exchange of diagonals**: a sum over the labels of the new diagonal and the
states of the new triangles, for the sign `b` of the quadrilateral. -/
def swapValue {J : Type*} (b : Bool) (i j : J) (Ψ : (J → Fin 3 → R.Label) → (J → ℕ) → k)
    (L : J → Fin 3 → R.Label) (s : J → ℕ) : k :=
  ∑ z ∈ R.labelsOfDegree ((L i 0).1 * (L j 0).1), R.weight z *
    ∑ n ∈ Finset.range (R.rank z (L i 1) (L j 2)), ∑ n' ∈ Finset.range (R.rank (L i 0) z (L j 0)),
      (if b then R.gn else R.gp) (L j 2) (L i 2) (L j 0) (L i 0) z (L i 1) n' (s i) n (s j) *
        Ψ (update (update L i ![z, L i 1, L j 2]) j ![L i 0, z, L j 0]) (update (update s i n) j n')

/-- The state sum with the other diagonal, by labels and states only. -/
theorem sum_swap_eq_swapValue [Nonempty R.Label] (hP : P.IsRegular) (hγ : γ.IsGFusion k)
    (hd : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {w : Slant}
    {flat : C(stdSimplex ℝ (Fin 4), P.around.W)} {i j : P.Index} (h : P.IsFlatOn w flat i j)
    {b : Bool} (hb : P.IsOutgoing φ i b) (Ψ : (P.Index → Fin 3 → R.Label) → (P.Index → ℕ) → k) :
    (P.swap i j flat).sum φ R
        (fun χ s => Ψ ((P.swap i j flat).sides χ) ((P.swap i j flat).middles s)) =
      P.sum φ R fun χ s => swapValue b i j Ψ (P.sides χ) (P.middles s) := by
  choose δ hδ using hP.exists_isSideDegree φ
  refine (sum_swap hP hγ hd h hb (hδ i 0) (hδ j 0) Ψ).trans
    (hP.isProper.sum_congr hδ fun χ s hχ _ => ?_)
  have e : ∀ i, (P.sides χ i 0).1 = δ i 0 := fun i => R.mem_labelsOfDegree.1 (hχ i 0)
  simp only [swapValue, e]

/-- **The other diagonal on both sides of a strip.** -/
theorem sum_swapRow [DecidableEq H] [Nonempty R.Label] {K : (H → List (Step R.Label)) → k}
    (hP : P.IsRegular) (hγ : γ.IsGFusion k) (hd : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hK : IsRowWeight R K) (hr : IsRows row) (e : row h = l ++ (true, i) :: (false, j) :: l')
    (hf : ∀ o, P.IsFlatOn (w o) (flat o) (i o) (j o))
    (hb : ∀ h, ∀ t ∈ row h, ∀ o, P.IsOutgoing φ (t.2 o) !o)
    (h₀ : P.face (i true) (sideMiddlePoint 0) = P.face (i false) (sideMiddlePoint 0))
    (h₂ : P.face (j true) (sideMiddlePoint 2) = P.face (j false) (sideMiddlePoint 2))
    (hl : ∀ t ∈ l.getLast?, ∀ o, P.face (t.2 o) (sideMiddlePoint (bif t.1 then 2 else 0)) =
      P.face (i o) (sideMiddlePoint 1)) :
    (P.swapRow i j flat).sum φ R ((P.swapRow i j flat).rowWeight K
      (update row h (l ++ (false, i) :: (true, j) :: l'))) = P.sum φ R (P.rowWeight K row) := by
  obtain rfl : ‹DecidableEq H› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  obtain ⟨g₁, g₂, g₃⟩ := hr.pair_ne e
  have hi : ∀ o, P.IsOutgoing φ (i o) !o := hb h (true, i) (by simp [e])
  let f (L : P.Index → Fin 3 → R.Label) (s : P.Index → ℕ) (t : Bool × (Bool → P.Index)) :
    Step R.Label := ⟨t.1, fun o => L (t.2 o), fun o => s (t.2 o)⟩
  let Ψ : (P.Index → Fin 3 → R.Label) → (P.Index → ℕ) → k := fun L s =>
    K fun h' => (update row h (l ++ (false, i) :: (true, j) :: l') h').map (f L s)
  refine (sum_swap_eq_swapValue (isRegular_swap hP (hf true)) hγ hd (isFlatOn_swap hr e hf)
    (isOutgoing_swap_of_ne hP (hf true) g₁.symm (g₃ _ _) (hi false)) Ψ).trans
      ((sum_swap_eq_swapValue hP hγ hd (hf true) (hi true)
        (swapValue (!false) (i false) (j false) Ψ)).trans
          (congrArg (P.sum φ R) (funext₂ fun χ s => ?_)))
  set L := P.sides χ
  set σ := P.middles s
  have e₀ : L (i false) 0 = L (i true) 0 := congrArg χ h₀.symm
  have e₁ : ∀ o, L (j o) 1 = L (i o) 2 := fun o => congrArg χ (by
    rw [(hf o).face_fst, (hf o).face_snd]
    refine congrArg (flat o) ?_
    rw [tetraSide_sideMiddlePoint, tetraSide_sideMiddlePoint]
    rfl)
  have e₂ : L (j false) 2 = L (j true) 2 := congrArg χ h₂.symm
  set r : H → List (Step R.Label) := fun h' => (row h').map (f L σ)
  have hrow : update r h (l.map (f L σ) ++
      ⟨true, fun o => ![L (i true) 0, L (i o) 1, L (i o) 2], fun o => σ (i o)⟩ ::
        ⟨false, fun o => ![L (j o) 0, L (i o) 2, L (j true) 2], fun o => σ (j o)⟩ ::
          l'.map (f L σ)) = r := by
    refine Eq.trans (congrArg (update r h) ?_) (update_eq_self h r)
    show _ = (row h).map _
    rw [e, List.map_append, List.map_cons, List.map_cons]
    refine congrArg _ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl))
    · refine congrArg₂ (Step.mk true) (funext fun o => funext fun m => ?_) rfl
      fin_cases m
      · cases o
        exacts [e₀.symm, rfl]
      · rfl
      · rfl
    · refine congrArg₂ (Step.mk false) (funext fun o => funext fun m => ?_) rfl
      fin_cases m
      · rfl
      · exact (e₁ o).symm
      · cases o
        exacts [e₂.symm, rfl]
  refine Eq.trans ?_ (congrArg K hrow)
  refine Eq.trans ?_ (hK.swap r h _ _ (L (i true) 0) (L (j true) 2) (fun o => L (j o) 0)
    (fun o => L (i o) 1) (fun o => L (i o) 2) (fun o => σ (i o)) (fun o => σ (j o)) ?_).symm
  · refine Finset.sum_congr rfl fun z _ => congrArg (R.weight z * ·) (Finset.sum_congr rfl
      fun n _ => Finset.sum_congr rfl fun n' _ => congrArg (_ * ·) ?_)
    set L₁ := update (update L (i true) ![z, L (i true) 1, L (j true) 2]) (j true)
      ![L (i true) 0, z, L (j true) 0]
    set σ₁ := update (update σ (i true) n) (j true) n'
    have a₁ : ∀ {m}, m ≠ i true → m ≠ j true → L₁ m = L m := fun h h' =>
      (update_of_ne h' _ _).trans (update_of_ne h _ _)
    have a₂ : ∀ {m}, m ≠ i true → m ≠ j true → σ₁ m = σ m := fun h h' =>
      (update_of_ne h' _ _).trans (update_of_ne h _ _)
    rw [swapValue, a₁ g₁.symm (g₃ _ _), a₁ (g₃ _ _).symm g₂.symm, a₂ g₁.symm (g₃ _ _),
      a₂ (g₃ _ _).symm g₂.symm, e₀, e₂]
    refine Finset.sum_congr rfl fun z' _ => congrArg (R.weight z' * ·) (Finset.sum_congr rfl
      fun m _ => Finset.sum_congr rfl fun m' _ => congrArg (_ * ·) (congrArg K ?_))
    set L₂ := update (update L₁ (i false) ![z', L (i false) 1, L (j true) 2]) (j false)
      ![L (i true) 0, z', L (j false) 0]
    set σ₂ := update (update σ₁ (i false) m) (j false) m'
    have a₃ : ∀ {h' t}, t ∈ row h' → (h' = h → t ∈ l ∨ t ∈ l') → f L₂ σ₂ t = f L σ t :=
      fun {h' t} ht ht' => by
        have hn := hr.ne_pair e ht ht'
        exact congrArg₂ (Step.mk t.1)
          (funext fun o => (update_of_ne (hn o false).2 _ _).trans
            ((update_of_ne (hn o false).1 _ _).trans (a₁ (hn o true).1 (hn o true).2)))
          (funext fun o => (update_of_ne (hn o false).2 _ _).trans
            ((update_of_ne (hn o false).1 _ _).trans (a₂ (hn o true).1 (hn o true).2)))
    funext h'
    by_cases hh : h' = h
    · subst hh
      rw [update_self, update_self, List.map_append, List.map_cons, List.map_cons]
      refine congrArg₂ (· ++ ·) (List.map_congr_left fun t ht => a₃ (h' := h') (by simp [e, ht])
        fun _ => .inl ht) (congrArg₂ List.cons (congrArg₂ (Step.mk false) (funext fun o => ?_)
          (funext fun o => ?_)) (congrArg₂ List.cons (congrArg₂ (Step.mk true)
            (funext fun o => ?_) (funext fun o => ?_)) (List.map_congr_left fun t ht =>
              a₃ (h' := h') (by simp [e, ht]) fun _ => .inr ht)))
      · cases o
        exacts [(update_of_ne (g₃ _ _) _ _).trans (update_self ..),
          (update_of_ne (g₃ _ _) _ _).trans ((update_of_ne g₁ _ _).trans
            ((update_of_ne (g₃ _ _) _ _).trans (update_self ..)))]
      · cases o
        exacts [(update_of_ne (g₃ _ _) _ _).trans (update_self ..),
          (update_of_ne (g₃ _ _) _ _).trans ((update_of_ne g₁ _ _).trans
            ((update_of_ne (g₃ _ _) _ _).trans (update_self ..)))]
      · cases o
        exacts [update_self .., (update_of_ne g₂ _ _).trans
          ((update_of_ne (g₃ _ _).symm _ _).trans (update_self ..))]
      · cases o
        exacts [update_self .., (update_of_ne g₂ _ _).trans
          ((update_of_ne (g₃ _ _).symm _ _).trans (update_self ..))]
    · rw [update_of_ne hh, update_of_ne hh]
      exact List.map_congr_left fun t ht => a₃ ht fun h => absurd h hh
  · intro t ht o
    rw [List.getLast?_map, Option.mem_map] at ht
    obtain ⟨t, ht, rfl⟩ := ht
    exact congrArg χ (hl t ht o)

end Region

end FurtherTheorems.GraphHQFT

end
