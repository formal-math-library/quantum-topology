/-
Loops acting on the forms on frames.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.Frames

/-!
# Loops acting on forms on frames

A linear map of the vectors of Laurent series, which lowers orders by a bounded amount and whose
trace vanishes in every power, acts on the forms on frames as a derivation: it is applied to one
vector of the frame at a time, and far out in the standard part the terms cancel.

## Main definitions

* `LaszloTheta.IsLoopMap`: the linear maps which act.
* `LaszloTheta.frameAction`: the action.

## Main results

* `LaszloTheta.frameAction_apply`: the action as a finite sum.
-/

noncomputable section

open Function

namespace LaszloTheta

variable {b : Type*} [Fintype b] [DecidableEq b]

/-- The linear map lowers orders by at most `q`, and its trace vanishes in every power. -/
structure IsLoopMap (q : ℕ) (X : (b → LaurentSeries ℂ) →ₗ[ℂ] (b → LaurentSeries ℂ)) : Prop where
  map_mem : ∀ n : ℤ, ∀ v ∈ regularSeries b n, X v ∈ regularSeries b (n - q)
  sum_eq_zero : ∀ j : ℕ, ∑ c, coordinate (j, c) (X (standardFrame (j, c))) = 0

variable {q : ℕ} {X : (b → LaurentSeries ℂ) →ₗ[ℂ] (b → LaurentSeries ℂ)}

/-- The sum of the values of an alternating map on a frame where the linear map `X` is applied to
one vector of a window. -/
def windowSum (X : (b → LaurentSeries ℂ) →ₗ[ℂ] (b → LaurentSeries ℂ)) (m : ℕ)
    (α : (b → LaurentSeries ℂ) [⋀^ℕ × b]→ₗ[ℂ] ℂ) :
    MultilinearMap ℂ (fun _ : ℕ × b => b → LaurentSeries ℂ) ℂ :=
  ∑ k ∈ window b m, α.toMultilinearMap.compLinearMap fun i => if i = k then X else LinearMap.id

theorem windowSum_apply (m : ℕ) (α : (b → LaurentSeries ℂ) [⋀^ℕ × b]→ₗ[ℂ] ℂ)
    (u : ℕ × b → b → LaurentSeries ℂ) :
    windowSum X m α u = ∑ k ∈ window b m, α (update u k (X (u k))) := by
  rw [windowSum, sum_apply]
  refine Finset.sum_congr rfl fun k _ => congrArg α (funext fun i => ?_)
  rcases eq_or_ne i k with rfl | h
  · simp
  · simp [h]

/-- Far out the terms of one power cancel. -/
theorem sum_update_eq_zero (hX : IsLoopMap q X) {α : (b → LaurentSeries ℂ) [⋀^ℕ × b]→ₗ[ℂ] ℂ}
    (hα : α ∈ frameForms b) {u : ℕ × b → b → LaurentSeries ℂ} {n : ℕ} (hu : IsStandardFrom n u)
    {j : ℕ} (hj : n + q ≤ j) : ∑ c, α (update u (j, c) (X (u (j, c)))) = 0 := by
  have key : ∀ c, α (update u (j, c) (X (u (j, c)))) =
      coordinate (j, c) (X (standardFrame (j, c))) * α u := fun c => by
    rw [hu (j, c) (by simp only; omega)]
    refine frameForms_update_of_mem hα hu ?_ _
    have h := hX.map_mem j _ (standardFrame_mem (b := b) (k := (j, c)) le_rfl)
    exact fun i k hk => h i k (by omega)
  rw [Finset.sum_congr rfl fun c _ => key c, ← Finset.sum_mul, hX.sum_eq_zero, zero_mul]

/-- The sum over all places, one power at a time. -/
def actionValue (X : (b → LaurentSeries ℂ) →ₗ[ℂ] (b → LaurentSeries ℂ))
    (α : (b → LaurentSeries ℂ) [⋀^ℕ × b]→ₗ[ℂ] ℂ) (u : ℕ × b → b → LaurentSeries ℂ) : ℂ :=
  ∑ᶠ j : ℕ, ∑ c, α (update u (j, c) (X (u (j, c))))

theorem actionValue_eq (hX : IsLoopMap q X) {α : (b → LaurentSeries ℂ) [⋀^ℕ × b]→ₗ[ℂ] ℂ}
    (hα : α ∈ frameForms b) {u : ℕ × b → b → LaurentSeries ℂ} {n : ℕ} (hu : IsStandardFrom n u)
    {m : ℕ} (hm : n + q ≤ m) : actionValue X α u = windowSum X m α u := by
  rw [actionValue, windowSum_apply, window, Finset.sum_product]
  refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hj (sum_update_eq_zero hX hα hu (hm.trans (not_lt.1 h)))

/-- All terms vanish on a family which is not standard from any power on. -/
theorem update_eq_zero {α : (b → LaurentSeries ℂ) [⋀^ℕ × b]→ₗ[ℂ] ℂ} (hα : α ∈ frameForms b)
    {u : ℕ × b → b → LaurentSeries ℂ} (hu : ∀ n, ¬IsStandardFrom n u) (k : ℕ × b) :
    α (update u k (X (u k))) = 0 :=
  hα.1 _ fun n hn => by
    obtain ⟨m, -, hm⟩ := exists_isStandardFrom_update ⟨n, hn⟩
    exact hu m (by simpa using hm (u k))

/-- For every family the sums over large windows agree. -/
theorem exists_actionValue_eq (hX : IsLoopMap q X) {α : (b → LaurentSeries ℂ) [⋀^ℕ × b]→ₗ[ℂ] ℂ}
    (hα : α ∈ frameForms b) (u : ℕ × b → b → LaurentSeries ℂ) :
    ∃ n, ∀ m, n ≤ m → actionValue X α u = windowSum X m α u := by
  by_cases h : ∃ n, IsStandardFrom n u
  · obtain ⟨n, hn⟩ := h
    exact ⟨n + q, fun m hm => actionValue_eq hX hα hn hm⟩
  · have key := update_eq_zero (X := X) hα fun n hn => h ⟨n, hn⟩
    refine ⟨0, fun m _ => ?_⟩
    rw [windowSum_apply, Finset.sum_eq_zero fun k _ => key k, actionValue]
    simp only [key, Finset.sum_const_zero, finsum_zero]

/-- The action of a linear map on a form, as an alternating map. -/
def actionForm (hX : IsLoopMap q X) {α : (b → LaurentSeries ℂ) [⋀^ℕ × b]→ₗ[ℂ] ℂ}
    (hα : α ∈ frameForms b) : (b → LaurentSeries ℂ) [⋀^ℕ × b]→ₗ[ℂ] ℂ where
  toMultilinearMap := MultilinearMap.mk' (actionValue X α)
    (fun u k x y => by
      obtain ⟨n₁, h₁⟩ := exists_actionValue_eq hX hα (update u k (x + y))
      obtain ⟨n₂, h₂⟩ := exists_actionValue_eq hX hα (update u k x)
      obtain ⟨n₃, h₃⟩ := exists_actionValue_eq hX hα (update u k y)
      rw [h₁ (n₁ + n₂ + n₃) (by omega), h₂ (n₁ + n₂ + n₃) (by omega), h₃ (n₁ + n₂ + n₃) (by omega),
        MultilinearMap.map_update_add])
    (fun u k c x => by
      obtain ⟨n₁, h₁⟩ := exists_actionValue_eq hX hα (update u k (c • x))
      obtain ⟨n₂, h₂⟩ := exists_actionValue_eq hX hα (update u k x)
      rw [h₁ (n₁ + n₂) (by omega), h₂ (n₁ + n₂) (by omega), MultilinearMap.map_update_smul])
  map_eq_zero_of_eq' := by
    intro u i j hij hne
    obtain ⟨n, hn⟩ := exists_actionValue_eq hX hα u
    have hi : i ∈ window b (n + i.1 + j.1 + 1) := mem_window.2 (by omega)
    have hj : j ∈ window b (n + i.1 + j.1 + 1) := mem_window.2 (by omega)
    change actionValue X α u = 0
    rw [hn (n + i.1 + j.1 + 1) (by omega), windowSum_apply, Finset.sum_eq_add_of_mem i j hi hj hne]
    · have hswap : update u j (X (u j)) = update u i (X (u i)) ∘ Equiv.swap i j := by
        funext l
        rcases eq_or_ne l i with rfl | hli
        · rw [comp_apply, Equiv.swap_apply_left, update_of_ne hne, update_of_ne hne.symm, hij]
        · rcases eq_or_ne l j with rfl | hlj
          · rw [comp_apply, Equiv.swap_apply_right, update_self, update_self, hij]
          · rw [comp_apply, Equiv.swap_apply_of_ne_of_ne hli hlj, update_of_ne hlj,
              update_of_ne hli]
      rw [hswap, α.map_swap _ hne, add_neg_cancel]
    · rintro l - ⟨hli, hlj⟩
      exact α.map_eq_zero_of_eq _ (by rw [update_of_ne hli.symm, update_of_ne hlj.symm, hij]) hne

theorem actionForm_apply (hX : IsLoopMap q X) {α : (b → LaurentSeries ℂ) [⋀^ℕ × b]→ₗ[ℂ] ℂ}
    (hα : α ∈ frameForms b) {u : ℕ × b → b → LaurentSeries ℂ} {n : ℕ} (hu : IsStandardFrom n u)
    {m : ℕ} (hm : n + q ≤ m) :
    actionForm hX hα u = ∑ k ∈ window b m, α (update u k (X (u k))) :=
  (actionValue_eq hX hα hu hm).trans (windowSum_apply m α u)

/-- The action preserves the forms on frames. -/
theorem actionForm_mem (hX : IsLoopMap q X) {α : (b → LaurentSeries ℂ) [⋀^ℕ × b]→ₗ[ℂ] ℂ}
    (hα : α ∈ frameForms b) : actionForm hX hα ∈ frameForms b := by
  refine ⟨fun u hu => ?_, fun n u k v hu hk hv => ?_⟩
  · change actionValue X α u = 0
    simp only [actionValue, update_eq_zero hα hu, Finset.sum_const_zero, finsum_zero]
  have hcoord : ∀ l : ℕ × b, l.1 < n → coordinate l v = 0 := fun l hl =>
    hv l.2 l.1 (by exact_mod_cast hl)
  rw [map_update_eq _ (m := n + q) (by omega) fun l _ _ h => hu l (not_lt.1 fun h' =>
    h (hcoord l h')), hcoord k hk, zero_mul, zero_add]
  have hv' := sub_sum_mem (fun i m hm => hv i m (by omega)) (n + q)
  set v' := v - ∑ l ∈ window b (n + q), coordinate l v • standardFrame l
  rw [actionForm_apply hX hα (hu.update hk v') le_rfl]
  refine Finset.sum_eq_zero fun l hl => ?_
  rcases eq_or_ne l k with rfl | hlk
  · rw [update_idem, update_self]
    exact hα.2 n u l _ hu hk fun i m hm => hX.map_mem _ v' hv' i m (by push_cast; omega)
  · rw [update_comm hlk.symm]
    exact hα.2 (n + q) _ k v' ((hu.mono (Nat.le_add_right n q)).update (mem_window.1 hl) _)
      (by omega) hv'

/-- **The action of a linear map on the forms on frames.** -/
def frameAction (hX : IsLoopMap q X) : Module.End ℂ (frameForms b) where
  toFun α := ⟨actionForm hX α.2, actionForm_mem hX α.2⟩
  map_add' α β := by
    refine Subtype.ext (AlternatingMap.ext fun u => ?_)
    obtain ⟨n₁, h₁⟩ := exists_actionValue_eq hX (α + β).2 u
    obtain ⟨n₂, h₂⟩ := exists_actionValue_eq hX α.2 u
    obtain ⟨n₃, h₃⟩ := exists_actionValue_eq hX β.2 u
    change actionValue X _ u = actionValue X _ u + actionValue X _ u
    rw [h₁ (n₁ + n₂ + n₃) (by omega), h₂ (n₁ + n₂ + n₃) (by omega), h₃ (n₁ + n₂ + n₃) (by omega)]
    simp only [windowSum_apply, ← Finset.sum_add_distrib]
    rfl
  map_smul' c α := by
    refine Subtype.ext (AlternatingMap.ext fun u => ?_)
    obtain ⟨n₁, h₁⟩ := exists_actionValue_eq hX (c • α).2 u
    obtain ⟨n₂, h₂⟩ := exists_actionValue_eq hX α.2 u
    change actionValue X _ u = c • actionValue X _ u
    rw [h₁ (n₁ + n₂) (by omega), h₂ (n₁ + n₂) (by omega)]
    simp only [windowSum_apply, Finset.smul_sum]
    rfl

/-- **The action as a finite sum.** -/
theorem frameAction_apply (hX : IsLoopMap q X) (α : frameForms b)
    {u : ℕ × b → b → LaurentSeries ℂ} {n : ℕ} (hu : IsStandardFrom n u) {m : ℕ}
    (hm : n + q ≤ m) : (frameAction hX α).1 u = ∑ k ∈ window b m, α.1 (update u k (X (u k))) :=
  actionForm_apply hX α.2 hu hm

end LaszloTheta

end
