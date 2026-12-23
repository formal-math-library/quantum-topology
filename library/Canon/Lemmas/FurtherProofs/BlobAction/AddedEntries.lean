/-
Adding an element to signed tuples.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.Quotients
import Canon.StatementNotions.SignedTuples
import Mathlib.Data.Fin.Tuple.Embedding

/-!
# Adding an element to signed tuples

Maps `V S → V (S ∪ {D})` of the labels give a map of degree one of the complex of signed tuples:
the element `D` is added to all tuples that do not contain it.

## Main definitions

* `FurtherProofs.BlobAction.addEntry`: adding the element `D`.
* `FurtherProofs.BlobAction.chainsIn`: the tuples with labels in given submodules.

## Main results

* `FurtherProofs.BlobAction.bracket_addEntry_addFirst`,
  `FurtherProofs.BlobAction.bracket_addEntry`: the boundary of this map.
-/

open CategoryTheory Opposite PLBlob.SignedTuples

universe u v w

noncomputable section

namespace FurtherProofs.BlobAction

variable {k : Type w} [CommRing k] {β : Type v} {V : (Finset β)ᵒᵖ ⥤ ModuleCat.{u} k} {D : β}

section ChainsIn

variable (W : ∀ S : Finset β, Submodule k (V.obj (op S)))

/-- The combinations of tuples with labels in given submodules. -/
def chainsIn (m : ℕ) : Submodule k (Chains V m) :=
  ⨆ B : Fin m ↪ β, (W (entries B)).map (gen V B le_rfl)

variable {W}

theorem gen_mem_chainsIn {m : ℕ} {B : Fin m ↪ β} {S : Finset β} (h : entries B ⊆ S)
    {x : V.obj (op S)} (hx : res V h x ∈ W (entries B)) : gen V B h x ∈ chainsIn W m := by
  rw [← gen_res V B le_rfl h]
  exact Submodule.mem_iSup_of_mem B (Submodule.mem_map_of_mem hx)

theorem chainsIn_le {m : ℕ} {N : Submodule k (Chains V m)}
    (h : ∀ (B : Fin m ↪ β), ∀ x ∈ W (entries B), gen V B le_rfl x ∈ N) : chainsIn W m ≤ N :=
  iSup_le fun B => Submodule.map_le_iff_le_comap.2 (h B)

theorem chainsIn_mono {W' : ∀ S : Finset β, Submodule k (V.obj (op S))} (h : ∀ S, W S ≤ W' S)
    (m : ℕ) : chainsIn W m ≤ chainsIn W' m :=
  iSup_mono fun B => Submodule.map_mono (h (entries B))

/-- The boundary preserves combinations of tuples if forgetting preserves the labels. -/
theorem boundary_mem_chainsIn
    (hW : ∀ {S T : Finset β} (h : T ⊆ S), ∀ x ∈ W S, res V h x ∈ W T) {m : ℕ}
    {y : Chains V (m + 1)} (hy : y ∈ chainsIn W (m + 1)) : boundary V m y ∈ chainsIn W m := by
  refine chainsIn_le (N := (chainsIn W m).comap (boundary V m)) (fun B x hx => ?_) hy
  rw [Submodule.mem_comap, boundary_gen]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (gen_mem_chainsIn _ (hW _ x hx))

end ChainsIn

section AddFirst

/-- The tuple with one more element, at the beginning. -/
abbrev addFirst {m : ℕ} (B : Fin m ↪ β) (hD : D ∉ entries B) : Fin (m + 1) ↪ β :=
  Fin.Embedding.cons B (by simpa using hD)

theorem forget_addFirst_zero {m : ℕ} {B : Fin m ↪ β} (hD : D ∉ entries B) :
    forget (addFirst B hD) 0 = B := DFunLike.ext _ _ fun i => by simp

theorem notMem_entries_forget {m : ℕ} {B : Fin (m + 1) ↪ β} (hD : D ∉ entries B) (i : Fin (m + 1)) :
    D ∉ entries (forget B i) := fun h => hD (entries_subset _ _ h)

theorem forget_addFirst_succ {m : ℕ} {B : Fin (m + 1) ↪ β} (hD : D ∉ entries B) (i : Fin (m + 1)) :
    forget (addFirst B hD) i.succ = addFirst (forget B i) (notMem_entries_forget hD i) :=
  DFunLike.ext _ _ fun j => by refine Fin.cases ?_ (fun j => ?_) j <;> simp

theorem entries_reorder {m : ℕ} (B : Fin m ↪ β) (σ : Equiv.Perm (Fin m)) :
    entries (reorder B σ) = entries B := by
  ext b
  simpa using (σ.surjective.exists (p := fun i => B i = b)).symm

/-- Each tuple that contains `D` starts with `D` after a permutation. -/
theorem exists_reorder_addFirst {m : ℕ} {B : Fin (m + 1) ↪ β} (hD : D ∈ entries B) :
    ∃ (B' : Fin m ↪ β) (hD' : D ∉ entries B') (σ : Equiv.Perm (Fin (m + 1))),
      B = reorder (addFirst B' hD') σ := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hD
  have hi : B i ∉ entries (forget B i) := by simp [Fin.succAbove_ne]
  refine ⟨forget B i, hi, i.cycleRange, DFunLike.ext _ _ fun j => ?_⟩
  obtain ⟨j, rfl⟩ := i.cycleRange.symm.surjective j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp

variable [DecidableEq β]

theorem entries_forget {m : ℕ} (B : Fin (m + 1) ↪ β) (i : Fin (m + 1)) :
    entries (forget B i) = (entries B).erase (B i) := by
  ext b
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨by simp [Fin.succAbove_ne], i.succAbove j, rfl⟩
  · rintro ⟨hb, j, rfl⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (fun e => hb (congrArg B e) : j ≠ i)
    exact ⟨j, rfl⟩

theorem entries_addFirst {m : ℕ} (B : Fin m ↪ β) (hD : D ∉ entries B) :
    entries (addFirst B hD) = insert D (entries B) := by
  ext b
  simp [Fin.exists_fin_succ, eq_comm]

theorem entries_addFirst_forget {m : ℕ} {B : Fin (m + 1) ↪ β} (hD : D ∉ entries B)
    (i : Fin (m + 1)) : entries (addFirst (forget B i) (notMem_entries_forget hD i)) =
      (insert D (entries B)).erase (B i) := by
  have hi : B i ∈ entries B := Finset.mem_map_of_mem B (Finset.mem_univ i)
  rw [entries_addFirst, entries_forget, Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hi hD).symm]

theorem entries_addFirst_subset {m : ℕ} {B : Fin (m + 1) ↪ β} (hD : D ∉ entries B)
    (i : Fin (m + 1)) : entries (addFirst (forget B i) (notMem_entries_forget hD i)) ⊆
      entries (addFirst B hD) := by
  rw [entries_addFirst, entries_addFirst]
  exact Finset.insert_subset_insert D (entries_subset _ B)

/-- The boundary of a tuple that starts with `D`. -/
theorem boundary_addFirst {m : ℕ} {B : Fin (m + 1) ↪ β} (hD : D ∉ entries B) {S : Finset β}
    (h : entries (addFirst B hD) ⊆ S) (x : V.obj (op S)) :
    boundary V (m + 1) (gen V (addFirst B hD) h x) =
      gen V B (((Finset.subset_insert D _).trans (entries_addFirst B hD).ge).trans h) x -
        ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) •
          gen V (addFirst (forget B i) (notMem_entries_forget hD i))
            ((entries_addFirst_subset hD i).trans h) x := by
  rw [boundary_gen, Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · rw [Fin.val_zero, pow_zero, one_smul]
    exact gen_congr V (forget_addFirst_zero hD) _ _ x
  · rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    exact congrArg _ (congrArg _ (gen_congr V (forget_addFirst_succ hD i) _ _ x))

end AddFirst

section AddEntry

variable [DecidableEq β] (a : ∀ S : Finset β, V.obj (op S) →ₗ[k] V.obj (op (insert D S)))

theorem addLabel_congr {S T : Finset β} (e : T = S) (x : V.obj (op S)) :
    a T (res V e.le x) = res V (Finset.insert_subset_insert D e.le) (a S x) := by
  subst e
  rw [res_refl, res_refl]

/-- Adding the element `D` to all tuples that do not contain it. -/
def addEntry (m : ℕ) : Chains V m →ₗ[k] Chains V (m + 1) :=
  lift (fun B => if hD : D ∈ entries B then 0 else
      gen V (addFirst B hD) (entries_addFirst B hD).le ∘ₗ a (entries B)) fun B σ x => by
    by_cases hD : D ∈ entries B
    · rw [dif_pos hD, dif_pos ((entries_reorder B σ).symm ▸ hD), LinearMap.zero_apply,
        LinearMap.zero_apply, smul_zero]
    · have hD' : D ∉ entries (reorder B σ) := by rwa [entries_reorder]
      have hB : addFirst (reorder B σ) hD' =
          reorder (addFirst B hD) (Equiv.Perm.decomposeFin.symm (0, σ)) := by
        refine DFunLike.ext _ _ fun i => ?_
        refine Fin.cases ?_ (fun i => ?_) i <;> simp
      rw [dif_neg hD, dif_neg hD', LinearMap.comp_apply, LinearMap.comp_apply,
        addLabel_congr a (entries_reorder B σ), gen_res,
        gen_congr V hB _ ((entries_reorder _ _).trans (entries_addFirst B hD)).le,
        gen_reorder V (addFirst B hD) _ (entries_addFirst B hD).le,
        Equiv.Perm.decomposeFin.symm_sign]
      simp

variable {a}

theorem addEntry_gen_of_mem {m : ℕ} {B : Fin m ↪ β} (hD : D ∈ entries B) {S : Finset β}
    (h : entries B ⊆ S) (x : V.obj (op S)) : addEntry a m (gen V B h x) = 0 := by
  rw [addEntry, lift_gen, dif_pos hD, LinearMap.zero_apply]

theorem addEntry_gen {m : ℕ} {B : Fin m ↪ β} (hD : D ∉ entries B) {S : Finset β}
    (h : entries B ⊆ S) (x : V.obj (op S)) : addEntry a m (gen V B h x) =
      gen V (addFirst B hD) (entries_addFirst B hD).le (a (entries B) (res V h x)) := by
  rw [addEntry, lift_gen, dif_neg hD, LinearMap.comp_apply]

theorem bracket_addEntry_zero (B : Fin 0 ↪ β) (x : V.obj (op (entries B))) :
    bracket (boundary V) (addEntry a) 0 (gen V B le_rfl x) =
      gen V B (Finset.subset_insert _ _) (a (entries B) x) := by
  have hD : D ∉ entries B := by simp
  rw [bracket, LinearMap.comp_apply, addEntry_gen hD, res_refl, boundary_gen, Fin.sum_univ_one,
    Fin.val_zero, pow_zero, one_smul]
  exact gen_congr V (forget_addFirst_zero hD) _ _ _

/-- The boundary of adding `D` on a tuple that does not contain `D`. -/
theorem bracket_addEntry {m : ℕ} {B : Fin (m + 1) ↪ β} (hD : D ∉ entries B)
    (x : V.obj (op (entries B))) :
    bracket (boundary V) (addEntry a) (m + 1) (gen V B le_rfl x) =
      gen V B (Finset.subset_insert _ _) (a (entries B) x) +
        ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) •
          gen V (addFirst (forget B i) (notMem_entries_forget hD i)) (entries_addFirst _ _).le
            (a _ (res V (entries_subset _ B) x) -
              res V (Finset.insert_subset_insert D (entries_subset _ B)) (a (entries B) x)) := by
  rw [bracket, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, addEntry_gen hD,
    res_refl, boundary_addFirst, boundary_gen, map_sum, sub_add_eq_add_sub, add_sub_assoc,
    ← Finset.sum_sub_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, addEntry_gen (notMem_entries_forget hD i), map_sub, smul_sub, gen_res]

/-- The boundary of adding `D` on a tuple that contains `D`. -/
theorem bracket_addEntry_addFirst {m : ℕ} {B : Fin m ↪ β} (hD : D ∉ entries B)
    (x : V.obj (op (insert D (entries B)))) :
    bracket (boundary V) (addEntry a) (m + 1)
        (gen V (addFirst B hD) (entries_addFirst B hD).le x) =
      gen V (addFirst B hD) (entries_addFirst B hD).le
        (a (entries B) (res V (Finset.subset_insert D _) x)) := by
  have hD' {m : ℕ} {B : Fin m ↪ β} (hD : D ∉ entries B) : D ∈ entries (addFirst B hD) :=
    (entries_addFirst B hD).symm ▸ Finset.mem_insert_self _ _
  rw [bracket, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    addEntry_gen_of_mem (hD' hD), map_zero, zero_add]
  cases m with
  | zero =>
    rw [boundary_gen, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
      gen_congr V (forget_addFirst_zero hD) _ (Finset.subset_insert D _), addEntry_gen hD]
  | succ m =>
    rw [boundary_addFirst, map_sub, addEntry_gen hD, map_sum, Finset.sum_eq_zero, sub_zero]
    intro i _
    rw [map_smul, addEntry_gen_of_mem (hD' _), smul_zero]

end AddEntry

end FurtherProofs.BlobAction
