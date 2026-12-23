/-
Permutations inside the cables and their positive permutation braids.
-/
import Canon.Lemmas.Braid.Cable.Holonomy
import Canon.Lemmas.Braid.GammaGroup.Shift
import Canon.Lemmas.Garside.PermBraid
import Canon.Lemmas.Homfly.SymmetricColoured.ColumnReading

/-!
# The permutations of a Young subgroup

Cables of `s a` strands stand side by side.  A permutation in each cable is a permutation of all
strands (`Homfly.ColumnColoured.blockPerm`); the inversions add up, and the positive permutation
braid is the product over the cables of the shifted braids
(`Homfly.ColumnColoured.positivePermBraid_blockPerm`).  These permutations are exactly those that
keep every strand in its cable (`Homfly.ColumnColoured.sum_blockPerm`).

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace Homfly.ColumnColoured

open Garside.Perm Braid Equiv

/-- The positive braid of a product without cancellation is the product of the braids. -/
theorem positivePermBraid_mul : ∀ {n : ℕ} {u v : Equiv.Perm (Fin n)},
    invCount (u * v) = invCount u + invCount v →
      Hecke.positivePermBraid (u * v) = Hecke.positivePermBraid u * Hecke.positivePermBraid v
  | 0, _, _, _ => (one_mul _).symm
  | m + 1, _, _, h => permBraid_mul (Braid.braidRel_σ m) h

/-- The exchange of two neighbouring points has one inversion and its braid is the generator. -/
theorem swap_neighbours : ∀ {n : ℕ} (p q : Fin n) (h : (q : ℕ) = p + 1),
    invCount (Equiv.swap p q) = 1 ∧
      Hecke.positivePermBraid (Equiv.swap p q) =
        BraidGroup.σ (n := n) ⟨p, by have := q.isLt; omega⟩
  | 0, p, _, _ => p.elim0
  | m + 1, p, q, h => by
    have hp : (p : ℕ) < m := by have := q.isLt; omega
    have e : Equiv.swap p q = adjSwap (⟨p, hp⟩ : Fin m) := by
      rw [adjSwap]
      congr 1
      exact Fin.ext h
    rw [e]
    exact ⟨invCount_adjSwap _, permBraid_adjSwap (Braid.braidRel_σ m) _⟩

/-- A permutation other than the identity starts with a neighbouring exchange. -/
theorem exists_split : ∀ {n : ℕ} {π : Equiv.Perm (Fin n)}, π ≠ 1 →
    ∃ p q : Fin n, (q : ℕ) = p + 1 ∧ invCount (Equiv.swap p q * π) + 1 = invCount π
  | 0, π, h => absurd (Subsingleton.elim π 1) h
  | m + 1, π, h => by
    obtain ⟨i, hi⟩ := exists_descent_of_ne_one (v := π⁻¹) (by simpa using h)
    exact ⟨i.castSucc, i.succ, by simp, invCount_adjSwap_mul_of_gt (v := π) hi⟩

variable {k : ℕ} {s : Fin k → ℕ} {M : ℕ} (hM : ∑ a, s a = M)

/-- The permutation of all strands that is `π a` in the cable `a`. -/
def blockPerm : (∀ a, Equiv.Perm (Fin (s a))) →* Equiv.Perm (Fin M) :=
  (Equiv.permCongrHom (cableSlot s hM (Equiv.refl _))).toMonoidHom.comp
    (Equiv.Perm.sigmaCongrRightHom fun a => Fin (s a))

/-- The image of a strand. -/
theorem blockPerm_cableSlot (π : ∀ a, Equiv.Perm (Fin (s a))) (a : Fin k) (j : Fin (s a)) :
    blockPerm hM π (cableSlot s hM (Equiv.refl _) ⟨a, j⟩) =
      cableSlot s hM (Equiv.refl _) ⟨a, π a j⟩ := by
  simp [blockPerm, Equiv.permCongr_apply]

/-- The inversions are those inside the cables. -/
theorem invCount_blockPerm (π : ∀ a, Equiv.Perm (Fin (s a))) :
    invCount (blockPerm hM π) = ∑ a, invCount (π a) := by
  classical
  set e := cableSlot s hM (Equiv.refl _) with he
  rw [invCount, show ∑ a, invCount (π a) = (Finset.univ.sigma fun a => inversions (π a)).card from
    (Finset.card_sigma _ _).symm]
  refine (Finset.card_bij (fun x _ => (e ⟨x.1, x.2.1⟩, e ⟨x.1, x.2.2⟩)) ?_ ?_ ?_).symm
  · rintro ⟨a, i, j⟩ hx
    rw [Finset.mem_sigma, mem_inversions] at hx
    rw [mem_inversions, blockPerm_cableSlot, blockPerm_cableSlot, he]
    exact ⟨cableSlot_lt hM _ (Or.inr ⟨rfl, hx.2.1⟩), cableSlot_lt hM _ (Or.inr ⟨rfl, hx.2.2⟩)⟩
  · rintro ⟨a, i, j⟩ _ ⟨b, i', j'⟩ _ h
    rw [Prod.mk.injEq] at h
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 (e.injective h.1)
    obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 (e.injective h.2)
    simp only at h1 h2
    obtain rfl := eq_of_heq h1
    obtain rfl := eq_of_heq h2
    rfl
  · rintro ⟨x, y⟩ hxy
    obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective y
    rw [mem_inversions, blockPerm_cableSlot, blockPerm_cableSlot, he] at hxy
    simp only [cableSlot_lt_iff, Equiv.refl_apply] at hxy
    rcases hxy.1 with h | ⟨h, hij⟩
    · exact absurd hxy.2 fun h' => h'.elim (fun h' => lt_asymm h h') fun h' => h.ne' h'.1
    · subst h
      refine ⟨⟨a, i, j⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, mem_inversions.2 ⟨hij, ?_⟩⟩, rfl⟩
      exact hxy.2.resolve_left (lt_irrefl _) |>.2

/-- The inversions of a permutation in one cable. -/
theorem invCount_blockPerm_mulSingle (a : Fin k) (π : Equiv.Perm (Fin (s a))) :
    invCount (blockPerm hM (Pi.mulSingle a π)) = invCount π := by
  classical
  rw [invCount_blockPerm, Finset.sum_eq_single a
    (fun b _ hb => by rw [Pi.mulSingle_eq_of_ne hb, invCount_one])
    (fun h => absurd (Finset.mem_univ a) h), Pi.mulSingle_eq_same]

/-- An exchange in one cable exchanges two strands. -/
theorem blockPerm_mulSingle_swap (a : Fin k) (p q : Fin (s a)) :
    blockPerm hM (Pi.mulSingle a (Equiv.swap p q)) =
      Equiv.swap (cableSlot s hM (Equiv.refl _) ⟨a, p⟩)
        (cableSlot s hM (Equiv.refl _) ⟨a, q⟩) := by
  classical
  set e := cableSlot s hM (Equiv.refl _) with he
  refine Equiv.ext fun x => ?_
  obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective x
  rw [he, blockPerm_cableSlot]
  rcases eq_or_ne b a with rfl | hb
  · rw [Pi.mulSingle_eq_same]
    simp only [Equiv.swap_apply_def, (cableSlot s hM (Equiv.refl _)).injective.eq_iff,
      Sigma.mk.inj_iff, heq_eq_eq, true_and]
    split_ifs <;> rfl
  · rw [Pi.mulSingle_eq_of_ne hb, Equiv.Perm.coe_one, id_eq,
      Equiv.swap_apply_of_ne_of_ne
        (fun h => hb (Sigma.mk.inj_iff.1 ((cableSlot s hM _).injective h)).1)
        (fun h => hb (Sigma.mk.inj_iff.1 ((cableSlot s hM _).injective h)).1)]

/-- The braid of a permutation in one cable is the shifted braid. -/
theorem positivePermBraid_blockPerm_mulSingle (a : Fin k) (π : Equiv.Perm (Fin (s a))) :
    Hecke.positivePermBraid (blockPerm hM (Pi.mulSingle a π)) =
      BraidGroup.shiftHom (cableOffset s (Equiv.refl _) a) (cableOffset_add_le hM _ _)
        (Hecke.positivePermBraid π) := by
  classical
  induction h : invCount π using Nat.strong_induction_on generalizing π with
  | _ n ih =>
    rcases eq_or_ne π 1 with rfl | hπ
    · rw [Pi.mulSingle_one, map_one, SymColour.positivePermBraid_one',
        SymColour.positivePermBraid_one', map_one]
    obtain ⟨p, q, hpq, hinv⟩ := exists_split hπ
    obtain ⟨h1, h2⟩ := swap_neighbours p q hpq
    have hπ' : π = Equiv.swap p q * (Equiv.swap p q * π) := by
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    have hadd : invCount (Equiv.swap p q * (Equiv.swap p q * π)) =
        invCount (Equiv.swap p q) + invCount (Equiv.swap p q * π) := by
      rw [← hπ', h1]
      omega
    have hrec := ih _ (by omega) (Equiv.swap p q * π) rfl
    have hq : (cableSlot s hM (Equiv.refl _) ⟨a, q⟩ : ℕ) =
        cableSlot s hM (Equiv.refl _) ⟨a, p⟩ + 1 := by
      rw [cableSlot_val, cableSlot_val, hpq, add_assoc]
    rw [hπ', Pi.mulSingle_mul, map_mul (blockPerm hM), positivePermBraid_mul (by
        rw [← map_mul (blockPerm hM), ← Pi.mulSingle_mul]
        simp only [invCount_blockPerm_mulSingle]
        exact hadd),
      positivePermBraid_mul hadd, map_mul (BraidGroup.shiftHom _ _), hrec, h2,
      blockPerm_mulSingle_swap, (swap_neighbours _ _ hq).2, BraidGroup.shiftHom_σ]
    congr 2
    exact Fin.ext (cableSlot_val hM _ _ _)

/-- **The positive braid of a permutation inside the cables** is the product over the cables. -/
theorem positivePermBraid_blockPerm (π : ∀ a, Equiv.Perm (Fin (s a))) :
    Hecke.positivePermBraid (blockPerm hM π) =
      (List.ofFn fun a => BraidGroup.shiftHom (cableOffset s (Equiv.refl _) a)
        (cableOffset_add_le hM _ _) (Hecke.positivePermBraid (π a))).prod := by
  classical
  have key : ∀ L : List (Fin k), L.Nodup →
      Hecke.positivePermBraid (blockPerm hM (L.map fun a => Pi.mulSingle a (π a)).prod) =
        (L.map fun a => BraidGroup.shiftHom (cableOffset s (Equiv.refl _) a)
          (cableOffset_add_le hM _ _) (Hecke.positivePermBraid (π a))).prod ∧
      ∀ b, (L.map fun a => Pi.mulSingle a (π a)).prod b = if b ∈ L then π b else 1 := by
    intro L
    induction L with
    | nil =>
      intro _
      exact ⟨by rw [List.map_nil, List.prod_nil, map_one, SymColour.positivePermBraid_one',
        List.map_nil, List.prod_nil], fun b => by simp⟩
    | cons a L ih =>
      intro hnd
      obtain ⟨ha, hL⟩ := List.nodup_cons.1 hnd
      obtain ⟨h1, h2⟩ := ih hL
      refine ⟨?_, fun b => ?_⟩
      · simp only [List.map_cons, List.prod_cons]
        rw [map_mul (blockPerm hM), positivePermBraid_mul, h1,
          positivePermBraid_blockPerm_mulSingle]
        rw [← map_mul (blockPerm hM), invCount_blockPerm, invCount_blockPerm, invCount_blockPerm,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Pi.mul_apply]
        rcases eq_or_ne b a with rfl | hba
        · rw [h2, if_neg ha, mul_one, invCount_one, add_zero]
        · rw [Pi.mulSingle_eq_of_ne hba, one_mul, invCount_one, zero_add]
      · simp only [List.map_cons, List.prod_cons, Pi.mul_apply, h2 b, List.mem_cons]
        rcases eq_or_ne b a with rfl | hba
        · simp [ha]
        · simp [hba]
  have hprod : ((List.finRange k).map fun a => Pi.mulSingle a (π a)).prod = π := by
    funext b
    rw [(key _ (List.nodup_finRange k)).2 b, if_pos (List.mem_finRange b)]
  have h := (key _ (List.nodup_finRange k)).1
  rw [hprod] at h
  rw [h, List.ofFn_eq_map]

/-- **The permutations that keep every strand in its cable** are those of the cables. -/
theorem sum_blockPerm {A : Type*} [AddCommMonoid A] (f : Equiv.Perm (Fin M) → A) :
    ∑ x ∈ Finset.univ.filter (fun x : Equiv.Perm (Fin M) => ∀ y,
        ((cableSlot s hM (Equiv.refl _)).symm (x y)).1 =
          ((cableSlot s hM (Equiv.refl _)).symm y).1), f x =
      ∑ π : ∀ a, Equiv.Perm (Fin (s a)), f (blockPerm hM π) := by
  classical
  set e := cableSlot s hM (Equiv.refl _) with he
  symm
  refine Finset.sum_bij (fun π _ => blockPerm hM π) ?_ ?_ ?_ fun _ _ => rfl
  · intro π _
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun y => ?_⟩
    obtain ⟨⟨a, j⟩, rfl⟩ := e.surjective y
    rw [he, blockPerm_cableSlot]
    simp
  · intro π _ π' _ h
    funext a
    refine Equiv.ext fun j => ?_
    have h1 := congrArg (fun x : Equiv.Perm (Fin M) => x (e ⟨a, j⟩)) h
    simp only [he, blockPerm_cableSlot] at h1
    exact eq_of_heq (Sigma.mk.inj_iff.1 ((cableSlot s hM _).injective h1)).2
  · intro x hx
    have hx' : ∀ z : Σ a, Fin (s a), (e.symm (x (e z))).1 = z.1 := fun z => by
      rw [(Finset.mem_filter.1 hx).2 (e z), e.symm_apply_apply]
    let g : ∀ a, Fin (s a) → Fin (s a) := fun a j =>
      Fin.cast (congrArg s (hx' ⟨a, j⟩)) (e.symm (x (e ⟨a, j⟩))).2
    have hg : ∀ a j, e ⟨a, g a j⟩ = x (e ⟨a, j⟩) := fun a j => by
      conv_rhs => rw [← e.apply_symm_apply (x (e ⟨a, j⟩))]
      refine congrArg e (Sigma.ext (hx' ⟨a, j⟩).symm ?_)
      exact (Fin.heq_ext_iff (congrArg s (hx' ⟨a, j⟩)).symm).2 rfl
    have hinj : ∀ a, Function.Injective (g a) := fun a i j h => by
      have h1 := (hg a i).symm.trans ((congrArg (fun t => e ⟨a, t⟩) h).trans (hg a j))
      exact eq_of_heq (Sigma.mk.inj_iff.1 (e.injective (x.injective h1))).2
    refine ⟨fun a => Equiv.ofBijective (g a) (Finite.injective_iff_bijective.1 (hinj a)),
      Finset.mem_univ _, Equiv.ext fun y => ?_⟩
    obtain ⟨⟨a, j⟩, rfl⟩ := e.surjective y
    rw [he, blockPerm_cableSlot]
    exact hg a j

end Homfly.ColumnColoured
