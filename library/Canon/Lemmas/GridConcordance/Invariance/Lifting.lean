/-
Lifting maps out of finite based complexes through level quasi-isomorphisms.
-/
import Canon.Lemmas.GridConcordance.Invariance.LevelQuasiIso
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Lifting through level quasi-isomorphisms

A filtered chain map out of a complex with finitely many generators, each of a degree and a level,
lifts through a level quasi-isomorphism up to a filtered homotopy.  So a finite complex mapped by a
level quasi-isomorphism to one foot of a roof maps by one to the other foot.

## Main results

* `GridConcordance.exists_lift`: the lift with its homotopy.
* `GridConcordance.exists_isLevelQuasiIso_of_roof`: the map to the other foot.
-/

namespace GridConcordance

open Module

/-- A linear map carrying the generators of a set into a subgroup carries their span into it. -/
theorem map_mem_addSubgroup_of_mem_span {P Q J : Type*} [AddCommGroup P] [Module (ZMod 2) P]
    [AddCommGroup Q] [Module (ZMod 2) Q] (h : P →ₗ[ZMod 2] Q) (L : AddSubgroup Q) {v : J → P}
    {S : Set J} (hv : ∀ j ∈ S, h (v j) ∈ L) {y : P} (hy : y ∈ Submodule.span (ZMod 2) (v '' S)) :
    h y ∈ L := by
  have hle : Submodule.span (ZMod 2) (v '' S) ≤ (AddSubgroup.toZModSubmodule 2 L).comap h :=
    Submodule.span_le.2 (by
      rintro _ ⟨j, hj, rfl⟩
      exact hv j hj)
  exact hle hy

variable {J P Q B : Type*} [AddCommGroup P] [Module (ZMod 2) P] [AddCommGroup Q]
  [Module (ZMod 2) Q] [AddCommGroup B] [Module (ZMod 2) B] (b : Basis J (ZMod 2) P)
  (deg lev : J → ℤ) (dP : P →ₗ[ZMod 2] P) {gQ LQ : ℤ → AddSubgroup Q} {dQ : Q →+ Q}
  {gB LB : ℤ → AddSubgroup B} {dB : B →+ B} {φ : Q →+ B}

/-- The conditions on a lift and its homotopy at one generator. -/
private def IsLiftAt (gQ LQ : ℤ → AddSubgroup Q) (dQ : Q →+ Q) (gB LB : ℤ → AddSubgroup B)
    (dB : B →+ B) (φ : Q →+ B) (f : P →ₗ[ZMod 2] B) (h : P →ₗ[ZMod 2] Q)
    (H : P →ₗ[ZMod 2] B) (j : J) : Prop :=
  h (b j) ∈ LQ (lev j) ∧ h (b j) ∈ gQ (deg j) ∧ H (b j) ∈ LB (lev j) ∧
    H (b j) ∈ gB (deg j + 1) ∧ dQ (h (b j)) = h (dP (b j)) ∧
    φ (h (b j)) - f (b j) = dB (H (b j)) + H (dP (b j))

/-- One step of the construction of a lift: from the generators of degree at most `N` to those
of degree at most `N + 1`. -/
private theorem exists_liftAt_succ
    (hφ : IsLevelQuasiIso gQ LQ dQ gB LB dB φ) (hLQ : Monotone LQ) (hLB : Monotone LB)
    (hd : ∀ j, dP (b j) ∈ Submodule.span (ZMod 2) (b '' {i | deg i = deg j - 1 ∧ lev i ≤ lev j}))
    (hdd : ∀ j, dP (dP (b j)) = 0) (f : P →ₗ[ZMod 2] B)
    (hfl : ∀ j, f (b j) ∈ LB (lev j)) (hfg : ∀ j, f (b j) ∈ gB (deg j))
    (hfd : ∀ j, dB (f (b j)) = f (dP (b j))) {N : ℤ} {h : P →ₗ[ZMod 2] Q} {H : P →ₗ[ZMod 2] B}
    (hh : ∀ j, deg j ≤ N → IsLiftAt b deg lev dP gQ LQ dQ gB LB dB φ f h H j) :
    ∃ h' H', ∀ j, deg j ≤ N + 1 → IsLiftAt b deg lev dP gQ LQ dQ gB LB dB φ f h' H' j := by
  classical
  have hnew : ∀ j, deg j = N + 1 → ∃ q c, q ∈ LQ (lev j) ∧ q ∈ gQ (deg j) ∧ c ∈ LB (lev j) ∧
      c ∈ gB (deg j + 1) ∧ dQ q = h (dP (b j)) ∧
      φ q - f (b j) = dB c + H (dP (b j)) := by
    intro j hj
    have hsub : ∀ i, (deg i = deg j - 1 ∧ lev i ≤ lev j) → deg i ≤ N := fun i hi => by
      omega
    set y := dP (b j) with hy
    have hyl : h y ∈ LQ (lev j) :=
      map_mem_addSubgroup_of_mem_span h _ (fun i hi => hLQ hi.2 (hh i (hsub i hi)).1) (hd j)
    have hyg : h y ∈ gQ N :=
      map_mem_addSubgroup_of_mem_span h _
        (fun i hi => (show deg i = N by have := hi.1; omega) ▸ (hh i (hsub i hi)).2.1) (hd j)
    have hHl : H y ∈ LB (lev j) :=
      map_mem_addSubgroup_of_mem_span H _ (fun i hi => hLB hi.2 (hh i (hsub i hi)).2.2.1) (hd j)
    have hHg : H y ∈ gB (N + 1) :=
      map_mem_addSubgroup_of_mem_span H _
        (fun i hi => (show deg i = N by have := hi.1; omega) ▸ (hh i (hsub i hi)).2.2.2.1) (hd j)
    have hcyc : dQ (h y) = 0 := by
      have h1 : ((dQ.toZModLinearMap 2).comp h) y = (h.comp dP) y :=
        LinearMap.eqOn_span (fun _ hx => by
          obtain ⟨i, hi, rfl⟩ := hx
          exact (hh i (hsub i hi)).2.2.2.2.1) (hd j)
      change dQ (h y) = h (dP y) at h1
      rw [h1, hdd, map_zero]
    have hhom : φ (h y) - f y = dB (H y) := by
      have h1 : ((φ.toZModLinearMap 2).comp h - f) y =
          ((dB.toZModLinearMap 2).comp H + H.comp dP) y :=
        LinearMap.eqOn_span (fun _ hx => by
          obtain ⟨i, hi, rfl⟩ := hx
          exact (hh i (hsub i hi)).2.2.2.2.2) (hd j)
      change φ (h y) - f y = dB (H y) + H (dP y) at h1
      rwa [hdd, map_zero, add_zero] at h1
    have hbnd : dB (f (b j) + H y) = φ (h y) := by
      rw [map_add, hfd, ← hhom, ← hy]
      abel
    have hmg : f (b j) + H y ∈ gB (N + 1) := add_mem (hj ▸ hfg j) hHg
    obtain ⟨q, hql, hqg, hdq⟩ := hφ.injective (lev j) N (h y) hyl hyg hcyc
      ⟨_, add_mem (hfl j) hHl, hmg, hbnd⟩
    obtain ⟨c, hcl, hcg, hdc, c', hc'l, hc'g, hdc'⟩ := hφ.surjective (lev j) (N + 1)
      (φ q - (f (b j) + H y)) (sub_mem (hφ.map_level _ _ hql) (add_mem (hfl j) hHl))
      (sub_mem (hφ.map_grade _ _ hqg) hmg)
      (by rw [map_sub, hbnd, ← hφ.map_d, hdq, sub_self])
    refine ⟨q - c, -c', sub_mem hql hcl, hj.symm ▸ sub_mem hqg hcg, neg_mem hc'l,
      hj.symm ▸ neg_mem hc'g, by rw [map_sub, hdq, hdc, sub_zero], ?_⟩
    rw [map_neg, hdc', map_sub]
    abel
  choose q c hq using hnew
  refine ⟨b.constr (ZMod 2) fun j => if hj : deg j = N + 1 then q j hj else h (b j),
    b.constr (ZMod 2) fun j => if hj : deg j = N + 1 then c j hj else H (b j), fun j hj => ?_⟩
  set h' := b.constr (ZMod 2) fun j => if hj : deg j = N + 1 then q j hj else h (b j) with hh'
  set H' := b.constr (ZMod 2) fun j => if hj : deg j = N + 1 then c j hj else H (b j) with hH'
  have hold : h' (dP (b j)) = h (dP (b j)) ∧ H' (dP (b j)) = H (dP (b j)) := by
    have hne : ∀ i, deg i = deg j - 1 ∧ lev i ≤ lev j → deg i ≠ N + 1 := fun i hi => by omega
    constructor <;> refine LinearMap.eqOn_span (fun _ hx => ?_) (hd j) <;>
      obtain ⟨i, hi, rfl⟩ := hx
    · rw [hh', Basis.constr_basis, dif_neg (hne i hi)]
    · rw [hH', Basis.constr_basis, dif_neg (hne i hi)]
  unfold IsLiftAt
  rw [hold.1, hold.2, hh', hH', Basis.constr_basis, Basis.constr_basis]
  by_cases hjN : deg j = N + 1
  · rw [dif_pos hjN, dif_pos hjN]
    exact hq j hjN
  · rw [dif_neg hjN, dif_neg hjN]
    exact hh j (by omega)

/-- **Lifting.**  A filtered chain map out of a complex with finitely many generators lifts
through a level quasi-isomorphism up to a filtered homotopy. -/
theorem exists_lift [Finite J]
    (hφ : IsLevelQuasiIso gQ LQ dQ gB LB dB φ) (hLQ : Monotone LQ) (hLB : Monotone LB)
    (hd : ∀ j, dP (b j) ∈ Submodule.span (ZMod 2) (b '' {i | deg i = deg j - 1 ∧ lev i ≤ lev j}))
    (hdd : ∀ j, dP (dP (b j)) = 0) (f : P →ₗ[ZMod 2] B)
    (hfl : ∀ j, f (b j) ∈ LB (lev j)) (hfg : ∀ j, f (b j) ∈ gB (deg j))
    (hfd : ∀ j, dB (f (b j)) = f (dP (b j))) :
    ∃ (h : P →ₗ[ZMod 2] Q) (H : P →ₗ[ZMod 2] B),
      (∀ j, h (b j) ∈ LQ (lev j) ∧ h (b j) ∈ gQ (deg j)) ∧
      (∀ j, H (b j) ∈ LB (lev j) ∧ H (b j) ∈ gB (deg j + 1)) ∧
      (∀ x, dQ (h x) = h (dP x)) ∧ ∀ x, φ (h x) - f x = dB (H x) + H (dP x) := by
  cases nonempty_fintype J
  obtain ⟨lo, hlo⟩ := (Finset.univ.image deg).bddBelow
  obtain ⟨hi, hhi⟩ := (Finset.univ.image deg).bddAbove
  have key : ∀ k : ℕ, ∃ h H, ∀ j, deg j ≤ lo - 1 + k →
      IsLiftAt b deg lev dP gQ LQ dQ gB LB dB φ f h H j := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, 0, fun j hj => absurd (hlo (Finset.mem_coe.2 (Finset.mem_image_of_mem deg
        (Finset.mem_univ j)))) ?_⟩
      simp only [Nat.cast_zero, add_zero] at hj
      omega
    | succ k ih =>
      obtain ⟨h, H, hh⟩ := ih
      obtain ⟨h', H', hh'⟩ :=
        exists_liftAt_succ b deg lev dP hφ hLQ hLB hd hdd f hfl hfg hfd hh
      exact ⟨h', H', fun j hj => hh' j (by push_cast at hj; omega)⟩
  obtain ⟨h, H, hh⟩ := key (hi - lo + 1).toNat
  have hall : ∀ j, IsLiftAt b deg lev dP gQ LQ dQ gB LB dB φ f h H j := fun j => hh j (by
    have := hhi (Finset.mem_coe.2 (Finset.mem_image_of_mem deg (Finset.mem_univ j)))
    omega)
  refine ⟨h, H, fun j => ⟨(hall j).1, (hall j).2.1⟩,
    fun j => ⟨(hall j).2.2.1, (hall j).2.2.2.1⟩, fun x => ?_, fun x => ?_⟩
  · exact LinearMap.congr_fun (b.ext (f₁ := (dQ.toZModLinearMap 2).comp h) (f₂ := h.comp dP)
      fun j => (hall j).2.2.2.2.1) x
  · exact LinearMap.congr_fun (b.ext (f₁ := (φ.toZModLinearMap 2).comp h - f)
      (f₂ := (dB.toZModLinearMap 2).comp H + H.comp dP) fun j => (hall j).2.2.2.2.2) x

omit [Module (ZMod 2) Q] [Module (ZMod 2) B] in
/-- A map homotopic, after a level quasi-isomorphism, to a level quasi-isomorphism is itself
one. -/
theorem IsLevelQuasiIso.of_comp_homotopic {A : Type*} [AddCommGroup A]
    {gA LA : ℤ → AddSubgroup A} {dA : A →+ A} {f H : A →+ B} {h : A →+ Q}
    (hφ : IsLevelQuasiIso gQ LQ dQ gB LB dB φ) (hf : IsLevelQuasiIso gA LA dA gB LB dB f)
    (hg : ∀ e, ∀ a ∈ gA e, h a ∈ gQ e) (hl : ∀ s, ∀ a ∈ LA s, h a ∈ LQ s)
    (hd : ∀ a, h (dA a) = dQ (h a)) (hHg : ∀ e, ∀ a ∈ gA e, H a ∈ gB (e + 1))
    (hHl : ∀ s, ∀ a ∈ LA s, H a ∈ LB s) (hH : ∀ a, φ (h a) - f a = dB (H a) + H (dA a)) :
    IsLevelQuasiIso gA LA dA gQ LQ dQ h where
  map_grade := hg
  map_level := hl
  map_d := hd
  injective s e a ha hae hda := by
    rintro ⟨q, hq, hqe, hdq⟩
    refine hf.injective s e a ha hae hda ⟨φ q - H a,
      sub_mem (hφ.map_level s q hq) (hHl s a ha),
      sub_mem (hφ.map_grade _ q hqe) (hHg e a hae), ?_⟩
    have h1 := hH a
    rw [hda, map_zero, add_zero] at h1
    rw [map_sub, ← hφ.map_d, hdq, ← h1, sub_sub_cancel]
  surjective s e q hq hqe hdq := by
    obtain ⟨a, ha, hae, hda, b', hb', hbe', hdb'⟩ := hf.surjective s e (φ q)
      (hφ.map_level s q hq) (hφ.map_grade e q hqe) (by rw [← hφ.map_d, hdq, map_zero])
    obtain ⟨q', hq', hqe', hdq'⟩ := hφ.injective s e (h a - q) (sub_mem (hl s a ha) hq)
      (sub_mem (hg e a hae) hqe) (by rw [map_sub, ← hd, hda, map_zero, hdq, sub_self])
      ⟨b' + H a, add_mem hb' (hHl s a ha), add_mem hbe' (hHg e a hae), by
        have h1 := hH a
        rw [hda, map_zero, add_zero] at h1
        rw [map_add, hdb', ← h1, map_sub]
        abel⟩
    exact ⟨a, ha, hae, hda, q', hq', hqe', hdq'⟩

/-- **Across a roof.**  A finite based complex mapped by a level quasi-isomorphism to one foot of
a roof of level quasi-isomorphisms is mapped by one to the other foot. -/
theorem exists_isLevelQuasiIso_of_roof [Finite J] {B' : Type*} [AddCommGroup B']
    [Module (ZMod 2) B'] {gB' LB' : ℤ → AddSubgroup B'} {dB' : B' →+ B'} {ψ : Q →+ B'}
    (hφ : IsLevelQuasiIso gQ LQ dQ gB LB dB φ) (hψ : IsLevelQuasiIso gQ LQ dQ gB' LB' dB' ψ)
    (hLQ : Monotone LQ) (hLB : Monotone LB)
    (hd : ∀ j, dP (b j) ∈ Submodule.span (ZMod 2) (b '' {i | deg i = deg j - 1 ∧ lev i ≤ lev j}))
    (hdd : ∀ j, dP (dP (b j)) = 0) (f : P →ₗ[ZMod 2] B)
    (hf : IsLevelQuasiIso (fun e => (Submodule.span (ZMod 2) (b '' {j | deg j = e})).toAddSubgroup)
      (fun m => (Submodule.span (ZMod 2) (b '' {j | lev j ≤ m})).toAddSubgroup)
      dP.toAddMonoidHom gB LB dB f.toAddMonoidHom) :
    ∃ g : P →ₗ[ZMod 2] B',
      IsLevelQuasiIso (fun e => (Submodule.span (ZMod 2) (b '' {j | deg j = e})).toAddSubgroup)
        (fun m => (Submodule.span (ZMod 2) (b '' {j | lev j ≤ m})).toAddSubgroup)
        dP.toAddMonoidHom gB' LB' dB' g.toAddMonoidHom := by
  obtain ⟨h, H, hh, hH, hhd, hHd⟩ := exists_lift b deg lev dP hφ hLQ hLB hd hdd f
    (fun j => hf.map_level _ _ (Submodule.subset_span ⟨j, (le_refl (lev j) :), rfl⟩))
    (fun j => hf.map_grade _ _ (Submodule.subset_span ⟨j, rfl, rfl⟩))
    fun j => (hf.map_d (b j)).symm
  have h' : IsLevelQuasiIso
      (fun e => (Submodule.span (ZMod 2) (b '' {j | deg j = e})).toAddSubgroup)
      (fun m => (Submodule.span (ZMod 2) (b '' {j | lev j ≤ m})).toAddSubgroup)
      dP.toAddMonoidHom gQ LQ dQ h.toAddMonoidHom :=
    hφ.of_comp_homotopic (H := H.toAddMonoidHom) hf
      (fun e a ha => map_mem_addSubgroup_of_mem_span h _
        (fun j hj => (show deg j = e from hj) ▸ (hh j).2) ha)
      (fun s a ha => map_mem_addSubgroup_of_mem_span h _ (fun j hj => hLQ hj (hh j).1) ha)
      (fun a => (hhd a).symm)
      (fun e a ha => map_mem_addSubgroup_of_mem_span H _
        (fun j hj => (show deg j = e from hj) ▸ (hH j).2) ha)
      (fun s a ha => map_mem_addSubgroup_of_mem_span H _ (fun j hj => hLB hj (hH j).1) ha)
      hHd
  exact ⟨(ψ.toZModLinearMap 2).comp h, hψ.comp h'⟩

end GridConcordance
