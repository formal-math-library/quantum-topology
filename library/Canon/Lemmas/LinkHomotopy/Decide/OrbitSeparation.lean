/-
Orbits are separated in finite quotients.
-/
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.ZMod.Basic

/-!
# Separation of orbits along a filtration

A group `P` of permutations of a group `H` is assumed to move the cosets of the terms of a finite
normal filtration `F` and of a family of normal subgroups of finite index, and to commute with
the translations by `F m` modulo `F (m + 1)`; the layers embed into finitely generated free
abelian groups so that congruences in the layers are seen by the family.  Then two elements in
different orbits stay in different orbits modulo some member of the family.  This is the finite
certificate for the inequivalence of two string links under the moves of Habegger and Lin.

## Main results

* `LinkHomotopy.exists_congruence_not_mem`: a subgroup of a lattice is an intersection of
  congruence subgroups.
* `LinkHomotopy.LayeredAction.exists_separating`: the separation.
-/

namespace LinkHomotopy

/-- A point off a subgroup of `ℤ^ι` is off the subgroup enlarged by the multiples of some positive
number. -/
theorem exists_congruence_not_mem {ι : Type*} [Finite ι] (B : AddSubgroup (ι → ℤ)) {v : ι → ℤ}
    (hv : v ∉ B) : ∃ t : ℕ, t ≠ 0 ∧ ∀ w : ι → ℤ, v - t • w ∉ B := by
  obtain ⟨r, κ, _, p, hp, e, ⟨f⟩⟩ :=
    AddCommGroup.equiv_free_prod_directSum_zmod ((ι → ℤ) ⧸ B)
  let n : ℕ := ∏ k, p k ^ e k
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hp k).ne_zero
  set q := f (QuotientAddGroup.mk v) with hq
  have hq0 : q ≠ 0 := by
    rw [hq, Ne, AddEquiv.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff]
    exact hv
  let a : ℕ := ∑ i, (q.1 i).natAbs
  refine ⟨n * (a + 1), mul_ne_zero hn (Nat.succ_ne_zero _), fun w hw => hq0 ?_⟩
  have h : q = (n * (a + 1)) • f (QuotientAddGroup.mk w) := by
    rw [hq, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, f.injective.eq_iff, QuotientAddGroup.eq]
    have := B.neg_mem hw
    rwa [neg_sub, sub_eq_neg_add] at this
  refine Prod.ext ?_ ?_
  · ext i
    have hi : q.1 i = ((n * (a + 1) : ℕ) : ℤ) * (f (QuotientAddGroup.mk w)).1 i := by
      conv_lhs => rw [h]
      simp [mul_comm, mul_left_comm]
    have hle : (q.1 i).natAbs ≤ a :=
      Finset.single_le_sum (f := fun i => (q.1 i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    by_contra hne
    have hdvd : n * (a + 1) ∣ (q.1 i).natAbs :=
      ⟨_, by rw [hi, Int.natAbs_mul, Int.natAbs_natCast]⟩
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hne) hdvd
    have : a + 1 ≤ n * (a + 1) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn)
    omega
  · rw [h]
    ext k
    have hk : ((n * (a + 1) : ℕ) : ZMod (p k ^ e k)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2
      (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)) _)
    rw [Prod.smul_snd, DirectSum.smul_apply, nsmul_eq_mul, hk, zero_mul]
    rfl

/-- A group of permutations of a group that respects a layered filtration and a family of
congruence subgroups. -/
structure LayeredAction (H : Type*) [Group H] where
  /-- The permutations. -/
  perms : Subgroup (Equiv.Perm H)
  /-- The congruence subgroups. -/
  Good : Subgroup H → Prop
  good_top : Good ⊤
  good_inf : ∀ {M M'}, Good M → Good M' → Good (M ⊓ M')
  good_normal : ∀ {M}, Good M → M.Normal
  good_finiteIndex : ∀ {M}, Good M → M.FiniteIndex
  /-- The number of layers. -/
  length : ℕ
  /-- The filtration. -/
  filt : ℕ → Subgroup H
  filt_zero : filt 0 = ⊤
  filt_length : filt length = ⊥
  filt_normal : ∀ m, (filt m).Normal
  filt_le : ∀ m, filt (m + 1) ≤ filt m
  /-- The index type of the coordinates of a layer. -/
  index : ℕ → Type
  finite_index : ∀ m, Finite (index m)
  /-- The coordinates of a layer. -/
  coord : ∀ m, filt m →* Multiplicative (index m → ℤ)
  coord_eq_one_iff : ∀ m (z : filt m), coord m z = 1 ↔ (z : H) ∈ filt (m + 1)
  /-- Congruences of the coordinates are seen by the congruence subgroups. -/
  residual : ∀ m (t : ℕ), t ≠ 0 → ∃ M, Good M ∧
    ∀ z : filt m, (z : H) ∈ M → ∃ w : index m → ℤ, (coord m z).toAdd = t • w
  map_good : ∀ π ∈ perms, ∀ {M}, Good M → ∀ x y : H, x⁻¹ * y ∈ M → (π x)⁻¹ * π y ∈ M
  map_filt : ∀ π ∈ perms, ∀ m, ∀ x y : H, x⁻¹ * y ∈ filt m → (π x)⁻¹ * π y ∈ filt m
  map_translate : ∀ π ∈ perms, ∀ m, ∀ x z : H, z ∈ filt m →
    (π x * z)⁻¹ * π (x * z) ∈ filt (m + 1)

namespace LayeredAction

variable {H : Type*} [Group H] (A : LayeredAction H) (x : H)

/-- The permutations that fix the coset of `x` in the `m`-th term. -/
def stab (m : ℕ) : Subgroup A.perms where
  carrier := {π | x⁻¹ * (π : Equiv.Perm H) x ∈ A.filt m}
  one_mem' := by simp [one_mem]
  mul_mem' := by
    intro π σ hπ hσ
    show x⁻¹ * ((π : Equiv.Perm H) * σ) x ∈ A.filt m
    have h := A.map_filt π π.2 m x ((σ : Equiv.Perm H) x) hσ
    simpa [mul_assoc] using mul_mem hπ h
  inv_mem' := by
    intro π hπ
    show x⁻¹ * ((π⁻¹ : A.perms) : Equiv.Perm H) x ∈ A.filt m
    have h := A.map_filt _ (π⁻¹ : A.perms).2 m ((π : Equiv.Perm H) x) x
      (by simpa using inv_mem (show _ ∈ A.filt m from hπ))
    simpa using h

/-- The coordinates of the displacement of `x` by a permutation that fixes its coset. -/
def shift (m : ℕ) : A.stab x m →* Multiplicative (A.index m → ℤ) where
  toFun π := A.coord m ⟨_, π.2⟩
  map_one' := by
    rw [A.coord_eq_one_iff]
    simp [one_mem]
  map_mul' π σ := by
    rw [← map_mul]
    refine eq_of_inv_mul_eq_one ?_ |>.symm
    rw [← map_inv, ← map_mul, A.coord_eq_one_iff]
    have h := A.map_translate π π.1.2 m x _ σ.2
    simp only [mul_inv_cancel_left] at h
    simpa [mul_assoc] using h

/-- The permutations that fix all cosets of a good subgroup. -/
def fixing (M : Subgroup H) : Subgroup A.perms where
  carrier := {π | ∀ y, y⁻¹ * (π : Equiv.Perm H) y ∈ M}
  one_mem' y := by simp [one_mem]
  mul_mem' := by
    intro π σ hπ hσ y
    show y⁻¹ * ((π : Equiv.Perm H) * σ) y ∈ M
    simpa [mul_assoc] using mul_mem (hσ y) (hπ ((σ : Equiv.Perm H) y))
  inv_mem' := by
    intro π hπ y
    show y⁻¹ * ((π⁻¹ : A.perms) : Equiv.Perm H) y ∈ M
    simpa using inv_mem (hπ (((π⁻¹ : A.perms) : Equiv.Perm H) y))

/-- The permutations fixing all cosets form a subgroup of finite index. -/
theorem finiteIndex_fixing {M : Subgroup H} (hM : A.Good M) : (A.fixing M).FiniteIndex := by
  have := A.good_finiteIndex hM
  let lift : A.perms → H ⧸ M → H ⧸ M := fun π => Quotient.map' (π : Equiv.Perm H) fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    exact A.map_good π π.2 hM a b h
  have hlift : ∀ π σ : A.perms, lift (π * σ) = lift π ∘ lift σ := fun π σ => funext fun y =>
    QuotientGroup.induction_on y fun y => rfl
  let g : A.perms →* Equiv.Perm (H ⧸ M) :=
    { toFun := fun π => ⟨lift π, lift π⁻¹, fun y => by
          rw [← Function.comp_apply (f := lift π⁻¹), ← hlift, inv_mul_cancel]
          exact QuotientGroup.induction_on y fun y => rfl, fun y => by
          rw [← Function.comp_apply (f := lift π), ← hlift, mul_inv_cancel]
          exact QuotientGroup.induction_on y fun y => rfl⟩
      map_one' := Equiv.ext fun y => QuotientGroup.induction_on y fun y => rfl
      map_mul' := fun π σ => Equiv.ext fun y => congrFun (hlift π σ) y }
  have he : A.fixing M = g.ker := by
    ext π
    rw [MonoidHom.mem_ker, Equiv.ext_iff]
    constructor
    · intro h y
      induction y using QuotientGroup.induction_on with
      | H y => exact ((QuotientGroup.eq).2 (h y)).symm
    · exact fun h y => QuotientGroup.eq.1 (h (y : H ⧸ M)).symm
  rw [he]
  infer_instance

/-- Members of the join of two normal subgroups. -/
theorem mem_sup_of_normal {N K : Subgroup H} (hN : N.Normal) {z : H} (hz : z ∈ N ⊔ K) :
    ∃ a ∈ N, ∃ b ∈ K, a * b = z := by
  rwa [← SetLike.mem_coe, Subgroup.normal_mul, Set.mem_mul] at hz

/-- An element of the `m`-th term in the join of the next term and a congruence subgroup has
the coordinates of an element of the congruence subgroup. -/
theorem exists_coord_eq_smul {m : ℕ} {M : Subgroup H} {t : ℕ}
    (hM : ∀ z : A.filt m, (z : H) ∈ M → ∃ w : A.index m → ℤ, (A.coord m z).toAdd = t • w)
    (z : A.filt m) (hz : (z : H) ∈ A.filt (m + 1) ⊔ M) :
    ∃ w : A.index m → ℤ, (A.coord m z).toAdd = t • w := by
  obtain ⟨f, hf, ν, hν, e⟩ := mem_sup_of_normal (A.filt_normal _) hz
  have hν' : ν ∈ A.filt m := by
    rw [show ν = f⁻¹ * (z : H) by rw [← e, inv_mul_cancel_left]]
    exact mul_mem (inv_mem (A.filt_le m hf)) z.2
  obtain ⟨w, hw⟩ := hM ⟨ν, hν'⟩ hν
  refine ⟨w, ?_⟩
  rw [show z = ⟨f, A.filt_le m hf⟩ * ⟨ν, hν'⟩ from Subtype.ext e.symm, map_mul,
    (A.coord_eq_one_iff m _).2 hf, one_mul, hw]

/-- The congruence behind the induction step: a permutation fixing all cosets of `M`, followed by
one fixing the coset of `x` in the `m`-th term, displaces `x` as the second does. -/
theorem mul_mem_of_fixing {m : ℕ} {M : Subgroup H} (hM : A.Good M) {p s : A.perms}
    (hp : p ∈ A.fixing M) (hs : s ∈ A.stab x m) :
    ((x⁻¹ * (s : Equiv.Perm H) x))⁻¹ * (x⁻¹ * ((p * s : A.perms) : Equiv.Perm H) x) ∈
      A.filt (m + 1) ⊔ M := by
  have h := A.map_translate p p.2 m x _ hs
  rw [mul_inv_cancel_left] at h
  have h1 : (x * (x⁻¹ * (s : Equiv.Perm H) x))⁻¹ *
      ((p : Equiv.Perm H) x * (x⁻¹ * (s : Equiv.Perm H) x)) ∈ A.filt (m + 1) ⊔ M := by
    refine Subgroup.mem_sup_right ?_
    have := (A.good_normal hM).conj_mem _ (hp x) (x⁻¹ * (s : Equiv.Perm H) x)⁻¹
    simpa [mul_assoc] using this
  simpa [mul_assoc] using mul_mem h1 (show _ ∈ A.filt (m + 1) ⊔ M from Subgroup.mem_sup_left h)

/-- The congruence property: near displacements come from near permutations. -/
theorem exists_congruence (m : ℕ) (N : Subgroup A.perms) [N.Normal] [N.FiniteIndex] :
    ∃ M, A.Good M ∧ ∀ π : A.perms, x⁻¹ * (π : Equiv.Perm H) x ∈ A.filt m ⊔ M →
      ∃ p ∈ N, ∃ s ∈ A.stab x m, π = p * s := by
  induction m generalizing N with
  | zero =>
    exact ⟨⊤, A.good_top, fun π _ => ⟨1, N.one_mem, π, by
      show x⁻¹ * (π : Equiv.Perm H) x ∈ A.filt 0
      simp [A.filt_zero], (one_mul π).symm⟩⟩
  | succ m ih =>
    classical
    have := A.finite_index m
    -- a modulus seeing the image of the permutations in `N`
    let B : AddSubgroup (A.index m → ℤ) :=
      Subgroup.toAddSubgroup' ((N.subgroupOf (A.stab x m)).map (A.shift x m))
    have hB : ∀ {v}, v ∈ B ↔ ∃ s : A.stab x m, (s : A.perms) ∈ N ∧ (A.shift x m s).toAdd = v := by
      intro v
      simp only [B, Subgroup.mem_toAddSubgroup', Subgroup.mem_map, Subgroup.mem_subgroupOf]
      exact exists_congr fun s => and_congr_right fun _ =>
        ⟨fun e => by rw [e]; rfl, fun e => by rw [← e]; rfl⟩
    have := fun q : A.stab x m ⧸ N.subgroupOf (A.stab x m) => (A.shift x m q.out).toAdd
    obtain ⟨t, ht, htB⟩ : ∃ t : ℕ, t ≠ 0 ∧
        ∀ s : A.stab x m, (∃ w, (A.shift x m s).toAdd = t • w) → (A.shift x m s).toAdd ∈ B := by
      have : Fintype (A.stab x m ⧸ N.subgroupOf (A.stab x m)) := Fintype.ofFinite _
      have h : ∀ q : A.stab x m ⧸ N.subgroupOf (A.stab x m), ∃ t : ℕ, t ≠ 0 ∧
          ((A.shift x m q.out).toAdd ∉ B → ∀ w, (A.shift x m q.out).toAdd - t • w ∉ B) := fun q => by
        by_cases hq : (A.shift x m q.out).toAdd ∈ B
        · exact ⟨1, one_ne_zero, fun h => absurd hq h⟩
        · obtain ⟨t, ht, h⟩ := exists_congruence_not_mem B hq
          exact ⟨t, ht, fun _ => h⟩
      choose t ht htB using h
      refine ⟨∏ q, t q, Finset.prod_ne_zero_iff.2 fun q _ => ht q, fun s ⟨w, hw⟩ => ?_⟩
      set q : A.stab x m ⧸ N.subgroupOf (A.stab x m) := QuotientGroup.mk s
      have hd : q.out⁻¹ * s ∈ N.subgroupOf (A.stab x m) :=
        QuotientGroup.eq.1 (QuotientGroup.out_eq' q)
      have hd' : (A.shift x m (q.out⁻¹ * s)).toAdd ∈ B :=
        hB.2 ⟨_, Subgroup.mem_subgroupOf.1 hd, rfl⟩
      rw [map_mul, map_inv, toAdd_mul, toAdd_inv] at hd'
      by_contra hsB
      have hqB : (A.shift x m q.out).toAdd ∉ B := fun hmem => hsB <| by
        simpa using add_mem hmem hd'
      obtain ⟨c, hc⟩ : t q ∣ ∏ q, t q := Finset.dvd_prod_of_mem _ (Finset.mem_univ q)
      refine htB q hqB (c • w) ?_
      rw [← mul_smul, ← hc, ← hw]
      simpa [sub_eq_add_neg, add_comm] using neg_mem hd'
    obtain ⟨Mt, hMt, hres⟩ := A.residual m t ht
    have := A.finiteIndex_fixing hMt
    obtain ⟨M', hM', hM'π⟩ := ih (N ⊓ (A.fixing Mt).normalCore)
    refine ⟨M' ⊓ Mt, A.good_inf hM' hMt, fun π hπ => ?_⟩
    obtain ⟨p, hp, s, hs, rfl⟩ := hM'π π (sup_le_sup (A.filt_le m) inf_le_left hπ)
    have h := A.mul_mem_of_fixing x hMt (Subgroup.normalCore_le _ hp.2) hs
    have hz : x⁻¹ * (s : Equiv.Perm H) x ∈ A.filt (m + 1) ⊔ Mt := by
      have := mul_mem (sup_le_sup (le_refl (A.filt (m + 1))) (inf_le_right : M' ⊓ Mt ≤ Mt) hπ) (inv_mem h)
      simpa [mul_assoc] using this
    obtain ⟨r, hrN, hr⟩ := hB.1 (htB ⟨s, hs⟩ (A.exists_coord_eq_smul hres ⟨_, hs⟩ hz))
    refine ⟨p * r, mul_mem hp.1 hrN, (r : A.perms)⁻¹ * s, ?_, by simp [mul_assoc]⟩
    have h1 : A.shift x m (r⁻¹ * ⟨s, hs⟩) = 1 := by
      rw [map_mul, map_inv, Multiplicative.toAdd.injective hr, inv_mul_cancel]
    exact (A.coord_eq_one_iff m _).1 h1

/-- **Separation of orbits.**  An element outside the orbit of `x` stays outside modulo some
congruence subgroup. -/
theorem exists_separating {x' : H} (h : ∀ π ∈ A.perms, π x ≠ x') :
    ∃ M, A.Good M ∧ ∀ π ∈ A.perms, x'⁻¹ * π x ∉ M := by
  suffices key : ∀ m x x', (∀ π ∈ A.perms, x'⁻¹ * π x ∉ A.filt m) →
      ∃ M, A.Good M ∧ ∀ π ∈ A.perms, x'⁻¹ * π x ∉ A.filt m ⊔ M by
    obtain ⟨M, hM, hsep⟩ := key A.length x x' fun π hπ hm => h π hπ
      (inv_mul_eq_one.1 (by simpa [A.filt_length] using hm)).symm
    exact ⟨M, hM, fun π hπ hm => hsep π hπ (Subgroup.mem_sup_right hm)⟩
  clear h
  intro m
  induction m with
  | zero =>
    intro x x' h
    exact absurd (by simp [A.filt_zero]) (h 1 A.perms.one_mem)
  | succ m ih =>
    intro x x' h
    by_cases h0 : ∀ π ∈ A.perms, x'⁻¹ * π x ∉ A.filt m
    · obtain ⟨M, hM, hsep⟩ := ih x x' h0
      exact ⟨M, hM, fun π hπ hm => hsep π hπ (sup_le_sup_right (A.filt_le m) M hm)⟩
    push Not at h0
    obtain ⟨π₀, hπ₀, hz⟩ := h0
    -- it is enough to separate from the orbit of `π₀ x`
    suffices hsuff : ∀ y, x'⁻¹ * y ∈ A.filt m → (∀ π ∈ A.perms, x'⁻¹ * π y ∉ A.filt (m + 1)) →
        ∃ M, A.Good M ∧ ∀ π ∈ A.perms, x'⁻¹ * π y ∉ A.filt (m + 1) ⊔ M by
      obtain ⟨M, hM, hsep⟩ := hsuff (π₀ x) hz fun π hπ => h (π * π₀) (mul_mem hπ hπ₀)
      refine ⟨M, hM, fun π hπ => ?_⟩
      simpa using hsep (π * π₀⁻¹) (mul_mem hπ (inv_mem hπ₀))
    clear h x π₀ hπ₀ hz
    intro x hz h
    have := A.finite_index m
    set z : A.filt m := ⟨x⁻¹ * x', by simpa using inv_mem hz⟩
    let B : AddSubgroup (A.index m → ℤ) := Subgroup.toAddSubgroup' (A.shift x m).range
    have hzB : (A.coord m z).toAdd ∉ B := by
      rintro ⟨s, hs⟩
      refine h s s.1.2 ?_
      have h1 : A.coord m (z⁻¹ * ⟨_, s.2⟩) = 1 := by
        rw [map_mul, map_inv, inv_mul_eq_one]
        exact (Multiplicative.toAdd.injective hs).symm
      simpa [z, mul_assoc] using (A.coord_eq_one_iff m _).1 h1
    obtain ⟨t, ht, htB⟩ := exists_congruence_not_mem B hzB
    obtain ⟨Mt, hMt, hres⟩ := A.residual m t ht
    have := A.finiteIndex_fixing hMt
    obtain ⟨M', hM', hM'π⟩ := A.exists_congruence x m (A.fixing Mt).normalCore
    refine ⟨M' ⊓ Mt, A.good_inf hM' hMt, fun π hπ hm => ?_⟩
    have h0 : x⁻¹ * π x ∈ A.filt m ⊔ M' := by
      have h1 : x'⁻¹ * π x ∈ A.filt m ⊔ M' := sup_le_sup (A.filt_le m) inf_le_left hm
      have h2 : x⁻¹ * x' ∈ A.filt m ⊔ M' := Subgroup.mem_sup_left z.2
      simpa [mul_assoc] using mul_mem h2 h1
    obtain ⟨p, hp, s, hs, hps⟩ := hM'π ⟨π, hπ⟩ h0
    have h3 := A.mul_mem_of_fixing x hMt (Subgroup.normalCore_le _ hp) hs
    rw [← hps] at h3
    have h4 : ((z⁻¹ * ⟨_, hs⟩ : A.filt m) : H) ∈ A.filt (m + 1) ⊔ Mt := by
      have := mul_mem (sup_le_sup (le_refl (A.filt (m + 1))) (inf_le_right : M' ⊓ Mt ≤ Mt) hm) (inv_mem h3)
      simpa [z, mul_assoc] using this
    obtain ⟨w, hw⟩ := A.exists_coord_eq_smul hres _ h4
    refine htB (-w) ⟨⟨s, hs⟩, ?_⟩
    rw [map_mul, map_inv, toAdd_mul, toAdd_inv] at hw
    show (A.shift x m ⟨s, hs⟩).toAdd = _
    rw [smul_neg, sub_neg_eq_add, ← hw]
    simp [shift]
    rfl

end LayeredAction

end LinkHomotopy
