/-
Chevalley generators of a split reductive Lie algebra for a base of its roots.
-/
import Canon.Lie.Root
import Canon.Lemmas.Lie.SplitReductive.Basic

/-!
# Chevalley generators for a base

For a base `α` of the roots of a split reductive datum a root vector of each simple root and its
normalised opposite are Chevalley generators: the Cartan integers are integers, nonpositive off
the diagonal, and Serre's relations hold.  Bracketing with `e i` is onto the root vectors of
every weight that is positive on the coroot, so there are no multiples of simple roots and every
positive root is reached from a simple one.

## Main results

* `Lie.SplitReductive.Chevalley`: a choice of generators, which exists.
* `Lie.SplitReductive.Chevalley.mem_map_lie_e`: bracketing with `e i` is onto.
* `Lie.SplitReductive.Chevalley.rootVectors_sub_smul_ne_bot`: the reflected weight is a root.
-/

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace Lie.SplitReductive

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {H : LieSubalgebra ℂ g} {κ : LinearMap.BilinForm ℂ g} {ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ι : Type*} [Fintype ι] {α : ι → Module.Dual ℂ H}

omit [Module.Finite ℂ g] in
/-- A nonzero weight with a nonzero vector is a root. -/
theorem isRootOf_of_mem_rootVectors {β : Module.Dual ℂ H} (hβ : β ≠ 0) {x : g}
    (hx : x ∈ rootVectors H β) (hx0 : x ≠ 0) : H.IsRootOf ⊤ β :=
  ⟨hβ, x, LieSubmodule.mem_top x, hx0, mem_rootVectors.1 hx⟩

omit [Module.Finite ℂ g] in
/-- A weight whose coefficients on a base have both signs has no vector. -/
theorem rootVectors_eq_bot_of_mixed (hα : H.IsRootBase α) {c : ι → ℤ}
    (hp : ∃ i, 0 < c i) (hn : ∃ i, c i < 0) : rootVectors H (∑ i, c i • α i) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  by_contra hx0
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hn
  have hinj : ∀ c' : ι → ℤ, ∑ l, c l • α l = ∑ l, c' l • α l → c = c' := fun c' e => by
    funext l
    have h := Fintype.linearIndependent_iff.1 hα.2.2.1 (fun l => ((c l - c' l : ℤ) : ℂ)) (by
      simp only [Int.cast_smul_eq_zsmul, sub_smul, Finset.sum_sub_distrib, e, sub_self]) l
    exact sub_eq_zero.1 (Int.cast_eq_zero.1 h)
  have hne : ∑ l, c l • α l ≠ 0 := fun e => by
    have := congrFun (hinj 0 (by simpa using e)) i
    simp at this
    omega
  obtain ⟨c', hsign, e⟩ := hα.2.2.2 _ (isRootOf_of_mem_rootVectors hne hx hx0)
  obtain rfl := hinj c' e
  rcases hsign with h | h
  · exact absurd (h j) (not_le.2 hj)
  · exact absurd (h i) (not_le.2 hi)

omit [Module.Finite ℂ g] in
/-- The difference of two simple roots has no vector. -/
theorem rootVectors_sub_eq_bot (hα : H.IsRootBase α) {i j : ι} (hij : i ≠ j) :
    rootVectors H (α j - α i) = ⊥ := by
  classical
  have h := rootVectors_eq_bot_of_mixed hα (c := Pi.single j 1 - Pi.single i 1)
    ⟨j, by simp [hij.symm]⟩ ⟨i, by simp [hij]⟩
  simpa [sub_smul, Finset.sum_sub_distrib, Pi.single_apply] using h

/-- Chevalley generators for a base. -/
structure Chevalley (S : IsDatum H κ ρ) (α : ι → Module.Dual ℂ H) where
  /-- The family is a base. -/
  isBase : H.IsRootBase α
  /-- The vector of a simple root. -/
  e : ι → g
  /-- The normalised vector of the opposite root. -/
  f : ι → g
  e_mem : ∀ i, e i ∈ rootVectors H (α i)
  f_mem : ∀ i, f i ∈ rootVectors H (-α i)
  e_ne_zero : ∀ i, e i ≠ 0
  apply_e_f : ∀ i, κ (e i) (f i) = 2 / H.dualForm κ (α i) (α i)

omit [Module.Finite ℂ g] [Module.Finite ℂ V] in
/-- Chevalley generators exist. -/
theorem nonempty_chevalley (S : IsDatum H κ ρ) (hα : H.IsRootBase α) :
    Nonempty (Chevalley S α) := by
  choose e he he0 hea using fun i => (hα.2.1 i).2
  choose f hf hfe using fun i => S.exists_opposite (mem_rootVectors.2 (hea i)) (he0 i)
  exact ⟨⟨hα, e, f, fun i => mem_rootVectors.2 (hea i), hf, he0, hfe⟩⟩

namespace Chevalley

variable {S : IsDatum H κ ρ} (C : Chevalley S α)

/-- The simple coroot. -/
def h (_C : Chevalley S α) (i : ι) : H :=
  S.corootVec (α i)

include C in
/-- A simple root is not isotropic. -/
theorem length_ne_zero (i : ι) : H.dualForm κ (α i) (α i) ≠ 0 :=
  S.apply_self_ne_zero (C.isBase.2.1 i).1 (C.e_mem i) (C.e_ne_zero i)

/-- The generators of a simple root form a triple. -/
theorem triple (i : ι) : IsSl2Triple (C.h i : g) (C.e i) (C.f i) :=
  S.isSl2Triple (C.length_ne_zero i) (C.e_mem i) (C.f_mem i) (C.apply_e_f i)

omit [Module.Finite ℂ V] in
/-- A coroot brackets a root vector by the value of its weight. -/
theorem lie_h (i : ι) {β : Module.Dual ℂ H} {x : g} (hx : x ∈ rootVectors H β) :
    ⁅(C.h i : g), x⁆ = β (C.h i) • x :=
  mem_rootVectors.1 hx _

/-- **The value of a root on a simple coroot is an integer.** -/
theorem exists_int_apply_h (i : ι) {β : Module.Dual ℂ H} {x : g} (hx : x ∈ rootVectors H β)
    (hx0 : x ≠ 0) : ∃ k : ℤ, β (C.h i) = k :=
  (C.triple i).exists_int_of_lie_h hx0 (C.lie_h i hx)

/-- The weight of a vector of the representation takes an integer value on a simple coroot. -/
theorem exists_int_of_apply_eq (i : ι) {v : V} {μ : ℂ} (hv : v ≠ 0)
    (h : ρ (C.h i : g) v = μ • v) : ∃ k : ℤ, μ = k := by
  let _ := LieRingModule.compLieHom V ρ
  have : LieModule ℂ g V := LieModule.compLieHom V ρ
  exact (C.triple i).exists_int_of_lie_h (M := V) hv h

/-- The Cartan integer `α j (h i)`. -/
def cartan (i j : ι) : ℤ :=
  (C.exists_int_apply_h i (C.e_mem j) (C.e_ne_zero j)).choose

/-- The value of a simple root on a simple coroot. -/
theorem apply_h (i j : ι) : α j (C.h i) = (C.cartan i j : ℂ) :=
  (C.exists_int_apply_h i (C.e_mem j) (C.e_ne_zero j)).choose_spec

/-- The diagonal Cartan integers are `2`. -/
theorem cartan_self (i : ι) : C.cartan i i = 2 := by
  have h := C.apply_h i i
  rw [show α i (C.h i) = 2 from S.apply_corootVec_self (C.length_ne_zero i)] at h
  exact_mod_cast h.symm

omit [Module.Finite ℂ V] in
/-- The value of a linear form on a simple coroot, through the form. -/
theorem apply_h_eq (i : ι) (β : Module.Dual ℂ H) :
    β (C.h i) = 2 * H.dualForm κ β (α i) / H.dualForm κ (α i) (α i) :=
  S.apply_corootVec _ _

/-- The Cartan integers are symmetrised by the square lengths. -/
theorem length_mul_cartan (i j : ι) :
    H.dualForm κ (α i) (α i) * (C.cartan i j : ℂ) =
      H.dualForm κ (α j) (α j) * (C.cartan j i : ℂ) := by
  rw [← C.apply_h, ← C.apply_h, C.apply_h_eq, C.apply_h_eq,
    mul_div_cancel₀ _ (C.length_ne_zero i), mul_div_cancel₀ _ (C.length_ne_zero j),
    S.dualForm_comm]

/-- The vanishing of the Cartan integers is symmetric. -/
theorem cartan_eq_zero_symm {i j : ι} (h : C.cartan i j = 0) : C.cartan j i = 0 := by
  have e := C.length_mul_cartan i j
  rw [h, Int.cast_zero, mul_zero, eq_comm, mul_eq_zero] at e
  exact_mod_cast e.resolve_left (C.length_ne_zero j)

omit [Module.Finite ℂ g] [Module.Finite ℂ V] in
/-- Vectors of different simple roots and their opposites commute. -/
theorem lie_e_f_ne {i j : ι} (hij : i ≠ j) : ⁅C.e i, C.f j⁆ = 0 := by
  have h := lie_mem_rootVectors (C.e_mem i) (C.f_mem j)
  rw [← sub_eq_add_neg, rootVectors_sub_eq_bot C.isBase hij.symm] at h
  exact h

/-- The `e j` is primitive for the opposite triple of `i ≠ j`. -/
theorem primitive_symm {i j : ι} (hij : i ≠ j) :
    (C.triple i).symm.HasPrimitiveVectorWith (C.e j) (-(C.cartan i j : ℂ)) :=
  ⟨C.e_ne_zero j, by rw [neg_lie, C.lie_h i (C.e_mem j), C.apply_h, neg_smul],
    by rw [← lie_skew, C.lie_e_f_ne hij.symm, neg_zero]⟩

/-- The Cartan integers off the diagonal are not positive. -/
theorem cartan_nonpos {i j : ι} (hij : i ≠ j) : C.cartan i j ≤ 0 := by
  obtain ⟨m, hm⟩ := (C.primitive_symm hij).exists_nat
  have : -(C.cartan i j) = m := by exact_mod_cast hm
  omega

/-- **Serre's relation of the raising generators.** -/
theorem serre_e {i j : ι} (hij : i ≠ j) :
    (LieAlgebra.ad ℂ g (C.e i) ^ (1 - C.cartan i j).toNat) (C.e j) = 0 := by
  have hn := C.cartan_nonpos hij
  have hm : (-(C.cartan i j : ℂ)) = ((-C.cartan i j).toNat : ℕ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg]
  rw [show (1 - C.cartan i j).toNat = (-C.cartan i j).toNat + 1 by omega]
  exact (C.primitive_symm hij).pow_toEnd_f_eq_zero_of_eq_nat hm

include C in
/-- The opposite of the vectors of the generators, for the opposite base. -/
theorem isBase_neg : H.IsRootBase fun i => -α i := by
  refine ⟨C.isBase.1, fun i => isRootOf_of_mem_rootVectors
    (neg_ne_zero.2 (C.isBase.2.1 i).1) (C.f_mem i) (C.triple i).f_ne_zero,
    ?_, fun β hβ => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    refine Fintype.linearIndependent_iff.1 C.isBase.2.2.1 c ?_ i
    simpa using hc
  · obtain ⟨c, hc, rfl⟩ := C.isBase.2.2.2 β hβ
    exact ⟨-c, hc.symm.imp (fun h i => neg_nonneg.2 (h i)) (fun h i => neg_nonpos.2 (h i)),
      Finset.sum_congr rfl fun i _ => by simp⟩

/-- The generators of the opposite base. -/
def opp : Chevalley S fun i => -α i where
  isBase := C.isBase_neg
  e := C.f
  f := C.e
  e_mem := C.f_mem
  f_mem i := by rw [neg_neg]; exact C.e_mem i
  e_ne_zero i := (C.triple i).f_ne_zero
  apply_e_f i := by
    rw [S.symm, C.apply_e_f]
    simp

/-- The coroots of the opposite base are the opposite coroots. -/
theorem opp_h (i : ι) : C.opp.h i = -C.h i := by
  simp [Chevalley.h, IsDatum.corootVec, IsDatum.dualVec]

/-- The Cartan integers of the opposite base. -/
theorem opp_cartan (i j : ι) : C.opp.cartan i j = C.cartan i j := by
  have h := C.opp.apply_h i j
  rw [C.opp_h, LinearMap.neg_apply, map_neg, neg_neg, C.apply_h] at h
  exact_mod_cast h.symm

/-- Serre's relation of the lowering generators. -/
theorem serre_f {i j : ι} (hij : i ≠ j) :
    (LieAlgebra.ad ℂ g (C.f i) ^ (1 - C.cartan i j).toNat) (C.f j) = 0 := by
  rw [← C.opp_cartan]
  exact C.opp.serre_e hij

omit [Module.Finite ℂ V] in
/-- A functional on the vectors of a weight is pairing with a vector of the opposite weight. -/
theorem exists_pairing (_C : Chevalley S α) (β : Module.Dual ℂ H)
    (φ : Module.Dual ℂ (rootVectors H β)) :
    ∃ y ∈ rootVectors H (-β), ∀ x : rootVectors H β, φ x = κ (x : g) y := by
  let Φ : rootVectors H (-β) →ₗ[ℂ] Module.Dual ℂ (rootVectors H β) :=
    (κ.compl₁₂ (rootVectors H β).subtype (rootVectors H (-β)).subtype).flip
  have htop : LinearMap.range Φ = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range Φ)]
    refine eq_top_iff.2 fun ψ _ => (Submodule.mem_dualAnnihilator _).2 fun x hx => ?_
    have hx0 : x = 0 := by
      by_contra h0
      obtain ⟨y, hy, hne⟩ := S.exists_apply_ne_zero x.2 fun e => h0 (Subtype.ext e)
      exact hne ((Submodule.mem_dualCoannihilator _).1 hx _ ⟨⟨y, hy⟩, rfl⟩)
    rw [hx0, map_zero]
  obtain ⟨y, hy⟩ := htop.ge (Submodule.mem_top (x := φ))
  exact ⟨y, y.2, fun x => by rw [← hy]; rfl⟩

/-- **Bracketing with `e i` is onto the vectors of a weight that is positive on the coroot**,
other than the simple root itself. -/
theorem mem_map_lie_e (i : ι) {β : Module.Dual ℂ H} {k : ℤ} (hk : β (C.h i) = k) (hpos : 0 < k)
    {x : g} (hx : x ∈ rootVectors H β) :
    ∃ z ∈ rootVectors H (β - α i), ⁅C.e i, z⁆ = x := by
  by_contra! hne
  let W := (Submodule.map (LieAlgebra.ad ℂ g (C.e i)) (rootVectors H (β - α i))).comap
    (rootVectors H β).subtype
  have hW : (⟨x, hx⟩ : rootVectors H β) ∉ W := fun ⟨z, hz, e⟩ => hne z hz e
  obtain ⟨φ, hφx, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hW inferInstance
  obtain ⟨y, hy, hφy⟩ := C.exists_pairing β φ
  have hzero : ⁅C.e i, y⁆ = 0 := by
    by_contra h0
    have hmem := lie_mem_rootVectors (C.e_mem i) hy
    obtain ⟨z, hz, hzne⟩ := S.exists_apply_ne_zero hmem h0
    rw [neg_add_rev, neg_neg, ← sub_eq_add_neg] at hz
    have hmem' := lie_mem_rootVectors (C.e_mem i) hz
    rw [add_sub_cancel] at hmem'
    have h := Submodule.mem_map_of_mem (f := φ)
      (show (⟨⁅C.e i, z⁆, hmem'⟩ : rootVectors H β) ∈ W from ⟨z, hz, rfl⟩)
    rw [hφ, Submodule.mem_bot, hφy] at h
    apply hzne
    change κ ⁅C.e i, z⁆ y = 0 at h
    rw [← lie_skew, map_neg, LinearMap.neg_apply, S.invariant, neg_eq_zero, S.symm] at h
    exact h
  have hy0 : y ≠ 0 := fun h => hφx (by rw [hφy]; simp [h])
  have hw : ⁅(C.h i : g), y⁆ = ((-k : ℤ) : ℂ) • y := by
    rw [C.lie_h i hy, LinearMap.neg_apply, hk, Int.cast_neg]
  have := (C.triple i).weight_nonneg hy0 hw hzero
  omega

/-- **The vectors of a simple root form a line.** -/
theorem exists_smul_e (i : ι) {x : g} (hx : x ∈ rootVectors H (α i)) :
    ∃ c : ℂ, c • C.e i = x := by
  have hef : κ (C.e i) (C.f i) ≠ 0 := by
    rw [C.apply_e_f]
    exact div_ne_zero two_ne_zero (C.length_ne_zero i)
  refine ⟨κ x (C.f i) / κ (C.e i) (C.f i), ?_⟩
  by_contra hne
  have hd0 : x - (κ x (C.f i) / κ (C.e i) (C.f i)) • C.e i ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  obtain ⟨y, hy, hy'⟩ := S.exists_apply_ne_zero
    (Submodule.sub_mem _ hx (Submodule.smul_mem _ _ (C.e_mem i))) hd0
  -- every vector of the opposite weight is a multiple of `f i`
  set r := κ (C.e i) y / κ (C.e i) (C.f i)
  have hmem : y - r • C.f i ∈ rootVectors H (-α i) :=
    Submodule.sub_mem _ hy (Submodule.smul_mem _ _ (C.f_mem i))
  have hzero : ⁅C.e i, y - r • C.f i⁆ = 0 := by
    rw [S.lie_eq (C.e_mem i) hmem, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hef,
      sub_self, zero_smul]
  have hy0 : y = r • C.f i := by
    by_contra h0
    have hw : ⁅(C.h i : g), y - r • C.f i⁆ = ((-2 : ℤ) : ℂ) • (y - r • C.f i) := by
      rw [C.lie_h i hmem, LinearMap.neg_apply, C.apply_h, C.cartan_self, ← Int.cast_neg]
    have := (C.triple i).weight_nonneg (sub_ne_zero.2 h0) hw hzero
    omega
  rw [hy0, map_smul, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul, div_mul_cancel₀ _ hef, sub_self, mul_zero] at hy'
  exact hy' rfl

include C in
/-- No multiple of a simple root by a natural number above one is a root. -/
theorem rootVectors_nsmul_eq_bot (i : ι) (m : ℕ) (hm : 2 ≤ m) :
    rootVectors H (m • α i) = ⊥ := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := C.mem_map_lie_e i (k := 4) (β := (2 : ℕ) • α i)
      (by rw [LinearMap.smul_apply, C.apply_h, C.cartan_self]; norm_num) (by norm_num) hx
    obtain ⟨c, rfl⟩ := C.exists_smul_e i (x := z) (by simpa [two_nsmul] using hz)
    rw [lie_smul, lie_self, smul_zero]
  | succ m hm ih =>
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := C.mem_map_lie_e i (k := 2 * (m + 1)) (β := (m + 1) • α i)
      (by rw [LinearMap.smul_apply, C.apply_h, C.cartan_self, nsmul_eq_mul]; push_cast; ring)
      (by omega) hx
    rw [succ_nsmul, add_sub_cancel_right, ih, Submodule.mem_bot] at hz
    rw [hz, lie_zero]

/-- **The reflection of a root that is positive on the coroot is a root.** -/
theorem rootVectors_sub_smul_ne_bot (i : ι) {β : Module.Dual ℂ H} {k : ℕ}
    (hk : β (C.h i) = k) {x : g} (hx : x ∈ rootVectors H β) (hx0 : x ≠ 0) :
    ∃ y ∈ rootVectors H (β - k • α i), y ≠ 0 := by
  refine ⟨(LieModule.toEnd ℂ g g (C.f i) ^ k) x, ?_,
    (C.triple i).pow_toEnd_f_ne_zero_of_lie_h hx0 (by rw [C.lie_h i hx, hk])⟩
  clear hk
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, LieModule.toEnd_apply_apply]
    have := lie_mem_rootVectors (C.f_mem i) ih
    convert this using 2
    module

/-- The reflection keeps the square length. -/
theorem length_sub_smul (i : ι) {β : Module.Dual ℂ H} {k : ℕ} (hk : β (C.h i) = k) :
    H.dualForm κ (β - k • α i) (β - k • α i) = H.dualForm κ β β := by
  rw [C.apply_h_eq, div_eq_iff (C.length_ne_zero i)] at hk
  simp only [← Nat.cast_smul_eq_nsmul ℂ, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, S.dualForm_comm (α i) β]
  linear_combination (-(k : ℂ)) * hk

end Chevalley

end Lie.SplitReductive
