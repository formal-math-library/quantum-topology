/-
The homology of a filtered matrix complex over an algebra, bounded by its first page.
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Filtered complexes with a finite-dimensional first page

Let `R` be an algebra over a field `K` and `M` a square matrix over `R` with `M * M = 0` and no
entry that lowers a level `η`.  The spaces may be infinite-dimensional over `K`; only the homology
of the part of level `0` is assumed finite-dimensional, given as a space `E` with a map `Φ` from
the cycles of level `0`.  If the part of level `1` induces `d` on `E`, then the homology of `M` is
finite-dimensional of dimension at most that of the homology of `d`.

The proof works with leading components: the classes of cycles from level `p` on are spanned,
modulo those from level `p + 1` on, by lifts of a complement of the leading components of
boundaries among those of cycles.  The latter lie in independent subspaces of `ker d` and the
former span at least `range d`.

## Main results

* `FloerLinks.GrigsbyNi.finrank_homology_add_le_firstPage`: the bound.
-/

open Module Matrix

namespace FloerLinks

namespace GrigsbyNi

variable {K R σ E : Type*} [Field K] [CommRing R] [Algebra K R]

/-- The entries of a matrix that raise the level by exactly `r`; `Matrix.heightPart` is the same
over a field. -/
def levelPart (η : σ → ℕ) (r : ℕ) (M : Matrix σ σ R) : Matrix σ σ R :=
  of fun x y => if η y = η x + r then M x y else 0

/-- The value of `levelPart`. -/
theorem levelPart_apply (η : σ → ℕ) (r : ℕ) (M : Matrix σ σ R) (x y : σ) :
    levelPart η r M x y = if η y = η x + r then M x y else 0 := rfl

/-- The component of a function at the level `p`. -/
def levelProj (η : σ → ℕ) (p : ℕ) : (σ → R) →ₗ[R] (σ → R) where
  toFun v x := if η x = p then v x else 0
  map_add' v w := by funext x; by_cases h : η x = p <;> simp [h]
  map_smul' c v := by funext x; by_cases h : η x = p <;> simp [h]

/-- The value of `levelProj`. -/
theorem levelProj_apply (η : σ → ℕ) (p : ℕ) (v : σ → R) (x : σ) :
    levelProj η p v x = if η x = p then v x else 0 := rfl

/-- The functions supported on the levels from `p` on. -/
def levelsFrom (η : σ → ℕ) (p : ℕ) : Submodule R (σ → R) :=
  Submodule.pi {x | η x < p} fun _ => ⊥

variable {η : σ → ℕ} {p q : ℕ} {v : σ → R}

/-- Membership in `levelsFrom`. -/
theorem mem_levelsFrom : v ∈ levelsFrom η p ↔ ∀ x, η x < p → v x = 0 := by
  simp [levelsFrom, Submodule.mem_pi]

/-- A component is supported from its level on. -/
theorem levelProj_mem_levelsFrom (η : σ → ℕ) (p : ℕ) (v : σ → R) :
    levelProj η p v ∈ levelsFrom η p :=
  mem_levelsFrom.2 fun _ hx => if_neg hx.ne

/-- The components of a component. -/
theorem levelProj_levelProj (η : σ → ℕ) (p q : ℕ) (v : σ → R) :
    levelProj η q (levelProj η p v) = if q = p then levelProj η p v else 0 := by
  funext x
  split_ifs <;> simp only [levelProj_apply, Pi.zero_apply] <;> split_ifs <;> first | rfl | omega

/-- A function from level `p` on whose component at `p` vanishes is supported from `p + 1` on. -/
theorem mem_levelsFrom_succ (hv : v ∈ levelsFrom η p) (h0 : levelProj η p v = 0) :
    v ∈ levelsFrom η (p + 1) :=
  mem_levelsFrom.2 fun x hx => by
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hx) with h | h
    · exact mem_levelsFrom.1 hv x h
    · simpa [levelProj_apply, h] using congrFun h0 x

/-- A function is the sum of its components. -/
theorem sum_levelProj [Fintype σ] (η : σ → ℕ) (v : σ → R) {N : ℕ} (hN : ∀ x, η x < N) :
    ∑ p : Fin N, levelProj η p v = v := by
  funext x
  rw [Finset.sum_apply, Finset.sum_eq_single (⟨η x, hN x⟩ : Fin N)]
  · simp [levelProj_apply]
  · exact fun b _ hb => if_neg fun h => hb (Fin.ext h.symm)
  · simp

variable [Fintype σ] {M : Matrix σ σ R}

/-- The part of level `0` commutes with taking components. -/
theorem levelProj_vecMul_levelPart_zero (η : σ → ℕ) (M : Matrix σ σ R) (p : ℕ) (v : σ → R) :
    levelProj η p (v ᵥ* levelPart η 0 M) = levelProj η p v ᵥ* levelPart η 0 M := by
  funext y
  simp only [levelProj_apply, vecMul, dotProduct, levelPart_apply, add_zero]
  split_ifs with hy
  · refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> first | omega | simp
  · refine (Finset.sum_eq_zero fun x _ => ?_).symm
    split_ifs <;> first | omega | simp

/-- A matrix that does not lower the level keeps the functions from `p` on. -/
theorem vecMul_mem_levelsFrom (hM : ∀ x y, M x y ≠ 0 → η x ≤ η y) (hv : v ∈ levelsFrom η p) :
    v ᵥ* M ∈ levelsFrom η p := by
  refine mem_levelsFrom.2 fun y hy => Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : η x < p
  · simp [mem_levelsFrom.1 hv x hx]
  · show v x * M x y = 0
    rw [not_ne_iff.1 fun h => absurd (hM x y h) (by omega), mul_zero]

/-- The leading component of an image is the image of the leading component at level `0`. -/
theorem levelProj_vecMul (hM : ∀ x y, M x y ≠ 0 → η x ≤ η y) (hv : v ∈ levelsFrom η p) :
    levelProj η p (v ᵥ* M) = levelProj η p v ᵥ* levelPart η 0 M := by
  funext y
  simp only [levelProj_apply, vecMul, dotProduct, levelPart_apply, add_zero]
  split_ifs with hy
  · refine Finset.sum_congr rfl fun x _ => ?_
    rcases lt_trichotomy (η x) p with hx | hx | hx
    · simp [mem_levelsFrom.1 hv x hx]
    · simp [hx, hy]
    · rw [not_ne_iff.1 fun h => absurd (hM x y h) (by omega)]
      split_ifs <;> simp
  · refine (Finset.sum_eq_zero fun x _ => ?_).symm
    split_ifs <;> first | omega | simp

/-- The second component of an image comes from the parts of level `1` and `0`. -/
theorem levelProj_succ_vecMul (hM : ∀ x y, M x y ≠ 0 → η x ≤ η y) (hv : v ∈ levelsFrom η p) :
    levelProj η (p + 1) (v ᵥ* M) = levelProj η p v ᵥ* levelPart η 1 M +
      levelProj η (p + 1) v ᵥ* levelPart η 0 M := by
  funext y
  simp only [levelProj_apply, vecMul, dotProduct, levelPart_apply, add_zero, Pi.add_apply,
    ← Finset.sum_add_distrib]
  split_ifs with hy
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : η x < p
    · simp [mem_levelsFrom.1 hv x hx]
    by_cases h : M x y = 0
    · simp [h]
    have := hM x y h
    split_ifs <;> first | omega | simp
  · refine (Finset.sum_eq_zero fun x _ => ?_).symm
    split_ifs <;> first | omega | simp

/-- The part of level `0` of a differential is a differential. -/
theorem vecMul_levelPart_zero_sq (hM : ∀ x y, M x y ≠ 0 → η x ≤ η y) (hMM : M * M = 0)
    (v : σ → R) : v ᵥ* levelPart η 0 M ᵥ* levelPart η 0 M = 0 := by
  funext x
  have hu := levelProj_mem_levelsFrom η (η x) v
  have key : levelProj η (η x) (v ᵥ* levelPart η 0 M ᵥ* levelPart η 0 M) = 0 := by
    have h := levelProj_vecMul hM (vecMul_mem_levelsFrom hM hu)
    rw [vecMul_vecMul _ M M, hMM, vecMul_zero, map_zero, levelProj_vecMul hM hu,
      levelProj_levelProj, if_pos rfl] at h
    rw [levelProj_vecMul_levelPart_zero, levelProj_vecMul_levelPart_zero, ← h]
  simpa [levelProj_apply] using congrFun key x

variable [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- **The homology is at most the homology of the first page.**  If `Φ` identifies the homology
of the part of level `0` with the finite-dimensional space `E` and carries the part of level `1`
to `d`, then the homology of the matrix is finite-dimensional, and its dimension plus twice the
rank of `d` is at most that of `E`. -/
theorem finrank_homology_add_le_firstPage (hM : ∀ x y, M x y ≠ 0 → η x ≤ η y)
    (hMM : M * M = 0) (Φ : (σ → R) →ₗ[K] E) (d : E →ₗ[K] E)
    (hsurj : ∀ e, ∃ v : σ → R, v ᵥ* levelPart η 0 M = 0 ∧ Φ v = e)
    (hker : ∀ v : σ → R, v ᵥ* levelPart η 0 M = 0 →
      (Φ v = 0 ↔ ∃ c : σ → R, c ᵥ* levelPart η 0 M = v))
    (hd : ∀ v : σ → R, v ᵥ* levelPart η 0 M = 0 → Φ (v ᵥ* levelPart η 1 M) = d (Φ v)) :
    FiniteDimensional K (↥(LinearMap.ker (M.vecMulLinear.restrictScalars K)) ⧸
        (LinearMap.range (M.vecMulLinear.restrictScalars K)).comap
          (LinearMap.ker (M.vecMulLinear.restrictScalars K)).subtype) ∧
      finrank K (↥(LinearMap.ker (M.vecMulLinear.restrictScalars K)) ⧸
          (LinearMap.range (M.vecMulLinear.restrictScalars K)).comap
            (LinearMap.ker (M.vecMulLinear.restrictScalars K)).subtype) +
        2 * finrank K (LinearMap.range d) ≤ finrank K E := by
  set D := M.vecMulLinear.restrictScalars K with hDdef
  have hDv : ∀ v, D v = v ᵥ* M := fun v => rfl
  set Z := LinearMap.ker D with hZdef
  set B := LinearMap.range D with hBdef
  have hBZ : B ≤ Z := by
    rintro _ ⟨c, rfl⟩
    rw [hZdef, LinearMap.mem_ker, hDv, hDv, vecMul_vecMul, hMM, vecMul_zero]
  have hDZ : ∀ z ∈ Z, z ᵥ* M = 0 := fun z hz => LinearMap.mem_ker.1 hz
  have hΦ0 : ∀ c : σ → R, Φ (c ᵥ* levelPart η 0 M) = 0 := fun c =>
    (hker _ (vecMul_levelPart_zero_sq hM hMM c)).2 ⟨c, rfl⟩
  set N := Finset.univ.sup η + 1 with hNdef
  have hN : ∀ x, η x < N := fun x => Nat.lt_succ_iff.2 (Finset.le_sup (Finset.mem_univ x))
  let F : ℕ → Submodule K (σ → R) := fun p => (levelsFrom η p).restrictScalars K
  let L : ℕ → (σ → R) →ₗ[K] E := fun p => Φ ∘ₗ (levelProj η p).restrictScalars K
  let ZE : ℕ → Submodule K E := fun p => (Z ⊓ F p).map (L p)
  let BE : ℕ → Submodule K E := fun p => (B ⊓ F p).map (L p)
  have hBEZE : ∀ p, BE p ≤ ZE p := fun p => Submodule.map_mono (inf_le_inf_right _ hBZ)
  -- leading components of cycles are cycles of level `0`
  have hlead : ∀ p, ∀ z ∈ Z ⊓ F p, levelProj η p z ᵥ* levelPart η 0 M = 0 := by
    intro p z hz
    rw [← levelProj_vecMul hM hz.2, hDZ z hz.1, map_zero]
  -- they lie in independent subspaces of the kernel of `d`
  have hZd : ∀ p, ZE p ≤ LinearMap.ker d := by
    rintro p _ ⟨z, hz, rfl⟩
    show d (Φ (levelProj η p z)) = 0
    have h := levelProj_succ_vecMul hM hz.2
    rw [hDZ z hz.1, map_zero] at h
    rw [← hd _ (hlead p z hz), eq_neg_of_add_eq_zero_left h.symm, map_neg, hΦ0, neg_zero]
  have hsum : ∑ p : Fin N, finrank K (ZE p) ≤ finrank K (LinearMap.ker d) := by
    let Θ : (∀ p : Fin N, ZE p) →ₗ[K] LinearMap.ker d :=
      ∑ p : Fin N, Submodule.inclusion (hZd p) ∘ₗ LinearMap.proj p
    have hΘ : ∀ a, (Θ a : E) = ∑ p : Fin N, (a p : E) := fun a => by
      simp [Θ, Submodule.inclusion_apply]
    rw [← finrank_pi_fintype K (M := fun p : Fin N => ↥(ZE p))]
    refine LinearMap.finrank_le_finrank_of_injective (f := Θ) ?_
    refine (injective_iff_map_eq_zero Θ).2 fun a ha => funext fun q => Subtype.ext ?_
    choose z hz hza using fun p => (a p).2
    have h0 : Φ (∑ p : Fin N, levelProj η p (z p)) = 0 := by
      have h := congrArg Subtype.val ha
      rw [hΘ, ZeroMemClass.coe_zero] at h
      rw [map_sum, ← h]
      exact Finset.sum_congr rfl fun p _ => hza p
    have hcyc : (∑ p : Fin N, levelProj η p (z p)) ᵥ* levelPart η 0 M = 0 := by
      rw [sum_vecMul]
      exact Finset.sum_eq_zero fun p _ => hlead p _ (hz p)
    obtain ⟨c, hc⟩ := (hker _ hcyc).1 h0
    have hq : levelProj η q (∑ p : Fin N, levelProj η p (z p)) = levelProj η q (z q) := by
      rw [map_sum, Finset.sum_eq_single q]
      · rw [levelProj_levelProj, if_pos rfl]
      · intro p _ hp
        rw [levelProj_levelProj, if_neg fun h => hp (Fin.ext h).symm]
      · simp
    rw [← hc, levelProj_vecMul_levelPart_zero] at hq
    rw [← hza q]
    show Φ (levelProj η q (z q)) = 0
    rw [← hq, hΦ0]
  -- those of boundaries span the range of `d`
  have hrange : finrank K (LinearMap.range d) ≤ ∑ p : Fin N, finrank K (BE p) := by
    let Ψ : (∀ p : Fin N, BE p) →ₗ[K] E :=
      ∑ p : Fin N, (BE p).subtype ∘ₗ LinearMap.proj p
    have hle : LinearMap.range d ≤ LinearMap.range Ψ := by
      have hone : ∀ (p : Fin N) (e : E), e ∈ BE p → e ∈ LinearMap.range Ψ := fun p e he =>
        ⟨Pi.single p ⟨e, he⟩, by
          simp only [Ψ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
            LinearMap.proj_apply, Submodule.subtype_apply]
          rw [Finset.sum_eq_single p]
          · simp
          · exact fun q _ hq => by simp [Pi.single_eq_of_ne hq]
          · simp⟩
      rintro _ ⟨e, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hsurj e
      rw [← sum_levelProj η v hN]
      rw [map_sum, map_sum]
      refine sum_mem fun p _ => ?_
      have hw : levelProj η p v ∈ levelsFrom η (p : ℕ) := levelProj_mem_levelsFrom η p v
      have hw0 : levelProj η p v ᵥ* levelPart η 0 M = 0 := by
        rw [← levelProj_vecMul_levelPart_zero, hv, map_zero]
      have hs : levelProj η ((p : ℕ) + 1) (levelProj η p v ᵥ* M) =
          levelProj η p v ᵥ* levelPart η 1 M := by
        rw [levelProj_succ_vecMul hM hw, levelProj_levelProj, if_pos rfl, levelProj_levelProj,
          if_neg (by omega), zero_vecMul, add_zero]
      by_cases hp : (p : ℕ) + 1 < N
      · refine hone ⟨(p : ℕ) + 1, hp⟩ _ ⟨levelProj η p v ᵥ* M, ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
        · refine mem_levelsFrom_succ (vecMul_mem_levelsFrom hM hw) ?_
          rw [levelProj_vecMul hM hw, levelProj_levelProj, if_pos rfl, hw0]
        · show Φ (levelProj η ((p : ℕ) + 1) (levelProj η p v ᵥ* M)) = _
          rw [hs, hd _ hw0]
      · have : levelProj η ((p : ℕ) + 1) (levelProj η p v ᵥ* M) = 0 := funext fun x =>
          if_neg fun h => hp (lt_of_eq_of_lt h.symm (hN x))
        rw [← hd _ hw0, ← hs, this, map_zero]
        exact zero_mem _
    calc finrank K (LinearMap.range d) ≤ finrank K (LinearMap.range Ψ) := Submodule.finrank_mono hle
      _ ≤ finrank K (∀ p : Fin N, BE p) := Ψ.finrank_range_le
      _ = _ := finrank_pi_fintype K
  -- complements and their lifts to cycles
  have hU : ∀ p, ∃ U : Submodule K E, U ≤ ZE p ∧ BE p ⊔ U = ZE p ∧
      finrank K (BE p) + finrank K U = finrank K (ZE p) := by
    intro p
    obtain ⟨C, hC⟩ := (BE p).exists_isCompl
    have hsup : BE p ⊔ C ⊓ ZE p = ZE p := by
      rw [← sup_inf_assoc_of_le C (hBEZE p), hC.sup_eq_top, top_inf_eq]
    refine ⟨C ⊓ ZE p, inf_le_right, hsup, ?_⟩
    have h := Submodule.finrank_sup_add_finrank_inf_eq (BE p) (C ⊓ ZE p)
    rw [hsup, ← inf_assoc, hC.inf_eq_bot, bot_inf_eq, finrank_bot] at h
    omega
  choose U hUle hUsup hUdim using hU
  choose s hs using fun p : ℕ => ((L p).submoduleMap (Z ⊓ F p)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 ((L p).submoduleMap_surjective (Z ⊓ F p)))
  let lift : ∀ p : ℕ, U p →ₗ[K] Z := fun p =>
    Submodule.inclusion inf_le_left ∘ₗ s p ∘ₗ Submodule.inclusion (hUle p)
  let Q := (↥Z ⧸ B.comap Z.subtype)
  let Λ : (∀ p : Fin N, U p) →ₗ[K] Q :=
    ∑ p : Fin N, (B.comap Z.subtype).mkQ ∘ₗ lift p ∘ₗ LinearMap.proj p
  have hΛ : Function.Surjective Λ := by
    suffices h : ∀ j p, N ≤ p + j → ∀ z : Z, (z : σ → R) ∈ F p →
        (B.comap Z.subtype).mkQ z ∈ LinearMap.range Λ by
      intro c
      obtain ⟨z, rfl⟩ := (B.comap Z.subtype).mkQ_surjective c
      exact h N 0 (by omega) z (mem_levelsFrom.2 fun x hx => absurd hx (Nat.not_lt_zero _))
    intro j
    induction j with
    | zero =>
      intro p hp z hz
      have : z = 0 := Subtype.ext (funext fun x => mem_levelsFrom.1 hz x ((hN x).trans_le hp))
      rw [this, map_zero]
      exact zero_mem _
    | succ j ih =>
      intro p hp z hz
      by_cases hpN : N ≤ p + j
      · exact ih p hpN z hz
      have hpN : p < N := by omega
      have hzE : L p z ∈ BE p ⊔ U p := by
        rw [hUsup]
        exact ⟨z, ⟨z.2, hz⟩, rfl⟩
      obtain ⟨_, ⟨b, hb, rfl⟩, u, hu, hbu⟩ := Submodule.mem_sup.1 hzE
      set y := s p ⟨u, hUle p hu⟩ with hy
      have hyu : L p y = u := congrArg Subtype.val (LinearMap.congr_fun (hs p) ⟨u, hUle p hu⟩)
      let r : σ → R := (z : σ → R) - b - y
      have hrZ : r ∈ Z := sub_mem (sub_mem z.2 (hBZ hb.1)) y.2.1
      have hrF : r ∈ F p := sub_mem (sub_mem hz hb.2) y.2.2
      have hr0 : Φ (levelProj η p r) = 0 := by
        show L p r = 0
        rw [map_sub, map_sub, hyu, ← hbu]
        abel
      obtain ⟨c, hc⟩ := (hker _ (hlead p r ⟨hrZ, hrF⟩)).1 hr0
      let c' := levelProj η p c
      have hc' : c' ∈ levelsFrom η p := levelProj_mem_levelsFrom η p c
      have hlast : r - c' ᵥ* M ∈ levelsFrom η (p + 1) := by
        refine mem_levelsFrom_succ (sub_mem hrF (vecMul_mem_levelsFrom hM hc')) ?_
        rw [map_sub, levelProj_vecMul hM hc', levelProj_levelProj, if_pos rfl,
          ← levelProj_vecMul_levelPart_zero, hc, levelProj_levelProj, if_pos rfl, sub_self]
      have hrest : r - c' ᵥ* M ∈ Z := sub_mem hrZ (hBZ ⟨c', rfl⟩)
      have hnext := ih (p + 1) (by omega) ⟨r - c' ᵥ* M, hrest⟩ hlast
      have hlift : (B.comap Z.subtype).mkQ (lift p ⟨u, hu⟩) ∈ LinearMap.range Λ :=
        ⟨Pi.single ⟨p, hpN⟩ ⟨u, hu⟩, by
          simp only [Λ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
            LinearMap.proj_apply]
          rw [Finset.sum_eq_single ⟨p, hpN⟩]
          · rw [Pi.single_eq_same]
          · exact fun q _ hq => by simp [Pi.single_eq_of_ne hq]
          · simp⟩
      have heq : (B.comap Z.subtype).mkQ z =
          (B.comap Z.subtype).mkQ (lift p ⟨u, hu⟩) +
            (B.comap Z.subtype).mkQ ⟨r - c' ᵥ* M, hrest⟩ := by
        rw [← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
          Submodule.mem_comap]
        show (z : σ → R) - ((y : σ → R) + (r - c' ᵥ* M)) ∈ B
        have : (z : σ → R) - ((y : σ → R) + (r - c' ᵥ* M)) = b + c' ᵥ* M := by
          simp only [r]
          abel
        rw [this]
        exact add_mem hb.1 ⟨c', rfl⟩
      rw [heq]
      exact add_mem hlift hnext
  have hfin : FiniteDimensional K Q := Module.Finite.of_surjective Λ hΛ
  refine ⟨hfin, ?_⟩
  have hQ : finrank K Q ≤ ∑ p : Fin N, finrank K (U p) := by
    rw [← finrank_pi_fintype K]
    exact LinearMap.finrank_le_finrank_of_surjective hΛ
  have hadd : ∑ p : Fin N, finrank K (BE p) + ∑ p : Fin N, finrank K (U p) =
      ∑ p : Fin N, finrank K (ZE p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => hUdim p
  have := d.finrank_range_add_finrank_ker
  show finrank K Q + 2 * finrank K (LinearMap.range d) ≤ finrank K E
  omega

end GrigsbyNi

end FloerLinks
