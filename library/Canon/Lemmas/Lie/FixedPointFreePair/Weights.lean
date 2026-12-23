/-
Weights of a pair of automorphisms without common fixed vectors.
-/
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Algebra.Lie.Sl2
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Canon.Lemmas.Algebra.Lie.Sl2Eigenvector
import Canon.Lemmas.Lie.FixedPointFreePair.Fixed

/-!
# Weights

For commuting automorphisms `A` and `B` without common fixed vector, `A` of finite order, the
fixed subalgebra `h` of `A` and `A` itself are simultaneously diagonalisable.  The weights are
written as elements of `h` by the Killing form, with an integral degree that matters modulo the
order of `A`.  A nonzero weight has positive norm and gives `sl₂`-triples.

## Main definitions

* `LieAlgebra.FixedPointFreePair.space`: the vectors of given weight and degree.
* `LieAlgebra.FixedPointFreePair.IsWeight`: the nonzero such spaces.
* `LieAlgebra.FixedPointFreePair.coroot`: the coroot of a nonzero weight.

## Main results

* `LieAlgebra.FixedPointFreePair.iSup_space`: the spaces span.
* `LieAlgebra.FixedPointFreePair.exists_killingForm_self`: nonzero weights have positive norm.
* `LieAlgebra.FixedPointFreePair.exists_isSl2Triple`: every weight vector lies in a triple.
* `LieAlgebra.FixedPointFreePair.space_le_map`: strings are symmetric.
-/

noncomputable section

open Module Module.End

namespace LieAlgebra.FixedPointFreePair

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] (P : FixedPointFreePair g)

/-- The vectors of weight `t` and degree `j`. -/
def space (t : g) (j : ℤ) : Submodule ℂ g :=
  P.degree j ⊓ ⨅ x : P.fixed, eigenspace (ad ℂ g (x : g)) (killingForm ℂ g t x)

theorem mem_space {t v : g} {j : ℤ} :
    v ∈ P.space t j ↔ P.A v = P.root ^ j • v ∧ ∀ x ∈ P.fixed, ⁅x, v⁆ = killingForm ℂ g t x • v := by
  simp only [space, Submodule.mem_inf, Submodule.mem_iInf, mem_eigenspace_iff, ad_apply,
    mem_degree, Subtype.forall]

theorem space_eq_of_dvd {t : g} {i j : ℤ} (h : (P.order : ℤ) ∣ i - j) :
    P.space t i = P.space t j := by
  rw [space, space, P.degree_eq_of_dvd h]

theorem lie_mem_space {s t u v : g} {i j : ℤ} (hu : u ∈ P.space s i) (hv : v ∈ P.space t j) :
    ⁅u, v⁆ ∈ P.space (s + t) (i + j) := by
  refine P.mem_space.2 ⟨P.mem_degree.1 (P.lie_mem_degree hu.1 hv.1), fun x hx => ?_⟩
  rw [leibniz_lie, (P.mem_space.1 hu).2 x hx, (P.mem_space.1 hv).2 x hx, smul_lie, lie_smul,
    map_add, LinearMap.add_apply, add_smul]

theorem pow_ad_mem_space {s t u v : g} {i j : ℤ} (hu : u ∈ P.space t j) (hv : v ∈ P.space s i)
    (n : ℕ) : (ad ℂ g u ^ n) v ∈ P.space (s + (n : ℤ) • t) (i + n * j) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ad_apply,
      show s + ((n + 1 : ℕ) : ℤ) • t = t + (s + (n : ℤ) • t) by push_cast; rw [add_smul]; module,
      show i + ((n + 1 : ℕ) : ℤ) * j = j + (i + n * j) by push_cast; ring]
    exact P.lie_mem_space hu ih

/-- The second automorphism moves weights as it moves the fixed subalgebra. -/
theorem B_mem_space {t v : g} {j : ℤ} (hv : v ∈ P.space t j) : P.B v ∈ P.space (P.B t) j := by
  refine P.mem_space.2 ⟨P.mem_degree.1 (P.B_mem_degree hv.1), fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := P.B.surjective x
  rw [LieEquiv.coe_toLieHom] at hx ⊢
  have hy : y ∈ P.fixed := P.mem_fixed.2 (P.B.injective
    (show P.B (P.A y) = P.B y by rw [← P.commute]; exact P.mem_fixed.1 hx))
  rw [killingForm_of_equiv_apply, ← LieEquiv.coe_toLieHom, ← LieHom.map_lie,
    (P.mem_space.1 hv).2 y hy, map_smul]

/-- A weight with a degree: the space is nonzero. -/
def IsWeight (t : g) (j : ℤ) : Prop := t ∈ P.fixed ∧ P.space t j ≠ ⊥

theorem IsWeight.exists_mem {P : FixedPointFreePair g} {t : g} {j : ℤ} (h : P.IsWeight t j) :
    ∃ v ∈ P.space t j, v ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot h.2

theorem isWeight_of_mem {t v : g} {j : ℤ} (ht : t ∈ P.fixed) (hv : v ∈ P.space t j) (h0 : v ≠ 0) :
    P.IsWeight t j :=
  ⟨ht, fun h => h0 (by simpa [h] using hv)⟩

theorem isWeight_iff_of_dvd {t : g} {i j : ℤ} (h : (P.order : ℤ) ∣ i - j) :
    P.IsWeight t i ↔ P.IsWeight t j := by
  rw [IsWeight, IsWeight, P.space_eq_of_dvd h]

/-- The coroot of a weight. -/
def coroot (t : g) : g := (2 / killingForm ℂ g t t) • t

theorem coroot_mem_fixed {t : g} (ht : t ∈ P.fixed) : coroot t ∈ P.fixed :=
  P.fixed.smul_mem _ ht

theorem lie_coroot {s t v : g} {i : ℤ} (ht : t ∈ P.fixed) (hv : v ∈ P.space s i) :
    ⁅coroot t, v⁆ = (2 * killingForm ℂ g s t / killingForm ℂ g t t) • v := by
  rw [(P.mem_space.1 hv).2 _ (P.coroot_mem_fixed ht), coroot, map_smul, smul_eq_mul,
    mul_div_right_comm]

variable [FiniteDimensional ℂ g] [IsKilling ℂ g]

/-- A weight is determined by any nonzero vector of it. -/
theorem eq_and_dvd_of_mem_space {s t v : g} {i j : ℤ} (hs : s ∈ P.fixed) (ht : t ∈ P.fixed)
    (h1 : v ∈ P.space s i) (h2 : v ∈ P.space t j) (hv : v ≠ 0) :
    s = t ∧ (P.order : ℤ) ∣ i - j := by
  refine ⟨sub_eq_zero.1 (P.eq_zero_of_forall_killingForm (sub_mem hs ht) fun x hx => ?_), ?_⟩
  · have h := smul_left_injective ℂ hv
      (((P.mem_space.1 h1).2 x hx).symm.trans ((P.mem_space.1 h2).2 x hx))
    rw [map_sub, LinearMap.sub_apply, h, sub_self]
  · refine (P.isPrimitiveRoot_root.zpow_eq_one_iff_dvd _).1 ?_
    rw [zpow_sub₀ P.root_ne_zero, smul_left_injective ℂ hv
      ((P.mem_space.1 h1).1.symm.trans (P.mem_space.1 h2).1),
      div_self (zpow_ne_zero _ P.root_ne_zero)]

/-- The weight spaces span. -/
theorem iSup_space : ⨆ (t : P.fixed) (j : ℤ), P.space t j = ⊤ := by
  let f : Option P.fixed → End ℂ g := fun o => o.elim (P.A : End ℂ g) fun x => ad ℂ g (x : g)
  have hcomm : ∀ o o', Commute (f o) (f o') := by
    rintro (_ | x) (_ | y)
    · exact Commute.refl _
    · refine LinearMap.ext fun v => ?_
      change P.A ⁅(y : g), v⁆ = ⁅(y : g), P.A v⁆
      rw [← LieEquiv.coe_toLieHom, LieHom.map_lie, LieEquiv.coe_toLieHom, P.mem_fixed.1 y.2]
    · refine LinearMap.ext fun v => ?_
      change ⁅(x : g), P.A v⁆ = P.A ⁅(x : g), v⁆
      rw [← LieEquiv.coe_toLieHom, LieHom.map_lie, LieEquiv.coe_toLieHom, P.mem_fixed.1 x.2]
    · refine LinearMap.ext fun v => ?_
      change ⁅(x : g), ⁅(y : g), v⁆⁆ = ⁅(y : g), ⁅(x : g), v⁆⁆
      rw [leibniz_lie, P.lie_eq_zero x.2 y.2, zero_lie, zero_add]
  have hAeig : ∀ a, maxGenEigenspace (P.A : End ℂ g) a = eigenspace (P.A : End ℂ g) a := by
    intro a
    refine (Submodule.eq_of_le_of_iSupIndep (fun _ => eigenspace_le_maxGenEigenspace) ?_
      (independent_maxGenEigenspace _) a).symm
    rw [eq_top_iff, ← P.iSup_degree]
    exact iSup_le fun j => le_iSup (fun b => eigenspace (P.A : End ℂ g) b) (P.root ^ j)
  rw [eq_top_iff, ← iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo f
    (fun o o' φ => (f o').mapsTo_maxGenEigenspace_of_comm (hcomm o' o) φ)
    fun o => iSup_maxGenEigenspace_eq_top _]
  refine iSup_le fun χ v hv => ?_
  rcases eq_or_ne v 0 with rfl | hv0
  · exact zero_mem _
  rw [Submodule.mem_iInf] at hv
  have hA : P.A v = χ none • v := mem_eigenspace_iff.1 (hAeig (χ none) ▸ hv none)
  have hx : ∀ x : P.fixed, ⁅(x : g), v⁆ = χ (some x) • v := fun x =>
    mem_eigenspace_iff.1 (P.maxGenEigenspace_ad_eq x.2 (χ (some x)) ▸ hv (some x))
  obtain ⟨j, hj⟩ : ∃ j : ℤ, χ none = P.root ^ j := by
    have h1 : χ none ^ P.order = 1 := smul_left_injective ℂ hv0 (by
      simp only [← (show HasEigenvector (P.A : End ℂ g) (χ none) v from
        ⟨mem_eigenspace_iff.2 hA, hv0⟩).pow_apply, P.pow_order, Module.End.one_apply, one_smul])
    have : NeZero P.order := ⟨P.order_pos.ne'⟩
    obtain ⟨i, -, hi⟩ := P.isPrimitiveRoot_root.eq_pow_of_pow_eq_one h1
    exact ⟨i, by rw [zpow_natCast, hi]⟩
  let l : P.fixed →ₗ[ℂ] ℂ :=
    { toFun := fun x => χ (some x)
      map_add' := fun x y => smul_left_injective ℂ hv0 (by
        simp only [← hx, add_smul]
        exact add_lie (x : g) (y : g) v)
      map_smul' := fun c x => smul_left_injective ℂ hv0 (by
        simp only [← hx, smul_assoc, RingHom.id_apply]
        exact smul_lie c (x : g) v) }
  have hnd : (LinearMap.BilinForm.restrict (killingForm ℂ g) P.fixed.toSubmodule).Nondegenerate :=
      by
    refine ⟨fun x h => Subtype.ext (P.eq_zero_of_forall_killingForm x.2 fun y hy => h ⟨y, hy⟩),
      fun x h => Subtype.ext (P.eq_zero_of_forall_killingForm x.2 fun y hy => ?_)⟩
    rw [LieModule.traceForm_comm]
    exact h ⟨y, hy⟩
  obtain ⟨t, ht⟩ := (LinearMap.BilinForm.toDual _ hnd).surjective l
  refine Submodule.mem_iSup_of_mem t (Submodule.mem_iSup_of_mem j (P.mem_space.2 ⟨hj ▸ hA,
    fun x hx' => ?_⟩))
  rw [show killingForm ℂ g (t : g) x = l ⟨x, hx'⟩ from LinearMap.congr_fun ht ⟨x, hx'⟩]
  exact hx ⟨x, hx'⟩

/-- To prove a linear statement for all vectors it suffices to treat weight vectors. -/
theorem induction_space {p : g → Prop} (h0 : p 0) (hadd : ∀ u v, p u → p v → p (u + v))
    (h : ∀ t ∈ P.fixed, ∀ j, ∀ v ∈ P.space t j, p v) (v : g) : p v := by
  have hv : v ∈ ⨆ (t : P.fixed) (j : ℤ), P.space t j := P.iSup_space ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem t u hu =>
    induction hu using Submodule.iSup_induction' with
    | mem j w hw => exact h t t.2 j w hw
    | zero => exact h0
    | add u w _ _ h1 h2 => exact hadd u w h1 h2
  | zero => exact h0
  | add u w _ _ h1 h2 => exact hadd u w h1 h2

/-- Weight spaces pair only with those of opposite weight. -/
theorem killingForm_eq_zero_of_add_ne_zero {s t u v : g} {i j : ℤ} (hs : s ∈ P.fixed)
    (ht : t ∈ P.fixed) (hu : u ∈ P.space s i) (hv : v ∈ P.space t j) (h : s + t ≠ 0) :
    killingForm ℂ g u v = 0 := by
  by_contra h0
  refine h (P.eq_zero_of_forall_killingForm (add_mem hs ht) fun x hx => ?_)
  have h1 := LieModule.traceForm_apply_lie_apply' ℂ g g x u v
  rw [(P.mem_space.1 hu).2 x hx, (P.mem_space.1 hv).2 x hx, map_smul, map_smul,
    LinearMap.smul_apply, eq_neg_iff_add_eq_zero, ← add_smul, smul_eq_zero] at h1
  rw [map_add, LinearMap.add_apply]
  exact h1.resolve_right h0

/-- Every nonzero weight vector pairs with one of opposite weight and degree. -/
theorem exists_killingForm_ne_zero {t v : g} {j : ℤ} (ht : t ∈ P.fixed) (hv : v ∈ P.space t j)
    (h0 : v ≠ 0) : ∃ w ∈ P.space (-t) (-j), killingForm ℂ g v w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine h0 ((IsKilling.killingForm_nondegenerate ℂ g).1 v fun w => ?_)
  induction w using P.induction_space with
  | h0 => simp
  | hadd u w h1 h2 => simp [map_add, h1, h2]
  | h s hs i w hw =>
    by_cases h : t + s = 0
    · by_cases hd : (P.order : ℤ) ∣ j + i
      · rw [eq_neg_of_add_eq_zero_right h,
          P.space_eq_of_dvd (i := i) (j := -j) (by simpa [add_comm] using hd)] at hw
        exact hcon w hw
      · exact P.killingForm_eq_zero_of_not_dvd hv.1 hw.1 hd
    · exact P.killingForm_eq_zero_of_add_ne_zero ht hs hv hw h

theorem IsWeight.neg {P : FixedPointFreePair g} {t : g} {j : ℤ} (h : P.IsWeight t j) :
    P.IsWeight (-t) (-j) := by
  obtain ⟨v, hv, h0⟩ := h.exists_mem
  obtain ⟨w, hw, hvw⟩ := P.exists_killingForm_ne_zero h.1 hv h0
  exact P.isWeight_of_mem (neg_mem h.1) hw fun e => hvw (by simp [e])

/-- The vectors of weight and degree zero are those fixed by the first automorphism. -/
theorem mem_space_zero {v : g} {j : ℤ} (hj : (P.order : ℤ) ∣ j) :
    v ∈ P.space 0 j ↔ v ∈ P.fixed := by
  rw [P.space_eq_of_dvd (j := 0) (by simpa using hj), mem_space, mem_fixed]
  refine ⟨fun h => by simpa using h.1, fun h => ⟨by simpa using h, fun x hx => ?_⟩⟩
  simp [P.lie_eq_zero hx (P.mem_fixed.2 h)]

/-- There is no nonzero weight of degree zero. -/
theorem eq_zero_of_mem_space_zero {t v : g} {j : ℤ} (ht : t ∈ P.fixed) (h0 : t ≠ 0)
    (hj : (P.order : ℤ) ∣ j) (hv : v ∈ P.space t j) : v = 0 := by
  by_contra hv0
  have hfix : v ∈ P.fixed := by
    have : v ∈ P.degree 0 := P.degree_eq_of_dvd (i := j) (j := 0) (by simpa using hj) ▸ hv.1
    exact this
  exact h0 (P.eq_and_dvd_of_mem_space ht (zero_mem _) hv ((P.mem_space_zero hj).2 hfix) hv0).1

theorem not_isWeight_zero {t : g} (h0 : t ≠ 0) : ¬P.IsWeight t 0 := fun h => by
  obtain ⟨v, hv, hv0⟩ := h.exists_mem
  exact hv0 (P.eq_zero_of_mem_space_zero h.1 h0 (dvd_zero _) hv)

/-- The bracket of opposite weight vectors. -/
theorem lie_eq_smul {t e f : g} {j : ℤ} (ht : t ∈ P.fixed) (he : e ∈ P.space t j)
    (hf : f ∈ P.space (-t) (-j)) : ⁅e, f⁆ = killingForm ℂ g e f • t := by
  have hef : ⁅e, f⁆ ∈ P.fixed := by
    have := P.lie_mem_space he hf
    rwa [add_neg_cancel, add_neg_cancel, P.mem_space_zero (dvd_zero _)] at this
  refine sub_eq_zero.1 (P.eq_zero_of_forall_killingForm (sub_mem hef (P.fixed.smul_mem _ ht))
    fun x hx => ?_)
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    LieModule.traceForm_apply_lie_apply, ← lie_skew f x, (P.mem_space.1 hf).2 x hx]
  simp only [map_neg, map_smul, LinearMap.neg_apply, smul_eq_mul]
  ring

/-- A nonzero weight has nonzero norm. -/
theorem killingForm_self_ne_zero {t : g} {j : ℤ} (h : P.IsWeight t j) (ht0 : t ≠ 0) :
    killingForm ℂ g t t ≠ 0 := by
  intro hz
  obtain ⟨e, he, he0⟩ := h.exists_mem
  obtain ⟨f, hf, hef⟩ := P.exists_killingForm_ne_zero h.1 he he0
  refine ht0 (eq_of_forall_lie_eq fun v => ?_)
  rw [zero_lie]
  induction v using P.induction_space with
  | h0 => simp
  | hadd u w h1 h2 => simp [lie_add, h1, h2]
  | h s hs i v hv =>
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    rw [(P.mem_space.1 hv).2 t h.1]
    set U : Submodule ℂ g := ⨆ k : ℤ, P.space (s + k • t) (i + k * j) with hU
    have hUt : ∀ u ∈ U, ⁅t, u⁆ = killingForm ℂ g s t • u := fun u hu => by
      induction hu using Submodule.iSup_induction' with
      | mem k w hw =>
        rw [(P.mem_space.1 hw).2 t h.1, map_add, map_zsmul, LinearMap.add_apply,
          LinearMap.smul_apply, hz, smul_zero, add_zero]
      | zero => simp
      | add u w _ _ h1 h2 => simp [lie_add, h1, h2]
    have hUe : ∀ u ∈ U, ad ℂ g e u ∈ U := fun u hu => by
      induction hu using Submodule.iSup_induction' with
      | mem k w hw =>
        refine Submodule.mem_iSup_of_mem (k + 1) ?_
        rw [show s + (k + 1) • t = t + (s + k • t) by module,
          show i + (k + 1) * j = j + (i + k * j) by ring]
        exact P.lie_mem_space he hw
      | zero => simp
      | add u w _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    have hUf : ∀ u ∈ U, ad ℂ g f u ∈ U := fun u hu => by
      induction hu using Submodule.iSup_induction' with
      | mem k w hw =>
        refine Submodule.mem_iSup_of_mem (k - 1) ?_
        rw [show s + (k - 1) • t = -t + (s + k • t) by module,
          show i + (k - 1) * j = -j + (i + k * j) by ring]
        exact P.lie_mem_space hf hw
      | zero => simp
      | add u w _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    have hprod : (ad ℂ g e).restrict hUe * (ad ℂ g f).restrict hUf -
        (ad ℂ g f).restrict hUf * (ad ℂ g e).restrict hUe = (killingForm ℂ g e f *
            killingForm ℂ g s t) • 1 := by
      refine LinearMap.ext fun u => Subtype.ext ?_
      change ⁅e, ⁅f, (u : g)⁆⁆ - ⁅f, ⁅e, (u : g)⁆⁆ = (killingForm ℂ g e f * killingForm ℂ g s t) •
          (u : g)
      rw [← lie_lie, P.lie_eq_smul h.1 he hf, smul_lie, hUt _ u.2, smul_smul]
    have htr := congrArg (LinearMap.trace ℂ U) hprod
    rw [map_sub, LinearMap.trace_mul_comm, sub_self, map_smul, LinearMap.trace_one,
      smul_eq_mul, eq_comm, mul_eq_zero, mul_eq_zero] at htr
    have : Nontrivial U := nontrivial_of_ne ⟨v, Submodule.mem_iSup_of_mem 0 (by simpa using hv)⟩ 0
      fun e => hv0 (congrArg Subtype.val e)
    rw [(htr.resolve_right (Nat.cast_ne_zero.2 Module.finrank_pos.ne')).resolve_left hef, zero_smul]

/-- A nonzero weight vector lies in an `sl₂`-triple with the coroot. -/
theorem exists_isSl2Triple {t e : g} {j : ℤ} (h : P.IsWeight t j) (ht0 : t ≠ 0)
    (he : e ∈ P.space t j) (he0 : e ≠ 0) :
    ∃ f ∈ P.space (-t) (-j), IsSl2Triple (coroot t) e f := by
  have hn := P.killingForm_self_ne_zero h ht0
  obtain ⟨f, hf, hef⟩ := P.exists_killingForm_ne_zero h.1 he he0
  set c : ℂ := 2 / killingForm ℂ g t t / killingForm ℂ g e f with hc
  have hcf : c • f ∈ P.space (-t) (-j) := (P.space (-t) (-j)).smul_mem c hf
  refine ⟨c • f, hcf, ⟨smul_ne_zero (by simp [hn]) ht0, ?_, ?_, ?_⟩⟩
  · rw [lie_smul, P.lie_eq_smul h.1 he hf, smul_smul, coroot]
    congr 1
    rw [hc]
    field_simp
  · rw [P.lie_coroot h.1 he, mul_div_assoc, div_self hn, mul_one, two_smul, two_nsmul]
  · rw [P.lie_coroot h.1 hcf, map_neg, LinearMap.neg_apply, mul_neg, neg_div, mul_div_assoc,
      div_self hn, mul_one, neg_smul, two_smul, two_nsmul]

/-- The pairing of a weight with a coroot is an integer. -/
theorem exists_int_killingForm {s t : g} {i j : ℤ} (h : P.IsWeight t j) (ht0 : t ≠ 0)
    (hs : P.IsWeight s i) : ∃ c : ℤ, 2 * killingForm ℂ g s t = c * killingForm ℂ g t t := by
  obtain ⟨e, he, he0⟩ := h.exists_mem
  obtain ⟨f, -, hsl⟩ := P.exists_isSl2Triple h ht0 he he0
  obtain ⟨v, hv, hv0⟩ := hs.exists_mem
  obtain ⟨c, hc⟩ := hsl.exists_int_of_lie_h (R := ℂ) (M := g) hv0 (P.lie_coroot h.1 hv)
  exact ⟨c, by rw [← hc, div_mul_cancel₀ _ (P.killingForm_self_ne_zero h ht0)]⟩

/-- Nonzero weights have positive norm. -/
theorem exists_killingForm_self {t : g} {j : ℤ} (h : P.IsWeight t j) (ht0 : t ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ killingForm ℂ g t t = r := by
  classical
  have hn := P.killingForm_self_ne_zero h ht0
  set T : End ℂ g := ad ℂ g (coroot t) with hT
  set N : ℤ → Submodule ℂ g := fun n => eigenspace T (n : ℂ) with hN
  have hind : iSupIndep N := (eigenspaces_iSupIndep T).comp Int.cast_injective
  have htop : ⨆ n, N n = ⊤ := Submodule.eq_top_iff'.2 fun v => by
    induction v using P.induction_space with
    | h0 => exact zero_mem _
    | hadd u w h1 h2 => exact add_mem h1 h2
    | h s hs i v hv =>
      rcases eq_or_ne v 0 with rfl | hv0
      · exact zero_mem _
      obtain ⟨c, hc⟩ := P.exists_int_killingForm h ht0 (P.isWeight_of_mem hs hv hv0)
      refine Submodule.mem_iSup_of_mem c (mem_eigenspace_iff.2 ?_)
      rw [hT, ad_apply, P.lie_coroot h.1 hv, hc, mul_div_assoc, div_self hn, mul_one]
  have hfin : {n | N n ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  have hmaps : ∀ n, Set.MapsTo (T * T) (N n) (N n) := fun n v hv => by
    simp only [SetLike.mem_coe, hN, mem_eigenspace_iff] at hv ⊢
    simp [Module.End.mul_apply, hv, smul_smul, mul_assoc]
  have htr := LinearMap.trace_eq_sum_trace_restrict'
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop) hfin hmaps
  have hterm : ∀ n, LinearMap.trace ℂ (N n) ((T * T).restrict (hmaps n)) =
      (((n ^ 2 * finrank ℂ (N n) : ℤ)) : ℂ) := fun n => by
    have : (T * T).restrict (hmaps n) = ((n : ℂ) ^ 2) • 1 := by
      refine LinearMap.ext fun v => Subtype.ext ?_
      change T (T v) = ((n : ℂ) ^ 2) • (v : g)
      rw [mem_eigenspace_iff.1 v.2, map_smul, mem_eigenspace_iff.1 v.2, smul_smul, sq]
    rw [this, map_smul, LinearMap.trace_one, smul_eq_mul]
    push_cast
    ring
  set S : ℤ := ∑ n ∈ hfin.toFinset, n ^ 2 * finrank ℂ (N n) with hS
  have hSpos : 0 < S := by
    obtain ⟨e, he, he0⟩ := h.exists_mem
    obtain ⟨f, -, hsl⟩ := P.exists_isSl2Triple h ht0 he he0
    have he2 : e ∈ N 2 := mem_eigenspace_iff.2 (by
      rw [hT, ad_apply, hsl.lie_h_e_nsmul]; simp [two_smul])
    have h2 : N 2 ≠ ⊥ := fun h => he0 (by simpa [h] using he2)
    refine Finset.sum_pos' (fun n _ => by positivity) ⟨2, by simpa using h2, ?_⟩
    have : Nontrivial (N 2) := (Submodule.nontrivial_iff_ne_bot).2 h2
    have := Module.finrank_pos (R := ℂ) (M := N 2)
    positivity
  have hkey : killingForm ℂ g (coroot t) (coroot t) = (S : ℂ) := by
    rw [LieModule.traceForm_apply_apply, ← Module.End.mul_eq_comp, hS, Int.cast_sum]
    exact htr.trans (Finset.sum_congr rfl fun n _ => hterm n)
  refine ⟨4 / (S : ℝ), by positivity, ?_⟩
  simp only [coroot, map_smul, LinearMap.smul_apply, smul_eq_mul] at hkey
  field_simp at hkey
  push_cast
  rw [eq_div_iff (by exact_mod_cast hSpos.ne')]
  linear_combination -hkey

variable {s t e f v : g} {i j : ℤ}

omit [FiniteDimensional ℂ g] [IsKilling ℂ g] in
/-- A power of an opposite root vector lowers the weight. -/
theorem pow_ad_mem_space_sub (hf : f ∈ P.space (-t) (-j)) (hv : v ∈ P.space s i) (k : ℕ) :
    (ad ℂ g f ^ k) v ∈ P.space (s - (k : ℤ) • t) (i - k * j) := by
  rw [sub_eq_add_neg, ← smul_neg, sub_eq_add_neg, ← mul_neg]
  exact P.pow_ad_mem_space hf hv k

/-- Along a string, the lowering operator does not kill before the end. -/
theorem pow_ad_ne_zero (h : P.IsWeight t j) (ht0 : t ≠ 0) (hsl : IsSl2Triple (coroot t) e f)
    (hv : v ∈ P.space s i) (hv0 : v ≠ 0) {c k : ℕ} (hc : 2 * killingForm ℂ g s t = c *
        killingForm ℂ g t t) (hk : k ≤ c) :
    (ad ℂ g f ^ k) v ≠ 0 := by
  have hn := P.killingForm_self_ne_zero h ht0
  have h1 := hsl.pow_toEnd_f_ne_zero_of_lie_h (R := ℂ) (M := g) hv0 (b := c) (by
    rw [P.lie_coroot h.1 hv, hc, mul_div_assoc, div_self hn, mul_one])
  exact fun h0 => h1 (pow_map_zero_of_le hk h0)

/-- Along a string, the weights lowered by multiples of the root are weights. -/
theorem isWeight_sub (h : P.IsWeight t j) (ht0 : t ≠ 0) (hs : P.IsWeight s i) {c k : ℕ}
    (hc : 2 * killingForm ℂ g s t = c * killingForm ℂ g t t) (hk : k ≤ c) :
    P.IsWeight (s - (k : ℤ) • t) (i - k * j) := by
  obtain ⟨e, he, he0⟩ := h.exists_mem
  obtain ⟨f, hf, hsl⟩ := P.exists_isSl2Triple h ht0 he he0
  obtain ⟨v, hv, hv0⟩ := hs.exists_mem
  exact P.isWeight_of_mem (sub_mem hs.1 (zsmul_mem h.1 _)) (P.pow_ad_mem_space_sub hf hv k)
    (P.pow_ad_ne_zero h ht0 hsl hv hv0 hc hk)

/-- Strings are symmetric: the top of a string is reached by the raising operator. -/
theorem space_le_map (h : P.IsWeight t j) (ht0 : t ≠ 0) (hsl : IsSl2Triple (coroot t) e f)
    (he : e ∈ P.space t j) (hf : f ∈ P.space (-t) (-j)) {c : ℕ}
        (hc : 2 * killingForm ℂ g s t = c * killingForm ℂ g t t) :
    P.space s i ≤ (P.space (s - (c : ℤ) • t) (i - c * j)).map (ad ℂ g e ^ c) := by
  have hn := P.killingForm_self_ne_zero h ht0
  set W := P.space (s - (c : ℤ) • t) (i - c * j) with hW
  have hEmem : ∀ w ∈ W, (ad ℂ g e ^ c) w ∈ P.space s i := fun w hw => by
    simpa using P.pow_ad_mem_space he hw c
  let F : P.space s i →ₗ[ℂ] W :=
    (ad ℂ g f ^ c).restrict fun v hv => P.pow_ad_mem_space_sub hf hv c
  let E : W →ₗ[ℂ] P.space s i := (ad ℂ g e ^ c).restrict hEmem
  have hF : Function.Injective F := (injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra hv0
    exact P.pow_ad_ne_zero h ht0 hsl v.2 (fun e => hv0 (Subtype.ext e)) hc le_rfl
      (congrArg Subtype.val hv)
  have hE : Function.Injective E := (injective_iff_map_eq_zero _).2 fun w hw => by
    by_contra hw0
    refine hsl.pow_toEnd_e_ne_zero_of_lie_h (R := ℂ) (M := g) (fun e => hw0 (Subtype.ext e))
      (b := c) ?_ (congrArg Subtype.val hw)
    rw [P.lie_coroot h.1 w.2, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply,
      zsmul_eq_mul, Int.cast_natCast, mul_sub, hc]
    congr 1
    field_simp
    ring
  have hfr : finrank ℂ W = finrank ℂ (P.space s i) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hE)
      (LinearMap.finrank_le_finrank_of_injective hF)
  intro v hv
  obtain ⟨w, hw⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hE ⟨v, hv⟩
  exact ⟨w, w.2, congrArg Subtype.val hw⟩

omit [IsKilling ℂ g] in
/-- A vector of weight orthogonal to a root is killed by the raising operator if by the lowering
one. -/
theorem lie_eq_zero_of_lie_eq_zero (h : P.IsWeight t j) (hsl : IsSl2Triple (coroot t) e f)
    (hv : v ∈ P.space s i) (hst : killingForm ℂ g s t = 0) (h0 : ⁅f, v⁆ = 0) : ⁅e, v⁆ = 0 := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hp : hsl.symm.HasPrimitiveVectorWith v (0 : ℂ) :=
    ⟨hv0, by simp [P.lie_coroot h.1 hv, hst], h0⟩
  simpa using hp.pow_toEnd_f_eq_zero_of_eq_nat (n := 0) (by simp)

end LieAlgebra.FixedPointFreePair
