import Canon.Lemmas.Lie.ClassicalRMatrix.OppositePair
import Canon.Lemmas.Lie.ClassicalRMatrix.Operator
import Mathlib.Algebra.Lie.Weights.Killing

/-!
# The opposite Borel subalgebras of a classical r-matrix

Let `f` be the operator of a solution of the classical Yang-Baxter equation with symmetric part
the Killing form. The generalised eigenspaces of `0` and `1` are isotropic subalgebras and the
others form a solvable subalgebra. So there is a pair of opposite maximal solvable subalgebras
`b`, `b'` with nilradicals `n`, `n'` for which `n`, `n'` and the Cartan subalgebra `b ∩ b'` are
invariant under `f`, with `f` unipotent on `n` and nilpotent on `n'`.

The invariance of `n` comes from the fact that no root vanishes on `(b ∩ b') ∩ (g₁ + g')`, so
that `n` is spanned by the brackets `[g₁ + g', g₁]`.

## Main results

* `LieAlgebra.BelavinDrinfeld.IsCayley.exists_frame`: existence of the invariant pair.
-/

noncomputable section

open Module Module.End

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- A subalgebra that is isotropic for the Killing form is solvable. -/
theorem isSolvable_of_killingForm_isotropic [FiniteDimensional K L] [CharZero K]
    (S : LieSubalgebra K L) (h : ∀ x ∈ S, ∀ y ∈ S, killingForm K L x y = 0) : IsSolvable S := by
  have htf : LieModule.traceForm K S L = 0 := by
    ext x y
    exact h x x.2 y y.2
  have hn := LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero htf
  have hring : LieRing.IsNilpotent (derivedSeries K S 1) := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := K)]
    intro x
    refine LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad
      ((derivedSeries K S 1 : LieIdeal K S) : LieSubalgebra K S) (x := x) ?_
    exact LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad S (x := x.1)
      ((LieModule.isNilpotent_iff_forall' (R := K)).mp hn x)
  obtain ⟨k, hk⟩ := IsSolvable.solvable K (derivedSeries K S 1)
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  refine IsSolvable.mk (R := K) (k := k + 1) ?_
  rw [derivedSeries_def, derivedSeriesOfIdeal_add, ← derivedSeries_def]
  exact hk

namespace BelavinDrinfeld.IsCayley

variable {B : LinearMap.BilinForm K L} {f : Module.End K L}

/-- The operator of the opposite tensor. -/
theorem one_sub (hf : IsCayley B f) : IsCayley B (1 - f) where
  lie_map x y := by
    have h := hf.lie_map x y
    simp only [LinearMap.sub_apply, Module.End.one_apply, sub_lie, lie_sub, map_sub, map_add]
      at h ⊢
    rw [h]
    abel
  form_map x y := by
    have h := hf.form_map x y
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, LinearMap.sub_apply]
    linear_combination -h

theorem maxGenEigenspace_one_sub (f : Module.End K L) (a : K) :
    (1 - f).maxGenEigenspace a = f.maxGenEigenspace (1 - a) := by
  ext x
  simp only [mem_maxGenEigenspace]
  have : 1 - f - a • 1 = (-1 : K) • (f - (1 - a) • (1 : Module.End K L)) := by module
  refine exists_congr fun k ↦ ?_
  rw [this, smul_pow, LinearMap.smul_apply, smul_eq_zero_iff_right (pow_ne_zero _ (by simp))]

theorem middle_one_sub (f : Module.End K L) : middle (1 - f) = middle f := by
  refine le_antisymm (iSup_le fun a ↦ ?_) (iSup_le fun a ↦ ?_)
  · rw [maxGenEigenspace_one_sub]
    exact fun x hx ↦ mem_middle_of_mem (sub_ne_zero.mpr (Ne.symm a.2.2))
      (fun h ↦ a.2.1 (by linear_combination -h)) hx
  · intro x hx
    refine mem_middle_of_mem (f := 1 - f) (a := 1 - a.1) (sub_ne_zero.mpr (Ne.symm a.2.2))
      (fun h ↦ a.2.1 (by linear_combination -h)) ?_
    rwa [maxGenEigenspace_one_sub, sub_sub_cancel]

/-- The generalised eigenspace of the value `1`, a subalgebra. -/
def oneSubalgebra (hf : IsCayley B f) : LieSubalgebra K L where
  __ := f.maxGenEigenspace 1
  lie_mem' := lie_mem_maxGenEigenspace hf (a := 1) (b := 1) (c := 1) (by simp) (by ring)

theorem lie_middle_mem_one (hf : IsCayley B f) {x y : L} (hx : x ∈ middle f)
    (hy : y ∈ f.maxGenEigenspace 1) : ⁅x, y⁆ ∈ f.maxGenEigenspace 1 := by
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv => rw [add_lie]; exact add_mem hu hv
  | mem a u hu =>
    exact lie_mem_maxGenEigenspace hf (by simpa using a.2.1) (by ring) hu hy

theorem form_middle_eq_zero (hf : IsCayley B f) {a : K} (ha : a = 0 ∨ a = 1) {x y : L}
    (hx : x ∈ f.maxGenEigenspace a) (hy : y ∈ middle f) : B x y = 0 ∧ B y x = 0 := by
  induction hy using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv => simp [hu.1, hu.2, hv.1, hv.2]
  | mem b v hv =>
    have hne : a + b.1 ≠ 1 := by
      rcases ha with rfl | rfl
      · simpa using b.2.2
      · simpa using b.2.1
    exact ⟨form_eq_zero_of_add_ne_one hf hne hx hv,
      form_eq_zero_of_add_ne_one hf (by rwa [add_comm]) hv hx⟩

variable [FiniteDimensional K L] [IsAlgClosed K]

/-- Every vector splits over the values `0`, `1` and the others. -/
theorem exists_split (f : Module.End K L) (x : L) :
    ∃ u ∈ f.maxGenEigenspace 0, ∃ v ∈ f.maxGenEigenspace 1, ∃ w ∈ middle f, u + v + w = x := by
  have hx : x ∈ ⨆ a, f.maxGenEigenspace a := by rw [iSup_maxGenEigenspace_eq_top]; trivial
  induction hx using Submodule.iSup_induction' with
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, 0, zero_mem _, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨u, hu, v, hv, w, hw, rfl⟩ := hy
    obtain ⟨u', hu', v', hv', w', hw', rfl⟩ := hz
    exact ⟨u + u', add_mem hu hu', v + v', add_mem hv hv', w + w', add_mem hw hw', by abel⟩
  | mem a y hy =>
    by_cases h0 : a = 0
    · exact ⟨y, h0 ▸ hy, 0, zero_mem _, 0, zero_mem _, by simp⟩
    by_cases h1 : a = 1
    · exact ⟨0, zero_mem _, y, h1 ▸ hy, 0, zero_mem _, by simp⟩
    exact ⟨0, zero_mem _, 0, zero_mem _, y, mem_middle_of_mem h0 h1 hy, by simp⟩

omit [IsAlgClosed K] [FiniteDimensional K L] in
theorem map_mem_middle (f : Module.End K L) {x : L} (hx : x ∈ middle f) : f x ∈ middle f := by
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | mem a u hu =>
    exact mem_middle_of_mem a.2.1 a.2.2 (mapsTo_maxGenEigenspace_of_comm (Commute.refl f) _ hu)

variable [CharZero K] [IsKilling K L]

/-- The sum of the generalised eigenspaces of the values other than `0`. -/
def upper (f : Module.End K L) : Submodule K L := f.maxGenEigenspace 1 ⊔ middle f

omit [IsAlgClosed K] [CharZero K] [IsKilling K L] in
theorem exists_map_eq {W : Submodule K L} (hW : ∀ x ∈ W, f x ∈ W)
    (h0 : W ⊓ f.maxGenEigenspace 0 = ⊥) {x : L} (hx : x ∈ W) : ∃ y ∈ W, f y = x := by
  have hinj : Function.Injective (f.restrict hW) := (injective_iff_map_eq_zero _).mpr fun z hz ↦ by
    refine Subtype.ext ((Submodule.eq_bot_iff _).mp h0 z ⟨z.2, eigenspace_le_maxGenEigenspace ?_⟩)
    simpa using congrArg Subtype.val hz
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hinj ⟨x, hx⟩
  exact ⟨y, y.2, congrArg Subtype.val hy⟩

omit [FiniteDimensional K L] [IsAlgClosed K] [CharZero K] [IsKilling K L] in
theorem upper_inf_zero (f : Module.End K L) : upper f ⊓ f.maxGenEigenspace 0 = ⊥ := by
  have hle : upper f ≤ ⨆ a : K, ⨆ _ : a ≠ 0, f.maxGenEigenspace a :=
    sup_le (le_iSup₂_of_le 1 one_ne_zero le_rfl)
      (iSup_le fun a ↦ le_iSup₂_of_le a.1 a.2.1 le_rfl)
  exact eq_bot_iff.mpr ((inf_le_inf_right _ hle).trans
    (disjoint_iff_inf_le.mp (f.independent_maxGenEigenspace 0).symm))

variable {f : Module.End K L}

omit [IsAlgClosed K] [IsKilling K L] in
theorem isSolvable_one (hf : IsCayley (killingForm K L) f) : IsSolvable (oneSubalgebra hf) :=
  isSolvable_of_killingForm_isotropic _ fun _ hx _ hy ↦
    form_eq_zero_of_add_ne_one hf (by norm_num) hx hy

/-- The generalised eigenspaces of the nonzero values form a solvable subalgebra, whose orthogonal
is the one of the value `1`. -/
theorem exists_upperSubalgebra (hf : IsCayley (killingForm K L) f) :
    ∃ P : LieSubalgebra K L, P.toSubmodule = upper f ∧ IsSolvable P ∧
      ∀ x, (∀ y ∈ upper f, killingForm K L y x = 0) → x ∈ f.maxGenEigenspace 1 := by
  let P : LieSubalgebra K L :=
    { toSubmodule := upper f
      lie_mem' := by
        intro x y hx hy
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp hy
        have h1 : ⁅a, c⁆ ∈ f.maxGenEigenspace 1 := (oneSubalgebra hf).lie_mem ha hc
        have h2 : ⁅b, d⁆ ∈ middle f := lie_mem_middle hf hb hd
        have h3 := lie_middle_mem_one hf hb hc
        have h4 : ⁅a, d⁆ ∈ f.maxGenEigenspace 1 := by
          rw [← lie_skew]
          exact neg_mem (lie_middle_mem_one hf hd ha)
        refine Submodule.mem_sup.mpr ⟨⁅a, c⁆ + ⁅a, d⁆ + ⁅b, c⁆,
          add_mem (add_mem h1 h4) h3, _, h2, ?_⟩
        simp only [add_lie, lie_add]
        abel }
  have : IsSolvable (oneSubalgebra hf) := isSolvable_one hf
  have : IsSolvable (middleSubalgebra hf) := isSolvable_middle hf
  refine ⟨P, rfl, ?_, fun x hx ↦ ?_⟩
  · refine isSolvable_of_ideal_sup_eq (P := P) (I := oneSubalgebra hf) (M := middleSubalgebra hf)
      ?_ (fun _ hm ↦ Submodule.mem_sup_right hm) le_rfl
    intro x hx y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_lie]
    exact add_mem ((oneSubalgebra hf).lie_mem ha hy) (lie_middle_mem_one hf hb hy)
  · obtain ⟨u, hu, v, hv, w, hw, rfl⟩ := exists_split f x
    have hu0 : u = 0 := by
      refine (IsKilling.killingForm_nondegenerate K L).2 u fun y ↦ ?_
      obtain ⟨u', hu', v', hv', w', hw', rfl⟩ := exists_split f y
      have h1 := hx v' (Submodule.mem_sup_left hv')
      rw [map_add, map_add, form_eq_zero_of_add_ne_one hf (by norm_num) hv' hv,
        (form_middle_eq_zero hf (.inr rfl) hv' hw).1, add_zero, add_zero] at h1
      simp [h1, form_eq_zero_of_add_ne_one hf (a := 0) (b := 0) (by norm_num) hu' hu,
        (form_middle_eq_zero hf (.inl rfl) hu hw').2]
    have hw0 : w = 0 := by
      refine (IsKilling.killingForm_nondegenerate K L).2 w fun y ↦ ?_
      obtain ⟨u', hu', v', hv', w', hw', rfl⟩ := exists_split f y
      have h1 := hx w' (Submodule.mem_sup_right hw')
      rw [map_add, map_add, (form_middle_eq_zero hf (.inl rfl) hu hw').2,
        (form_middle_eq_zero hf (.inr rfl) hv hw').2, zero_add, zero_add] at h1
      simp [h1, (form_middle_eq_zero hf (.inl rfl) hu' hw).1,
        (form_middle_eq_zero hf (.inr rfl) hv' hw).1]
    simpa [hu0, hw0] using hv

/-- No root vanishes on the part of the Cartan subalgebra in the nonzero values. -/
theorem exists_mem_upper_apply_ne_zero (hf : IsCayley (killingForm K L) f)
    {b b' : LieSubalgebra K L}
    (h : OppositePair b b') (hb : upper f ≤ b.toSubmodule)
    (hb' : f.maxGenEigenspace 0 ⊔ middle f ≤ b'.toSubmodule)
    [(b ⊓ b').IsCartanSubalgebra] {α : LieModule.Weight K (b ⊓ b' : LieSubalgebra K L) L}
    (hα : α.IsNonZero) :
    ∃ t : (b ⊓ b' : LieSubalgebra K L), (t : L) ∈ upper f ∧ α t ≠ 0 := by
  classical
  by_contra! hcon
  set H : LieSubalgebra K L := b ⊓ b'
  set c : H := (IsKilling.cartanEquivDual H).symm (α : Module.Dual K H)
  have hc : ∀ t : H, killingForm K L (c : L) (t : L) = α t := by
    intro t
    have := LinearMap.congr_fun
      ((IsKilling.cartanEquivDual H).apply_symm_apply (α : Module.Dual K H)) t
    exact this
  -- the components of `c` lie in `H`
  have comp : ∀ x : L, x ∈ H → ∃ u ∈ f.maxGenEigenspace 0, u ∈ H ∧
      ∃ r ∈ upper f, r ∈ H ∧ u + r = x := by
    intro x hx
    obtain ⟨u, hu, v, hv, w, hw, rfl⟩ := exists_split f x
    have hr : v + w ∈ upper f := add_mem (Submodule.mem_sup_left hv) (Submodule.mem_sup_right hw)
    have hu' : u ∈ b' := hb' (Submodule.mem_sup_left hu)
    have hrb : v + w ∈ b := hb hr
    have hrb' : v + w ∈ b' := by
      have := sub_mem hx.2 hu'
      rwa [show u + v + w - u = v + w by abel] at this
    have hub : u ∈ b := by
      have := sub_mem hx.1 hrb
      rwa [show u + v + w - (v + w) = u by abel] at this
    exact ⟨u, hu, ⟨hub, hu'⟩, v + w, hr, ⟨hrb, hrb'⟩, (add_assoc u v w).symm⟩
  obtain ⟨u, hu, huH, r, hr, hrH, hsum⟩ := comp (c : L) c.2
  have hu0 : u = 0 := by
    refine h.eq_zero_of_forall_inf huH fun y hy ↦ ?_
    obtain ⟨u', hu', hu'H, r', hr', hr'H, rfl⟩ := comp y hy
    have h1 : killingForm K L (c : L) r' = 0 := (hc ⟨r', hr'H⟩).trans (hcon ⟨r', hr'H⟩ hr')
    rw [← hsum, map_add, LinearMap.add_apply] at h1
    rw [map_add, form_eq_zero_of_add_ne_one hf (a := 0) (b := 0) (by norm_num) hu hu', zero_add]
    obtain ⟨v₁, hv₁, w₁, hw₁, rfl⟩ := Submodule.mem_sup.mp hr'
    -- only the value `1` pairs with `u`
    rw [map_add, (form_middle_eq_zero hf (.inl rfl) hu hw₁).1, add_zero]
    have hv₁H : v₁ ∈ H := by
      refine ⟨hb (Submodule.mem_sup_left hv₁), ?_⟩
      have := sub_mem hr'H.2 (hb' (Submodule.mem_sup_right hw₁) : w₁ ∈ b')
      rwa [add_sub_cancel_right] at this
    have h2 : killingForm K L (c : L) v₁ = 0 :=
      (hc ⟨v₁, hv₁H⟩).trans (hcon ⟨v₁, hv₁H⟩ (Submodule.mem_sup_left hv₁))
    rw [← hsum, map_add, LinearMap.add_apply] at h2
    obtain ⟨v₂, hv₂, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hr
    simpa [form_eq_zero_of_add_ne_one hf (a := 1) (b := 1) (by norm_num) hv₂ hv₁,
      (form_middle_eq_zero hf (.inr rfl) hv₁ hw₂).2] using h2
  rw [hu0, zero_add] at hsum
  exact IsKilling.root_apply_cartanEquivDual_symm_ne_zero hα (hcon c (hsum ▸ hr))

/-- The nilradical of an adapted pair is invariant. -/
theorem map_mem_killingOrth (hf : IsCayley (killingForm K L) f) {b b' : LieSubalgebra K L}
    (h : OppositePair b b') (hb : upper f ≤ b.toSubmodule)
    (hb' : f.maxGenEigenspace 0 ⊔ middle f ≤ b'.toSubmodule)
    (hn : killingOrth b ≤ f.maxGenEigenspace 1) {x : L} (hx : x ∈ killingOrth b) :
    f x ∈ killingOrth b := by
  classical
  have := h.isCartanSubalgebra
  set H : LieSubalgebra K L := b ⊓ b'
  set S := Submodule.span K {z | ∃ a ∈ upper f, ∃ c ∈ f.maxGenEigenspace 1, ⁅a, c⁆ = z}
  have hS1 : S ≤ killingOrth b := Submodule.span_le.mpr <| by
    rintro _ ⟨a, ha, c, hc, rfl⟩
    exact h.lie_mem_orth_of_mem (hb ha) (hb (Submodule.mem_sup_left hc))
  have hS2 : killingOrth b ≤ S := by
    intro p hp
    -- split into weight vectors
    have htop : p ∈ ⨆ χ : LieModule.Weight K H L,
        (LieAlgebra.rootSpace H χ : LieSubmodule K H L) := by
      rw [LieModule.iSup_genWeightSpace_eq_top']; trivial
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.iSup_toSubmodule,
      Submodule.mem_iSup_iff_exists_finsupp] at htop
    obtain ⟨e, he, hpe⟩ := htop
    -- every weight component of `p` is in `n`
    have hcomp : ∀ χ ∈ e.support, e χ ∈ killingOrth b ∧ χ.IsNonZero := by
      have hdec : ∀ χ : LieModule.Weight K H L, ∀ z ∈ LieAlgebra.rootSpace H χ,
          ∃ z₁ ∈ killingOrth b, ∃ z₂, z₂ ∈ b' ∧ z₁ + z₂ = z ∧
            z₁ ∈ LieAlgebra.rootSpace H χ ∧ (χ.IsZero → z₁ = 0) := by
        intro χ z hz
        obtain ⟨u, hu, k, hk, m, hm, rfl⟩ := h.exists_decomposition z
        have heq : ∀ q : H, ⁅(q : L), u⁆ = χ q • u := by
          intro q
          have h1 : ⁅(q : L), u + k + m⁆ = χ q • (u + k + m) :=
            IsKilling.lie_eq_smul_of_mem_rootSpace hz q
          rw [lie_add, lie_add, h.lie_eq_zero q.2 hk, add_zero, smul_add, smul_add] at h1
          have h2 : ⁅(q : L), u⁆ - χ q • u = χ q • k + χ q • m - ⁅(q : L), m⁆ := by
            rw [sub_eq_sub_iff_add_eq_add, h1]; abel
          refine sub_eq_zero.mp (h.eq_zero_of_mem_orth_of_mem
            (sub_mem (lie_mem_killingOrth q.2.1 hu) (Submodule.smul_mem _ _ hu)) ?_)
          rw [h2]
          exact sub_mem (add_mem (b'.smul_mem _ hk.2) (b'.smul_mem _ (h.orth_le' hm)))
            (b'.lie_mem q.2.2 (h.orth_le' hm))
        refine ⟨u, hu, k + m, add_mem hk.2 (h.orth_le' hm), (add_assoc u k m).symm, ?_, ?_⟩
        · rw [LieAlgebra.rootSpace, LieModule.mem_genWeightSpace]
          exact fun q ↦ ⟨1, by simp [heq q]⟩
        · intro h0
          refine h.eq_zero_of_mem_orth_of_mem hu (h.centralizer_le ?_).2
          intro q hq
          have := heq ⟨q, hq⟩
          simpa [show (χ : H → K) = 0 from h0] using this
      choose z₁ hz₁ z₂ hz₂ hsum₁ hroot hzero using fun χ ↦ hdec χ (e χ) (he χ)
      intro χ hχ
      -- the sum of the parts in `b'` is in `n ∩ b' = 0`
      have h2 : ∀ η ∈ e.support, z₂ η ∈ LieAlgebra.rootSpace H η := by
        intro η _
        have := sub_mem (he η) (hroot η)
        rwa [← hsum₁ η, add_sub_cancel_left] at this
      have hsum2 : ∑ η ∈ e.support, z₂ η = 0 := by
        refine h.eq_zero_of_mem_orth_of_mem ?_ (sum_mem fun η _ ↦ hz₂ η)
        have : ∑ η ∈ e.support, z₂ η = p - ∑ η ∈ e.support, z₁ η := by
          rw [← hpe, Finsupp.sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun η _ ↦ ?_
          rw [← hsum₁ η, add_sub_cancel_left]
        rw [this]
        exact sub_mem hp (sum_mem fun η _ ↦ hz₁ η)
      have hind : iSupIndep fun η : LieModule.Weight K H L ↦
          (LieAlgebra.rootSpace H η).toSubmodule :=
        LieSubmodule.iSupIndep_toSubmodule.mpr (LieModule.iSupIndep_genWeightSpace' K H L)
      have hz20 : z₂ χ = 0 :=
        (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind e.support z₂ h2 hsum2 χ hχ
      have hχe : e χ = z₁ χ := by rw [← hsum₁ χ, hz20, add_zero]
      refine ⟨hχe ▸ hz₁ χ, fun h0 ↦ Finsupp.mem_support_iff.mp hχ ?_⟩
      rw [hχe, hzero χ h0]
    rw [← hpe]
    refine sum_mem fun χ hχ ↦ ?_
    obtain ⟨hmem, hne⟩ := hcomp χ hχ
    obtain ⟨t, ht, ht0⟩ := exists_mem_upper_apply_ne_zero hf h hb hb' hne
    have he0 : ⁅(t : L), e χ⁆ = χ t • e χ := IsKilling.lie_eq_smul_of_mem_rootSpace (he χ) t
    have he1 : e χ = ⁅(t : L), (χ t)⁻¹ • e χ⁆ := by
      rw [lie_smul, he0, inv_smul_smul₀ ht0]
    rw [he1]
    exact Submodule.subset_span ⟨t, ht, _, Submodule.smul_mem _ _ (hn hmem), rfl⟩
  have hup : ∀ z ∈ upper f, f z ∈ upper f := fun z hz ↦ by
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left
      (mapsTo_maxGenEigenspace_of_comm (Commute.refl f) 1 hu))
      (Submodule.mem_sup_right (map_mem_middle f hw))
  have hone : f.maxGenEigenspace 1 ⊓ f.maxGenEigenspace 0 = ⊥ :=
    disjoint_iff.mp (f.independent_maxGenEigenspace.pairwiseDisjoint one_ne_zero)
  have hSmap : S ≤ S.map f := Submodule.span_le.mpr <| by
    rintro _ ⟨a, ha, c, hc, rfl⟩
    obtain ⟨a', ha', rfl⟩ := exists_map_eq hup (upper_inf_zero f) ha
    obtain ⟨c', hc', rfl⟩ := exists_map_eq
      (fun z hz ↦ mapsTo_maxGenEigenspace_of_comm (Commute.refl f) 1 hz) hone hc
    refine ⟨⁅f a', c'⁆ + ⁅a', f c'⁆ - ⁅a', c'⁆, ?_, (hf.lie_map a' c').symm⟩
    exact sub_mem (add_mem (Submodule.subset_span ⟨_, ha, _, hc', rfl⟩)
      (Submodule.subset_span ⟨_, ha', _, hc, rfl⟩)) (Submodule.subset_span ⟨_, ha', _, hc', rfl⟩)
  have hSeq : S = S.map f :=
    Submodule.eq_of_le_of_finrank_le hSmap (Submodule.finrank_map_le f S)
  exact hS1 (hSeq.ge (Submodule.mem_map_of_mem (hS2 hx)))

/-- There are opposite maximal solvable subalgebras whose nilradicals lie in the generalised
eigenspaces of `1` and `0`, all of them invariant under the operator. -/
theorem exists_frame (hf : IsCayley (killingForm K L) f) :
    ∃ b b' : LieSubalgebra K L, OppositePair b b' ∧
      killingOrth b ≤ f.maxGenEigenspace 1 ∧ killingOrth b' ≤ f.maxGenEigenspace 0 ∧
      (∀ x ∈ killingOrth b, f x ∈ killingOrth b) ∧
      (∀ x ∈ killingOrth b', f x ∈ killingOrth b') ∧
      ∀ x ∈ b ⊓ b', f x ∈ b ⊓ b' := by
  obtain ⟨P, hP, hPs, hPo⟩ := exists_upperSubalgebra hf
  obtain ⟨Q, hQ, hQs, hQo⟩ := exists_upperSubalgebra hf.one_sub
  obtain ⟨b, hPb, hb⟩ := exists_maximal_isSolvable_ge hPs
  obtain ⟨b', hQb, hb'⟩ := exists_maximal_isSolvable_ge hQs
  have hb₀ : upper f ≤ b.toSubmodule := hP ▸ fun x hx ↦ hPb hx
  have hQeq : upper (1 - f) = f.maxGenEigenspace 0 ⊔ middle f := by
    rw [upper, maxGenEigenspace_one_sub, sub_self, middle_one_sub]
  have hb₀' : f.maxGenEigenspace 0 ⊔ middle f ≤ b'.toSubmodule :=
    hQeq ▸ hQ ▸ fun x hx ↦ hQb hx
  have hn : killingOrth b ≤ f.maxGenEigenspace 1 :=
    fun x hx ↦ hPo x fun y hy ↦ hx y (hb₀ hy)
  have hn' : killingOrth b' ≤ f.maxGenEigenspace 0 := by
    intro x hx
    have := hQo x fun y hy ↦ hx y (hb₀' (hQeq ▸ hy))
    rwa [maxGenEigenspace_one_sub, sub_self] at this
  have h : OppositePair b b' := by
    refine ⟨hb, hb', hn.trans (le_sup_left.trans hb₀), hn'.trans (le_sup_left.trans hb₀'),
      eq_top_iff.mpr fun x _ ↦ ?_⟩
    obtain ⟨u, hu, v, hv, w, hw, rfl⟩ := exists_split f x
    exact add_mem (add_mem (Submodule.mem_sup_right (hb₀' (Submodule.mem_sup_left hu)))
      (Submodule.mem_sup_left (hb₀ (Submodule.mem_sup_left hv))))
      (Submodule.mem_sup_left (hb₀ (Submodule.mem_sup_right hw)))
  have hstab := fun x ↦ map_mem_killingOrth hf h hb₀ hb₀' hn (x := x)
  have hmid : f.maxGenEigenspace (1 - 0) ⊔ middle f = upper f := by rw [sub_zero]; rfl
  have hstab' : ∀ x ∈ killingOrth b', f x ∈ killingOrth b' := by
    intro x hx
    have hone : upper (1 - f) ≤ b'.toSubmodule := by rw [hQeq]; exact hb₀'
    have hzero : (1 - f).maxGenEigenspace 0 ⊔ middle (1 - f) ≤ b.toSubmodule := by
      rw [maxGenEigenspace_one_sub, middle_one_sub, hmid]; exact hb₀
    have hn1 : killingOrth b' ≤ (1 - f).maxGenEigenspace 1 := by
      rw [maxGenEigenspace_one_sub, sub_self]; exact hn'
    have := sub_mem hx (map_mem_killingOrth hf.one_sub h.symm hone hzero hn1 hx)
    simpa using this
  refine ⟨b, b', h, hn, hn', hstab, hstab', fun x hx ↦ ?_⟩
  -- `f` is the adjoint of `1 - f`, which preserves both nilradicals
  have key : ∀ {c : LieSubalgebra K L}, (∀ z ∈ killingOrth c, f z ∈ killingOrth c) →
      (∀ y, (∀ z ∈ killingOrth c, killingForm K L z y = 0) → y ∈ c) → x ∈ c → f x ∈ c := by
    intro c hc horth hxc
    refine horth _ fun z hz ↦ ?_
    have h1 := hf.form_map z x
    have h2 : killingForm K L z x = 0 := by rw [LieModule.traceForm_comm]; exact hz x hxc
    have h3 : killingForm K L (f z) x = 0 := by rw [LieModule.traceForm_comm]; exact hc z hz x hxc
    linear_combination h1 + h2 - h3
  have horth : ∀ c : LieSubalgebra K L, ∀ y,
      (∀ z ∈ killingOrth c, killingForm K L z y = 0) → y ∈ c := by
    intro c y hy
    have := LinearMap.BilinForm.orthogonal_orthogonal (IsKilling.killingForm_nondegenerate K L)
      (LieModule.traceForm_isSymm K L L).isRefl c.toSubmodule
    exact this.le hy
  exact ⟨key hstab (horth b) hx.1, key hstab' (horth b') hx.2⟩

end BelavinDrinfeld.IsCayley

end LieAlgebra
