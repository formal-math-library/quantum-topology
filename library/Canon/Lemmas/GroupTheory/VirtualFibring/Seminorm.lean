/-
Seminorms on a division closure from characters of finite-index normal subgroups.
-/
import Canon.Lemmas.GroupTheory.VirtualFibring.Valuation
import Mathlib.GroupTheory.Index

/-!
# Seminorms from characters of subgroups of finite index

Let `N` be a normal subgroup of finite index of `H` and `T` a transversal containing `1`.  An
element `x` of the division closure of `H` acts on the sum of the `ι t` over the division closure
of `N`, so it has a matrix with entries there.  For a character `ψ` of `N` the least valuation of
an entry is a seminorm in the multiplicative sense, `VirtualFibring.Transversal.cosetVal`.  An element is
approximable at `ψ` when each entry is a limit of finite rational combinations of group
elements of `N`.

## Main results

* `VirtualFibring.Transversal.le_cosetVal_mul`: the seminorm is supermultiplicative.
* `VirtualFibring.Transversal.exists_le_cosetVal_of_restrict`: passing to a smaller subgroup
  costs a constant.
* `VirtualFibring.Transversal.IsApproximable.inv_one_sub`: geometric series.
-/

open Set

namespace VirtualFibring

variable {Γ D : Type*} [Group Γ] [DivisionRing D] {ι : Γ →* D}

section Sums

variable {H : Subgroup Γ} {ψ : RealChars H}

theorem le_val_sum (hι : CosetIndependent ι) {α : Type*} (u : Finset α) (f : α → D)
    (hf : ∀ i ∈ u, f i ∈ divClosure ι H) {c : WithTop ℝ} (hc : ∀ i ∈ u, c ≤ val ι ψ (f i)) :
    c ≤ val ι ψ (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [val_zero hι]
  | insert i u hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf hc
    rw [Finset.sum_insert hi]
    exact le_trans (le_min hc.1 (ih hf.2 hc.2))
      (min_val_le_val_add hι hf.1 (sum_mem hf.2))

theorem val_one (hι : CosetIndependent ι) : val ι ψ (1 : D) = 0 := by
  have := val_map (ψ := ψ) hι H.one_mem
  rwa [map_one, show (⟨1, H.one_mem⟩ : H) = 1 from rfl, ψ.map_one, WithTop.coe_zero] at this

theorem divClosure_bot_le (H : Subgroup Γ) :
    divClosure ι (⊥ : Subgroup Γ) ≤ divClosure ι H :=
  divClosure_mono bot_le

/-- Constants have valuation zero. -/
theorem val_of_mem_bot (hι : CosetIndependent ι) {c : D}
    (hc : c ∈ divClosure ι (⊥ : Subgroup Γ)) (hc0 : c ≠ 0) : val ι ψ c = 0 := by
  let ψ₀ : RealChars (⊥ : Subgroup Γ) := ⟨0, fun _ _ => by simp⟩
  have hψ : ∀ g : (⊥ : Subgroup Γ), ψ₀.1 g = ψ.1 ⟨g, bot_le (a := H) g.2⟩ := fun g => by
    obtain ⟨g, hg⟩ := g
    obtain rfl := Subgroup.mem_bot.1 hg
    exact (RealChars.map_one ψ).symm
  rw [← val_restrict hι bot_le hψ hc]
  obtain ⟨r, y, hy⟩ := exists_isLead (ψ := ψ₀) hι hc hc0
  rw [hy.val_eq hι]
  obtain ⟨p, q, u, v, a, b, hp, hq, -, rfl, -⟩ := hy
  have key : ∀ {p u : D} {a : ℝ}, IsLow ι ψ₀ p a u → a = 0 := fun {p u a} h => by
    by_contra ha
    refine h.2.1 (eq_zero_of_mem_gradedPart hι
      ((disjoint_singleton_left (s := ({0} : Set ℝ))).2 (by simpa using ha)) h.1 ?_)
    refine AddSubgroup.closure_mono ?_ h.1
    rintro _ ⟨g, ⟨hg, -⟩, w, hw, e⟩
    exact ⟨g, ⟨hg, rfl⟩, w, hw, e⟩
  rw [key hp, key hq, sub_self, WithTop.coe_zero]

variable (ι) in
/-- An element of the division closure is a limit, for the valuation of a character, of rational
combinations of group elements. -/
def IsValApproximable (ψ : RealChars H) (z : D) : Prop :=
  ∀ r : ℝ, ∃ b ∈ cosetSpan ι (⊥ : Subgroup Γ) H, (r : WithTop ℝ) ≤ val ι ψ (z - b)

theorem isValApproximable_of_mem_cosetSpan (hι : CosetIndependent ι) {z : D}
    (hz : z ∈ cosetSpan ι (⊥ : Subgroup Γ) H) : IsValApproximable ι ψ z :=
  fun _ => ⟨z, hz, by simp [val_zero hι]⟩

theorem IsValApproximable.add (hι : CosetIndependent ι) {z w : D}
    (hz : IsValApproximable ι ψ z) (hzm : z ∈ divClosure ι H) (hwm : w ∈ divClosure ι H)
    (hw : IsValApproximable ι ψ w) : IsValApproximable ι ψ (z + w) := fun r => by
  obtain ⟨a, ha, hza⟩ := hz r
  obtain ⟨b, hb, hwb⟩ := hw r
  refine ⟨a + b, add_mem ha hb, ?_⟩
  rw [add_sub_add_comm]
  exact le_trans (le_min hza hwb) (min_val_le_val_add hι
    (sub_mem hzm (cosetSpan_le_divClosure bot_le ha))
    (sub_mem hwm (cosetSpan_le_divClosure bot_le hb)))

theorem IsValApproximable.neg (hι : CosetIndependent ι) {z : D}
    (hz : IsValApproximable ι ψ z) : IsValApproximable ι ψ (-z) := fun r => by
  obtain ⟨a, ha, hza⟩ := hz r
  exact ⟨-a, neg_mem ha, by rwa [← neg_sub', val_neg hι]⟩

/-- The valuation of every element is bounded below by a real number. -/
theorem exists_coe_le_val (z : D) : ∃ r : ℝ, (r : WithTop ℝ) ≤ val ι ψ z := by
  by_cases h : val ι ψ z = ⊤
  · exact ⟨0, h ▸ le_top⟩
  · exact ⟨(val ι ψ z).untop h, (WithTop.coe_untop _ h).le⟩

theorem IsValApproximable.mul (hι : CosetIndependent ι) {z w : D}
    (hz : IsValApproximable ι ψ z) (hzm : z ∈ divClosure ι H) (hwm : w ∈ divClosure ι H)
    (hw : IsValApproximable ι ψ w) : IsValApproximable ι ψ (z * w) := fun r => by
  obtain ⟨lw, hlw⟩ := exists_coe_le_val (ι := ι) (ψ := ψ) w
  obtain ⟨a, ha, hza⟩ := hz (r - lw)
  obtain ⟨la, hla⟩ := exists_coe_le_val (ι := ι) (ψ := ψ) a
  obtain ⟨b, hb, hwb⟩ := hw (r - la)
  have haH := cosetSpan_le_divClosure (ι := ι) (bot_le : ⊥ ≤ H) ha
  have hbH := cosetSpan_le_divClosure (ι := ι) (bot_le : ⊥ ≤ H) hb
  refine ⟨a * b, mul_mem_cosetSpan (fun h _ n hn => by simp [Subgroup.mem_bot.1 hn]) ha hb, ?_⟩
  have e : z * w - a * b = (z - a) * w + a * (w - b) := by
    rw [sub_mul, mul_sub]
    abel
  rw [e]
  refine le_trans (le_min ?_ ?_) (min_val_le_val_add hι
    (mul_mem (sub_mem hzm haH) hwm) (mul_mem haH (sub_mem hwm hbH)))
  · rw [val_mul hι (sub_mem hzm haH) hwm]
    rw [show (r : WithTop ℝ) = ((r - lw : ℝ) : WithTop ℝ) + (lw : ℝ) by
      rw [← WithTop.coe_add, sub_add_cancel]]
    exact add_le_add hza hlw
  · rw [val_mul hι haH (sub_mem hwm hbH)]
    rw [show (r : WithTop ℝ) = (la : ℝ) + ((r - la : ℝ) : WithTop ℝ) by
      rw [← WithTop.coe_add, add_sub_cancel]]
    exact add_le_add hla hwb

theorem isValApproximable_sum (hι : CosetIndependent ι) {α : Type*} (u : Finset α) (f : α → D)
    (hm : ∀ i ∈ u, f i ∈ divClosure ι H) (hf : ∀ i ∈ u, IsValApproximable ι ψ (f i)) :
    IsValApproximable ι ψ (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using isValApproximable_of_mem_cosetSpan hι (zero_mem _)
  | insert i u hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf hm
    rw [Finset.sum_insert hi]
    exact hf.1.add hι hm.1 (sum_mem hm.2) (ih hm.2 hf.2)

end Sums

/-- A transversal of a normal subgroup of finite index, containing the identity. -/
structure Transversal (N H : Subgroup Γ) where
  /-- The representatives. -/
  reps : Finset Γ
  le : N ≤ H
  normalised : NormalisedBy N H
  subset : ∀ t ∈ reps, t ∈ H
  one_mem_reps : (1 : Γ) ∈ reps
  exists_rep : ∀ h ∈ H, ∃ t ∈ reps, h * t⁻¹ ∈ N
  eq_of_mem : ∀ t ∈ reps, ∀ t' ∈ reps, t * t'⁻¹ ∈ N → t = t'

theorem nonempty_transversal {N H : Subgroup Γ} (hle : N ≤ H) (hN : NormalisedBy N H)
    [(N.subgroupOf H).FiniteIndex] : Nonempty (Transversal N H) := by
  classical
  have : Fintype (H ⧸ N.subgroupOf H) := Fintype.ofFinite _
  have : (N.subgroupOf H).Normal := ⟨fun n hn h => hN h h.2 n hn⟩
  let r : H ⧸ N.subgroupOf H → H := fun c => if c = 1 then 1 else Quotient.out c
  have hr : ∀ c, (r c : H ⧸ N.subgroupOf H) = c := fun c => by
    simp only [r]
    split_ifs with h
    · rw [h]; rfl
    · exact QuotientGroup.out_eq' c
  have hdiv : ∀ a b : H, (a : Γ) * (b : Γ)⁻¹ ∈ N ↔ (a : H ⧸ N.subgroupOf H) = b := fun a b => by
    rw [eq_comm, QuotientGroup.eq_iff_div_mem, ← inv_mem_iff, Subgroup.mem_subgroupOf]
    simp [div_eq_mul_inv]
  refine ⟨⟨Finset.univ.image fun c => (r c : Γ), hle, hN, ?_, ?_, ?_, ?_⟩⟩
  · intro t ht
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 ht
    exact (r c).2
  · exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, by simp [r]⟩
  · intro h hh
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ((⟨h, hh⟩ : H) : H ⧸ N.subgroupOf H)),
      (hdiv ⟨h, hh⟩ _).2 (hr _).symm⟩
  · intro t ht t' ht' h
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 ht'
    rw [hdiv, hr, hr] at h
    rw [h]

namespace Transversal

variable {N H : Subgroup Γ} (R : Transversal N H)

theorem exists_left_rep {h : Γ} (hh : h ∈ H) : ∃ t ∈ R.reps, t⁻¹ * h ∈ N := by
  obtain ⟨t, ht, htn⟩ := R.exists_rep h hh
  refine ⟨t, ht, ?_⟩
  simpa [mul_assoc] using R.normalised t⁻¹ (H.inv_mem (R.subset t ht)) _ htn

theorem eq_of_mem_left {t t' : Γ} (ht : t ∈ R.reps) (ht' : t' ∈ R.reps) (h : t⁻¹ * t' ∈ N) :
    t = t' :=
  R.eq_of_mem t ht t' ht' (by
    simpa [mul_assoc] using N.inv_mem (R.normalised t (R.subset t ht) _ h))

theorem conj_mem {t : Γ} (ht : t ∈ R.reps) {a : D} (ha : a ∈ divClosure ι N) :
    ι t * a * ι t⁻¹ ∈ divClosure ι N :=
  conj_mem_divClosure (R.normalised t (R.subset t ht)) ha

theorem conj_mem' {t : Γ} (ht : t ∈ R.reps) {a : D} (ha : a ∈ divClosure ι N) :
    ι t⁻¹ * a * ι t ∈ divClosure ι N := by
  simpa using conj_mem_divClosure (g := t⁻¹)
    (fun n hn => R.normalised t⁻¹ (H.inv_mem (R.subset t ht)) n hn) ha

/-- Every element expands with coefficients on the left of the representatives. -/
theorem exists_sum_eq {x : D} (hx : x ∈ divClosure ι H) :
    ∃ a : Γ → D, (∀ t, a t ∈ divClosure ι N) ∧ ∑ t ∈ R.reps, a t * ι t = x := by
  classical
  obtain ⟨b, hb, rfl⟩ :=
    exists_sum_eq_of_finite R.le R.normalised R.reps (fun h hh => R.exists_left_rep hh) hx
  refine ⟨fun t => if t ∈ R.reps then ι t * b t * ι t⁻¹ else 0, fun t => ?_,
    Finset.sum_congr rfl fun t ht => ?_⟩
  · dsimp only
    split_ifs with ht
    exacts [R.conj_mem ht (hb t), zero_mem _]
  · simp only [ht, if_true]
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

theorem coeff_unique (hι : CosetIndependent ι) {a b : Γ → D}
    (ha : ∀ t ∈ R.reps, a t ∈ divClosure ι N) (hb : ∀ t ∈ R.reps, b t ∈ divClosure ι N)
    (h : ∑ t ∈ R.reps, a t * ι t = ∑ t ∈ R.reps, b t * ι t) {t : Γ} (ht : t ∈ R.reps) :
    a t = b t := by
  have hconj : ∀ (c : Γ → D) t, ι t * (ι t⁻¹ * c t * ι t) = c t * ι t := fun c t => by
    rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have := hι.coeff_unique (s := R.reps) (fun g hg g' hg' => R.eq_of_mem_left hg hg')
    (a := fun t => ι t⁻¹ * a t * ι t) (b := fun t => ι t⁻¹ * b t * ι t)
    (fun g hg => R.conj_mem' hg (ha g hg)) (fun g hg => R.conj_mem' hg (hb g hg))
    (by simpa only [hconj] using h) ht
  exact mul_right_cancel₀ (map_ne_zero_of_group t)
    (by rw [← hconj a, ← hconj b]; exact congrArg (ι t * ·) this)

open Classical in
variable (ι) in
/-- The entry `(t, t')` of the matrix of `x`: the coefficient of `ι t'` in `ι t * x`. -/
noncomputable def entry (x : D) (t t' : Γ) : D :=
  if h : ι t * x ∈ divClosure ι H then (R.exists_sum_eq h).choose t' else 0

theorem entry_mem (x : D) (t t' : Γ) : R.entry ι x t t' ∈ divClosure ι N := by
  unfold entry
  split_ifs with h
  exacts [(R.exists_sum_eq h).choose_spec.1 t', zero_mem _]

theorem sum_entry {x : D} (hx : x ∈ divClosure ι H) {t : Γ} (ht : t ∈ R.reps) :
    ∑ u ∈ R.reps, R.entry ι x t u * ι u = ι t * x := by
  have h := mul_mem (map_mem_divClosure (ι := ι) (R.subset t ht)) hx
  simp only [entry, dif_pos h]
  exact (R.exists_sum_eq h).choose_spec.2

theorem entry_eq_of_sum (hι : CosetIndependent ι) {x : D} (hx : x ∈ divClosure ι H) {t : Γ}
    (ht : t ∈ R.reps) {a : Γ → D} (ha : ∀ u ∈ R.reps, a u ∈ divClosure ι N)
    (h : ∑ u ∈ R.reps, a u * ι u = ι t * x) {u : Γ} (hu : u ∈ R.reps) :
    R.entry ι x t u = a u :=
  R.coeff_unique hι (fun u _ => R.entry_mem x t u) ha ((R.sum_entry hx ht).trans h.symm) hu

theorem entry_add (hι : CosetIndependent ι) {x y : D} (hx : x ∈ divClosure ι H)
    (hy : y ∈ divClosure ι H) {t u : Γ} (ht : t ∈ R.reps) (hu : u ∈ R.reps) :
    R.entry ι (x + y) t u = R.entry ι x t u + R.entry ι y t u :=
  R.entry_eq_of_sum hι (add_mem hx hy) ht (a := fun u => R.entry ι x t u + R.entry ι y t u)
    (fun u _ => add_mem (R.entry_mem x t u) (R.entry_mem y t u))
    (by simp [add_mul, Finset.sum_add_distrib, R.sum_entry hx ht, R.sum_entry hy ht, mul_add]) hu

theorem entry_neg (hι : CosetIndependent ι) {x : D} (hx : x ∈ divClosure ι H) {t u : Γ}
    (ht : t ∈ R.reps) (hu : u ∈ R.reps) : R.entry ι (-x) t u = -R.entry ι x t u :=
  R.entry_eq_of_sum hι (neg_mem hx) ht (a := fun u => -R.entry ι x t u)
    (fun u _ => neg_mem (R.entry_mem x t u)) (by simp [R.sum_entry hx ht]) hu

theorem entry_mul (hι : CosetIndependent ι) {x y : D} (hx : x ∈ divClosure ι H)
    (hy : y ∈ divClosure ι H) {t v : Γ} (ht : t ∈ R.reps) (hv : v ∈ R.reps) :
    R.entry ι (x * y) t v = ∑ u ∈ R.reps, R.entry ι x t u * R.entry ι y u v := by
  refine R.entry_eq_of_sum hι (mul_mem hx hy) ht
    (a := fun v => ∑ u ∈ R.reps, R.entry ι x t u * R.entry ι y u v)
    (fun v _ => sum_mem fun u _ => mul_mem (R.entry_mem x t u) (R.entry_mem y u v)) ?_ hv
  rw [← mul_assoc, ← R.sum_entry hx ht, Finset.sum_mul]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [mul_assoc, ← R.sum_entry hy hu, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => mul_assoc _ _ _

open Classical in
variable (ι) in
/-- The least valuation of an entry of the matrix of `x`. -/
noncomputable def cosetVal (ψ : RealChars N) (x : D) : WithTop ℝ :=
  (R.reps ×ˢ R.reps).inf fun p => val ι ψ (R.entry ι x p.1 p.2)

theorem le_cosetVal_iff {ψ : RealChars N} {x : D} {c : WithTop ℝ} :
    c ≤ R.cosetVal ι ψ x ↔ ∀ t ∈ R.reps, ∀ u ∈ R.reps, c ≤ val ι ψ (R.entry ι x t u) := by
  rw [cosetVal, Finset.le_inf_iff]
  exact ⟨fun h t ht u hu => h (t, u) (Finset.mem_product.2 ⟨ht, hu⟩),
    fun h p hp => h _ (Finset.mem_product.1 hp).1 _ (Finset.mem_product.1 hp).2⟩

theorem cosetVal_le {ψ : RealChars N} {x : D} {t u : Γ} (ht : t ∈ R.reps) (hu : u ∈ R.reps) :
    R.cosetVal ι ψ x ≤ val ι ψ (R.entry ι x t u) :=
  R.le_cosetVal_iff.1 le_rfl t ht u hu

theorem cosetVal_zero (hι : CosetIndependent ι) {ψ : RealChars N} :
    R.cosetVal ι ψ (0 : D) = ⊤ := by
  refine top_le_iff.1 (R.le_cosetVal_iff.2 fun t ht u hu => ?_)
  rw [R.entry_eq_of_sum hι (zero_mem _) ht (a := 0) (fun _ _ => zero_mem _) (by simp) hu]
  simp [val_zero hι]

theorem cosetVal_one (hι : CosetIndependent ι) {ψ : RealChars N} :
    R.cosetVal ι ψ (1 : D) ≤ 0 := by
  classical
  refine (R.cosetVal_le R.one_mem_reps R.one_mem_reps).trans (le_of_eq ?_)
  rw [R.entry_eq_of_sum hι (one_mem _) R.one_mem_reps (a := fun t => if t = 1 then 1 else 0)
    (fun t _ => by split_ifs <;> simp [one_mem, zero_mem]) ?_ R.one_mem_reps, if_pos rfl, val_one hι]
  simp [ite_mul, R.one_mem_reps]

theorem cosetVal_neg (hι : CosetIndependent ι) {ψ : RealChars N} {x : D}
    (hx : x ∈ divClosure ι H) : R.cosetVal ι ψ (-x) = R.cosetVal ι ψ x := by
  refine eq_of_forall_le_iff fun c => ?_
  simp only [le_cosetVal_iff]
  refine forall₂_congr fun t ht => forall₂_congr fun u hu => ?_
  rw [R.entry_neg hι hx ht hu, val_neg hι]

theorem min_le_cosetVal_add (hι : CosetIndependent ι) {ψ : RealChars N} {x y : D}
    (hx : x ∈ divClosure ι H) (hy : y ∈ divClosure ι H) :
    min (R.cosetVal ι ψ x) (R.cosetVal ι ψ y) ≤ R.cosetVal ι ψ (x + y) := by
  refine R.le_cosetVal_iff.2 fun t ht u hu => ?_
  rw [R.entry_add hι hx hy ht hu]
  exact le_trans (min_le_min (R.cosetVal_le ht hu) (R.cosetVal_le ht hu))
    (min_val_le_val_add hι (R.entry_mem x t u) (R.entry_mem y t u))

theorem le_cosetVal_mul (hι : CosetIndependent ι) {ψ : RealChars N} {x y : D}
    (hx : x ∈ divClosure ι H) (hy : y ∈ divClosure ι H) :
    R.cosetVal ι ψ x + R.cosetVal ι ψ y ≤ R.cosetVal ι ψ (x * y) := by
  refine R.le_cosetVal_iff.2 fun t ht v hv => ?_
  rw [R.entry_mul hι hx hy ht hv]
  refine le_val_sum hι _ _ (fun u _ => mul_mem (R.entry_mem x t u) (R.entry_mem y u v))
    fun u hu => ?_
  rw [val_mul hι (R.entry_mem x t u) (R.entry_mem y u v)]
  exact add_le_add (R.cosetVal_le ht hu) (R.cosetVal_le hu hv)

theorem cosetVal_ne_top (hι : CosetIndependent ι) {ψ : RealChars N} {x : D}
    (hx : x ∈ divClosure ι H) (hx0 : x ≠ 0) : R.cosetVal ι ψ x ≠ ⊤ := fun h => by
  refine hx0 ?_
  have h1 := R.sum_entry hx R.one_mem_reps
  rw [map_one, one_mul] at h1
  rw [← h1]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [(val_eq_top_iff hι (R.entry_mem x 1 u)).1
    (top_le_iff.1 (h ▸ R.cosetVal_le R.one_mem_reps hu)), zero_mul]

/-- The seminorm of every element is bounded below by a real number. -/
theorem exists_coe_le_cosetVal {ψ : RealChars N} (x : D) :
    ∃ r : ℝ, (r : WithTop ℝ) ≤ R.cosetVal ι ψ x := by
  by_cases h : R.cosetVal ι ψ x = ⊤
  · exact ⟨0, h ▸ le_top⟩
  · exact ⟨(R.cosetVal ι ψ x).untop h, (WithTop.coe_untop _ h).le⟩

theorem isOpen_lt_cosetVal (hι : CosetIndependent ι) (x : D) (c : ℝ) :
    IsOpen {ψ : RealChars N | (c : WithTop ℝ) < R.cosetVal ι ψ x} := by
  have e : {ψ : RealChars N | (c : WithTop ℝ) < R.cosetVal ι ψ x} =
      ⋂ p ∈ R.reps ×ˢ R.reps, {ψ | (c : WithTop ℝ) < val ι ψ (R.entry ι x p.1 p.2)} := by
    ext ψ
    simp only [mem_iInter, mem_ofPred_eq, cosetVal]
    exact Finset.lt_inf_iff (WithTop.coe_lt_top c)
  rw [e]
  exact isOpen_biInter_finset fun p _ => isOpen_lt_val hι (R.entry_mem x p.1 p.2) c

theorem le_cosetVal_pow (hι : CosetIndependent ι) {ψ : RealChars N} {w : D}
    (hw : w ∈ divClosure ι H) {δ : ℝ} (h : (δ : WithTop ℝ) ≤ R.cosetVal ι ψ w) :
    ∀ k : ℕ, (((k : ℝ) + 1) * δ : ℝ) ≤ R.cosetVal ι ψ (w ^ (k + 1)) := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ w (k + 1), show (((k + 1 : ℕ) : ℝ) + 1) * δ = ((k : ℝ) + 1) * δ + δ by
      push_cast; ring, WithTop.coe_add]
    exact (add_le_add ih h).trans (R.le_cosetVal_mul hι (pow_mem hw _) hw)

/-- An element of positive seminorm is not one. -/
theorem one_sub_ne_zero (hι : CosetIndependent ι) {ψ : RealChars N} {w : D}
    (h : (0 : WithTop ℝ) < R.cosetVal ι ψ w) : 1 - w ≠ 0 := fun e => by
  rw [← sub_eq_zero.1 e] at h
  exact not_lt.2 (R.cosetVal_one hι) h

variable (ι) in
/-- An element is approximable at a character of `N` when each entry of its matrix is a limit,
for the valuation, of rational combinations of elements of `N`. -/
def IsApproximable (ψ : RealChars N) (x : D) : Prop :=
  x ∈ divClosure ι H ∧ ∀ t ∈ R.reps, ∀ u ∈ R.reps, IsValApproximable ι ψ (R.entry ι x t u)

/-- Entries of rational combinations of group elements are again such combinations. -/
theorem entry_mem_cosetSpan_bot (hι : CosetIndependent ι) {a : D}
    (ha : a ∈ cosetSpan ι (⊥ : Subgroup Γ) H) {t u : Γ} (ht : t ∈ R.reps) (hu : u ∈ R.reps) :
    R.entry ι a t u ∈ cosetSpan ι (⊥ : Subgroup Γ) N := by
  classical
  induction ha using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨h, hh, q, hq, rfl⟩ := ha
    have hth : t * h ∈ H := H.mul_mem (R.subset t ht) hh
    obtain ⟨d, hd, hdN⟩ := R.exists_rep _ hth
    obtain ⟨b, hb, hqb⟩ := exists_mul_comm_of_normalisedBy (N := (⊥ : Subgroup Γ)) (H := H)
      (fun g _ n hn => by simp [Subgroup.mem_bot.1 hn]) (H.inv_mem (R.subset d hd)) hq
    let a' : Γ → D := fun v => if v = d then ι (t * h * d⁻¹) * b else 0
    rw [R.entry_eq_of_sum hι (mul_mem (map_mem_divClosure hh) (divClosure_mono bot_le hq)) ht
      (a := a') (fun v _ => by
        simp only [a']
        split_ifs
        · exact mul_mem (map_mem_divClosure hdN) (divClosure_mono bot_le hb)
        · exact zero_mem _) ?_ hu]
    · simp only [a']
      split_ifs
      exacts [mem_cosetSpan_of hdN hb, zero_mem _]
    · simp only [a', ite_mul, zero_mul, Finset.sum_ite_eq', hd, if_true]
      have h1 : q = ι d⁻¹ * b * ι d := by
        rw [← hqb, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
      rw [h1]
      simp only [map_mul, mul_assoc]
  | zero =>
    rw [R.entry_eq_of_sum hι (zero_mem _) ht (a := fun _ => (0 : D))
      (fun _ _ => zero_mem _) (by simp) hu]
    exact zero_mem _
  | add v w hv hw ihv ihw =>
    rw [R.entry_add hι (cosetSpan_le_divClosure bot_le hv) (cosetSpan_le_divClosure bot_le hw)
      ht hu]
    exact add_mem ihv ihw
  | neg v hv ih =>
    rw [R.entry_neg hι (cosetSpan_le_divClosure bot_le hv) ht hu]
    exact neg_mem ih

theorem isApproximable_of_mem_cosetSpan (hι : CosetIndependent ι) {ψ : RealChars N} {x : D}
    (hx : x ∈ cosetSpan ι (⊥ : Subgroup Γ) H) : R.IsApproximable ι ψ x :=
  ⟨cosetSpan_le_divClosure bot_le hx, fun _ ht _ hu =>
    isValApproximable_of_mem_cosetSpan hι (R.entry_mem_cosetSpan_bot hι hx ht hu)⟩

theorem IsApproximable.add (hι : CosetIndependent ι) {ψ : RealChars N} {x y : D}
    (hx : R.IsApproximable ι ψ x) (hy : R.IsApproximable ι ψ y) :
    R.IsApproximable ι ψ (x + y) := by
  refine ⟨add_mem hx.1 hy.1, fun t ht u hu => ?_⟩
  rw [R.entry_add hι hx.1 hy.1 ht hu]
  exact (hx.2 t ht u hu).add hι (R.entry_mem x t u) (R.entry_mem y t u) (hy.2 t ht u hu)

theorem IsApproximable.neg (hι : CosetIndependent ι) {ψ : RealChars N} {x : D}
    (hx : R.IsApproximable ι ψ x) : R.IsApproximable ι ψ (-x) := by
  refine ⟨neg_mem hx.1, fun t ht u hu => ?_⟩
  rw [R.entry_neg hι hx.1 ht hu]
  exact (hx.2 t ht u hu).neg hι

theorem IsApproximable.mul (hι : CosetIndependent ι) {ψ : RealChars N} {x y : D}
    (hx : R.IsApproximable ι ψ x) (hy : R.IsApproximable ι ψ y) :
    R.IsApproximable ι ψ (x * y) := by
  refine ⟨mul_mem hx.1 hy.1, fun t ht v hv => ?_⟩
  rw [R.entry_mul hι hx.1 hy.1 ht hv]
  exact isValApproximable_sum hι _ _
    (fun u _ => mul_mem (R.entry_mem x t u) (R.entry_mem y u v))
    fun u hu => (hx.2 t ht u hu).mul hι (R.entry_mem x t u) (R.entry_mem y u v) (hy.2 u hu v hv)

theorem IsApproximable.pow (hι : CosetIndependent ι) {ψ : RealChars N} {x : D}
    (hx : R.IsApproximable ι ψ x) : ∀ k : ℕ, R.IsApproximable ι ψ (x ^ k)
  | 0 => by simpa using R.isApproximable_of_mem_cosetSpan hι one_mem_cosetSpan
  | k + 1 => by rw [pow_succ]; exact (IsApproximable.pow hι hx k).mul R hι hx

theorem IsApproximable.sum (hι : CosetIndependent ι) {ψ : RealChars N} {α : Type*}
    (u : Finset α) (f : α → D) (hf : ∀ i ∈ u, R.IsApproximable ι ψ (f i)) :
    R.IsApproximable ι ψ (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using R.isApproximable_of_mem_cosetSpan hι (zero_mem _)
  | insert i u hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf
    rw [Finset.sum_insert hi]
    exact hf.1.add R hι (ih hf.2)

/-- A limit of approximable elements is approximable. -/
theorem isApproximable_of_forall_exists (hι : CosetIndependent ι) {ψ : RealChars N} {x : D}
    (hx : x ∈ divClosure ι H)
    (h : ∀ r : ℝ, ∃ y, R.IsApproximable ι ψ y ∧ (r : WithTop ℝ) ≤ R.cosetVal ι ψ (x - y)) :
    R.IsApproximable ι ψ x := by
  refine ⟨hx, fun t ht u hu r => ?_⟩
  obtain ⟨y, hy, hxy⟩ := h r
  obtain ⟨b, hb, hyb⟩ := hy.2 t ht u hu r
  refine ⟨b, hb, ?_⟩
  have e : R.entry ι x t u - b = R.entry ι (x - y) t u + (R.entry ι y t u - b) := by
    have h1 := R.entry_add hι (sub_mem hx hy.1) hy.1 ht hu
    rw [sub_add_cancel] at h1
    rw [h1]
    abel
  rw [e]
  exact le_trans (le_min (hxy.trans (R.cosetVal_le ht hu)) hyb)
    (min_val_le_val_add hι (R.entry_mem _ t u)
      (sub_mem (R.entry_mem y t u) (cosetSpan_le_divClosure bot_le hb)))

/-- **Geometric series**: if `w` is approximable of positive seminorm, so is `(1 - w)⁻¹`. -/
theorem IsApproximable.inv_one_sub (hι : CosetIndependent ι) {ψ : RealChars N} {w : D}
    (hw : R.IsApproximable ι ψ w) (h : (0 : WithTop ℝ) < R.cosetVal ι ψ w) :
    R.IsApproximable ι ψ (1 - w)⁻¹ := by
  have hne := R.one_sub_ne_zero hι h
  have hmem : (1 - w)⁻¹ ∈ divClosure ι H := inv_mem (sub_mem (one_mem _) hw.1)
  refine R.isApproximable_of_forall_exists hι hmem fun r => ?_
  obtain ⟨l, hl⟩ := R.exists_coe_le_cosetVal (ι := ι) (ψ := ψ) (1 - w)⁻¹
  obtain ⟨δ, hδ, hδw⟩ : ∃ δ : ℝ, 0 < δ ∧ (δ : WithTop ℝ) ≤ R.cosetVal ι ψ w := by
    by_cases ht : R.cosetVal ι ψ w = ⊤
    · exact ⟨1, one_pos, ht ▸ le_top⟩
    · refine ⟨_, ?_, (WithTop.coe_untop _ ht).le⟩
      rw [← WithTop.coe_lt_coe, WithTop.coe_untop]
      exact h
  obtain ⟨k, hk⟩ := exists_nat_gt ((r - l) / δ)
  refine ⟨∑ i ∈ Finset.range (k + 1), w ^ i, IsApproximable.sum R hι _ _ fun i _ => hw.pow R hι i,
    ?_⟩
  have e : (1 - w)⁻¹ - ∑ i ∈ Finset.range (k + 1), w ^ i = w ^ (k + 1) * (1 - w)⁻¹ := by
    refine mul_right_cancel₀ hne ?_
    rw [sub_mul, inv_mul_cancel₀ hne, inv_mul_cancel_right₀ hne, geom_sum_mul_neg, sub_sub_cancel]
  rw [e]
  refine le_trans ?_ (R.le_cosetVal_mul hι (pow_mem hw.1 _) hmem)
  refine le_trans ?_ (add_le_add (R.le_cosetVal_pow hι hw.1 hδw k) hl)
  rw [← WithTop.coe_add, WithTop.coe_le_coe]
  rw [div_lt_iff₀ hδ] at hk
  linarith

end Transversal

/-- In an expansion over distinct cosets of a subgroup no term has smaller valuation than the
sum. -/
theorem val_sum_le (hι : CosetIndependent ι) {N H : Subgroup Γ} (hle : N ≤ H)
    {ψ : RealChars H} {ψ' : RealChars N} (hψ : ∀ g : N, ψ'.1 g = ψ.1 ⟨g, hle g.2⟩)
    (u : Finset Γ) (a : Γ → D) (hu : ∀ t ∈ u, t ∈ H) (ha : ∀ t ∈ u, a t ∈ divClosure ι N)
    (hd : ∀ t ∈ u, ∀ t' ∈ u, t⁻¹ * t' ∈ N → t = t') {t₀ : Γ} (ht₀ : t₀ ∈ u) :
    val ι ψ (∑ t ∈ u, ι t * a t) ≤ val ι ψ (ι t₀ * a t₀) := by
  classical
  rcases eq_or_ne (a t₀) 0 with h0 | h0
  · simp [h0, val_zero hι]
  let u' := u.filter fun t => a t ≠ 0
  obtain ⟨tm, htm, hmin⟩ := u'.exists_min_image (fun t => val ι ψ (ι t * a t))
    ⟨t₀, Finset.mem_filter.2 ⟨ht₀, h0⟩⟩
  refine le_trans ?_ (hmin t₀ (Finset.mem_filter.2 ⟨ht₀, h0⟩))
  have hH : ∀ t ∈ u, ι t * a t ∈ divClosure ι H := fun t ht =>
    mul_mem (map_mem_divClosure (hu t ht)) (divClosure_mono hle (ha t ht))
  have hlead : ∀ t ∈ u', ∃ r y, IsLead ι ψ' (a t) r y := fun t ht =>
    exists_isLead hι (ha t (Finset.mem_filter.1 ht).1) (Finset.mem_filter.1 ht).2
  choose! rr yy hyy using hlead
  have hL : ∀ t ∈ u', IsLead ι ψ (ι t * a t) (charEval ψ t + rr t) (ι t * yy t) := fun t ht => by
    have := (isLead_map (ι := ι) (ψ := ψ) (hu t (Finset.mem_filter.1 ht).1)).mul hι
      ((hyy t ht).of_restrict hle hψ)
    rwa [← charEval_of_mem] at this
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = charEval ψ tm + rr tm := ⟨_, rfl⟩
  have hvm : val ι ψ (ι tm * a tm) = (m : ℝ) := hm ▸ (hL tm htm).val_eq hι
  rw [hvm]
  let v := u'.filter fun t => charEval ψ t + rr t = m
  let S := ∑ t ∈ v, ι t * yy t
  have hvu : ∀ t ∈ v, t ∈ u' := fun t ht => (Finset.mem_filter.1 ht).1
  have hyN : ∀ t ∈ u', yy t ∈ divClosure ι N := fun t ht =>
    cosetSpan_le_divClosure (charKer_le ψ') (gradedPart_le_cosetSpan _ (hyy t ht).lead_mem)
  have hS : IsLow ι ψ S m S := by
    refine ⟨AddSubgroup.sum_mem _ fun t ht => ?_, fun h => ?_, by simp⟩
    · rw [← (Finset.mem_filter.1 ht).2]
      exact (hL t (hvu t ht)).lead_mem
    · refine (hyy tm htm).lead_ne_zero (hι N v yy (fun t ht => hyN t (hvu t ht))
        (fun t ht t' ht' => hd t (Finset.mem_filter.1 (hvu t ht)).1 t'
          (Finset.mem_filter.1 (hvu t' ht')).1) h tm (Finset.mem_filter.2 ⟨htm, hm.symm⟩))
  have hS1 : IsLead ι ψ S m S := by
    have h1 : IsLow ι ψ (1 : D) 0 1 := by
      refine ⟨AddSubgroup.subset_closure ⟨1, ⟨H.one_mem, ψ.map_one⟩, 1, one_mem _, by simp⟩,
        one_ne_zero, by simp⟩
    exact ⟨S, 1, S, 1, m, 0, hS, h1, by simp, by simp, by simp⟩
  have hSH : S ∈ divClosure ι H := cosetSpan_le_divClosure (charKer_le ψ) hS.mem_cosetSpan
  have hrest : (m : WithTop ℝ) < val ι ψ ((∑ t ∈ u, ι t * a t) - S) := by
    have e : (∑ t ∈ u, ι t * a t) - S =
        ∑ t ∈ u, (ι t * a t - if t ∈ v then ι t * yy t else 0) := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_mem,
        Finset.inter_eq_right.2 fun t ht => (Finset.mem_filter.1 (hvu t ht)).1]
    have hmem : ∀ t ∈ u, ι t * a t - (if t ∈ v then ι t * yy t else 0) ∈ divClosure ι H :=
      fun t ht => by
        refine sub_mem (hH t ht) ?_
        split_ifs with htv
        · exact mul_mem (map_mem_divClosure (hu t ht)) (divClosure_mono hle (hyN t (hvu t htv)))
        · exact zero_mem _
    have hstrict : ∀ t ∈ u,
        (m : WithTop ℝ) < val ι ψ (ι t * a t - if t ∈ v then ι t * yy t else 0) := fun t ht => by
      split_ifs with htv
      · rw [← (Finset.mem_filter.1 htv).2]
        exact (hL t (hvu t htv)).val_sub_lead hι
      · rw [sub_zero]
        by_cases hat : a t = 0
        · simp [hat, val_zero hι]
        have htu : t ∈ u' := Finset.mem_filter.2 ⟨ht, hat⟩
        rw [(hL t htu).val_eq hι, WithTop.coe_lt_coe]
        refine lt_of_le_of_ne ?_ fun h => htv (Finset.mem_filter.2 ⟨htu, h.symm⟩)
        have := hmin t htu
        rwa [hvm, (hL t htu).val_eq hι, WithTop.coe_le_coe] at this
    rw [e]
    exact lt_of_lt_of_le ((Finset.lt_inf_iff (WithTop.coe_lt_top m)).2 hstrict)
      (le_val_sum hι u _ hmem fun t ht => Finset.inf_le ht)
  have hsum : (∑ t ∈ u, ι t * a t) ∈ divClosure ι H := sum_mem hH
  have h2 := min_val_le_val_add (ψ := ψ) hι hsum (neg_mem (sub_mem hsum hSH))
  rw [val_neg hι, neg_sub, add_sub_cancel, hS1.val_eq hι] at h2
  rcases min_le_iff.1 h2 with h | h
  · exact h
  · exact absurd h (not_le.2 hrest)

namespace Transversal

variable {N K H : Subgroup Γ} (R : Transversal N H) (S : Transversal K H)

/-- **Passing to a smaller subgroup costs a constant.** -/
theorem exists_le_cosetVal_of_restrict (hι : CosetIndependent ι) (hle : K ≤ N)
    {ψ : RealChars N} {ψ' : RealChars K} (hψ : ∀ g : K, ψ'.1 g = ψ.1 ⟨g, hle g.2⟩) :
    ∃ C : ℝ, ∀ x ∈ divClosure ι H,
      R.cosetVal ι ψ x + ((-C : ℝ) : WithTop ℝ) ≤ S.cosetVal ι ψ' x := by
  classical
  -- write each representative of `K` as `n * t` with `t` a representative of `N`
  have hdec : ∀ s ∈ S.reps, ∃ t ∈ R.reps, s * t⁻¹ ∈ N := fun s hs =>
    R.exists_rep s (S.subset s hs)
  choose! τ hτ hτN using hdec
  let F : Γ × Γ → ℝ := fun p => |charEval ψ (p.1 * (τ p.1)⁻¹)| + |charEval ψ (p.2 * (τ p.2)⁻¹)|
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ p ∈ S.reps ×ˢ S.reps, F p ≤ C :=
    ⟨(S.reps ×ˢ S.reps).sup' ⟨(1, 1), Finset.mem_product.2 ⟨S.one_mem_reps, S.one_mem_reps⟩⟩ F,
      fun p hp => Finset.le_sup' F hp⟩
  refine ⟨C, fun x hx => S.le_cosetVal_iff.2 fun s hs s' hs' => ?_⟩
  set n := s * (τ s)⁻¹
  set n' := s' * (τ s')⁻¹
  have hn : n ∈ N := hτN s hs
  have hn' : n' ∈ N := hτN s' hs'
  have hK : ∀ g ∈ N, ∀ k ∈ K, g * k * g⁻¹ ∈ K := fun g hg k hk =>
    S.normalised g (R.le hg) k hk
  -- the coefficient of `ι (τ s')` in `ι s * x` is a sum over the cosets of `K` lying in it
  let u := S.reps.filter fun v => τ v = τ s'
  let a : Γ → D := fun v => S.entry ι x s v
  have hkey : ι n * R.entry ι x (τ s) (τ s') = ∑ v ∈ u, a v * ι (v * (τ v)⁻¹) := by
    have e1 : ∑ t ∈ R.reps, (ι n * R.entry ι x (τ s) t) * ι t = ι s * x := by
      simp only [mul_assoc]
      rw [← Finset.mul_sum, R.sum_entry hx (hτ s hs), ← mul_assoc, ← map_mul]
      simp [n]
    have e2 : ∑ t ∈ R.reps, (∑ v ∈ S.reps.filter (fun v => τ v = t), a v * ι (v * (τ v)⁻¹)) * ι t =
        ι s * x := by
      rw [← S.sum_entry hx hs, ← Finset.sum_fiberwise_of_maps_to (fun v hv => hτ v hv)]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [mul_assoc, ← map_mul, ← (Finset.mem_filter.1 hv).2, inv_mul_cancel_right]
    exact R.coeff_unique hι (a := fun t => ι n * R.entry ι x (τ s) t)
      (b := fun t => ∑ v ∈ S.reps.filter (fun v => τ v = t), a v * ι (v * (τ v)⁻¹))
      (fun t _ => mul_mem (map_mem_divClosure hn) (R.entry_mem x _ t))
      (fun t _ => sum_mem fun v hv => mul_mem (divClosure_mono hle (S.entry_mem x s v))
        (map_mem_divClosure (hτN v (Finset.mem_filter.1 hv).1)))
      (e1.trans e2.symm) (hτ s' hs')
  -- move the coefficients to the right
  let c : Γ → Γ := fun v => v * (τ v)⁻¹
  let b : Γ → D := fun v => ι (c v)⁻¹ * a v * ι (c v)
  have hb : ∀ v, ι (c v) * b v = a v * ι (c v) := fun v => by
    simp only [b]
    rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have hinj : Set.InjOn c u := fun v hv w hw h => by
    simp only [Finset.coe_filter, u, mem_ofPred_eq] at hv hw
    simp only [c, hv.2, hw.2] at h
    exact mul_right_cancel h
  let w := u.image c
  let g : Γ → Γ := fun z => z * τ s'
  have hg : ∀ v ∈ u, g (c v) = v := fun v hv => by
    simp [g, c, (Finset.mem_filter.1 hv).2]
  have hsum : ∑ v ∈ u, a v * ι (c v) = ∑ z ∈ w, ι z * b (g z) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun v hv => by rw [hg v hv, hb]
  have hle' : val ι ψ (ι n * R.entry ι x (τ s) (τ s')) ≤ val ι ψ (a s' * ι n') := by
    rw [hkey, hsum, show a s' * ι n' = ι n' * b (g n') by
      rw [show g n' = s' by simp [g, n'], ← hb]]
    refine val_sum_le hι hle hψ w (fun z => b (g z)) ?_ ?_ ?_
      (Finset.mem_image.2 ⟨s', Finset.mem_filter.2 ⟨hs', rfl⟩, rfl⟩)
    · intro z hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz
      exact hτN v (Finset.mem_filter.1 hv).1
    · intro z hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz
      rw [hg v hv]
      simpa [b] using conj_mem_divClosure (g := (c v)⁻¹)
        (fun k hk => hK _ (N.inv_mem (hτN v (Finset.mem_filter.1 hv).1)) k hk)
        (S.entry_mem (ι := ι) x s v)
    · intro z hz z' hz' hzz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hz'
      obtain ⟨hvS, hvτ⟩ := Finset.mem_filter.1 hv
      obtain ⟨hvS', hvτ'⟩ := Finset.mem_filter.1 hv'
      refine congrArg c (S.eq_of_mem_left hvS hvS' ?_)
      have := S.normalised (τ v)⁻¹ (H.inv_mem (R.subset _ (hτ v hvS))) _ hzz
      simpa [c, hvτ, hvτ', mul_assoc] using this
  have hN1 : R.entry ι x (τ s) (τ s') ∈ divClosure ι N := R.entry_mem _ _ _
  have ha' : a s' ∈ divClosure ι N := divClosure_mono hle (S.entry_mem x s s')
  rw [val_mul hι (map_mem_divClosure hn) hN1, val_mul hι ha' (map_mem_divClosure hn'),
    val_map hι hn, val_map hι hn', ← charEval_of_mem, ← charEval_of_mem] at hle'
  rw [show S.entry ι x s s' = a s' from rfl, val_restrict hι hle hψ (S.entry_mem x s s')]
  have h1 : R.cosetVal ι ψ x + (charEval ψ n : ℝ) ≤ val ι ψ (a s') + (charEval ψ n' : ℝ) := by
    refine le_trans ?_ hle'
    rw [add_comm]
    exact add_le_add le_rfl (R.cosetVal_le (hτ s hs) (hτ s' hs'))
  have h2 := hC (s, s') (Finset.mem_product.2 ⟨hs, hs'⟩)
  have h3 : ((-C : ℝ) : WithTop ℝ) ≤ ((charEval ψ n - charEval ψ n' : ℝ) : WithTop ℝ) := by
    rw [WithTop.coe_le_coe]
    have := neg_abs_le (charEval ψ n)
    have := le_abs_self (charEval ψ n')
    simp only [F] at h2
    linarith
  calc R.cosetVal ι ψ x + ((-C : ℝ) : WithTop ℝ)
      ≤ R.cosetVal ι ψ x + ((charEval ψ n - charEval ψ n' : ℝ) : WithTop ℝ) :=
        add_le_add le_rfl h3
    _ = R.cosetVal ι ψ x + (charEval ψ n : ℝ) + ((-charEval ψ n' : ℝ) : WithTop ℝ) := by
        rw [add_assoc, ← WithTop.coe_add, sub_eq_add_neg]
    _ ≤ val ι ψ (a s') + (charEval ψ n' : ℝ) + ((-charEval ψ n' : ℝ) : WithTop ℝ) :=
        add_le_add h1 le_rfl
    _ = val ι ψ (a s') := by
        rw [add_assoc, ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero, add_zero]

end Transversal

end VirtualFibring
