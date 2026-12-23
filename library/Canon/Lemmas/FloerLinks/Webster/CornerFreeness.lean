/-
Strips that are free over a smaller ring.
-/
import Canon.Lemmas.FloerLinks.Webster.CornerStrip

/-!
# Strips that are free over a smaller ring

A multiplicative additive map `j` from `B` to `R` makes the elements `y` with `e * y = y = y * j 1`
a right module over `B`. If it is the sum of the `w m * j (u m * B)` for idempotents `u m` and
elements `w m`, with unique coefficients, then the strips between `e` and images of idempotents of
`B` are sums of strips inside `B`. So they inherit projectivity and the vanishing of higher `Tor`,
and their products with strips inside `B` are bijective. The same holds on the left.

## Main definitions

* `FloerLinks.Webster.IsRightFree`, `FloerLinks.Webster.IsLeftFree`: such families.

## Main results

* `FloerLinks.Webster.IsRightFree.torVanishes`, `FloerLinks.Webster.IsLeftFree.torVanishes`:
  the vanishing passes from the pieces.
* `FloerLinks.Webster.IsRightFree.pullHom_bijective`: products with strips inside `B`.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

section Family

variable {A : Type u} [Ring A] {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M] {N : Type u}
  [AddCommGroup N] [Module A N] {ι : Type v}

/-- The vanishing passes to a module that is a sum of pieces of the first factor, finitely many
for each element. -/
theorem TorVanishes.of_family_left {M' : ι → Type u} [∀ m, AddCommGroup (M' m)]
    [∀ m, Module Aᵐᵒᵖ (M' m)] (s : ∀ m, M →ₗ[Aᵐᵒᵖ] M' m) (r : ∀ m, M' m →ₗ[Aᵐᵒᵖ] M)
    (h : ∀ x, ∃ S : Finset ι, ∀ T, S ⊆ T → ∑ m ∈ T, r m (s m x) = x) {n : ℕ}
    (hM : ∀ m, TorVanishes A (M' m) n N) : TorVanishes A M n N := by
  classical
  induction n generalizing N with
  | zero =>
    rw [torVanishes_zero, torOneVanishes_iff_syzygy]
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have hs : ∀ m, map (M' := M' m) (N := syzygy A N) (N' := syzygy A N) (s m) LinearMap.id z =
        0 := fun m => by
      refine (torOneVanishes_iff_syzygy (M := M' m) (N := N)).1 (hM m) ?_
      have h1 := congrArg (map (M' := M' m) (N := N →₀ A) (N' := N →₀ A) (s m) LinearMap.id) hz
      rw [map_zero] at h1
      rw [map_zero, ← h1, map_map, map_map]
      simp only [LinearMap.id_comp, LinearMap.comp_id]
    obtain ⟨S, hS⟩ : ∃ S : Finset ι, ∀ T, S ⊆ T →
        ∑ m ∈ T, map (r m) LinearMap.id (map (s m) LinearMap.id z) = z := by
      clear hz hs
      induction z using tmul_induction with
      | zero => exact ⟨∅, fun T _ => by simp⟩
      | tmul x y =>
        obtain ⟨S, hS⟩ := h x
        refine ⟨S, fun T hT => ?_⟩
        simp only [map_tmulHom, LinearMap.id_apply]
        rw [← AddMonoidHom.finsetSum_apply, ← map_sum, hS T hT]
      | add a b ha hb =>
        obtain ⟨S, hS⟩ := ha
        obtain ⟨S', hS'⟩ := hb
        refine ⟨S ∪ S', fun T hT => ?_⟩
        simp only [map_add, Finset.sum_add_distrib, hS T (Finset.union_subset_left hT),
          hS' T (Finset.union_subset_right hT)]
    rw [← hS S subset_rfl]
    exact Finset.sum_eq_zero fun m _ => by rw [hs, map_zero]
  | succ n ih => exact ih hM

/-- The vanishing passes to a module that is a sum of pieces of the second factor, finitely many
for each element. -/
theorem TorVanishes.of_family_right {N' : ι → Type u} [∀ m, AddCommGroup (N' m)]
    [∀ m, Module A (N' m)] (s : ∀ m, N →ₗ[A] N' m) (r : ∀ m, N' m →ₗ[A] N)
    (h : ∀ x, ∃ S : Finset ι, ∀ T, S ⊆ T → ∑ m ∈ T, r m (s m x) = x) {n : ℕ}
    (hN : ∀ m, TorVanishes A M n (N' m)) : TorVanishes A M n N := by
  classical
  induction n generalizing M with
  | zero =>
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have hs : ∀ m, map (M := syzygy Aᵐᵒᵖ M) (M' := syzygy Aᵐᵒᵖ M) (N' := N' m) LinearMap.id
        (s m) z = 0 := fun m => by
      refine hN m ?_
      have h1 := congrArg (map (M := M →₀ Aᵐᵒᵖ) (M' := M →₀ Aᵐᵒᵖ) (N' := N' m) LinearMap.id (s m))
        hz
      rw [map_zero] at h1
      rw [map_zero, ← h1, map_map, map_map]
      simp only [LinearMap.id_comp, LinearMap.comp_id]
    obtain ⟨S, hS⟩ : ∃ S : Finset ι, ∀ T, S ⊆ T →
        ∑ m ∈ T, map LinearMap.id (r m) (map LinearMap.id (s m) z) = z := by
      clear hz hs
      induction z using tmul_induction with
      | zero => exact ⟨∅, fun T _ => by simp⟩
      | tmul x y =>
        obtain ⟨S, hS⟩ := h y
        refine ⟨S, fun T hT => ?_⟩
        simp only [map_tmulHom, LinearMap.id_apply]
        rw [← map_sum, hS T hT]
      | add a b ha hb =>
        obtain ⟨S, hS⟩ := ha
        obtain ⟨S', hS'⟩ := hb
        refine ⟨S ∪ S', fun T hT => ?_⟩
        simp only [map_add, Finset.sum_add_distrib, hS T (Finset.union_subset_left hT),
          hS' T (Finset.union_subset_right hT)]
    rw [← hS S subset_rfl]
    exact Finset.sum_eq_zero fun m _ => by rw [hs, map_zero]
  | succ n ih =>
    exact (torVanishes_syzygy_iff n M N).2
      (ih fun m => (torVanishes_syzygy_iff n M (N' m)).1 (hN m))

end Family

variable {B R : Type u} [Ring B] [Ring R]

/-- The elements `y` with `e * y = y = y * j 1` are the combinations `∑ m, w m * j (c m)` with
unique coefficients `c m` fixed by `u m`. -/
structure IsRightFree (j : B →ₙ+* R) (e : R) {ι : Type v} (u : ι → B) (w : ι → R) : Prop where
  idem : ∀ m, IsIdempotentElem (u m)
  left_mul : ∀ m, e * w m = w m
  mul_right : ∀ m, w m * j (u m) = w m
  exists_coeff : ∀ y, e * y = y → y * j 1 = y →
    ∃ c : ι →₀ B, (∀ m, u m * c m = c m) ∧ c.sum (fun m b => w m * j b) = y
  eq_zero : ∀ c : ι →₀ B, (∀ m, u m * c m = c m) → c.sum (fun m b => w m * j b) = 0 → c = 0

/-- The elements `y` with `j 1 * y = y = y * e` are the combinations `∑ m, j (c m) * w m` with
unique coefficients `c m` fixed by `u m`. -/
structure IsLeftFree (j : B →ₙ+* R) (e : R) {ι : Type v} (u : ι → B) (w : ι → R) : Prop where
  idem : ∀ m, IsIdempotentElem (u m)
  mul_right : ∀ m, w m * e = w m
  left_mul : ∀ m, j (u m) * w m = w m
  exists_coeff : ∀ y, j 1 * y = y → y * e = y →
    ∃ c : ι →₀ B, (∀ m, c m * u m = c m) ∧ c.sum (fun m b => j b * w m) = y
  eq_zero : ∀ c : ι →₀ B, (∀ m, c m * u m = c m) → c.sum (fun m b => j b * w m) = 0 → c = 0

variable {j : B →ₙ+* R} {e : R} {ι : Type v} {u : ι → B} {w : ι → R}

namespace IsRightFree

variable (h : IsRightFree j e u w)

include h

/-- Combinations with the same value have the same coefficients. -/
theorem eq_of_sum_eq {c c' : ι →₀ B} (hc : ∀ m, u m * c m = c m) (hc' : ∀ m, u m * c' m = c' m)
    (he : c.sum (fun m b => w m * j b) = c'.sum (fun m b => w m * j b)) : c = c' := by
  refine sub_eq_zero.1 (h.eq_zero _ (fun m => by simp [mul_sub, hc, hc']) ?_)
  rw [Finsupp.sum_sub_index fun m a b => by rw [map_sub, mul_sub], he, sub_self]

/-- The combinations lie in the module. -/
theorem sum_mem (c : ι →₀ B) :
    e * c.sum (fun m b => w m * j b) = c.sum (fun m b => w m * j b) ∧
      c.sum (fun m b => w m * j b) * j 1 = c.sum (fun m b => w m * j b) :=
  ⟨by rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun m _ => by rw [← mul_assoc, h.left_mul],
    by
      rw [Finsupp.sum_mul]
      exact Finsupp.sum_congr fun m _ => by rw [mul_assoc, ← map_mul, mul_one]⟩

open scoped Classical in
/-- The coefficients of an element. -/
def coeff (y : R) : ι →₀ B :=
  if hy : e * y = y ∧ y * j 1 = y then (h.exists_coeff y hy.1 hy.2).choose else 0

theorem fix_coeff (y : R) (m : ι) : u m * h.coeff y m = h.coeff y m := by
  rw [coeff]
  split_ifs with hy
  · exact (h.exists_coeff y hy.1 hy.2).choose_spec.1 m
  · simp

theorem sum_coeff {y : R} (h₁ : e * y = y) (h₂ : y * j 1 = y) :
    (h.coeff y).sum (fun m b => w m * j b) = y := by
  rw [coeff, dif_pos ⟨h₁, h₂⟩]
  exact (h.exists_coeff y h₁ h₂).choose_spec.2

theorem coeff_sum {c : ι →₀ B} (hc : ∀ m, u m * c m = c m) :
    h.coeff (c.sum fun m b => w m * j b) = c :=
  h.eq_of_sum_eq (h.fix_coeff _) hc (h.sum_coeff (h.sum_mem c).1 (h.sum_mem c).2)

theorem coeff_add {y z : R} (hy : e * y = y) (hy' : y * j 1 = y) (hz : e * z = z)
    (hz' : z * j 1 = z) : h.coeff (y + z) = h.coeff y + h.coeff z := by
  refine h.eq_of_sum_eq (h.fix_coeff _) (fun m => by simp [mul_add, h.fix_coeff]) ?_
  rw [h.sum_coeff (by rw [mul_add, hy, hz]) (by rw [add_mul, hy', hz']),
    Finsupp.sum_add_index' (fun m => by simp) (fun m a b => by rw [map_add, mul_add]),
    h.sum_coeff hy hy', h.sum_coeff hz hz']

theorem coeff_mul {y : R} (hy : e * y = y) (hy' : y * j 1 = y) (b : B) (m : ι) :
    h.coeff (y * j b) m = h.coeff y m * b := by
  have key : h.coeff (y * j b) = (h.coeff y).mapRange (· * b) (zero_mul b) := by
    refine h.eq_of_sum_eq (h.fix_coeff _) (fun m => ?_) ?_
    · rw [Finsupp.mapRange_apply, ← mul_assoc, h.fix_coeff]
    · rw [h.sum_coeff (by rw [← mul_assoc, hy]) (by rw [mul_assoc, ← map_mul, mul_one]),
        Finsupp.sum_mapRange_index (fun m => by simp)]
      conv_lhs => rw [← h.sum_coeff hy hy', Finsupp.sum_mul]
      exact Finsupp.sum_congr fun m _ => by rw [map_mul, mul_assoc]
  rw [key, Finsupp.mapRange_apply]

variable {f : B} {hf : IsIdempotentElem f} {he : IsIdempotentElem e}

omit h in
theorem val_mul_one (y : Strip (NonUnitalRingHom.id R) he j hf) : y.val * j 1 = y.val := by
  rw [← y.val_right, mul_assoc, ← map_mul, mul_one]

theorem coeff_mul_idem (y : Strip (NonUnitalRingHom.id R) he j hf) (m : ι) :
    h.coeff y.val m * f = h.coeff y.val m := by
  rw [← h.coeff_mul (show e * y.val = y.val from y.left_val) (val_mul_one y), y.val_right]

omit h in
/-- The coefficient of a strip at one element, as a map of right modules. -/
def component (h : IsRightFree j e u w) (m : ι) :
    Strip (NonUnitalRingHom.id R) he j hf →ₗ[hf.Cornerᵐᵒᵖ]
      Strip (NonUnitalRingHom.id B) (h.idem m) (NonUnitalRingHom.id B) hf where
  toFun y := Strip.mk (h.coeff y.val m) (h.fix_coeff _ m) (h.coeff_mul_idem y m)
  map_add' y z := Strip.ext (by
    simp only [Strip.val_mk, Strip.val_add,
      h.coeff_add (show e * y.val = y.val from y.left_val) (val_mul_one y)
        (show e * z.val = z.val from z.left_val) (val_mul_one z), Finsupp.add_apply])
  map_smul' b y := Strip.ext (by
    simp only [Strip.val_mk, Strip.val_op_smul, RingHom.id_apply, NonUnitalRingHom.id_apply,
      h.coeff_mul (show e * y.val = y.val from y.left_val) (val_mul_one y)])

omit h in
/-- The combination of one coefficient, as a map of right modules. -/
def single (h : IsRightFree j e u w) (m : ι) :
    Strip (NonUnitalRingHom.id B) (h.idem m) (NonUnitalRingHom.id B) hf →ₗ[hf.Cornerᵐᵒᵖ]
      Strip (NonUnitalRingHom.id R) he j hf where
  toFun z := Strip.mk (w m * j z.val)
    (show e * (w m * j z.val) = _ by rw [← mul_assoc, h.left_mul])
    (by rw [mul_assoc, ← map_mul]; exact congrArg (fun b => w m * j b) z.val_right)
  map_add' y z := Strip.ext (by simp [mul_add])
  map_smul' b z := Strip.ext (by simp [mul_assoc])

theorem sum_single_component (y : Strip (NonUnitalRingHom.id R) he j hf) (T : Finset ι)
    (hT : (h.coeff y.val).support ⊆ T) :
    ∑ m ∈ T, h.single (hf := hf) (he := he) m (h.component m y) = y := by
  refine Strip.ext ?_
  rw [Strip.val_sum]
  conv_rhs => rw [← h.sum_coeff (show e * y.val = y.val from y.left_val) (val_mul_one y)]
  exact (Finset.sum_subset hT fun m _ hm => by
    simp [single, component, Finsupp.notMem_support_iff.1 hm]).symm

/-- The vanishing passes from the pieces to the strip. -/
theorem torVanishes {n : ℕ} {N : Type u} [AddCommGroup N] [Module hf.Corner N]
    (hN : ∀ m, TorVanishes hf.Corner
      (Strip (NonUnitalRingHom.id B) (h.idem m) (NonUnitalRingHom.id B) hf) n N) :
    TorVanishes hf.Corner (Strip (NonUnitalRingHom.id R) he j hf) n N :=
  TorVanishes.of_family_left (fun m => h.component m) (fun m => h.single m)
    (fun y => ⟨_, fun T hT => h.sum_single_component y T hT⟩) hN

/-- The strip is projective if the pieces lie in the corner. -/
theorem projective (hu : ∀ m, f * u m = u m ∧ u m * f = u m) :
    Module.Projective hf.Cornerᵐᵒᵖ (Strip (NonUnitalRingHom.id R) he j hf) := by
  classical
  let toFree : Strip (NonUnitalRingHom.id R) he j hf →ₗ[hf.Cornerᵐᵒᵖ] (ι →₀ hf.Cornerᵐᵒᵖ) :=
    { toFun := fun y => Finsupp.onFinset (h.coeff y.val).support
        (fun m => op (toCorner hf (h.coeff y.val m)
          (by rw [← h.fix_coeff y.val m, ← mul_assoc, (hu m).1]) (h.coeff_mul_idem y m)))
        fun m hm => by
          by_contra h0
          exact hm (unop_injective (cornerVal_injective (Finsupp.notMem_support_iff.1 h0)))
      map_add' := fun y z => Finsupp.ext fun m => unop_injective (cornerVal_injective (by
        simp [h.coeff_add (show e * y.val = y.val from y.left_val) (val_mul_one y)
          (show e * z.val = z.val from z.left_val) (val_mul_one z)]))
      map_smul' := fun b y => Finsupp.ext fun m => unop_injective (cornerVal_injective (by
        simp [h.coeff_mul (show e * y.val = y.val from y.left_val) (val_mul_one y)])) }
  let x : ι → Strip (NonUnitalRingHom.id R) he j hf := fun m => h.single m
    (Strip.mk (u m) (h.idem m).eq (hu m).2)
  refine Module.Projective.of_split toFree (Finsupp.linearCombination hf.Cornerᵐᵒᵖ x)
    (LinearMap.ext fun y => Strip.ext ?_)
  rw [LinearMap.comp_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset (toFree y) (s := (h.coeff y.val).support)
      (fun m hm => by
        by_contra h0
        exact Finsupp.mem_support_iff.1 hm
          (unop_injective (cornerVal_injective (Finsupp.notMem_support_iff.1 h0))))
      (fun m a => a • x m)
      (fun m _ => zero_smul hf.Cornerᵐᵒᵖ (x m)),
    Strip.val_sum]
  conv_rhs => rw [LinearMap.id_apply,
    ← h.sum_coeff (show e * y.val = y.val from y.left_val) (val_mul_one y)]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [toFree, x, single, mul_assoc, ← map_mul, h.fix_coeff]

/-- The product of the strip with one inside `B` is bijective if the pieces lie in the corner. -/
theorem pullHom_bijective {g : B} {hg : IsIdempotentElem g}
    (hu : ∀ m, f * u m = u m ∧ u m * f = u m) :
    Function.Bijective (Strip.pullHom : BalancedTensorProduct hf.Corner
      (Strip (NonUnitalRingHom.id R) he j hf)
      (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg) →+
        Strip (NonUnitalRingHom.id R) he j hg) := by
  classical
  let x : ι → Strip (NonUnitalRingHom.id R) he j hf := fun m => h.single m
    (Strip.mk (u m) (h.idem m).eq (hu m).2)
  have hmem : ∀ (y : Strip (NonUnitalRingHom.id R) he j hg) m,
      f * h.coeff y.val m = h.coeff y.val m := fun y m => by
    rw [← h.fix_coeff y.val m, ← mul_assoc, (hu m).1]
  let term : Strip (NonUnitalRingHom.id R) he j hg → ι → BalancedTensorProduct hf.Corner
      (Strip (NonUnitalRingHom.id R) he j hf)
      (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg) := fun y m =>
    tmulHom _ _ _ (x m) (Strip.mk (h.coeff y.val m) (hmem y m) (h.coeff_mul_idem y m))
  have hterm : ∀ y m, m ∉ (h.coeff y.val).support → term y m = 0 := fun y m hm => by
    show tmulHom _ _ _ (x m) _ = 0
    rw [show Strip.mk (h.coeff y.val m) (hmem y m) (h.coeff_mul_idem y m) =
      (0 : Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg) from
        Strip.ext (Finsupp.notMem_support_iff.1 hm), map_zero]
  let inv : Strip (NonUnitalRingHom.id R) he j hg →+ BalancedTensorProduct hf.Corner
      (Strip (NonUnitalRingHom.id R) he j hf)
      (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg) :=
    AddMonoidHom.mk' (fun y => ∑ m ∈ (h.coeff y.val).support, term y m) fun y z => by
      set T := (h.coeff (y + z).val).support ∪ (h.coeff y.val).support ∪ (h.coeff z.val).support
      rw [Finset.sum_subset (s₁ := (h.coeff (y + z).val).support) (s₂ := T)
          (by intro a ha; simp only [T, Finset.mem_union]; exact Or.inl (Or.inl ha))
          (fun m _ => hterm _ m),
        Finset.sum_subset (s₁ := (h.coeff y.val).support) (s₂ := T) (by intro a ha; simp [T, ha])
          (fun m _ => hterm _ m),
        Finset.sum_subset (s₁ := (h.coeff z.val).support) (s₂ := T) (by intro a ha; simp [T, ha])
          (fun m _ => hterm _ m), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      show tmulHom _ _ _ (x m) _ = tmulHom _ _ _ (x m) _ + tmulHom _ _ _ (x m) _
      rw [← map_add]
      refine congrArg _ (Strip.ext ?_)
      simp [h.coeff_add (show e * y.val = y.val from y.left_val) (val_mul_one y)
        (show e * z.val = z.val from z.left_val) (val_mul_one z)]
  refine Function.bijective_iff_has_inverse.2 ⟨inv, fun z => ?_, fun y => Strip.ext ?_⟩
  · refine DFunLike.congr_fun (addHom_ext (φ := inv.comp Strip.pullHom)
      (ψ := AddMonoidHom.id _) fun y b => ?_) z
    set y' := Strip.pullHom (tmulHom hf.Corner _ _ y b)
    show ∑ m ∈ (h.coeff y'.val).support, term y' m = _
    set T := (h.coeff y'.val).support ∪ (h.coeff y.val).support
    rw [Finset.sum_subset (s₁ := (h.coeff y'.val).support) (s₂ := T)
      (by intro a ha; simp only [T, Finset.mem_union]; exact Or.inl ha)
      (fun m _ => hterm _ m), AddMonoidHom.id_apply]
    conv_rhs => rw [← h.sum_single_component y T (by intro a ha; simp [T, ha]), map_sum,
      AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    let c : hf.Corner := toCorner hf (h.coeff y.val m)
      (by rw [← h.fix_coeff y.val m, ← mul_assoc, (hu m).1]) (h.coeff_mul_idem y m)
    let t := tmulHom hf.Corner (Strip (NonUnitalRingHom.id R) he j hf)
      (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg)
    calc term y' m = t (x m) (c • b) := by
          refine congrArg (t (x m)) (Strip.ext ?_)
          simp [y', c, h.coeff_mul (show e * y.val = y.val from y.left_val) (val_mul_one y)]
      _ = t (op c • x m) b := (tmulHom_balanced (D := hf.Corner) (x m) c b).symm
      _ = _ := by
          refine congrArg (t · b) (Strip.ext ?_)
          simp [x, c, single, component, mul_assoc, ← map_mul, h.fix_coeff]
  · show (Strip.pullHom (∑ m ∈ (h.coeff y.val).support, term y m)).val = y.val
    rw [map_sum, Strip.val_sum]
    conv_rhs => rw [← h.sum_coeff (show e * y.val = y.val from y.left_val) (val_mul_one y)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [term, x, single, mul_assoc, ← map_mul, h.fix_coeff]

end IsRightFree

namespace IsLeftFree

variable (h : IsLeftFree j e u w)

include h

/-- Combinations with the same value have the same coefficients. -/
theorem eq_of_sum_eq {c c' : ι →₀ B} (hc : ∀ m, c m * u m = c m) (hc' : ∀ m, c' m * u m = c' m)
    (he : c.sum (fun m b => j b * w m) = c'.sum (fun m b => j b * w m)) : c = c' := by
  refine sub_eq_zero.1 (h.eq_zero _ (fun m => by simp [sub_mul, hc, hc']) ?_)
  rw [Finsupp.sum_sub_index fun m a b => by rw [map_sub, sub_mul], he, sub_self]

/-- The combinations lie in the module. -/
theorem sum_mem (c : ι →₀ B) :
    j 1 * c.sum (fun m b => j b * w m) = c.sum (fun m b => j b * w m) ∧
      c.sum (fun m b => j b * w m) * e = c.sum (fun m b => j b * w m) :=
  ⟨by
      rw [Finsupp.mul_sum]
      exact Finsupp.sum_congr fun m _ => by rw [← mul_assoc, ← map_mul, one_mul],
    by rw [Finsupp.sum_mul]; exact Finsupp.sum_congr fun m _ => by rw [mul_assoc, h.mul_right]⟩

open scoped Classical in
/-- The coefficients of an element. -/
def coeff (y : R) : ι →₀ B :=
  if hy : j 1 * y = y ∧ y * e = y then (h.exists_coeff y hy.1 hy.2).choose else 0

theorem coeff_fix (y : R) (m : ι) : h.coeff y m * u m = h.coeff y m := by
  rw [coeff]
  split_ifs with hy
  · exact (h.exists_coeff y hy.1 hy.2).choose_spec.1 m
  · simp

theorem sum_coeff {y : R} (h₁ : j 1 * y = y) (h₂ : y * e = y) :
    (h.coeff y).sum (fun m b => j b * w m) = y := by
  rw [coeff, dif_pos ⟨h₁, h₂⟩]
  exact (h.exists_coeff y h₁ h₂).choose_spec.2

theorem coeff_sum {c : ι →₀ B} (hc : ∀ m, c m * u m = c m) :
    h.coeff (c.sum fun m b => j b * w m) = c :=
  h.eq_of_sum_eq (h.coeff_fix _) hc (h.sum_coeff (h.sum_mem c).1 (h.sum_mem c).2)

theorem coeff_add {y z : R} (hy : j 1 * y = y) (hy' : y * e = y) (hz : j 1 * z = z)
    (hz' : z * e = z) : h.coeff (y + z) = h.coeff y + h.coeff z := by
  refine h.eq_of_sum_eq (h.coeff_fix _) (fun m => by simp [add_mul, h.coeff_fix]) ?_
  rw [h.sum_coeff (by rw [mul_add, hy, hz]) (by rw [add_mul, hy', hz']),
    Finsupp.sum_add_index' (fun m => by simp) (fun m a b => by rw [map_add, add_mul]),
    h.sum_coeff hy hy', h.sum_coeff hz hz']

theorem coeff_mul {y : R} (hy : j 1 * y = y) (hy' : y * e = y) (b : B) (m : ι) :
    h.coeff (j b * y) m = b * h.coeff y m := by
  have key : h.coeff (j b * y) = (h.coeff y).mapRange (b * ·) (mul_zero b) := by
    refine h.eq_of_sum_eq (h.coeff_fix _) (fun m => ?_) ?_
    · rw [Finsupp.mapRange_apply, mul_assoc, h.coeff_fix]
    · rw [h.sum_coeff (by rw [← mul_assoc, ← map_mul, one_mul]) (by rw [mul_assoc, hy']),
        Finsupp.sum_mapRange_index (fun m => by simp)]
      conv_lhs => rw [← h.sum_coeff hy hy', Finsupp.mul_sum]
      exact Finsupp.sum_congr fun m _ => by rw [map_mul, mul_assoc]
  rw [key, Finsupp.mapRange_apply]

variable {f : B} {hf : IsIdempotentElem f} {he : IsIdempotentElem e}

omit h in
theorem one_mul_val (y : Strip j hf (NonUnitalRingHom.id R) he) : j 1 * y.val = y.val := by
  rw [← y.left_val, ← mul_assoc, ← map_mul, one_mul]

theorem idem_mul_coeff (y : Strip j hf (NonUnitalRingHom.id R) he) (m : ι) :
    f * h.coeff y.val m = h.coeff y.val m := by
  rw [← h.coeff_mul (one_mul_val y) (show y.val * e = y.val from y.val_right), y.left_val]

omit h in
/-- The coefficient of a strip at one element, as a map of left modules. -/
def component (h : IsLeftFree j e u w) (m : ι) :
    Strip j hf (NonUnitalRingHom.id R) he →ₗ[hf.Corner]
      Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) (h.idem m) where
  toFun y := Strip.mk (h.coeff y.val m) (h.idem_mul_coeff y m) (h.coeff_fix _ m)
  map_add' y z := Strip.ext (by
    simp only [Strip.val_mk, Strip.val_add,
      h.coeff_add (one_mul_val y) (show y.val * e = y.val from y.val_right)
        (one_mul_val z) (show z.val * e = z.val from z.val_right), Finsupp.add_apply])
  map_smul' b y := Strip.ext (by
    simp only [Strip.val_mk, Strip.val_smul, RingHom.id_apply, NonUnitalRingHom.id_apply,
      h.coeff_mul (one_mul_val y) (show y.val * e = y.val from y.val_right)])

omit h in
/-- The combination of one coefficient, as a map of left modules. -/
def single (h : IsLeftFree j e u w) (m : ι) :
    Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) (h.idem m) →ₗ[hf.Corner]
      Strip j hf (NonUnitalRingHom.id R) he where
  toFun z := Strip.mk (j z.val * w m)
    (by rw [← mul_assoc, ← map_mul]; exact congrArg (fun b => j b * w m) z.left_val)
    (show (j z.val * w m) * e = _ by rw [mul_assoc, h.mul_right])
  map_add' y z := Strip.ext (by simp [add_mul])
  map_smul' b z := Strip.ext (by simp [mul_assoc])

theorem sum_single_component (y : Strip j hf (NonUnitalRingHom.id R) he) (T : Finset ι)
    (hT : (h.coeff y.val).support ⊆ T) :
    ∑ m ∈ T, h.single (hf := hf) (he := he) m (h.component m y) = y := by
  refine Strip.ext ?_
  rw [Strip.val_sum]
  conv_rhs => rw [← h.sum_coeff (one_mul_val y) (show y.val * e = y.val from y.val_right)]
  exact (Finset.sum_subset hT fun m _ hm => by
    simp [single, component, Finsupp.notMem_support_iff.1 hm]).symm

/-- The vanishing passes from the pieces to the strip. -/
theorem torVanishes {n : ℕ} {M : Type u} [AddCommGroup M] [Module hf.Cornerᵐᵒᵖ M]
    (hM : ∀ m, TorVanishes hf.Corner M n
      (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) (h.idem m))) :
    TorVanishes hf.Corner M n (Strip j hf (NonUnitalRingHom.id R) he) :=
  TorVanishes.of_family_right (fun m => h.component m) (fun m => h.single m)
    (fun y => ⟨_, fun T hT => h.sum_single_component y T hT⟩) hM

/-- The strip is projective if the pieces lie in the corner. -/
theorem projective (hu : ∀ m, f * u m = u m ∧ u m * f = u m) :
    Module.Projective hf.Corner (Strip j hf (NonUnitalRingHom.id R) he) := by
  classical
  let toFree : Strip j hf (NonUnitalRingHom.id R) he →ₗ[hf.Corner] (ι →₀ hf.Corner) :=
    { toFun := fun y => Finsupp.onFinset (h.coeff y.val).support
        (fun m => toCorner hf (h.coeff y.val m) (h.idem_mul_coeff y m)
          (by rw [← h.coeff_fix y.val m, mul_assoc, (hu m).2]))
        fun m hm => by
          by_contra h0
          exact hm (cornerVal_injective (Finsupp.notMem_support_iff.1 h0))
      map_add' := fun y z => Finsupp.ext fun m => cornerVal_injective (by
        simp [h.coeff_add (one_mul_val y) (show y.val * e = y.val from y.val_right)
          (one_mul_val z) (show z.val * e = z.val from z.val_right)])
      map_smul' := fun b y => Finsupp.ext fun m => cornerVal_injective (by
        simp [h.coeff_mul (one_mul_val y) (show y.val * e = y.val from y.val_right)]) }
  let x : ι → Strip j hf (NonUnitalRingHom.id R) he := fun m => h.single m
    (Strip.mk (u m) (hu m).1 (h.idem m).eq)
  refine Module.Projective.of_split toFree (Finsupp.linearCombination hf.Corner x)
    (LinearMap.ext fun y => Strip.ext ?_)
  rw [LinearMap.comp_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset (toFree y) (s := (h.coeff y.val).support)
      (fun m hm => by
        by_contra h0
        exact Finsupp.mem_support_iff.1 hm (cornerVal_injective (Finsupp.notMem_support_iff.1 h0)))
      (fun m a => a • x m)
      (fun m _ => zero_smul hf.Corner (x m)),
    Strip.val_sum]
  conv_rhs => rw [LinearMap.id_apply,
    ← h.sum_coeff (one_mul_val y) (show y.val * e = y.val from y.val_right)]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [toFree, x, single, ← mul_assoc, ← map_mul, h.coeff_fix]

end IsLeftFree

end FloerLinks.Webster

end
