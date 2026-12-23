/-
The slopes of actions of the groups of tori on leaf orders.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.ConeSlope
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafAlternating
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafSlope
import Canon.Lemmas.FurtherProofs.GraphManifold.VertexExtension

/-!
# Existence and uniqueness of leaf slopes

An action of the group of a torus on a leaf order has exactly one slope if no two independent
elements have a common fixed point.  It is the fibre exactly if the boundary curve moves a fixed
point of the fibre along a line.  Round a pair of pants times the circle the slopes fit together if
the group keeps a line, by the theorem on left orders, or if the fibre alternates.

## Main definitions

* `restrictHom`: the action on an invariant set.
* `kerSlope`: the slope of the kernel of a homomorphism to the integers.

## Main results

* `exists_isLeafSlope`, `IsLeafSlope.eq`: there is exactly one slope.
* `isLeafSlope_comp_gluing`: gluings carry slopes to slopes.
* `isLeafSlope_infty_iff`: when the slope is the fibre.
* `isCoherent_of_isLine`, `isCoherent_of_alternates`: the slopes fit together round a pair of pants.
-/

open Function Group
open FurtherProofs.GraphManifold.LeafOrder
open scoped OnePoint

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

/-! ### Orders on groups of automorphisms -/

/-- The automorphisms of a linear order form a left-ordered group in which those that move all
points upwards are positive. -/
theorem exists_isPositiveCone_orderIso {T : Type*} [PartialOrder T] [Nonempty T]
    (hT : ∀ x y : T, x ≤ y ∨ y ≤ x) :
    ∃ P : Set (T ≃o T), IsPositiveCone P ∧ ∀ g : T ≃o T, (∀ x, x < g x) → g ∈ P := by
  let r := WellOrderingRel (α := T)
  have hr : IsWellOrder T r := WellOrderingRel.isWellOrder
  refine ⟨{g | ∃ x, (∀ y, r y x → g y = y) ∧ x < g x}, ⟨?_, ?_, ?_, fun g => ?_⟩, fun g hg => ?_⟩
  · rintro a ⟨x, hx, hax⟩ b ⟨y, hy, hby⟩
    rcases trichotomous_of r x y with h | rfl | h
    · exact ⟨x, fun z hz => by simp [hy z (trans_of r hz h), hx z hz], by simpa [hy x h]⟩
    · exact ⟨x, fun z hz => by simp [hy z hz, hx z hz], hax.trans (a.lt_iff_lt.2 hby)⟩
    · refine ⟨y, fun z hz => by simp [hy z hz, hx z (trans_of r hz h)], ?_⟩
      exact (hx y h).symm.trans_lt (a.lt_iff_lt.2 hby)
  · rintro ⟨x, -, hx⟩
    exact lt_irrefl x hx
  · rintro a ⟨x, hx, hax⟩ ⟨y, hy, hay⟩
    rcases trichotomous_of r x y with h | rfl | h
    · exact hax.ne (a.symm_apply_eq.1 (hy x h))
    · exact lt_asymm hax (a.lt_symm_apply.1 hay)
    · exact hay.ne (a.eq_symm_apply.2 (hx y h))
  · by_cases h : ∃ x, g x ≠ x
    · let x := hr.wf.min {x | g x ≠ x} h
      have hx : g x ≠ x := hr.wf.min_mem _ h
      have hmin (y) (hy : r y x) : g y = y := by_contra fun h' => hr.wf.not_lt_min _ h' hy
      rcases hT x (g x) with h' | h'
      · exact .inr (.inl ⟨x, hmin, h'.lt_of_ne' hx⟩)
      · refine .inr (.inr ⟨x, fun y hy => g.symm_apply_eq.2 (hmin y hy).symm, ?_⟩)
        exact g.lt_symm_apply.2 (h'.lt_of_ne hx)
    · push Not at h
      exact .inl (RelIso.ext h)
  · obtain ⟨x₀⟩ := ‹Nonempty T›
    let x := hr.wf.min Set.univ ⟨x₀, trivial⟩
    exact ⟨x, fun y hy => absurd hy (hr.wf.not_lt_min _ (Set.mem_univ y)), hg x⟩

variable {L : Type u} [PartialOrder L] {J : Set L}

/-- The automorphisms that keep the set `J`. -/
def keep (J : Set L) : Subgroup (L ≃o L) where
  carrier := {g | ∀ x, g x ∈ J ↔ x ∈ J}
  mul_mem' ha hb x := (ha _).trans (hb x)
  one_mem' _ := .rfl
  inv_mem' {g} hg x := by simpa using (hg (g⁻¹ x)).symm

/-- The restriction of automorphisms that keep `J` to `J`. -/
def restrictHom {G : Type*} [Group G] (ρ : G →* (L ≃o L)) (h : ∀ g x, ρ g x ∈ J ↔ x ∈ J) :
    G →* (J ≃o J) where
  toFun g := {
    toFun x := ⟨ρ g x, (h g x).2 x.2⟩
    invFun x := ⟨ρ g⁻¹ x, (h g⁻¹ x).2 x.2⟩
    left_inv x := Subtype.ext (by simp)
    right_inv x := Subtype.ext (by simp)
    map_rel_iff' := (ρ g).le_iff_le }
  map_one' := by ext; simp
  map_mul' g g' := by ext; simp

variable {ρ : Lattice →* (L ≃o L)} {s s' : OnePoint ℝ} {v : Lattice} {x : L}

theorem lt_map_inv_iff (v : Lattice) (x : L) : x < ρ v⁻¹ x ↔ ρ v x < x := by
  rw [map_inv]
  exact (ρ v).lt_symm_apply

theorem map_inv_lt_iff (v : Lattice) (x : L) : ρ v⁻¹ x < x ↔ x < ρ v x := by
  rw [map_inv]
  exact (ρ v).symm_apply_lt

theorem alternates_inv {e : L ≃o L} : Alternates e⁻¹ ↔ Alternates e :=
  e.surjective.forall.trans <| forall_congr' fun x => not_congr <| by
    rw [RelIso.inv_apply_self]
    exact or_comm

/-- The slope on the other torus of a gluing. -/
theorem isLeafSlope_comp_gluing (A : Gluing) :
    IsLeafSlope (ρ.comp A.hom) (A.toGL • s) ↔ IsLeafSlope ρ s := by
  have h₀ (J : Set L) : (∀ v x, (ρ.comp A.hom) v x ∈ J ↔ x ∈ J) ↔ ∀ v x, ρ v x ∈ J ↔ x ∈ J :=
    (A.hom_surjective.forall (p := fun v => ∀ x, ρ v x ∈ J ↔ x ∈ J)).symm
  rcases mem_side_smul A s with h | h
  · have key (q : Lattice → Prop) : (∀ v ∈ side (A.toGL • s), q (A.hom v)) ↔ ∀ v ∈ side s, q v := by
      simp only [h, A.hom_surjective.forall (p := fun v => v ∈ side s → q v)]
    exact or_congr (exists_congr fun J => and_congr_right fun _ => and_congr (h₀ J) <|
      or_congr (key fun v => ∀ x ∈ J, x < ρ v x) (key fun v => ∀ x ∈ J, ρ v x < x))
        (key fun v => Alternates (ρ v))
  · have key (q : Lattice → Prop) :
        (∀ v ∈ side (A.toGL • s), q (A.hom v)⁻¹) ↔ ∀ v ∈ side s, q v := by
      simp only [h, (inv_surjective.comp A.hom_surjective).forall (p := fun v => v ∈ side s → q v),
        comp_apply]
    have h₁ := key fun v => Alternates (ρ v)
    simp only [map_inv, alternates_inv] at h₁
    refine or_congr (exists_congr fun J => and_congr_right fun _ => and_congr (h₀ J) ?_) h₁
    have h₂ := key fun v => ∀ x ∈ J, x < ρ v x
    have h₃ := key fun v => ∀ x ∈ J, ρ v x < x
    simp only [lt_map_inv_iff, map_inv_lt_iff] at h₂ h₃
    exact (or_congr h₃ h₂).trans or_comm

theorem map_apply_of_fixed (hx : ρ (.ofAdd ![0, 1]) x = x) (v : Lattice) :
    ρ v x = (ρ (.ofAdd ![1, 0]) ^ v.toAdd 0) x := by
  rw [map_eq_zpow_mul_zpow]
  exact congrArg _ ((MulAction.stabilizer (L ≃o L) x).zpow_mem hx _)

theorem map_mem_iff (h₁ : ∀ x, ρ (.ofAdd ![1, 0]) x ∈ J ↔ x ∈ J)
    (h₂ : ∀ x, ρ (.ofAdd ![0, 1]) x ∈ J ↔ x ∈ J) (v : Lattice) (x : L) : ρ v x ∈ J ↔ x ∈ J := by
  rw [map_eq_zpow_mul_zpow]
  exact (keep J).mul_mem ((keep J).zpow_mem h₁ _) ((keep J).zpow_mem h₂ _) x

variable [IsLeafOrder L] {a b g : L ≃o L} {y : L}

/-- An automorphism without fixed point on an invariant line moves all its points upwards or all
downwards. -/
theorem lt_apply_of_lt (hJ : IsLine J) (hg : ∀ x, g x ∈ J ↔ x ∈ J) (hno : ∀ x ∈ J, g x ≠ x)
    (hx : x ∈ J) (h : x < g x) : ∀ y ∈ J, y < g y := fun _ hy =>
  lt_apply_of_mem_axis h <| subset_of_invariant (f := fun _ : Unit => g) hJ (isLine_axis h.le)
    (fun _ => hg) (fun _ _ => apply_mem_axis_iff (.refl g) ((g.symm_apply_le.2 h.le).trans h.le)
      le_rfl) (fun ⟨s, hs, h'⟩ => hno s hs (h' ())) hx mem_axis_self hy

theorem forall_lt_or_forall_lt (hJ : IsLine J) (hg : ∀ x, g x ∈ J ↔ x ∈ J)
    (hno : ∀ x ∈ J, g x ≠ x) : (∀ x ∈ J, x < g x) ∨ ∀ x ∈ J, g x < x := by
  obtain ⟨x, hx⟩ := hJ.nonempty
  rcases hJ.cmp x hx (g x) ((hg x).2 hx) with h | h
  · exact .inl (lt_apply_of_lt hJ hg hno hx (h.lt_of_ne' (hno x hx)))
  · have hg' (x) : g⁻¹ x ∈ J ↔ x ∈ J := by simpa using (hg (g⁻¹ x)).symm
    refine .inr fun y hy => g.lt_symm_apply.1 (lt_apply_of_lt hJ hg' (fun x hx h => ?_) hx ?_ y hy)
    · exact hno x hx (g.symm_apply_eq.1 h).symm
    · exact g.lt_symm_apply.2 (h.lt_of_ne (hno x hx))

/-- Let `a` and `b` commute and keep a line.  If the powers of `b` keep a fixed point of `a` on the
line below another point of the line, then `a` and `b` have a common fixed point. -/
theorem exists_common_fixed_of_le (hJ : IsLine J) (ha : ∀ x, a x ∈ J ↔ x ∈ J)
    (hb : ∀ x, b x ∈ J ↔ x ∈ J) (h : Commute a b) (hx : x ∈ J) (hax : a x = x) (hy : y ∈ J)
    (hxy : ∀ n : ℤ, (b ^ n) x ≤ y) : ∃ s ∈ J, a s = s ∧ b s = s := by
  have hf (i : Bool) (x) : (cond i a b) x ∈ J ↔ x ∈ J := by cases i; exacts [hb x, ha x]
  have hK (i : Bool) (z) : (∃ n : ℤ, (cond i a b) z ≤ (b ^ n) x) ↔ ∃ n : ℤ, z ≤ (b ^ n) x := by
    cases i
    · refine (Equiv.addRight (1 : ℤ)).surjective.exists.trans (exists_congr fun n => ?_)
      exact (zpow_succ_apply b n x).symm ▸ b.le_iff_le
    · refine exists_congr fun n => ?_
      have hn : a ((b ^ n) x) = (b ^ n) x :=
        (DFunLike.congr_fun (h.zpow_right n) x).trans (congrArg _ hax)
      conv_lhs => rw [← hn]
      exact a.le_iff_le
  obtain ⟨s, hs, h⟩ := exists_fixed_of_bounded hJ hf (K := {z ∈ J | ∃ n : ℤ, z ≤ (b ^ n) x})
    (fun z hz => hz.1) ⟨x, hx, 0, le_rfl⟩ (fun i z => and_congr (hf i z) (hK i z)) hy
    fun z ⟨_, n, hz⟩ => hz.trans (hxy n)
  exact ⟨s, hs, h true, h false⟩

/-- Two commuting automorphisms with fixed points on an invariant line have a common one. -/
theorem exists_common_fixed (hJ : IsLine J) (ha : ∀ x, a x ∈ J ↔ x ∈ J)
    (hb : ∀ x, b x ∈ J ↔ x ∈ J) (h : Commute a b) (hx : x ∈ J) (hax : a x = x) (hy : y ∈ J)
    (hby : b y = y) : ∃ s ∈ J, a s = s ∧ b s = s := by
  have key {e : L ≃o L} {z} (he : e z = z) (n : ℤ) : (e ^ n) z = z :=
    (MulAction.stabilizer (L ≃o L) z).zpow_mem he n
  rcases hJ.cmp x hx y hy with hxy | hxy
  · exact exists_common_fixed_of_le hJ ha hb h hx hax hy fun n =>
      ((b ^ n).monotone hxy).trans_eq (key hby n)
  · obtain ⟨s, hs, h₁, h₂⟩ := exists_common_fixed_of_le hJ hb ha h.symm hy hby hx fun n =>
      ((a ^ n).monotone hxy).trans_eq (key hax n)
    exact ⟨s, hs, h₂, h₁⟩

/-! ### Existence -/

theorem exists_pow_mul_mem_side (hv : v ∈ side s) (w : Lattice) : ∃ k : ℕ, v ^ k * w ∈ side s := by
  rw [mem_side_iff] at hv
  obtain ⟨k, hk⟩ := exists_nat_gt (-slopeForm s w.toAdd / slopeForm s v.toAdd)
  rw [div_lt_iff₀ hv] at hk
  refine ⟨k, mem_side_iff.2 ?_⟩
  rw [toAdd_mul, slopeForm_add, slopeForm_pow]
  linarith

/-- If no element on one side of a line is negative for an order on the automorphisms of an
invariant line `J`, then they all move the points of `J` upwards. -/
theorem lt_apply_of_cone (hJ : IsLine J) (hρJ : ∀ v x, ρ v x ∈ J ↔ x ∈ J)
    (hno : ∃ w, ∀ x ∈ J, ρ w x ≠ x) {P : Set (J ≃o J)} (hP : ∀ g : J ≃o J, (∀ x, x < g x) → g ∈ P)
    {V : Set Lattice} (hV : ∀ v ∈ V, ∀ w, ∃ k : ℕ, v ^ k * w ∈ V)
    (h : ∀ v ∈ V, (restrictHom ρ hρJ v)⁻¹ ∉ P) : ∀ v ∈ V, ∀ x ∈ J, x < ρ v x := by
  have key {v} (hv : v ∈ V) (h' : ∀ x ∈ J, x < ρ v⁻¹ x) : False :=
    h v hv <| map_inv (restrictHom ρ hρJ) v ▸ hP _ fun x => h' x x.2
  have hcomm (v w) : Commute (ρ v) (ρ w) := (Commute.all v w).map ρ
  intro v hv
  suffices hfix : ∀ y ∈ J, ρ v y ≠ y by
    exact (forall_lt_or_forall_lt hJ (hρJ v) hfix).resolve_right fun h' =>
      key hv fun x hx => (lt_map_inv_iff v x).2 (h' x hx)
  intro y hy hvy
  obtain ⟨w, hw, hwy⟩ : ∃ w, (∀ x ∈ J, ρ w x ≠ x) ∧ y < ρ w y := by
    obtain ⟨w, hw⟩ := hno
    rcases forall_lt_or_forall_lt hJ (hρJ w) hw with h' | h'
    · exact ⟨w, hw, h' y hy⟩
    · refine ⟨w⁻¹, fun x hx => ((lt_map_inv_iff w x).2 (h' x hx)).ne', ?_⟩
      exact (lt_map_inv_iff w y).2 (h' y hy)
  obtain ⟨k, hk⟩ := hV v hv w⁻¹
  have hvk : ρ (v ^ k) y = y := map_pow ρ v k ▸ (MulAction.stabilizer (L ≃o L) y).pow_mem hvy k
  refine key hk (lt_apply_of_lt hJ (hρJ _) (fun z hz hz' => ?_) hy ?_)
  · obtain ⟨s, hs, h₁, h₂⟩ := exists_common_fixed hJ (hρJ (v ^ k)) (hρJ _) (hcomm _ _) hy hvk hz hz'
    have hw' : w = (v ^ k * w⁻¹)⁻¹ * v ^ k := by simp
    refine hw s hs ?_
    rw [hw', map_mul]
    exact (congrArg _ h₁).trans h₂
  · have h' : ρ (v ^ k * w⁻¹)⁻¹ y = ρ w y := by
      conv_lhs => rw [← hvk, ← RelIso.mul_apply, ← map_mul]
      simp
    exact h' ▸ hwy

/-- The line on which a homomorphism to the integers vanishes.  As in `side`, the number `t` stands
for the line on which the functional with the values `t` and `1` at the basis vanishes. -/
def kerSlope (φ : Lattice →* Multiplicative ℤ) : OnePoint ℝ :=
  if ((φ (.ofAdd ![0, 1])).toAdd : ℝ) = 0 then ∞ else
    ((φ (.ofAdd ![1, 0])).toAdd / (φ (.ofAdd ![0, 1])).toAdd : ℝ)

/-- The elements on the line of the slope `kerSlope φ` are those of the kernel of `φ`. -/
theorem slopeForm_kerSlope_eq_zero_iff {φ : Lattice →* Multiplicative ℤ} (hφ : φ ≠ 1) :
    slopeForm (kerSlope φ) v.toAdd = 0 ↔ φ v = 1 := by
  have hφv (v) : φ v = 1 ↔ (v.toAdd 0 * (φ (.ofAdd ![1, 0])).toAdd +
      v.toAdd 1 * (φ (.ofAdd ![0, 1])).toAdd : ℝ) = 0 := by
    rw [map_eq_zpow_mul_zpow φ v, ← Multiplicative.toAdd.injective.eq_iff]
    norm_cast
  rw [hφv, kerSlope]
  split_ifs with hy
  · have hx : ((φ (.ofAdd ![1, 0])).toAdd : ℝ) ≠ 0 := fun hx =>
      hφ (MonoidHom.ext fun w => (hφv w).2 (by rw [hx, hy, mul_zero, mul_zero, add_zero]))
    rw [hy, mul_zero, add_zero, mul_eq_zero, or_iff_left hx]
    rfl
  · change (v.toAdd 0 * (_ / _) + v.toAdd 1 : ℝ) = 0 ↔ _
    rw [← mul_left_inj' hy, zero_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hy]

theorem forall_map_ne_one_iff {φ : Lattice →* Multiplicative ℤ} (hφ : φ v ≠ 1) :
    (∀ v ∈ side s, φ v ≠ 1) ↔ s = kerSlope φ := by
  set x := (φ (.ofAdd ![1, 0])).toAdd with hx
  set y := (φ (.ofAdd ![0, 1])).toAdd with hy
  have hφv (v) : φ v = 1 ↔ (v.toAdd 0 * x + v.toAdd 1 * y : ℝ) = 0 := by
    rw [map_eq_zpow_mul_zpow φ v, ← Multiplicative.toAdd.injective.eq_iff]
    norm_cast
  have hxy : (y : ℝ) = 0 → (x : ℝ) ≠ 0 := fun hy hx => hφ <| by simp [hφv, hx, hy]
  refine ⟨fun h => ?_, ?_⟩
  · have h₁ := mt (h (.ofAdd ![y, -x])) (not_not.2 ((hφv _).2 (by simp; ring)))
    have h₂ := mt (h (.ofAdd ![y, -x])⁻¹) (not_not.2 ((hφv _).2 (by simp; ring)))
    rw [mem_side_iff, not_lt] at h₁ h₂
    rw [toAdd_inv, slopeForm_neg, neg_nonpos] at h₂
    have h₃ := h₁.antisymm h₂
    unfold kerSlope
    induction s using OnePoint.rec with
    | infty => exact (if_pos h₃).symm
    | coe t =>
      change (y * t + (-x : ℤ) : ℝ) = 0 at h₃
      push_cast at h₃
      have hy' : (y : ℝ) ≠ 0 := fun h => hxy h (by simpa [h] using h₃)
      rw [if_neg hy', OnePoint.coe_eq_coe, eq_div_iff hy']
      linarith
  · rintro rfl v hv h
    rw [hφv] at h
    rcases side_ite hxy with h' | h' <;> have := (h' v).1 hv <;> linarith

/-- An action of the group of a torus has a slope. -/
theorem exists_isLeafSlope [Nonempty L]
    (hρ : ∀ i : Lattice →* Lattice, Injective i → ∀ x, ∃ v, ρ (i v) x ≠ x) :
    ∃ s, IsLeafSlope ρ s := by
  have hfix (x) (h₁ : ρ (.ofAdd ![1, 0]) x = x) (h₂ : ρ (.ofAdd ![0, 1]) x = x) : False := by
    obtain ⟨v, hv⟩ := hρ (.id _) injective_id x
    refine hv ?_
    rw [MonoidHom.id_apply, map_eq_zpow_mul_zpow]
    exact (MulAction.stabilizer (L ≃o L) x).mul_mem (Subgroup.zpow_mem _ h₁ _)
      (Subgroup.zpow_mem _ h₂ _)
  obtain ⟨x₀⟩ := ‹Nonempty L›
  have halt (v) (hv : Alternates (ρ v)) : ∃ s, IsLeafSlope ρ s := by
    obtain ⟨φ, hφ, h, -⟩ := exists_hom_of_alternates ρ (Commute.all · v) hv x₀
    exact ⟨kerSlope φ, .inr fun v hv => h v ((forall_map_ne_one_iff hφ).2 rfl v hv)⟩
  rcases exists_fixed_or_keepAxis ((Commute.all (.ofAdd ![1, 0] : Lattice) (.ofAdd ![0, 1])).map ρ)
    with ⟨s, hs, hs'⟩ | ⟨e, t, ht, -, -, ha, hb⟩ | h | h
  · exact (hfix s hs hs').elim
  · have hJ := isLine_axis ht.le
    have hρJ := map_mem_iff ha hb
    have hno : ∃ w, ∀ x ∈ axis e t, ρ w x ≠ x := by
      by_contra! h
      obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := And.intro (h (.ofAdd ![1, 0])) (h (.ofAdd ![0, 1]))
      obtain ⟨s, -, hs, hs'⟩ := exists_common_fixed hJ ha hb ((Commute.all _ _).map ρ) hx hx' hy hy'
      exact hfix s hs hs'
    have := hJ.nonempty.to_subtype
    obtain ⟨P, hP, hup⟩ := exists_isPositiveCone_orderIso (T := axis e t) fun x y =>
      hJ.cmp x x.2 y y.2
    obtain ⟨s, hs⟩ := exists_isConeSlope hP (restrictHom ρ hρJ)
    refine ⟨s, .inl ⟨axis e t, hJ, hρJ, hs.imp (lt_apply_of_cone hJ hρJ hno hup
      fun v hv w => exists_pow_mul_mem_side hv w) fun h v hv x hx => (lt_map_inv_iff v x).1 ?_⟩⟩
    refine lt_apply_of_cone hJ hρJ hno hup (V := {v | v⁻¹ ∈ side s}) (fun v hv w => ?_)
      (fun v hv => map_inv (restrictHom ρ hρJ) v ▸ h _ hv) v⁻¹ (by simpa) x hx
    obtain ⟨k, hk⟩ := exists_pow_mul_mem_side hv w⁻¹
    exact ⟨k, by simpa [mul_comm] using hk⟩
  · exact halt _ h
  · exact halt _ h

/-! ### Uniqueness -/

theorem eq_of_isConeSlope_side (h : IsConeSlope (side s') (.id Lattice) s) : s = s' := by
  induction s' using OnePoint.rec with
  | infty => exact h.eq_infty (a := -1) fun b => by simp [side]
  | coe t => exact h.eq_coe fun a b hab => by simpa [side] using hab

/-- An action of the group of a torus has at most one slope. -/
theorem IsLeafSlope.eq [Nonempty L]
    (hρ : ∀ i : Lattice →* Lattice, Injective i → ∀ x, ∃ v, ρ (i v) x ≠ x)
    (h : IsLeafSlope ρ s) (h' : IsLeafSlope ρ s') : s = s' := by
  rcases h with ⟨J, hJ, hρJ, h⟩ | h <;> rcases h' with ⟨J', hJ', hρJ', h'⟩ | h'
  · obtain rfl := eq_of_invariant hJ hJ' hρJ hρJ' fun ⟨x, hx⟩ =>
      (hρ (.id _) injective_id x).elim fun v hv => hv (hx v)
    obtain ⟨x, hx⟩ := hJ.nonempty
    refine eq_of_isConeSlope_side ?_
    rcases h with h | h <;> rcases h' with h' | h'
    · exact .inl fun v hv hv' => lt_asymm (h v hv x hx) ((lt_map_inv_iff v x).1 (h' _ hv' x hx))
    · exact .inr fun v hv hv' => lt_asymm (h v hv x hx) (h' v hv' x hx)
    · exact .inr fun v hv hv' => lt_asymm (h v hv x hx) (h' v hv' x hx)
    · exact .inl fun v hv hv' => lt_asymm (h v hv x hx) ((map_inv_lt_iff v x).1 (h' _ hv' x hx))
  · obtain ⟨x, hx⟩ := hJ.nonempty
    exact eq_of_isConeSlope_side <| .inr fun v hv hv' =>
      h' v hv' x (hJ.cmp x hx _ ((hρJ v x).2 hx))
  · obtain ⟨x, hx⟩ := hJ'.nonempty
    exact eq_of_isConeSlope_side <| .inr fun v hv hv' =>
      h v hv x (hJ'.cmp x hx _ ((hρJ' v x).2 hx))
  · by_cases halt : ∃ v, Alternates (ρ v)
    · obtain ⟨v, hv⟩ := halt
      obtain ⟨φ, hφ, -, p, q, -, hp, -⟩ :=
        exists_hom_of_alternates ρ (Commute.all · v) hv (Classical.arbitrary L)
      have key {s} (h : ∀ v ∈ side s, Alternates (ρ v)) : s = kerSlope φ :=
        (forall_map_ne_one_iff hφ).1 fun v hv hv' => h v hv p (.inl (hp v hv').1.ge)
      exact (key h).trans (key h').symm
    · exact eq_of_isConeSlope_side (.inr fun v hv _ => halt ⟨v, h v hv⟩)

/-! ### The fibre -/

/-- If the boundary curve moves a fixed point of the fibre upwards, then the slope is the fibre. -/
theorem exists_isLine_of_lt (hx : ρ (.ofAdd ![0, 1]) x = x) (hlt : x < ρ (.ofAdd ![1, 0]) x) :
    ∃ J, IsLine J ∧ (∀ v x, ρ v x ∈ J ↔ x ∈ J) ∧ ∀ v ∈ side ∞, ∀ x ∈ J, x < ρ v x := by
  have hcomm (v w) : Commute (ρ v) (ρ w) := (Commute.all v w).map ρ
  have hinv := (ρ (.ofAdd ![1, 0])).symm_apply_le.2 hlt.le
  have hJ := isLine_axis hlt.le
  have hρJ := map_mem_iff (fun _ => apply_mem_axis_iff (.refl _) (hinv.trans hlt.le) le_rfl)
    fun _ => apply_mem_axis_iff (hcomm _ _) (hinv.trans_eq hx.symm) (hx.trans_le hlt.le)
  have hup (v) (hv : v ∈ side ∞) (y) (hy : y ∈ axis (ρ (.ofAdd ![1, 0])) x)
      (hhy : ρ (.ofAdd ![0, 1]) y = y) : y < ρ v y := by
    have hy' := lt_apply_of_mem_axis hlt hy
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.sub_nonneg_of_le hv)
    rw [map_apply_of_fixed hhy, show v.toAdd 0 = (k + 1 : ℕ) by push_cast; linarith, zpow_natCast]
    exact hy'.trans_le (pow_le_pow (n := 1) hy'.le (by omega))
  refine ⟨_, hJ, hρJ, fun v hv => lt_apply_of_lt hJ (hρJ v) (fun y hy hvy => ?_) mem_axis_self
    (hup v hv x mem_axis_self hx)⟩
  obtain ⟨s, hs, h₁, h₂⟩ :=
    exists_common_fixed hJ (hρJ v) (hρJ _) (hcomm _ _) hy hvy mem_axis_self hx
  exact (hup v hv s hs h₂).ne' h₁

/-- The slope of a torus whose fibre does not alternate is the fibre exactly if it is vertical. -/
theorem isLeafSlope_infty_iff (h : ¬ Alternates (ρ (.ofAdd ![0, 1]))) :
    IsLeafSlope ρ ∞ ↔ IsVertical (ρ (.ofAdd ![0, 1])) (ρ (.ofAdd ![1, 0])) := by
  refine or_congr ⟨?_, ?_⟩ ⟨fun h => h _ Int.one_pos, fun hc => ?_⟩
  · rintro ⟨J, hJ, hρJ, hs⟩
    obtain ⟨x, hx⟩ := hJ.nonempty
    obtain ⟨b, hb, hxb⟩ : ∃ b ∈ J, ∀ n : ℤ, (ρ (.ofAdd ![0, 1]) ^ n) x ≤ b := by
      have hn (n : ℤ) : .ofAdd ![1, 0] * .ofAdd ![0, 1] ^ n ∈ side ∞ := by
        simp [side]
      rcases hs with hs | hs
      · refine ⟨_, (hρJ (.ofAdd ![1, 0]) x).2 hx, fun n => ?_⟩
        have h' := hs _ (hn (-n)) _ ((hρJ (.ofAdd ![0, 1] ^ n) x).2 hx)
        simpa using h'.le
      · refine ⟨_, (hρJ (.ofAdd ![1, 0])⁻¹ x).2 hx, fun n => ?_⟩
        have h' := hs _ (hn n) _ ((hρJ (.ofAdd ![1, 0])⁻¹ x).2 hx)
        rw [mul_comm] at h'
        simpa using h'.le
    obtain ⟨s, hsJ, -, h⟩ := exists_common_fixed_of_le (a := 1) hJ (fun _ => .rfl) (hρJ _)
      (.one_left _) hx rfl hb hxb
    exact ⟨s, h, hs.imp (fun hs => hs _ Int.one_pos s hsJ) fun hs => hs _ Int.one_pos s hsJ⟩
  · rintro ⟨x, hx, h | h⟩
    · obtain ⟨J, hJ, hρJ, h⟩ := exists_isLine_of_lt hx h
      exact ⟨J, hJ, hρJ, .inl h⟩
    · have hx' : ρ (.ofAdd ![0, 1])⁻¹ x = x := by
        rw [map_inv]
        exact (ρ _).symm_apply_eq.2 hx.symm
      obtain ⟨J, hJ, hρJ, h⟩ :=
        exists_isLine_of_lt (ρ := ρ.comp invMonoidHom) hx' ((lt_map_inv_iff _ x).2 h)
      exact ⟨J, hJ, fun v x => by simpa using hρJ v⁻¹ x, .inr fun v hv x hx =>
        (lt_map_inv_iff v x).1 (h v hv x hx)⟩
  · obtain ⟨x, -⟩ := not_forall.1 h
    obtain ⟨φ, hφ, h', -⟩ := exists_hom_of_alternates ρ (Commute.all · _) hc x
    have h₀ : φ (.ofAdd ![0, 1]) = 1 := by_contra fun h₀ => h (h' _ h₀)
    exact fun v hv => h' v ((forall_map_ne_one_iff hφ).2 (by simp [kerSlope, h₀]) v hv)

/-! ### Pairs of pants -/

/-- The slope of a filled torus. -/
theorem isConeSlope_of_isOnLine {G : Type*} [Group G] {P : Set G} (hP : IsPositiveCone P)
    {ψ : Lattice →* G} (hv : v.toAdd 0 ≠ 0) (hψ : ψ v = 1) (h : IsOnLine v s) :
    IsConeSlope P ψ s := by
  obtain ⟨t, rfl, ht⟩ := h
  wlog hv' : 0 < v.toAdd 0 generalizing v
  · exact this (v := v⁻¹) (by simpa) (by simp [hψ]) (by simp; linarith) (by simp; omega)
  -- an element on the positive side has the sign of the fibre
  have key {Q : Set G} (hQ : IsPositiveCone Q) {w} (hw : w ∈ side t) (hwQ : ψ w ∈ Q) :
      ψ (.ofAdd ![0, 1]) ∈ Q := by
    set m := w.toAdd 1 * v.toAdd 0 - w.toAdd 0 * v.toAdd 1 with hm
    have h₁ : w ^ v.toAdd 0 = .ofAdd ![0, 1] ^ m * v ^ w.toAdd 0 :=
      Multiplicative.toAdd.injective (funext fun i => by fin_cases i <;> simp [hm] <;> ring)
    have h₂ := congrArg ψ h₁
    rw [map_mul, map_zpow ψ v, hψ, one_zpow, mul_one, map_zpow, map_zpow] at h₂
    have h₃ : (m : ℝ) = v.toAdd 0 * (w.toAdd 0 * t + w.toAdd 1) := by
      rw [hm]
      push_cast
      linear_combination -w.toAdd 0 * ht
    have h₄ : 0 < m := by
      rw [← Int.cast_pos (R := ℝ), h₃]
      exact mul_pos (Int.cast_pos.2 hv') (mem_side_iff.1 hw)
    have h₅ := (zpow_mem_cone_iff hQ (ψ w) (v.toAdd 0)).2 (.inl ⟨hv', hwQ⟩)
    rw [h₂, zpow_mem_cone_iff hQ] at h₅
    exact (h₅.resolve_right fun h => by omega).2
  by_cases h : ψ (.ofAdd ![0, 1]) ∈ P
  · exact .inl fun w hw h' => hP.2.2.1 _ h (key (isPositiveCone_inv hP) hw h')
  · exact .inr fun w hw h' => h (key hP hw h')

/-- **A common line.**  If the group of a piece keeps a line, the slopes fit together.  The tori of
`F` carry solid tori. -/
theorem isCoherent_of_isLine {p : PantsGroup →* (L ≃o L)} (hJ : IsLine J)
    (hp : ∀ g x, p g x ∈ J ↔ x ∈ J) (hfix : ∀ x ∈ J, ∃ g, p g x ≠ x) {F : Set (Fin 3)}
    {s : Fin 3 → OnePoint ℝ}
    (hF : ∀ j ∈ F, ∃ v : Lattice, v.toAdd 0 ≠ 0 ∧ p (peripheral j v) = 1 ∧ IsOnLine v (s j))
    (hs : ∀ j ∉ F, IsLeafSlope (p.comp (peripheral j)) (s j) ∧
      ∀ i : Lattice →* Lattice, Injective i → ∀ x, ∃ v, p (peripheral j (i v)) x ≠ x) :
    IsCoherent F s := by
  have := hJ.nonempty.to_subtype
  obtain ⟨P, hP, hup⟩ := exists_isPositiveCone_orderIso (T := J) fun x y => hJ.cmp x x.2 y y.2
  obtain ⟨x, hx⟩ := hJ.nonempty
  refine isCoherent_of_isConeSlope hP (p := restrictHom p hp) (fun h => ?_) (fun j hj => ?_)
    fun j => ?_
  · obtain ⟨g, hg⟩ := hfix x hx
    exact hg (congrArg (fun f : J ≃o J => (f ⟨x, hx⟩ : L)) (DFunLike.congr_fun h g))
  · obtain ⟨v, hv, h, -⟩ := hF j hj
    exact ⟨v, hv, by ext; simp [restrictHom, h]⟩
  by_cases hj : j ∈ F
  · obtain ⟨v, hv, h, h'⟩ := hF j hj
    exact isConeSlope_of_isOnLine hP hv (by ext; simp [restrictHom, h]) h'
  · obtain ⟨⟨J', hJ', hpJ', h⟩ | h, hN⟩ := hs j hj
    · obtain rfl := eq_of_invariant hJ hJ' (fun v => hp (peripheral j v)) hpJ' fun ⟨x, hx⟩ =>
        (hN (.id _) injective_id x).elim fun v hv => hv (hx v)
      refine h.imp (fun h v hv => hP.2.2.1 _ (hup _ fun x => h v hv x x.2)) fun h v hv h' => ?_
      exact hP.2.2.1 _ h' (hup _ fun x => (OrderIso.lt_symm_apply _).2 (h v hv x x.2))
    · exact .inl fun v hv _ => h v hv x (hJ.cmp x hx _ ((hp _ x).2 hx))

/-- **An alternating fibre**: the slopes are finite and have sum zero. -/
theorem isCoherent_of_alternates [Nonempty L] {p : PantsGroup →* (L ≃o L)}
    (hp : Alternates (p (1, .ofAdd 1))) {F : Set (Fin 3)} {s : Fin 3 → OnePoint ℝ}
    (hF : ∀ j ∈ F, ∃ v : Lattice, v.toAdd 0 ≠ 0 ∧ p (peripheral j v) = 1 ∧ IsOnLine v (s j))
    (hs : ∀ j ∉ F, IsLeafSlope (p.comp (peripheral j)) (s j)) :
    IsCoherent F s := by
  obtain ⟨φ, hφ, halt, q, q', -, hq, -⟩ := exists_hom_of_alternates p
    (h := (1, .ofAdd 1)) (fun g => Prod.ext (by simp) (mul_comm _ _)) hp (Classical.arbitrary L)
  set z := (φ (1, .ofAdd 1)).toAdd with hz
  set x := fun j => (φ (boundaryWord j, 1)).toAdd with hx
  have h₀ (j) : φ.comp (peripheral j) (.ofAdd ![0, 1]) = φ (1, .ofAdd 1) := by simp [peripheral]
  have h₁ (j) : φ.comp (peripheral j) (.ofAdd ![1, 0]) = φ (boundaryWord j, 1) := by
    simp [peripheral]
  have hz₀ : (z : ℝ) ≠ 0 := Int.cast_ne_zero.2 hφ
  have hsum : ∑ j, (x j / z : ℝ) = 0 := by
    have h : x 0 + x 1 + x 2 = 0 := by
      simp only [hx, ← toAdd_mul, ← map_mul]
      simp [boundaryWord, ← Prod.one_eq_mk]
    rw [← Finset.sum_div, Fin.sum_univ_three, div_eq_zero_iff]
    exact .inl (by exact_mod_cast h)
  have hfix {g} (hg : ¬ Alternates (p g)) : φ g = 1 := by_contra fun h => hg (halt g h)
  refine .inr ⟨fun j => x j / z, fun j => ?_, fun h => (h.ne' hsum).elim, fun h => (h.ne hsum).elim⟩
  by_cases hj : j ∈ F
  · obtain ⟨v, hv, h, t, ht, ht'⟩ := hF j hj
    have h₂ := hfix (g := peripheral j v) fun h' => h' q (h ▸ .inl le_rfl)
    have h₃ := (map_eq_zpow_mul_zpow (φ.comp (peripheral j)) v).symm.trans h₂
    rw [h₀, h₁] at h₃
    have h₄ : (v.toAdd 0 * x j + v.toAdd 1 * z : ℝ) = 0 := by
      exact_mod_cast congrArg Multiplicative.toAdd h₃
    rw [ht, OnePoint.coe_eq_coe, eq_div_iff hz₀]
    refine mul_left_cancel₀ (Int.cast_ne_zero.2 hv : (v.toAdd 0 : ℝ) ≠ 0) ?_
    linear_combination z * ht' - h₄
  · have h₂ : φ.comp (peripheral j) (.ofAdd ![0, 1]) ≠ 1 := (h₀ j).trans_ne hφ
    have h₃ : kerSlope (φ.comp (peripheral j)) = (x j / z : ℝ) := by
      rw [kerSlope, h₀, h₁, if_neg hz₀]
    rw [← h₃, ← forall_map_ne_one_iff h₂]
    rcases hs j hj with ⟨J, hJ, hpJ, -⟩ | h
    · obtain ⟨y, hy⟩ := hJ.nonempty
      refine (hp y ?_).elim
      simpa [peripheral] using hJ.cmp y hy _ ((hpJ (.ofAdd ![0, 1]) y).2 hy)
    · exact fun v hv h' => h v hv q (.inl (hq _ h').1.ge)

end FurtherProofs.GraphManifold
