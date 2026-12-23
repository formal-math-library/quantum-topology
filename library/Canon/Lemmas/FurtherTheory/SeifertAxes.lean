/-
Independent cyclic normal subgroups in the groups of Seifert fibred manifolds.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreCharacteristic
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Two axes in the group of a Seifert manifold

Two elements are axes of a group when each generates a normal subgroup and no power of one but
the trivial one is a power of the other.  The groups of the 3-torus and of the flat manifold over
the projective plane with two cones of order two have two axes.  A Seifert group over a finite
orbifold group has none, and neither has one whose cyclic normal subgroups lie in that of the
fibre.

## Main results

* `FurtherTheory.not_hasTwoAxes_of_finite`, `FurtherTheory.not_hasTwoAxes_of_isFibreRigid`
* `FurtherTheory.projective_group`
* `FurtherTheory.infinite_orbifoldGroup_of_mulEquiv`: the groups over finite orbifold groups.
-/

namespace FurtherTheory

open Manifold3 NormalSurfaces.SeifertClass Subgroup Finset

/-- Two elements generate normal subgroups and no nontrivial power of one is a power of the
other. -/
def HasTwoAxes (G : Type*) [Group G] : Prop :=
  ∃ x y : G, (zpowers x).Normal ∧ (zpowers y).Normal ∧ ∀ m n : ℤ, x ^ m = y ^ n → m = 0 ∧ n = 0

/-- Axes are carried along isomorphisms. -/
theorem HasTwoAxes.of_mulEquiv {G H : Type*} [Group G] [Group H] (h : HasTwoAxes G) (e : G ≃* H) :
    HasTwoAxes H := by
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  have hn : ∀ z : G, (zpowers z).Normal → (zpowers (e z)).Normal := fun z hz => by
    rw [← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_zpowers]
    exact hz.map _ e.surjective
  exact ⟨e x, e y, hn x hx, hn y hy, fun m n h => hxy m n (e.injective (by simpa using h))⟩

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}

/-- Two elements with powers in one cyclic subgroup are no axes. -/
theorem exists_zpow_eq_zpow {G : Type*} [Group G] {h x y : G} {k : ℤ} (hk : k ≠ 0)
    (hx : x ^ k ∈ zpowers h) (hy : y ^ k ∈ zpowers h) :
    ∃ m n : ℤ, x ^ m = y ^ n ∧ ¬ (m = 0 ∧ n = 0) := by
  obtain ⟨i, hi⟩ := mem_zpowers_iff.1 hx
  obtain ⟨j, hj⟩ := mem_zpowers_iff.1 hy
  by_cases hi0 : i = 0
  · exact ⟨k, 0, by simp [← hi, hi0], fun h => hk h.1⟩
  · refine ⟨k * j, k * i, ?_, fun h => hi0 ((mul_eq_zero.1 h.2).resolve_left hk)⟩
    rw [zpow_mul, zpow_mul, ← hi, ← hj, ← zpow_mul, ← zpow_mul, mul_comm]

/-- **Over a finite orbifold group there are no two axes.** -/
theorem not_hasTwoAxes_of_finite [Finite (OrbifoldGroup ε g α)] :
    ¬ HasTwoAxes (SeifertGroup ε g α β b) := by
  rintro ⟨x, y, -, -, hxy⟩
  have hmem : ∀ z : SeifertGroup ε g α β b,
      z ^ (Nat.card (OrbifoldGroup ε g α) : ℤ) ∈ zpowers (PresentedGroup.of none) := fun z => by
    rw [← ker_toOrbifold, MonoidHom.mem_ker, map_zpow, zpow_natCast, pow_card_eq_one']
  obtain ⟨m, n, e, h⟩ := exists_zpow_eq_zpow (Nat.cast_ne_zero.2 Nat.card_pos.ne') (hmem x) (hmem y)
  exact h (hxy m n e)

/-- **When the cyclic normal subgroups lie in the fibre there are no two axes.** -/
theorem not_hasTwoAxes_of_isFibreRigid {I : SeifertSymbol} (hR : IsFibreRigid I)
    (hp : I.pairs = univ.val.map fun i => (α i, β i))
    [Infinite (OrbifoldGroup I.orientableBase I.genus α)] :
    ¬ HasTwoAxes (SeifertGroup I.orientableBase I.genus α β I.b) := by
  rintro ⟨x, y, hx, hy, hxy⟩
  obtain ⟨m, n, e, h⟩ := exists_zpow_eq_zpow (k := 1) one_ne_zero
    (by simpa using mem_zpowers_fibre_of_symbol hR hp hx)
    (by simpa using mem_zpowers_fibre_of_symbol hR hp hy)
  exact h (hxy m n e)

/-- The subgroup of the fibre has finite index only over a finite orbifold group. -/
theorem index_zpowers_fibre_ne_zero :
    (zpowers (PresentedGroup.of none : SeifertGroup ε g α β b)).index ≠ 0 ↔
      Finite (OrbifoldGroup ε g α) := by
  rw [← ker_toOrbifold, Subgroup.index_ker, MonoidHom.range_eq_top.2 toOrbifold_surjective]
  refine ⟨fun h => ?_, fun _ => Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩⟩
  have := (Nat.card_ne_zero.1 h).2
  exact Finite.of_equiv _ Subgroup.topEquiv.toEquiv

/-- **A group whose cyclic normal subgroups lie in the fibre is no Seifert group over a finite
orbifold group.** -/
theorem infinite_orbifoldGroup_of_mulEquiv {I : SeifertSymbol} (hR : IsFibreRigid I)
    {r' : ℕ} {α' : Fin r' → ℕ} {β' : Fin r' → ℤ}
    (hp : I.pairs = univ.val.map fun i => (α' i, β' i))
    [Infinite (OrbifoldGroup I.orientableBase I.genus α')]
    (φ : SeifertGroup ε g α β b ≃* SeifertGroup I.orientableBase I.genus α' β' I.b) :
    Infinite (OrbifoldGroup ε g α) := by
  refine not_finite_iff_infinite.1 fun hfin => not_finite_iff_infinite.2 ‹_›
    (index_zpowers_fibre_ne_zero (β := β') (b := I.b) |>.1 fun h0 => ?_)
  have hmem : φ (PresentedGroup.of none) ∈ zpowers (PresentedGroup.of none) := by
    refine mem_zpowers_fibre_of_symbol hR hp ?_
    rw [← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_zpowers]
    exact normal_zpowers_fibre.map _ φ.surjective
  refine index_zpowers_fibre_ne_zero (β := β) (b := b) |>.2 hfin ?_
  rw [← Subgroup.index_map_of_bijective (f := φ.toMonoidHom) φ.bijective, MonoidHom.map_zpowers]
  exact Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le (zpowers_le.2 hmem))

/-- An element commuting with generators commutes with the group. -/
theorem commute_of_gens {z : SeifertGroup ε g α β b} (hh : Commute (PresentedGroup.of none) z)
    (hgen : ∀ a, Commute (PresentedGroup.of (some a)) z) (x : SeifertGroup ε g α β b) :
    Commute x z := by
  have : closure {x | Commute x z} = ⊤ :=
    closure_eq_top_of_gens (subset_closure hh) fun a => subset_closure (hgen a)
  have hx : x ∈ closure {x | Commute x z} := this ▸ mem_top x
  induction hx using closure_induction with
  | mem x hx => exact hx
  | one => exact Commute.one_left z
  | mul x y _ _ hx hy => exact hx.mul_left hy
  | inv x _ hx => exact hx.inv_left

/-- An element that the generators keep or invert generates a normal subgroup. -/
theorem normal_zpowers_of_gens {z : SeifertGroup ε g α β b}
    (hh : Commute (PresentedGroup.of none) z)
    (hgen : ∀ a, PresentedGroup.of (some a) * z * (PresentedGroup.of (some a))⁻¹ = z ∨
      PresentedGroup.of (some a) * z * (PresentedGroup.of (some a))⁻¹ = z⁻¹) :
    (zpowers z).Normal := by
  let K : Subgroup (SeifertGroup ε g α β b) :=
    { carrier := {x | x * z * x⁻¹ = z ∨ x * z * x⁻¹ = z⁻¹}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy => by
        have e : x * y * z * (x * y)⁻¹ = x * (y * z * y⁻¹) * x⁻¹ := by group
        rw [Set.mem_ofPred_eq, e]
        rcases hy with hy | hy <;> rw [hy]
        · exact hx
        · rw [← conj_inv, inv_inj, inv_eq_iff_eq_inv]
          exact hx.symm
      inv_mem' := fun {x} hx => by
        rcases hx with hx | hx
        · exact Or.inl (by simpa [mul_assoc] using (congrArg (fun w => x⁻¹ * w * x) hx).symm)
        · refine Or.inr ?_
          have := congrArg (fun w => (x⁻¹ * w * x)⁻¹) hx
          simpa [mul_assoc] using this.symm }
  have hK : ∀ x, x ∈ K := fun x => by
    have : closure (K : Set (SeifertGroup ε g α β b)) = ⊤ :=
      closure_eq_top_of_gens (subset_closure (Or.inl (by rw [hh.eq, mul_inv_cancel_right])))
        fun a => subset_closure (hgen a)
    rw [Subgroup.closure_eq] at this
    exact this ▸ mem_top x
  refine ⟨fun y hy x => ?_⟩
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hy
  rw [← conj_zpow]
  rcases hK x with e | e <;> rw [e]
  · exact zpow_mem (mem_zpowers z) k
  · exact zpow_mem (inv_mem (mem_zpowers z)) k

/-- The fibre is independent of an element of infinite order in the base. -/
theorem eq_zero_of_zpow_fibre
    (hh : ¬ IsOfFinOrder (PresentedGroup.of none : SeifertGroup ε g α β b))
    {y : SeifertGroup ε g α β b} (hy : ¬ IsOfFinOrder (toOrbifold ε g α β b y)) (m n : ℤ)
    (e : PresentedGroup.of none ^ m = y ^ n) : m = 0 ∧ n = 0 := by
  have hn : n = 0 := by
    by_contra hn
    refine hy (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hn, ?_⟩)
    rw [← map_zpow, ← e, map_zpow, show toOrbifold ε g α β b (PresentedGroup.of none) = 1 from
      PresentedGroup.toGroup.of _, one_zpow]
  refine ⟨?_, hn⟩
  by_contra hm
  exact hh (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm, by rw [e, hn, zpow_zero]⟩)

/-- **The group of the 3-torus is commutative and has two axes.** -/
theorem torus_group {α : Fin 0 → ℕ} {β : Fin 0 → ℤ} :
    (∀ x y : SeifertGroup true 1 α β 0, Commute x y) ∧ HasTwoAxes (SeifertGroup true 1 α β 0) := by
  have hh : ¬ IsOfFinOrder (PresentedGroup.of none : SeifertGroup true 1 α β 0) := by
    have := infinite_orbifoldGroup (ε := true) (g := 1) (α := α) (fun i => i.elim0) nofun nofun
      (fun _ h => by omega)
    exact not_isOfFinOrder_fibre (fun i => i.elim0) (fun i => i.elim0)
  set h : SeifertGroup true 1 α β 0 := PresentedGroup.of none
  let a : Bool → SeifertGroup true 1 α β 0 :=
    fun i => PresentedGroup.of (some (Sum.inr ((0 : Fin 1), i)))
  have ha : ∀ i, Commute (a i) h := fun i => by
    have e := of_mul_fibre_mul_inv (α := α) (β := β) (b := 0)
      (Sum.inr ((0 : Fin 1), i) : Gen true 1 0)
    simp only [baseSign, cond_true, Units.val_one, zpow_one] at e
    exact mul_inv_eq_iff_eq_mul.1 e
  have haa : Commute (a false) (a true) := by
    have e := mk_baseWord (ε := true) (g := 1) (α := α) (β := β) (b := 0)
    have e' : a false * a true * (a false)⁻¹ * (a true)⁻¹ = 1 := by
      rw [← e]
      simp [baseWord, surfaceWord, liftWord, List.finRange_succ, a, mul_assoc, PresentedGroup.of]
    exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 e')
  have hall : ∀ i j, Commute (a i) (a j) := by
    rintro (_ | _) (_ | _)
    exacts [Commute.refl _, haa, haa.symm, Commute.refl _]
  have hgen : ∀ w : Gen true 1 0, ∃ i, (PresentedGroup.of (some w) : SeifertGroup true 1 α β 0) =
      a i := by
    rintro (i | ⟨j, i⟩)
    · exact i.elim0
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact ⟨i, rfl⟩
  have hcomm : ∀ x y : SeifertGroup true 1 α β 0, Commute x y := fun x y => by
    refine commute_of_gens (commute_of_gens (Commute.refl h) (fun w => ?_) y).symm (fun w => ?_) x
    · obtain ⟨i, e⟩ := hgen w
      rw [e]; exact ha i
    · obtain ⟨i, e⟩ := hgen w
      rw [e]
      refine (commute_of_gens (ha i).symm (fun w' => ?_) y).symm
      obtain ⟨j, e'⟩ := hgen w'
      rw [e']; exact hall j i
  have hnorm : ∀ x : SeifertGroup true 1 α β 0, (zpowers x).Normal := fun x => ⟨fun y _ z => by
    rwa [(hcomm z y).eq, mul_inv_cancel_right]⟩
  refine ⟨hcomm, h, a false, hnorm _, hnorm _, eq_zero_of_zpow_fibre hh ?_⟩
  obtain ⟨φ, hφ⟩ := exists_orbifold_hom (ε := true) (g := 1) (α := α)
    (fun w => Sum.elim (fun _ => 1) (fun p => bif p.2 then 1 else Multiplicative.ofAdd (1 : ℤ)) w)
    (fun i => i.elim0) (by simp [surfaceWord, List.finRange_succ])
  intro hfin
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (φ.isOfFinOrder hfin)
  rw [show toOrbifold true 1 α β 0 (a false) = PresentedGroup.of (Sum.inr ((0 : Fin 1), false)) from
    PresentedGroup.toGroup.of _, hφ] at e
  exact hn.ne' (by simpa [← ofAdd_nsmul] using congrArg Multiplicative.toAdd e)

/-- **The group over the projective plane with two cones of order two and Euler number zero**
has two axes and is not commutative. -/
theorem projective_group :
    (∃ x y : SeifertGroup false 1 (fun _ : Fin 2 => 2) (fun _ => 1) (-1), ¬ Commute x y) ∧
      HasTwoAxes (SeifertGroup false 1 (fun _ : Fin 2 => 2) (fun _ => 1) (-1)) := by
  have hh : ¬ IsOfFinOrder
      (PresentedGroup.of none : SeifertGroup false 1 (fun _ : Fin 2 => 2) (fun _ => 1) (-1)) := by
    have := infinite_orbifoldGroup (ε := false) (g := 1) (α := fun _ : Fin 2 => 2)
      (fun _ => le_rfl) (fun _ => one_ne_zero) (fun _ _ => le_rfl) nofun
    exact not_isOfFinOrder_fibre (fun _ => two_ne_zero)
      (orderOf_orbifold_cone (fun _ => le_rfl) (fun _ => one_ne_zero) nofun)
  have hhn := normal_zpowers_fibre (ε := false) (g := 1) (α := fun _ : Fin 2 => 2) (β := fun _ => 1)
    (b := -1)
  set h : SeifertGroup false 1 (fun _ : Fin 2 => 2) (fun _ => 1) (-1) := PresentedGroup.of none
  let c : Fin 2 → SeifertGroup false 1 (fun _ : Fin 2 => 2) (fun _ => 1) (-1) :=
    fun i => PresentedGroup.of (some (cone i))
  set a : SeifertGroup false 1 (fun _ : Fin 2 => 2) (fun _ => 1) (-1) :=
    PresentedGroup.of (some (Sum.inr ((0 : Fin 1), ())))
  have hc : ∀ i, Commute (c i) h := fun i => by
    have e := of_mul_fibre_mul_inv (α := fun _ : Fin 2 => 2) (β := fun _ => 1) (b := -1)
      (cone i : Gen false 1 2)
    simp only [baseSign, Units.val_one, zpow_one] at e
    exact mul_inv_eq_iff_eq_mul.1 e
  have ha : a * h * a⁻¹ = h⁻¹ := by
    simpa [baseSign] using of_mul_fibre_mul_inv (α := fun _ : Fin 2 => 2) (β := fun _ => 1)
      (b := -1) (Sum.inr ((0 : Fin 1), ()) : Gen false 1 2)
  have hsq : ∀ i, c i * c i = h⁻¹ := fun i => by
    have e := of_cone_pow (ε := false) (g := 1) (α := fun _ : Fin 2 => 2) (β := fun _ => 1)
      (b := -1) i
    simpa [pow_two] using eq_inv_of_mul_eq_one_left e
  have hbase : c 0 * c 1 * (a * a) = h⁻¹ := by
    have e := mk_baseWord (ε := false) (g := 1) (α := fun _ : Fin 2 => 2) (β := fun _ => 1)
      (b := -1)
    rw [neg_neg, zpow_one] at e
    rw [← eq_inv_of_mul_eq_one_left e]
    simp [baseWord, surfaceWord, liftWord, List.finRange_succ, c, a, mul_assoc, pow_two,
      PresentedGroup.of]
  obtain ⟨v, hv'⟩ : ∃ v, v = a * a := ⟨_, rfl⟩
  rw [← hv', ← hsq 0, mul_assoc, mul_right_inj] at hbase
  have hv : Commute v h := mul_inv_eq_iff_eq_mul.1 (by
    calc v * h * v⁻¹ = a * (a * h * a⁻¹) * a⁻¹ := by rw [hv']; group
      _ = (a * h * a⁻¹)⁻¹ := by rw [conj_inv, ha]
      _ = h := by rw [ha, inv_inv])
  have hc1 : c 1 * v * (c 1)⁻¹ = v⁻¹ := by
    have e : c 1 * c 1 = c 1 * v * (c 1 * v) := by rw [hbase, hsq, hsq]
    rw [mul_assoc, mul_right_inj] at e
    rw [mul_inv_eq_iff_eq_mul, ← mul_right_inj v, ← e, mul_inv_cancel_left]
  refine ⟨⟨a, h, fun e => hh (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, ?_⟩)⟩, h, v, hhn,
    normal_zpowers_of_gens hv.symm ?_, eq_zero_of_zpow_fibre hh ?_⟩
  · rw [e.eq, mul_inv_cancel_right] at ha
    rw [pow_two]
    exact eq_inv_iff_mul_eq_one.1 ha
  · rintro (i | ⟨j, ⟨⟩⟩)
    · fin_cases i
      · refine Or.inr ?_
        show c 0 * v * (c 0)⁻¹ = v⁻¹
        rw [← hbase, ← hc1]
        group
      · exact Or.inr hc1
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      refine Or.inl ?_
      show a * v * a⁻¹ = v
      rw [hv', mul_inv_eq_iff_eq_mul, mul_assoc]
  · obtain ⟨φ, hφ⟩ := exists_orbifold_hom (ε := false) (g := 1) (α := fun _ : Fin 2 => 2)
      (Sum.elim ![DihedralGroup.sr (0 : ZMod 0), DihedralGroup.sr 2] fun _ => DihedralGroup.r (-1))
      (Fin.forall_fin_two.2 ⟨by simp [pow_two], by simp [pow_two]⟩)
      (by simp [surfaceWord, List.finRange_succ, pow_two]; rfl)
    intro hfin
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (φ.isOfFinOrder hfin)
    rw [hv', map_mul, show toOrbifold false 1 _ _ _ a =
      PresentedGroup.of (Sum.inr ((0 : Fin 1), ())) from PresentedGroup.toGroup.of _, map_mul,
      hφ] at e
    simp only [Sum.elim_inr, DihedralGroup.r_mul_r, DihedralGroup.r_pow, DihedralGroup.one_def,
      DihedralGroup.r.injEq] at e
    have e' : (-1 + -1 : ℤ) * n = 0 := e
    omega

/-- **The group of the bundle over the projective plane with Euler number zero** is infinite, and
the orbifold group is finite. -/
theorem dihedral_group {α : Fin 0 → ℕ} {β : Fin 0 → ℤ} :
    Infinite (SeifertGroup false 1 α β 0) ∧ Finite (OrbifoldGroup false 1 α) := by
  constructor
  · let φ : SeifertGroup false 1 α β 0 →* DihedralGroup 0 :=
      PresentedGroup.toGroup
        (f := fun w => w.elim (DihedralGroup.r 1) fun _ => DihedralGroup.sr 0) (by
        rintro _ (⟨i | ⟨j, ⟨⟩⟩, rfl⟩ | rfl | ⟨i, rfl⟩)
        · exact i.elim0
        · simp [fibreGen, baseSign]
        · simp [fibreGen, baseWord, liftWord, surfaceWord, List.finRange_succ, pow_two]
        · exact i.elim0)
    refine not_finite_iff_infinite.1 fun _ => ?_
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1
      (φ.isOfFinOrder (isOfFinOrder_of_finite (PresentedGroup.of none)))
    rw [show φ (PresentedGroup.of none) = DihedralGroup.r 1 from PresentedGroup.toGroup.of _,
      DihedralGroup.r_one_pow, DihedralGroup.one_def, DihedralGroup.r.injEq] at e
    have e' : (n : ℤ) = 0 := e
    omega
  · set a : OrbifoldGroup false 1 α := PresentedGroup.of (Sum.inr ((0 : Fin 1), ())) with ha
    have ha2 : a ^ 2 = 1 := by
      have e := PresentedGroup.one_of_mem (rels := orbifoldRels false 1 α) (Set.mem_insert _ _)
      simp only [baseWord, surfaceWord, List.finRange_zero, List.finRange_succ, List.map_nil,
        List.map_cons, List.prod_nil, List.prod_cons, one_mul, mul_one, map_pow] at e
      exact e
    have htop : zpowers a = ⊤ := by
      rw [eq_top_iff, ← PresentedGroup.closure_range_of, closure_le]
      rintro _ ⟨i | ⟨j, ⟨⟩⟩, rfl⟩
      · exact i.elim0
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        exact mem_zpowers a
    have : Finite (zpowers a) := finite_zpowers.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, ha2⟩)
    rw [htop] at this
    exact Finite.of_equiv _ Subgroup.topEquiv.toEquiv

end FurtherTheory
