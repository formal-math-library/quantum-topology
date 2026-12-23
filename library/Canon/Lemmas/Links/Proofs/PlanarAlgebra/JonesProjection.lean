/-
The Jones projection and its ideal in a calculus of cups, caps and insertions.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.Ideal
import Canon.Lemmas.PlanarAlgebra.Embedding.OperationsCalculus
import Canon.Lemmas.PlanarAlgebra.Embedding.WordEval
import Canon.PlanarAlgebra.Shaded.PrincipalGraph

/-!
# The Jones projection and its ideal in a calculus of cups and caps

In a planar algebra `ShadedPlanar.Operations.jonesProjection` is the inverse of the loop value times
the diagram with a cap and a cup behind the through strands, and
`ShadedPlanar.Operations.basicIdeal` is the ideal which it generates. In a calculus of cups, caps
and insertions `PlanarEmbedding.SliceCalculus.doubleCup` is the same diagram without the factor, and
`PlanarEmbedding.SliceCalculus.through` is the span of the composites through two strings fewer.

A planar algebra is *drawn* in a calculus when its elements are boxes of the calculus and the value
of every tangle is computed there slice by slice. Then the Jones projection is the inverse of the
loop value times the double cup, and when the loop value is not zero the two ideals agree. Every
calculus has a planar algebra drawn in it, and every planar algebra with a real loop value is drawn
in a calculus.

## Main results

* `Published.Links.JonesProjection.IsDrawnIn.coe_jonesProjection`,
  `Published.Links.JonesProjection.IsDrawnIn.doubleCup_eq`: the Jones projection and the double cup.
* `Published.Links.JonesProjection.IsDrawnIn.map_basicIdeal`,
  `Published.Links.JonesProjection.IsDrawnIn.mem_basicIdeal_iff`: the two ideals agree.
* `Published.Links.JonesProjection.isDrawnIn_boxOperations`: the planar algebra of a calculus.
* `Published.Links.JonesProjection.isDrawnIn_sliceCalculus`: the calculus of a planar algebra.
-/

noncomputable section

namespace Published.Links.JonesProjection

open PlanarEmbedding
open ShadedPlanar (Colour Operations Picture IsPlanarAlgebra HasLoopValue)

universe u v

variable {W : Bool → Type v} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]

/-- The operations `O` are drawn in the calculus `K`: the maps `e` identify the elements of each
colour with the boxes that have as many marked points, and the value of a tangle is the value of its
slices, read upwards from the empty diagram. -/
def IsDrawnIn (O : Operations P) (K : SliceCalculus W)
    (e : ∀ c, P c ≃ₗ[ℂ] K.gr c.1 (2 * c.2)) : Prop :=
  ∀ {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y) (x : ∀ i, P (X i)),
    (e Y (O.act T x) : W Y.1) =
      K.eval (fun i => (e (X i) (x i) : W (X i).1)) T.word (K.unit Y.1)

/-- The number in front of a non-zero empty diagram is the scalar of an element without points. -/
theorem scalar_eq_of_smul {O : Operations P} {s : Bool} {x : P (s, 0)} {c : ℂ}
    (hne : O.empty s ≠ 0) (hc : c • O.empty s = x) : O.scalar s x = c := by
  have hu : ∃! a : ℂ, a • O.empty s = x :=
    ⟨c, hc, fun a ha => smul_left_injective ℂ hne (ha.trans hc.symm)⟩
  rw [Operations.scalar, dif_pos hu]
  exact smul_left_injective ℂ hne (hu.exists.choose_spec.trans hc.symm)

namespace IsDrawnIn

variable {O : Operations P} {K : SliceCalculus W} {e : ∀ c, P c ≃ₗ[ℂ] K.gr c.1 (2 * c.2)}

/-- The empty diagram is the unit of the calculus. -/
theorem coe_empty (h : IsDrawnIn O K e) (s : Bool) : (e (s, 0) (O.empty s) : W s) = K.unit s :=
  h (Picture.empty s) nofun

/-- The product is composition of boxes. -/
theorem coe_mul (h : IsDrawnIn O K e) {s : Bool} {n : ℕ} (x y : P (s, n)) :
    (e (s, n) (O.mul x y) : W s) = K.act n n (e (s, n) x : W s) (e (s, n) y : W s) := by
  have hx := (e (s, n) x).2
  have hy := (e (s, n) y).2
  refine (h (Picture.mul s n) fun b => bif b then y else x).trans ?_
  show K.eval _ (ShadedPlanar.maxes n n)
    (K.ins (2 * n) (e (s, n) y : W s) (K.ins 0 (e (s, n) x : W s) (K.unit s))) = _
  rw [K.eval_maxes (X := fun _ : Bool => ((s, n) : Colour)), K.ins_unit hx,
    ← K.ins_zero_comm hx hy (even_two_mul n)]
  rfl

/-- A further strand on the right is a cup in the middle. -/
theorem coe_incl (h : IsDrawnIn O K e) {s : Bool} {n : ℕ} (x : P (s, n)) :
    (e (s, n + 1) (O.incl x) : W s) = K.cup n (e (s, n) x : W s) := by
  refine (h (Picture.incl s n) fun _ => x).trans ?_
  show K.cup n (K.ins 0 (e (s, n) x : W s) (K.unit s)) = _
  rw [K.ins_unit (e (s, n) x).2]

/-- The diagram with a cap and a cup behind `m` through strands is the double cup. -/
theorem coe_capCup (h : IsDrawnIn O K e) (m : ℕ) :
    (e (false, m + 2) (O.act (Picture.capCup false m) nofun) : W false) = K.doubleCup m := by
  refine (h (Picture.capCup false m) nofun).trans ?_
  have hI := K.idn_mem (s := false) m
  have hc := K.cup_mem hI (p := m) (by omega)
  have hu : ∀ t, K.cup 0 (K.unit t) ∈ K.gr t 2 := fun t => K.cup_mem (K.unit_mem t) le_rfl
  show K.eval _ (ShadedPlanar.mins 0 m ++
    [ShadedPlanar.Slice.min m, ShadedPlanar.Slice.min (m + 2)]) (K.unit false) = _
  rw [K.eval_append, K.eval_mins le_rfl (K.unit_mem _), shade_zero, K.ins_unit hI]
  show K.cup (m + 2) (K.cup m (K.idn false m)) = K.cup m (K.cup m (K.idn false m))
  rw [K.cup_eq_ins hc (p := m) (by omega), K.cup_eq_ins hI (p := m) (by omega),
    K.ins_comm rfl rfl (shade_add_two false m).symm (hu _) (hu _) hI le_rfl (by omega),
    ← K.cup_eq_ins hI (by omega), K.cup_eq_ins hc (p := m + 2) (by omega), shade_add_two]

/-- When the empty diagram is not zero the loop parameter is the loop value of the calculus. -/
theorem loopParameter_eq (h : IsDrawnIn O K e) (h0 : K.unit false ≠ 0) :
    O.loopParameter = (K.δ : ℂ) := by
  have hne : O.empty false ≠ 0 := fun e0 => h0 (by
    rw [← h.coe_empty false, e0, map_zero]
    rfl)
  refine scalar_eq_of_smul hne ((e (false, 0)).injective (Subtype.ext ?_))
  refine Eq.trans ?_ (h Picture.loop nofun).symm
  rw [map_smul]
  refine (congrArg ((K.δ : ℂ) • ·) (h.coe_empty false)).trans ?_
  exact (K.cap_cup_self (K.unit_mem false) le_rfl).symm

/-- The Jones projection is the inverse of the loop value times the double cup. -/
theorem coe_jonesProjection (h : IsDrawnIn O K e) (m : ℕ) :
    (e (false, m + 2) (O.jonesProjection m) : W false) = (K.δ : ℂ)⁻¹ • K.doubleCup m := by
  rw [Operations.jonesProjection, map_smul]
  refine (congrArg (O.loopParameter⁻¹ • ·) (h.coe_capCup m)).trans ?_
  by_cases h0 : K.unit false = 0
  · have hz : K.doubleCup m = 0 := by
      rw [← K.ins_unit (K.doubleCup_mem m), h0, map_zero]
    simp [hz]
  · rw [h.loopParameter_eq h0]

/-- When the loop value is not zero the double cup is the loop value times the Jones projection. -/
theorem doubleCup_eq (h : IsDrawnIn O K e) (hδ : K.δ ≠ 0) (m : ℕ) :
    K.doubleCup m = (K.δ : ℂ) • (e (false, m + 2) (O.jonesProjection m) : W false) := by
  rw [h.coe_jonesProjection, smul_inv_smul₀ (by exact_mod_cast hδ)]

/-- The product of two included elements with the Jones projection between them is the inverse of
the loop value times their composite through two strings fewer. -/
theorem coe_sandwich (h : IsDrawnIn O K e) {m : ℕ} (x y : P (false, m + 1)) :
    (e (false, m + 2) (O.mul (O.mul (O.incl x) (O.jonesProjection m)) (O.incl y)) : W false) =
      (K.δ : ℂ)⁻¹ • K.act (m + 2) m (e (false, m + 1) x : W false)
        (e (false, m + 1) y : W false) := by
  have hx : (e (false, m + 1) x : W false) ∈ K.gr false (m + 1 + (m + 1)) := by
    rw [← two_mul]
    exact (e (false, m + 1) x).2
  have hy : (e (false, m + 1) y : W false) ∈ K.gr false (m + 1 + (m + 1)) := by
    rw [← two_mul]
    exact (e (false, m + 1) y).2
  have hx' := K.cup_mem hx (p := m + 1) (by omega)
  have hy' := K.cup_mem hy (p := m + 1) (by omega)
  rw [h.coe_mul, h.coe_mul, h.coe_jonesProjection, h.coe_incl x, h.coe_incl y, map_smul, map_smul,
    LinearMap.smul_apply]
  congr 1
  rw [K.act_assoc (r := m + 2) (by convert hx' using 2; omega) (K.doubleCup_mem m)
    (by convert hy' using 2; omega)]
  exact K.act_doubleCup hx hy

/-- When the loop value is not zero the ideal of the last Jones projection is carried onto the span
of the composites through two strings fewer. -/
theorem map_basicIdeal (h : IsDrawnIn O K e) (hδ : K.δ ≠ 0) (k : ℕ) :
    (O.basicIdeal k).map ((K.gr false (2 * k)).subtype ∘ₗ (e (false, k)).toLinearMap) =
      K.through k := by
  match k with
  | 0 => exact Submodule.map_bot _
  | 1 => exact Submodule.map_bot _
  | m + 2 =>
    have hδ' : (K.δ : ℂ) ≠ 0 := by exact_mod_cast hδ
    rw [Operations.basicIdeal, Submodule.map_span, SliceCalculus.through]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨_, ⟨x, y, rfl⟩, rfl⟩
      refine (congrArg (· ∈ Submodule.span ℂ _) (h.coe_sandwich x y)).mpr ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨_, by convert (e (false, m + 1) x).2 using 2; dsimp only; omega,
          _, by convert (e (false, m + 1) y).2 using 2; dsimp only; omega, rfl⟩)
    · rintro _ ⟨f, hf, g, hg, rfl⟩
      obtain ⟨x, hx⟩ := (e (false, m + 1)).surjective
        ⟨f, by convert hf using 2; dsimp only; omega⟩
      obtain ⟨y, hy⟩ := (e (false, m + 1)).surjective
        ⟨g, by convert hg using 2; dsimp only; omega⟩
      have key := h.coe_sandwich x y
      rw [hx, hy] at key
      rw [show K.act (m + 2) m f g = (K.δ : ℂ) • (e (false, m + 2)
          (O.mul (O.mul (O.incl x) (O.jonesProjection m)) (O.incl y)) : W false) by
        rw [key, smul_inv_smul₀ hδ']]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨x, y, rfl⟩, rfl⟩)

/-- When the loop value is not zero an element lies in the ideal of the last Jones projection
exactly when its box is a combination of composites through two strings fewer. -/
theorem mem_basicIdeal_iff (h : IsDrawnIn O K e) (hδ : K.δ ≠ 0) {k : ℕ} (x : P (false, k)) :
    x ∈ O.basicIdeal k ↔ (e (false, k) x : W false) ∈ K.through k := by
  rw [← h.map_basicIdeal hδ k]
  refine ⟨fun hx => ⟨x, hx, rfl⟩, ?_⟩
  rintro ⟨y, hy, hxy⟩
  exact (e (false, k)).injective (Subtype.ext hxy) ▸ hy

end IsDrawnIn

/-! ### The planar algebra of a calculus -/

/-- The operations of tangles on the boxes of a calculus. A calculus has no reflection, so that the
adjoint is taken to be the identity; it plays no part in the Jones projection. -/
def boxOperations (K : SliceCalculus W) : Operations fun c : Colour => K.gr c.1 (2 * c.2) where
  act {_ X Y} T x := ⟨K.eval (fun i => (x i : W (X i).1)) T.word (K.unit Y.1),
    K.eval_mem (fun i => (x i).2) T.valid (K.unit_mem Y.1)⟩
  star x := x

/-- The planar algebra of a calculus is drawn in it. -/
theorem isDrawnIn_boxOperations (K : SliceCalculus W) :
    IsDrawnIn (boxOperations K) K fun _ => LinearEquiv.refl ℂ _ :=
  fun _ _ => rfl

/-! ### The calculus of a planar algebra -/

/-- The elements of one colour are the boxes with as many marked points in the calculus of a planar
algebra. -/
def towerEquiv (c : Colour) : P c ≃ₗ[ℂ] towerGr P c.1 (2 * c.2) :=
  LinearEquiv.ofBijective (towerSingle.codRestrict _ towerSingle_mem)
    ⟨fun _ _ h => Pi.single_injective (M := fun k => P (c.1, k)) c.2 (congrArg Subtype.val h),
      fun y => by
        rcases tower_cases y.2 with h | ⟨k, a, hk, h⟩
        · exact ⟨0, Subtype.ext (by rw [map_zero, h]; rfl)⟩
        · obtain rfl : c.2 = k := by omega
          exact ⟨a, Subtype.ext h.symm⟩⟩

/-- A planar algebra with a real loop value is drawn in its calculus. -/
theorem isDrawnIn_sliceCalculus {O : Operations P} {δ : ℝ} (h : IsPlanarAlgebra O)
    (hloop : HasLoopValue O (δ : ℂ)) : IsDrawnIn O (sliceCalculus h hloop) towerEquiv := by
  intro ι X Y T x
  refine (single_act_eq_towerWord h T x).trans ?_
  have key : ∀ (w : List (ShadedPlanar.Slice ι)) (y : Tower P Y.1),
      w.foldl (towerStep h x) y =
        (sliceCalculus h hloop).eval (fun i => towerSingle (x i)) w y := by
    intro w
    induction w with
    | nil => exact fun y => rfl
    | cons g w ih =>
      intro y
      rw [List.foldl_cons, ih, SliceCalculus.eval_cons]
      cases g <;> rfl
  exact key _ _

end Published.Links.JonesProjection

end
