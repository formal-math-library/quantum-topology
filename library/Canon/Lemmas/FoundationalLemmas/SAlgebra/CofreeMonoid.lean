import Canon.AlgebraicTopology.Spectrum.SModule.LinearIsometries
import Canon.Lemmas.FoundationalLemmas.SAlgebra.CofreeLSpectrum
import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Action

/-!
# The laws of the cofree spectrum on a monoid with zero

For a monoid with zero `M` the levels `V ↦ (V^⊥ → M)`, indiscrete, form an `𝕃`-spectrum with a
product `μ_g` (`SAlgebra/CofreeLSpectrum`). Together with a unit, the indicator of `0`, it satisfies
the associativity and unit laws of an S-algebra. `SAlgebra/CofreeMonoidNotUnital` shows that it is
not an S-module over an infinite dimensional `U`.

## Main results

* `FoundationalLemmas.CofreeMonoid.unit`: the unit.
* `FoundationalLemmas.CofreeMonoid.mul_act`: the product is a map of `𝕃`-spectra.
* `FoundationalLemmas.CofreeMonoid.mul_assoc`, `unit_mul`, `mul_unit`: the laws.
-/

universe u w

open CategoryTheory OnePoint Topology CoordinateFree FoundationalLemmas.SphereLSpectrum

noncomputable section

namespace FoundationalLemmas.CofreeMonoid

open CoordinateFree.IndexingSet (mapIsometry)
open WithLp (toLp)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable {M : Type w} [MonoidWithZero M] (𝕃 : LinearIsometriesMonad.{u, max u w} U)

/-- `k` acts by extension by zero off its image. -/
theorem act_algebra (k : LinearIsometrySpace U U) (V : allLevels U) (f : Level M V) :
    LSpectrum.act (algebra M 𝕃) k V f = push k.toLinearIsometry f :=
  action_ι 𝕃 k V f

/-! ### The product and the unit -/

/-- `k μ_g(f, f') = μ_{k ∘ g}(f, f')`. -/
theorem mul_act (k : LinearIsometrySpace U U) (g : Isometries U 2) (V : Fin 2 → allLevels U)
    (W : allLevels U) (hW hW')
    (f : ∀ i, Level M (V i)) :
    LSpectrum.act (algebra M 𝕃) k W ((mul M g).map V W hW f) =
      (mul M ⟨k.toLinearIsometry.comp g.toLinearIsometry⟩).map V
        (mapIsometry k.toLinearIsometry W) hW' f :=
  (act_algebra 𝕃 k W _).trans (push_mul k g V W hW hW' f)

/-- The product is associative. -/
theorem mul_assoc (g h g' h' : Isometries U 2)
    (he : ∀ a b c : U,
      g (toLp 2 ![h (toLp 2 ![a, b]), c]) = g' (toLp 2 ![a, h' (toLp 2 ![b, c])]))
    (V₀ V₁ V₂ A B W : allLevels U) (hA hB hW hW') (f₀ : Level M V₀) (f₁ : Level M V₁)
        (f₂ : Level M V₂) :
    (mul M g).map ![A, V₂] W hW (Fin.cons ((mul M h).map ![V₀, V₁] A hA
        (Fin.cons f₀ (Fin.cons f₁ finZeroElim))) (Fin.cons f₂ finZeroElim)) =
      (mul M g').map ![V₀, B] W hW' (Fin.cons f₀ (Fin.cons ((mul M h').map ![V₁, V₂] B hB
        (Fin.cons f₁ (Fin.cons f₂ finZeroElim))) finZeroElim)) := by
  refine Level.ext (funext fun x => ?_)
  change Function.extend g.toLinearIsometry
      (pairMul (Function.extend h.toLinearIsometry (pairMul f₀.val f₁.val) 0) f₂.val) 0 x =
    Function.extend g'.toLinearIsometry
      (pairMul f₀.val (Function.extend h'.toLinearIsometry (pairMul f₁.val f₂.val) 0)) 0 x
  have hη : ∀ y : PiLp 2 fun _ : Fin 2 => U, toLp 2 ![y 0, y 1] = y :=
    fun y => PiLp.ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  by_cases hx : ∃ a b c : U, g (toLp 2 ![h (toLp 2 ![a, b]), c]) = x
  · obtain ⟨a, b, c, rfl⟩ := hx
    refine ((g.toLinearIsometry.injective.extend_apply _ _ _).trans ?_).trans
      ((congrArg _ (he a b c)).trans (g'.toLinearIsometry.injective.extend_apply _ _ _)).symm
    simp only [pairMul, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine (congrArg (· * _) (h.toLinearIsometry.injective.extend_apply _ _ _)).trans
      (Eq.trans ?_ (congrArg (_ * ·) (h'.toLinearIsometry.injective.extend_apply _ _ _)).symm)
    exact _root_.mul_assoc (f₀.val a) (f₁.val b) (f₂.val c)
  · have hl : ∀ y, g.toLinearIsometry y = x →
        pairMul (Function.extend h.toLinearIsometry (pairMul f₀.val f₁.val) 0) f₂.val y = 0 := by
      intro y hy
      rw [pairMul, extend_eq_zero (g := h.toLinearIsometry) _ fun ⟨z, hz⟩ => hx
        ⟨z 0, z 1, y 1, by
          rw [hη z, show h z = y 0 from hz, hη y]
          exact hy⟩]
      exact zero_mul _
    have hr : ∀ y, g'.toLinearIsometry y = x →
        pairMul f₀.val (Function.extend h'.toLinearIsometry (pairMul f₁.val f₂.val) 0) y = 0 := by
      intro y hy
      rw [pairMul, extend_eq_zero (g := h'.toLinearIsometry) _ fun ⟨z, hz⟩ => hx
        ⟨y 0, z 0, z 1, by
          rw [he, hη z, show h' z = y 1 from hz, hη y]
          exact hy⟩]
      exact mul_zero _
    refine Eq.trans (b := (0 : M)) ?_ ?_
    · by_cases hy : ∃ y, g.toLinearIsometry y = x
      · obtain ⟨y, rfl⟩ := hy
        exact (g.toLinearIsometry.injective.extend_apply _ _ _).trans (hl y rfl)
      · exact extend_eq_zero _ hy
    · by_cases hy : ∃ y, g'.toLinearIsometry y = x
      · obtain ⟨y, rfl⟩ := hy
        exact ((g'.toLinearIsometry.injective.extend_apply _ _ _).trans (hr y rfl)).symm
      · exact (extend_eq_zero _ hy).symm

open Classical in
/-- The indicator of `0`, placed at the point `v` of `V`. -/
def unitLevel (V : allLevels U) (v : U) : Level M V where
  val z := if v = 0 ∧ z = 0 then 1 else 0
  eq_zero z hz := if_neg fun (h : v = 0 ∧ z = 0) => hz (h.2 ▸ zero_mem _)

variable (M) in
/-- The unit `S → E`, the indicator of `0`. -/
def unit : SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0)))
    (spectrum (U := U) M).obj where
  map V := ⟨fun p => p.1.elim (Level.zero V) fun v => p.2.elim (Level.zero V) fun _ =>
    unitLevel V v.1, continuous_top⟩
  map_infty _ _ := rfl
  map_base V v := by induction v using OnePoint.rec <;> rfl
  map_structureMap V W h v a x := by
    induction x using OnePoint.rec with
    | infty => exact ((prespectrum M).structureMap_base V W h _).symm
    | coe x =>
      classical
      refine Level.ext (funext fun z => ?_)
      change (unitLevel (M := M) W (v.1 + a.1)).val z = ((unitLevel V v.1).shift W a.1).val z
      by_cases hz : z ∈ W.1ᗮ
      · rw [Level.shift_val_of_mem _ hz]
        refine if_congr ⟨fun ⟨hv, hz0⟩ => ?_, fun ⟨hv, haz⟩ => ?_⟩ rfl rfl
        · have hva : v.1 = -a.1 := eq_neg_of_add_eq_zero_left hv
          have hv0 : v.1 = 0 := Submodule.disjoint_def.1 V.1.orthogonal_disjoint _ v.2
            (hva ▸ neg_mem a.2.2)
          refine ⟨hv0, ?_⟩
          rw [hz0, add_zero]
          simpa [hv0] using hv
        · have hz0 : z = 0 := Submodule.disjoint_def.1 W.1.orthogonal_disjoint _
            (eq_neg_of_add_eq_zero_right haz ▸ neg_mem a.2.1) hz
          refine ⟨?_, hz0⟩
          rw [hz0, add_zero] at haz
          rw [hv, haz, add_zero]
      · rw [Level.shift_val_of_notMem _ hz]
        exact (unitLevel W _).eq_zero z hz

/-- `k` takes the unit at `v` to the unit at `k v`. -/
theorem unit_act (k : LinearIsometrySpace U U) (V : allLevels U) (v : V.1) :
    LSpectrum.act (algebra M 𝕃) k V ((unit M).map V (OnePoint.some v, OnePoint.some 0)) =
      (unit M).map (mapIsometry k.toLinearIsometry V)
        (OnePoint.some ⟨k.toLinearIsometry v, Submodule.mem_map_of_mem v.2⟩,
          OnePoint.some 0) := by
  classical
  refine (act_algebra 𝕃 k V _).trans (Level.ext (funext fun x => ?_))
  change Function.extend k.toLinearIsometry (unitLevel (M := M) V v.1).val 0 x =
    (unitLevel _ (k.toLinearIsometry v.1)).val x
  by_cases hx : ∃ z, k.toLinearIsometry z = x
  · obtain ⟨z, rfl⟩ := hx
    rw [k.toLinearIsometry.injective.extend_apply]
    exact if_congr (by simp only [map_eq_zero_iff k.toLinearIsometry k.toLinearIsometry.injective])
      rfl rfl
  · rw [extend_eq_zero _ hx]
    exact (if_neg fun h => hx ⟨0, by rw [map_zero, h.2]⟩).symm

/-- `g ∘ i₂` on a vector. -/
theorem restrictSecond_pair (g : Isometries U 2) (b : U) :
    g.restrictSecond.toLinearIsometry b = g.toLinearIsometry (toLp 2 ![0, b]) :=
  congrArg g.toLinearIsometry (PiLp.ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- `g ∘ i₁` on a vector. -/
theorem restrictFirst_pair (g : Isometries U 2) (a : U) :
    (g.permRight (Equiv.swap 0 1)).restrictSecond.toLinearIsometry a =
      g.toLinearIsometry (toLp 2 ![a, 0]) :=
  congrArg g.toLinearIsometry (PiLp.ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- The left unit law. -/
theorem unit_mul (g : Isometries U 2) (V₀ V₁ W : allLevels U) (hW)
    (hle : (mapIsometry g.restrictSecond.toLinearIsometry V₁).1 ≤ W.1) (v : V₀.1)
    (y : Level M V₁) (b : ↥(W.1 ⊓ (mapIsometry g.restrictSecond.toLinearIsometry V₁).1ᗮ))
    (hb : (b : U) = g (toLp 2 ![(v : U), 0])) :
    (mul M g).map ![V₀, V₁] W hW
        (Fin.cons ((unit M).map V₀ (OnePoint.some v, OnePoint.some 0))
          (Fin.cons y finZeroElim)) =
      (algebra M 𝕃).A.obj.structureMap _ W hle
        (LSpectrum.act (algebra M 𝕃) g.restrictSecond V₁ y, OnePoint.some b) := by
  classical
  rw [act_algebra]
  refine Level.ext (funext fun x => ?_)
  change Function.extend g.toLinearIsometry (pairMul (unitLevel V₀ v.1).val y.val) 0 x =
    ((push g.restrictSecond.toLinearIsometry y).shift W b.1).val x
  have hb' : b.1 = g.toLinearIsometry (toLp 2 ![v.1, 0]) := hb
  by_cases hx : ∃ z, g.toLinearIsometry z = x
  · obtain ⟨z, rfl⟩ := hx
    rw [g.toLinearIsometry.injective.extend_apply]
    by_cases h0 : v.1 = 0 ∧ z 0 = 0
    · have hz : z = toLp 2 ![0, z 1] := PiLp.ext (Fin.forall_fin_two.2 ⟨h0.2, rfl⟩)
      have hval : pairMul (unitLevel V₀ v.1).val y.val z = y.val (z 1) := by
        change (if v.1 = 0 ∧ z 0 = 0 then (1 : M) else 0) * _ = _
        rw [if_pos h0, one_mul]
      rw [hval]
      by_cases h1 : z 1 ∈ V₁.1ᗮ
      · rw [Level.shift_val_of_mem _ (hW.symm ▸ (mem_orthogonal_imageLevel_iff g ![V₀, V₁] z).2
          (Fin.forall_fin_two.2 ⟨show z 0 ∈ V₀.1ᗮ from h0.2 ▸ zero_mem _, h1⟩))]
        rw [hb', ← map_add, show toLp 2 ![v.1, 0] + z = toLp 2 ![0, z 1] from
          PiLp.ext (Fin.forall_fin_two.2
            ⟨show v.1 + z 0 = 0 by rw [h0.1, h0.2, add_zero], zero_add _⟩),
          ← restrictSecond_pair g]
        exact (g.restrictSecond.toLinearIsometry.injective.extend_apply _ _ _).symm
      · rw [y.eq_zero _ h1, Level.shift_val_of_notMem _ fun hm => h1
          ((mem_orthogonal_imageLevel_iff g ![V₀, V₁] z).1 (hW ▸ hm) 1)]
    · have hval : pairMul (unitLevel V₀ v.1).val y.val z = 0 := by
        change (if v.1 = 0 ∧ z 0 = 0 then (1 : M) else 0) * _ = _
        rw [if_neg h0, zero_mul]
      rw [hval]
      by_cases hm : g.toLinearIsometry z ∈ W.1ᗮ
      · rw [Level.shift_val_of_mem _ hm]
        refine (extend_eq_zero _ ?_).symm
        rintro ⟨c, hc⟩
        rw [restrictSecond_pair, hb', ← map_add] at hc
        have h₀ : (0 : U) = v.1 + z 0 := congrArg (fun w => w 0) (g.toLinearIsometry.injective hc)
        have hz0 : z 0 ∈ V₀.1ᗮ := (mem_orthogonal_imageLevel_iff g ![V₀, V₁] z).1 (hW ▸ hm) 0
        have hv0 : v.1 = 0 := Submodule.disjoint_def.1 V₀.1.orthogonal_disjoint _ v.2
          (eq_neg_of_add_eq_zero_left h₀.symm ▸ neg_mem hz0)
        exact h0 ⟨hv0, by rw [hv0, zero_add] at h₀; exact h₀.symm⟩
      · exact (Level.shift_val_of_notMem _ hm).symm
  · rw [extend_eq_zero _ hx]
    by_cases hxW : x ∈ W.1ᗮ
    · rw [Level.shift_val_of_mem _ hxW]
      refine (extend_eq_zero _ ?_).symm
      rintro ⟨c, hc⟩
      exact hx ⟨toLp 2 ![0, c] - toLp 2 ![v.1, 0], by
        rw [map_sub, ← restrictSecond_pair, hc, hb', add_sub_cancel_left]⟩
    · exact (Level.shift_val_of_notMem _ hxW).symm

/-- The right unit law. -/
theorem mul_unit (g : Isometries U 2) (V₀ V₁ W : allLevels U) (hW)
    (hle : (mapIsometry (g.permRight (Equiv.swap 0 1)).restrictSecond.toLinearIsometry V₀).1 ≤ W.1)
    (f : Level M V₀) (v : V₁.1)
    (b : ↥(W.1 ⊓
      (mapIsometry (g.permRight (Equiv.swap 0 1)).restrictSecond.toLinearIsometry V₀).1ᗮ))
    (hb : (b : U) = g (toLp 2 ![0, (v : U)])) :
    (mul M g).map ![V₀, V₁] W hW
        (Fin.cons f (Fin.cons ((unit M).map V₁ (OnePoint.some v, OnePoint.some 0)) finZeroElim)) =
      (algebra M 𝕃).A.obj.structureMap _ W hle
        (LSpectrum.act (algebra M 𝕃) (g.permRight (Equiv.swap 0 1)).restrictSecond V₀ f,
          OnePoint.some b) := by
  classical
  rw [act_algebra]
  refine Level.ext (funext fun x => ?_)
  change Function.extend g.toLinearIsometry (pairMul f.val (unitLevel V₁ v.1).val) 0 x =
    ((push (g.permRight (Equiv.swap 0 1)).restrictSecond.toLinearIsometry f).shift W b.1).val x
  have hb' : b.1 = g.toLinearIsometry (toLp 2 ![0, v.1]) := hb
  by_cases hx : ∃ z, g.toLinearIsometry z = x
  · obtain ⟨z, rfl⟩ := hx
    rw [g.toLinearIsometry.injective.extend_apply]
    by_cases h0 : v.1 = 0 ∧ z 1 = 0
    · have hval : pairMul f.val (unitLevel V₁ v.1).val z = f.val (z 0) := by
        change _ * (if v.1 = 0 ∧ z 1 = 0 then (1 : M) else 0) = _
        rw [if_pos h0, mul_one]
      rw [hval]
      by_cases h1 : z 0 ∈ V₀.1ᗮ
      · rw [Level.shift_val_of_mem _ (hW.symm ▸ (mem_orthogonal_imageLevel_iff g ![V₀, V₁] z).2
          (Fin.forall_fin_two.2 ⟨h1, show z 1 ∈ V₁.1ᗮ from h0.2 ▸ zero_mem _⟩))]
        rw [hb', ← map_add, show toLp 2 ![0, v.1] + z = toLp 2 ![z 0, 0] from
          PiLp.ext (Fin.forall_fin_two.2
            ⟨zero_add _, show v.1 + z 1 = 0 by rw [h0.1, h0.2, add_zero]⟩),
          ← restrictFirst_pair g]
        exact ((g.permRight (Equiv.swap 0 1)).restrictSecond.toLinearIsometry.injective.extend_apply
          _ _ _).symm
      · rw [f.eq_zero _ h1, Level.shift_val_of_notMem _ fun hm => h1
          ((mem_orthogonal_imageLevel_iff g ![V₀, V₁] z).1 (hW ▸ hm) 0)]
    · have hval : pairMul f.val (unitLevel V₁ v.1).val z = 0 := by
        change _ * (if v.1 = 0 ∧ z 1 = 0 then (1 : M) else 0) = _
        rw [if_neg h0, mul_zero]
      rw [hval]
      by_cases hm : g.toLinearIsometry z ∈ W.1ᗮ
      · rw [Level.shift_val_of_mem _ hm]
        refine (extend_eq_zero _ ?_).symm
        rintro ⟨c, hc⟩
        rw [restrictFirst_pair, hb', ← map_add] at hc
        have h₁ : (0 : U) = v.1 + z 1 := congrArg (fun w => w 1) (g.toLinearIsometry.injective hc)
        have hz1 : z 1 ∈ V₁.1ᗮ := (mem_orthogonal_imageLevel_iff g ![V₀, V₁] z).1 (hW ▸ hm) 1
        have hv0 : v.1 = 0 := Submodule.disjoint_def.1 V₁.1.orthogonal_disjoint _ v.2
          (eq_neg_of_add_eq_zero_left h₁.symm ▸ neg_mem hz1)
        exact h0 ⟨hv0, by rw [hv0, zero_add] at h₁; exact h₁.symm⟩
      · exact (Level.shift_val_of_notMem _ hm).symm
  · rw [extend_eq_zero _ hx]
    by_cases hxW : x ∈ W.1ᗮ
    · rw [Level.shift_val_of_mem _ hxW]
      refine (extend_eq_zero _ ?_).symm
      rintro ⟨c, hc⟩
      exact hx ⟨toLp 2 ![c, 0] - toLp 2 ![0, v.1], by
        rw [map_sub, ← restrictFirst_pair, hc, hb', add_sub_cancel_left]⟩
    · exact (Level.shift_val_of_notMem _ hxW).symm

end FoundationalLemmas.CofreeMonoid
