/-
The virtual normal bundle of the fixed maps without a closed part.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.BareIntegral
import Canon.Lemmas.GromovWitten.FixedMaps.BareSequence
import Canon.Lemmas.GromovWitten.FixedMaps.DiscDifferential

/-!
# The virtual normal bundle at the maps without a closed part

The circle fixes one stable map `f : (Σ, ∂Σ) → (X, L)` without a closed part for given windings: one
disc, perhaps with a marked centre, or two discs with a node at their centres.  The virtual tangent
space of the space of stable maps at `f` is `H⁰(Σ, f^*TX) + Def Σ - H¹(Σ, f^*TX) - Aut Σ`, where the
sections have boundary values tangent to `L`.  We show that `bareNormalClass` is the Euler class of
the part that the circle moves, and that the part that it fixes is zero.

## Main definitions

* `GromovWitten.FixedMaps.bareAut`: the infinitesimal automorphisms of `Σ`.
* `GromovWitten.FixedMaps.bareDef`: the infinitesimal deformations of `Σ`.
* `GromovWitten.FixedMaps.bareTangentEuler`: the Euler class of the moving part.

## Main results

* `GromovWitten.FixedMaps.bareNormalClass_eq`: the Euler class of the virtual normal bundle.
* `GromovWitten.FixedMaps.bareTangent_weight_zero`: the part that the circle fixes.
-/

open Function Module
open scoped TensorProduct
open GromovWitten.TorusKnotBrane FurtherNotions.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {h : ℕ} (P Q : ℕ) (ε : ℝ) (μ : Fin h → ℕ) (n : ℕ)

/-- The **infinitesimal automorphisms of the domain**: of discs of windings `μ`, joined at their
centres, with `n` marked points there.  The centres are special points if `2 ≤ h + n`. -/
def bareAut : Rep ℝ Circle :=
  .of (discsRepresentation μ fun _ => (domainH0 (2 ≤ h + n)).ρ)

/-- The line in which the node of two discs is smoothed: the product of their tangent lines at the
centres.  The circle turns these by `c ^ a` and `c ^ b`. -/
def smoothingRotation (a b : ℕ) : Representation ℝ Circle (ℂ ⊗[ℂ] ℂ) where
  toFun c := (TensorProduct.map (LinearMap.mulLeft ℂ ((c : ℂ) ^ a))
    (LinearMap.mulLeft ℂ ((c : ℂ) ^ b))).restrictScalars ℝ
  map_one' := by
    ext x
    induction x with
    | zero => simp
    | tmul => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add]
  map_mul' c d := by
    ext x
    induction x with
    | zero => simp
    | tmul => simp [mul_pow]
    | add x y hx hy => rw [map_add, hx, hy, map_add]

/-- The **infinitesimal deformations of the domain**: those of the discs, and for two discs the
smoothing of the node at their centres. -/
def bareDef : Rep ℝ Circle :=
  .of ((discsRepresentation μ fun _ => (domainH1 (2 ≤ h + n)).ρ).prod
    (piRepresentation fun k : Fin (h - 1) =>
      smoothingRotation (∏ i ∈ Finset.univ.erase ⟨k, by omega⟩, μ i)
        (∏ i ∈ Finset.univ.erase ⟨k + 1, by omega⟩, μ i)))

/-- The Euler class of the moving part of the **virtual tangent space**
`H⁰(Σ, f^*TX) + Def Σ - H¹(Σ, f^*TX) - Aut Σ`.  In `movingEuler` all weights are positive.  The
signs come from the orientation: each disc has that of `discClass`, and for two discs there is
another one, as one of the three weights of the tangent space of `X` at the node is negative in its
complex structure. -/
def bareTangentEuler : ℂ :=
  (-1) ^ (h - 1) * (∏ j, (-1) ^ ((P + Q) * μ j - 1)) *
    (movingEuler (bareH0 P Q ε μ).ρ (1 / ∏ j, (μ j : ℂ)) *
      movingEuler (bareDef μ n).ρ (1 / ∏ j, (μ j : ℂ))) /
    (movingEuler (bareH1 P Q ε μ).ρ (1 / ∏ j, (μ j : ℂ)) *
      movingEuler (bareAut μ n).ρ (1 / ∏ j, (μ j : ℂ)))

/-- The circle turns the product of the tangent lines by the sum of the weights. -/
theorem lid_smoothingRotation (a b : ℕ) (c : Circle) (x : ℂ ⊗[ℂ] ℂ) :
    (TensorProduct.lid ℂ ℂ).restrictScalars ℝ (smoothingRotation a b c x) =
      character (a + b : ℕ) c ((TensorProduct.lid ℂ ℂ).restrictScalars ℝ x) := by
  induction x with
  | zero => simp
  | tmul x y =>
    change (c : ℂ) ^ a * x * ((c : ℂ) ^ b * y) = (c : ℂ) ^ ((a + b : ℕ) : ℤ) * (x * y)
    rw [zpow_natCast, pow_add]
    ring
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable {P Q μ n}

theorem finiteDimensional_domainH0 (special : Prop) : FiniteDimensional ℝ (domainH0 special) :=
  .of_injective _ (domainModes_injective (special := special))

/-- The Euler class of the infinitesimal automorphisms. -/
theorem movingEuler_bareAut (hμ : ∀ j, 0 < μ j) (h0 : 0 < h) (v : ℂ) :
    movingEuler (bareAut μ n).ρ (v / ∏ j, (μ j : ℂ)) = if h + n = 1 then ∑ j, v / μ j else 1 := by
  classical
  have := finiteDimensional_domainH0 (2 ≤ h + n)
  refine (movingEuler_discsRepresentation hμ _ v).trans ?_
  simp only [movingEuler_domainH0]
  split_ifs with h1 h2 h2
  · omega
  · exact Finset.prod_const_one
  · obtain rfl : h = 1 := by omega
    simp
  · omega

theorem movingEuler_bareDef (hμ : ∀ j, 0 < μ j) (hn : h + n ≤ 2) (v : ℂ) :
    movingEuler (bareDef μ n).ρ (v / ∏ j, (μ j : ℂ)) = if h = 2 then ∑ j, v / μ j else 1 := by
  have : FiniteDimensional ℝ (ℂ ⊗[ℂ] ℂ) :=
    .equiv ((TensorProduct.lid ℂ ℂ).symm.restrictScalars ℝ)
  refine (movingEuler_prod _ _ _).trans ?_
  rw [movingEuler_discsRepresentation hμ, movingEuler_piRepresentation]
  simp only [movingEuler_domainH1, Finset.prod_const_one, one_mul]
  split_ifs with h2
  · subst h2
    have e0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have e1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    have h3 : (μ 0 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hμ 0).ne'
    have h4 : (μ 1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hμ 1).ne'
    refine (Fin.prod_univ_one _).trans ?_
    refine (movingEuler_congr _ _ (lid_smoothingRotation (∏ i ∈ Finset.univ.erase (0 : Fin 2), μ i)
      (∏ i ∈ Finset.univ.erase (1 : Fin 2), μ i))).trans ?_
    rw [e0, e1, Finset.prod_singleton, Finset.prod_singleton, movingEuler_character,
      if_neg (Nat.cast_ne_zero.2 (Nat.add_pos_left (hμ 1) _).ne'), Int.natAbs_natCast,
      Nat.cast_add, Fin.prod_univ_two, Fin.sum_univ_two]
    field_simp
  · exact Finset.prod_eq_one fun k _ => absurd k.2 (by omega)

/-- The factor of a disc in terms of its deformations and obstructions. -/
theorem inv_discClass (hP : 0 < P) (hQ : 0 < Q) (ε : ℝ) {m : ℕ} (hm : 0 < m) (v : ℂ) :
    (discClass P Q m v)⁻¹ = (-1) ^ ((P + Q) * m - 1) *
      (movingEuler (discH0 P Q ε m).ρ (v / m) / movingEuler (discH1 P Q ε m).ρ (v / m)) := by
  have h0 (w : ℂ) : movingEuler (discH0 P Q 1 m).ρ w = movingEuler (discH0 P Q ε m).ρ w :=
    finprod_congr fun k => by
      rw [finrank_weightPart_discH0 hP hQ hm _ k.succ_pos,
        finrank_weightPart_discH0 hP hQ hm _ k.succ_pos]
  have h1 (w : ℂ) : movingEuler (discH1 P Q 1 m).ρ w = movingEuler (discH1 P Q ε m).ρ w :=
    finprod_congr fun k => by
      rw [finrank_weightPart_discH1 hP hQ hm, finrank_weightPart_discH1 hP hQ hm]
  rw [discClass, h0, h1, inv_div, ← div_div, div_right_comm, div_eq_mul_inv _ ((-1 : ℂ) ^ _),
    ← inv_pow, inv_neg_one, mul_comm]

/-- **The Euler class of the virtual normal bundle** at a fixed map without a closed part is that of
the moving part of the virtual tangent space. -/
theorem bareNormalClass_eq (hP : 0 < P) (hQ : 0 < Q) (ε : ℝ) (hμ : ∀ j, 0 < μ j) (h0 : 0 < h)
    (hn : h + n ≤ 2) :
    bareNormalClass P Q μ n = bareTangentEuler P Q ε μ n := by
  have h1 := movingEuler_bareH0_div (ε := ε) hP hQ hμ h0 (one_ne_zero (α := ℂ))
  have h2 : (∏ j, discClass P Q (μ j) 1)⁻¹ = (∏ j, (-1 : ℂ) ^ ((P + Q) * μ j - 1)) *
      ∏ j, movingEuler (discH0 P Q ε (μ j)).ρ (1 / μ j : ℂ) /
        movingEuler (discH1 P Q ε (μ j)).ρ (1 / μ j : ℂ) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => inv_discClass hP hQ ε (hμ j) 1
  have h3 : ∏ l, braneWeights P Q 1 l = -(P * Q * (P + Q) : ℂ) := by
    simp [braneWeights, Fin.prod_univ_three]
    ring
  rw [bareNormalClass, bareTangentEuler, movingEuler_bareAut hμ h0, movingEuler_bareDef hμ hn,
    div_mul_eq_div_div, div_eq_mul_inv _ (∏ j, discClass P Q (μ j) 1), h2, h3]
  generalize (if h + n = 1 then ∑ j, 1 / (μ j : ℂ) else 1) = A
  rw [show ∀ s t x y z w : ℂ, s * t * (x * y) / (z * w) = s * t * (y / w) * (x / z) by
    intros; ring, h1]
  generalize (P * Q * (P + Q) : ℂ) = B
  obtain rfl | rfl : h = 1 ∨ h = 2 := by omega
  · simp
    ring
  · simp
    ring

/-! ### The part that the circle fixes -/

/-- A vector field that vanishes at the centre does not move it. -/
theorem deformationCentre_discDifferential (hP : 0 < P) (hQ : 0 < Q) (ε : ℝ) {m : ℕ}
    {special : Prop} (hs : special) (v : domainH0 special) :
    deformationCentre P Q ε m (discDifferential m hP hQ ε special v) = 0 := by
  obtain ⟨F, hF, hv, h0⟩ := v.2.1
  refine (centreValue_eq (hF.smul (differentiable_deriv_discMap P Q m).differentiableOn)
    fun t ht => congrArg (· • _) (hv ht)).trans ?_
  exact (congrArg (· • deriv (discMap P Q m) 0) (h0 hs)).trans (zero_smul _ _)

variable (μ n) in
/-- The **differential of the map** given by the discs, from the infinitesimal automorphisms of the
domain to the deformations. -/
def bareDifferential (hP : 0 < P) (hQ : 0 < Q) (ε : ℝ) : bareAut μ n →ₗ[ℝ] bareH0 P Q ε μ :=
  (LinearMap.pi fun j =>
    (interiorSections P Q (μ j) ⊓ boundarySections P Q ε (μ j)).toSubmodule.subtype ∘ₗ
      discDifferential (μ j) hP hQ ε (2 ≤ h + n) ∘ₗ LinearMap.proj j).codRestrict _ fun v => by
  refine ⟨?_, fun j _ => (discDifferential (μ j) hP hQ ε (2 ≤ h + n) (v j)).2.2⟩
  let r (j) : (interiorSections P Q (μ j)).toSubmodule :=
    ⟨_, (discDifferential (μ j) hP hQ ε (2 ≤ h + n) (v j)).2.1⟩
  by_cases hs : 2 ≤ h + n
  · exact ⟨0, fun j => ⟨r j, rfl, deformationCentre_discDifferential hP hQ ε hs (v j)⟩⟩
  · have : Subsingleton (Fin h) := ⟨fun i j => Fin.ext (by omega)⟩
    obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin h)
    · exact ⟨0, fun j => isEmptyElim j⟩
    · exact ⟨centreValue P Q (μ i) (r i), fun j => ⟨r j, rfl, by rw [Subsingleton.elim j i]⟩⟩

/-- The circle respects the differential. -/
theorem bareDifferential_rotation (hP : 0 < P) (hQ : 0 < Q) (ε : ℝ) (c : Circle)
    (v : bareAut μ n) : bareDifferential μ n hP hQ ε ((bareAut μ n).ρ c v) =
      (bareH0 P Q ε μ).ρ c (bareDifferential μ n hP hQ ε v) := by
  refine Subtype.ext (funext fun j => ?_)
  exact congrArg Subtype.val (discDifferential_rotation (μ := μ j) hP hQ ε
    (c ^ ∏ i ∈ Finset.univ.erase j, μ i) (v j))

/-- **The virtual tangent space in weight zero** at a fixed map without a closed part: the
differential is bijective from the infinitesimal automorphisms of the domain to the deformations of
the map that the circle fixes, and the circle fixes no deformation of the domain and no obstruction.
So the space of the fixed maps is a point there with the virtual class `1`. -/
theorem bareTangent_weight_zero (hP : 0 < P) (hQ : 0 < Q) (ε : ℝ) (hμ : ∀ j, 0 < μ j) :
    Set.BijOn (bareDifferential μ n hP hQ ε) (weightPart (bareAut μ n).ρ 0)
        (weightPart (bareH0 P Q ε μ).ρ 0) ∧
      weightPart (bareDef μ n).ρ 0 = ⊥ ∧ weightPart (bareH1 P Q ε μ).ρ 0 = ⊥ := by
  have h0 (j : Fin h) := erase_prod_ne_zero hμ j
  refine ⟨⟨fun v hv => map_mem_weightPart (bareDifferential_rotation hP hQ ε) hv,
    fun v _ w _ h => funext fun j => discDifferential_injective hP hQ ε (hμ j)
      (Subtype.ext (congrFun (congrArg Subtype.val h) j)), fun s hs => ?_⟩,
    (Submodule.eq_bot_iff _).2 fun x hx => ?_, weightPart_zero_bareH1 hP hQ hμ⟩
  · have h1 (j) : ∃ v ∈ weightPart (domainH0 (2 ≤ h + n)).ρ 0,
        discDifferential (μ j) hP hQ ε _ v = (bareRestriction P Q ε μ j s).2 j := by
      have h2 := (mem_weightPart_prod.1 (map_mem_weightPart (bareRestriction_rotation j) hs)).2
      refine (bijOn_discDifferential hP hQ ε (hμ j)).surjOn ?_
      rw [← weightPart_comp_pow _ (h0 j), mul_zero]
      exact (mem_weightPart_pi _).1 h2 j
    choose v hv hvs using h1
    refine ⟨v, (mem_weightPart_pi _).2 fun j => ?_, Subtype.ext (funext fun j =>
      congrArg Subtype.val (hvs j))⟩
    have h2 := (weightPart_comp_pow _ (h0 j) 0).ge (hv j)
    rwa [mul_zero] at h2
  · obtain ⟨-, h2⟩ := mem_weightPart_prod.1 hx
    refine Prod.ext (funext fun j => Subsingleton.elim _ _) (funext fun k => ?_)
    have h3 := map_mem_weightPart (lid_smoothingRotation _ _) ((mem_weightPart_pi _).1 h2 k)
    rw [weightPart_character_of_ne] at h3
    · exact ((TensorProduct.lid ℂ ℂ).restrictScalars ℝ).map_eq_zero_iff.1 h3
    · rw [Int.natAbs_natCast]
      exact (Nat.add_pos_left (Nat.pos_of_ne_zero (h0 _)) _).ne

end GromovWitten.FixedMaps
