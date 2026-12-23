import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmann
import Canon.Lemmas.FurtherNotions.CircleSymmetry.SuspendedCocycle
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Thom spectra of rank zero are suspension spectra

For the orthogonal group of degree zero the structure maps of the Thom spectra over the orbit space
`P / Γ` collapse the ends of the cylinders and the segments over the base points, and the base
points are cofibred: the levels are the suspensions of `P / Γ` with a point added.

## Main results

* `FurtherNotions.CircleSymmetry.isCollapse_structMap`
* `FurtherNotions.CircleSymmetry.cofibred_base`
-/

open StiefelThom Topology Set Matrix
open scoped unitInterval

noncomputable section

namespace FurtherNotions.CircleSymmetry

variable {P : Type} {q : ℕ}

/-- Every vector of the disc is a raised one. -/
theorem surjective_raise :
    Function.Surjective fun p : I × Disc P true q 0 0 => Disc.raise p.1 p.2 := by
  rintro ⟨⟨p, A, w⟩, hA, hw, hn⟩
  let s : ℝ := w (.inl (Fin.last q))
  let w' : Fin q ⊕ Fin 0 → ℝ := fun i => w (Sum.map Fin.castSucc id i)
  have e : w = snoc w' s := funext fun i => by
    rcases i with i | i
    · induction i using Fin.lastCases <;> simp [w', s]
    · exact i.elim0
  have hs : w' ⬝ᵥ w' + s * s ≤ 1 := by
    rw [← snoc_dotProduct, ← e]
    exact hn
  have h0 : 0 ≤ w' ⬝ᵥ w' := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hs1 : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hr : √(1 - s ^ 2) * √(1 - s ^ 2) = 1 - s ^ 2 := Real.mul_self_sqrt hs1
  obtain ⟨v, hv, hv1⟩ : ∃ v : Fin q ⊕ Fin 0 → ℝ, √(1 - s ^ 2) • v = w' ∧ v ⬝ᵥ v ≤ 1 := by
    by_cases h : √(1 - s ^ 2) = 0
    · refine ⟨0, ?_, by simp⟩
      rw [h, zero_smul]
      exact (dotProduct_self_eq_zero.1 (le_antisymm (by nlinarith) h0)).symm
    · refine ⟨(√(1 - s ^ 2))⁻¹ • w', smul_inv_smul₀ h w', ?_⟩
      rw [dotProduct_smul, smul_dotProduct, smul_smul, ← mul_inv, hr, smul_eq_mul]
      exact inv_mul_le_one_of_le₀ (by nlinarith) hs1
  refine ⟨(⟨(s + 1) / 2, by constructor <;> nlinarith⟩, ⟨(p, Matrix.of fun _ j => j.elim0, v),
    Matrix.ext fun j => j.elim0, fun _ => funext fun j => j.elim0, hv1⟩), ?_⟩
  refine Subtype.ext (Prod.ext rfl (Prod.ext (Matrix.ext fun _ j => j.elim0) ?_))
  have ht : 2 * ((s + 1) / 2) - 1 = s := by ring
  show snoc (√(1 - (2 * ((s + 1) / 2) - 1) ^ 2) • v) (2 * ((s + 1) / 2) - 1) = w
  rw [ht, hv, ← e]

instance : T2Space (Disc Unit true q 0 0) :=
  inferInstanceAs
    (T2Space {_x : Unit × Matrix (Fin q ⊕ Fin 0) (Fin 0) ℝ × (Fin q ⊕ Fin 0 → ℝ) // _})

instance : CompactSpace (Disc Unit true q 0 0) := by
  induction q with
  | zero =>
    have : Subsingleton (Disc Unit true 0 0 0) := ⟨fun x y => Subtype.ext (Prod.ext rfl
      (Prod.ext (Matrix.ext fun _ j => j.elim0) (funext fun i => i.elim Fin.elim0 Fin.elim0)))⟩
    infer_instance
  | succ q ih => exact surjective_raise.compactSpace Disc.continuous_raise

variable [TopologicalSpace P]

/-- The disc bundle over `P` is a product. -/
def discHomeo : Disc P true q 0 0 ≃ₜ P × Disc Unit true q 0 0 where
  toFun x := (x.1.1, Disc.map (fun _ => ()) x)
  invFun y := ⟨(y.1, y.2.1.2), y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    (Disc.continuous_map continuous_const)
  continuous_invFun := Continuous.subtype_mk (continuous_fst.prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))) _

/-- Raising the vectors of the disc bundle is a closed map. -/
theorem isClosedMap_raise :
    IsClosedMap fun p : I × Disc P true q 0 0 => Disc.raise p.1 p.2 := by
  have h : IsProperMap fun p : I × Disc Unit true q 0 0 => Disc.raise p.1 p.2 :=
    Disc.continuous_raise.isProperMap
  have h' := (discHomeo (P := P) (q := q + 1)).symm.isClosedMap.comp
    ((isProperMap_id (X := P)).prodMap h).isClosedMap
  let e : I × Disc P true q 0 0 ≃ₜ P × (I × Disc Unit true q 0 0) :=
    ((Homeomorph.refl I).prodCongr discHomeo).trans
      (((Homeomorph.prodAssoc _ _ _).symm.trans ((Homeomorph.prodComm _ _).prodCongr
        (Homeomorph.refl _))).trans (Homeomorph.prodAssoc _ _ _))
  exact h'.comp e.isClosedMap

variable {Γ : Type} [Group Γ] [MulAction Γ P] (ρ : Γ →* orthogonalGroup (Fin 0) ℝ)

/-- The structure maps are quotient maps. -/
theorem isQuotientMap_structFun :
    IsQuotientMap (Space.structFun ρ : I × Space ρ P true 0 q → Space ρ P true 0 (q + 1)) := by
  have h : IsQuotientMap (Sum.map (fun p : I × Disc P true q 0 0 => Disc.raise p.1 p.2)
      (fun p : I × Unit => p.2)) :=
    (isClosedMap_raise.sumMap (isClosedMap_snd_of_compactSpace)).isQuotientMap
      (Disc.continuous_raise.sumMap continuous_snd)
      (surjective_raise.sumMap fun u => ⟨(0, u), rfl⟩)
  refine .of_comp (f := Prod.map id (Quotient.mk _)) (continuous_id.prodMap continuous_quotient_mk')
    Space.continuous_structFun ?_
  refine (congrArg IsQuotientMap (funext ?_)).mp ((isQuotientMap_quotient_mk'
    (s := setoid ρ P true 0 (q + 1))).comp (h.comp Homeomorph.prodSumDistrib.isQuotientMap))
  rintro ⟨t, x | u⟩ <;> rfl

omit [TopologicalSpace P] in
/-- The points of the disc bundle over the base point are the collapsed ones. -/
theorem mk_eq_base_iff {a : Disc P true q 0 0 ⊕ Unit} :
    (Quotient.mk (setoid ρ P true 0 q) a : Space ρ P true 0 q) = Space.base ρ ↔ IsCollapsed a := by
  refine ⟨fun h => ?_, fun h => Quotient.sound (.inl ⟨h, trivial⟩)⟩
  rcases Quotient.exact h with h | ⟨γ, h⟩
  · exact h.1
  · exact (isCollapsed_map_smul ρ γ a).1 (h ▸ trivial)

omit [TopologicalSpace P] in
/-- The structure maps take only the ends of the cylinders and the segments over the base points to
the base point. -/
theorem structFun_eq_base_iff {t : I} {z : Space ρ P true 0 q} :
    Space.structFun ρ (t, z) = Space.base ρ ↔
      (t, z) ∈ cylinderBase (Space.base ρ : Space ρ P true 0 q) := by
  constructor
  · induction z using Quotient.inductionOn with
    | _ a =>
    intro h
    rcases a with x | u
    · have h' : (Disc.raise t x).1.2.2 ⬝ᵥ (Disc.raise t x).1.2.2 = 1 := (mk_eq_base_iff ρ).1 h
      rw [Disc.raise_dotProduct] at h'
      have h₁ : (t : ℝ) * ((1 - t) * (1 - x.1.2.2 ⬝ᵥ x.1.2.2)) = 0 := by linear_combination -h' / 4
      rcases mul_eq_zero.1 h₁ with h₂ | h₂
      · exact .inr ⟨.inl (Subtype.ext h₂), trivial⟩
      rcases mul_eq_zero.1 h₂ with h₃ | h₃
      · exact .inr ⟨.inr (Subtype.ext (sub_eq_zero.1 h₃).symm), trivial⟩
      · exact .inl ⟨trivial, (mk_eq_base_iff ρ).2 (sub_eq_zero.1 h₃).symm⟩
    · exact .inl ⟨trivial, rfl⟩
  · rintro (⟨-, h⟩ | ⟨h | h, -⟩)
    · obtain rfl : z = Space.base ρ := h
      exact Space.structFun_base t
    · obtain rfl : t = 0 := h
      exact Space.structFun_zero z
    · obtain rfl : t = 1 := h
      exact Space.structFun_one z

/-- **The levels are suspensions**: the structure maps collapse the ends of the cylinders and the
segments over the base points. -/
theorem isCollapse_structMap (q : ℕ) :
    IsCollapse (cylinderBase ((StiefelThom.spectrum ρ P true 0).base q))
      ((StiefelThom.spectrum ρ P true 0).structMap q) := by
  refine ⟨isQuotientMap_structFun ρ, fun p p' => ⟨fun h => ?_, ?_⟩⟩
  · by_cases hp : Space.structFun ρ p = Space.base ρ
    · exact .inr ⟨(structFun_eq_base_iff ρ).1 hp, (structFun_eq_base_iff ρ).1 (h.symm.trans hp)⟩
    obtain ⟨t, z⟩ := p
    obtain ⟨t', z'⟩ := p'
    induction z using Quotient.inductionOn with
    | _ a =>
    induction z' using Quotient.inductionOn with
    | _ a' =>
    rcases a with x | u
    swap
    · exact absurd rfl hp
    rcases a' with x' | u'
    swap
    · exact absurd h hp
    rcases Quotient.exact h with h' | ⟨γ, h'⟩
    · exact absurd ((mk_eq_base_iff ρ).2 h'.1) hp
    have e : Disc.smul ρ γ (Disc.raise t x) = Disc.raise t' x' := Sum.inl_injective h'
    have hv := congrArg (fun y : Disc P true (q + 1) 0 0 => y.1.2.2) e
    change snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1) =
      snoc (fun i => √(1 - (2 * (t' : ℝ) - 1) ^ 2) * x'.1.2.2 i) (2 * (t' : ℝ) - 1) at hv
    obtain rfl : t = t' := Subtype.ext (by
      have h₁ := congrFun hv (.inl (Fin.last q))
      rw [snoc_inl_last, snoc_inl_last] at h₁
      linarith)
    have ht : √(1 - (2 * (t : ℝ) - 1) ^ 2) ≠ 0 := fun h₁ => hp (by
      have h₂ := Real.sqrt_eq_zero'.1 h₁
      have h₃ : (t : ℝ) * (1 - t) = 0 :=
        le_antisymm (by linarith) (mul_nonneg t.2.1 (sub_nonneg.2 t.2.2))
      refine (structFun_eq_base_iff ρ).2 (.inr ⟨(mul_eq_zero.1 h₃).imp (Subtype.ext ·)
        fun h₄ => Subtype.ext (sub_eq_zero.1 h₄).symm, trivial⟩))
    refine .inl (congrArg (Prod.mk t) (Quotient.sound (.inr ⟨γ, congrArg Sum.inl (Subtype.ext
      (Prod.ext (congrArg (fun y : Disc P true (q + 1) 0 0 => y.1.1) e) (Prod.ext
        (Matrix.ext fun _ j => j.elim0) (funext fun i => mul_left_cancel₀ ht ?_))))⟩)))
    have h₁ := congrFun hv (Sum.map Fin.castSucc id i)
    rwa [snoc_map, snoc_map] at h₁
  · rintro (rfl | ⟨h, h'⟩)
    · rfl
    · exact ((structFun_eq_base_iff ρ).2 h).trans ((structFun_eq_base_iff ρ).2 h').symm

/-- The base point of the level zero is isolated. -/
theorem isClopen_base : IsClopen ({Space.base ρ} : Set (Space ρ P true 0 0)) := by
  refine (isQuotientMap_quotient_mk' (s := setoid ρ P true 0 0)).isClopen_preimage.1 ?_
  have h : (Quotient.mk (setoid ρ P true 0 0) ⁻¹' {Space.base ρ}) = range Sum.inr := by
    ext a
    refine (mk_eq_base_iff ρ).trans ?_
    rcases a with x | u
    · refine ⟨fun h => ?_, fun ⟨u, h⟩ => by cases h⟩
      have h' : x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := h
      simp [dotProduct] at h'
    · exact ⟨fun _ => ⟨u, rfl⟩, fun _ => trivial⟩
  exact h ▸ isClopen_range_inr

/-- **The base points are cofibred.** -/
theorem cofibred_base (q : ℕ) :
    Cofibred ({(StiefelThom.spectrum ρ P true 0).base q} :
      Set ((StiefelThom.spectrum ρ P true 0).space q)) := by
  induction q with
  | zero =>
    classical
    have hA := isClopen_base (P := P) ρ
    refine ⟨⟨fun x => if x ∈ ({Space.base ρ} : Set (Space ρ P true 0 0)) then 0 else 1,
      continuous_const.if (fun x hx => (hA.frontier_eq.subset hx).elim) continuous_const⟩,
      ⟨Prod.fst, continuous_fst⟩, fun _ => rfl, fun _ _ _ => rfl, fun x => ?_, fun x t h => ?_⟩
    · exact ite_eq_left_iff.trans ⟨fun h => by_contra fun h' => one_ne_zero (h h'),
        fun h h' => absurd h h'⟩
    · by_contra hx
      exact (h.trans_le unitInterval.le_one').ne (if_neg hx)
  | succ q ih =>
    have h := (cofibred_endpoints.prod ih).image_of_isCollapse subset_rfl
      (isCollapse_structMap ρ q)
    refine (congrArg Cofibred ?_).mp h
    refine eq_singleton_iff_nonempty_unique_mem.2
      ⟨⟨_, (0, Space.base ρ), .inl ⟨trivial, rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (structFun_eq_base_iff ρ).2 hp

end FurtherNotions.CircleSymmetry
