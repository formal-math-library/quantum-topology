/-
The irreducible flat connections of a manifold with Seifert blocks, by their classes.
-/
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.Gauge.Holonomy.Classification
import Canon.Lemmas.Gauge.Holonomy.Existence
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Classification.Angles
import Canon.Lemmas.Gauge.SeifertLeadingTerm.FibreData
import Canon.Lemmas.Gauge.SeifertRigid.Classes

/-!
# The classification of irreducible flat connections by classes

Given a presentation of the fundamental group of a manifold with Seifert blocks by the fibre and
the three circles around the ends of the pants, the irreducible flat `SU(2)`-connections up to
gauge correspond to the classes `(m, v)`: the holonomy of the fibre is central, the half traces
of the circles are those of the classes, and by the rigidity of three generators they determine
the holonomy up to conjugation.

## Main definitions

* `Manifold3.SeifertBlocks.IsPresentation`: the loops present the fundamental group.

## Main results

* `Manifold3.SeifertBlocks.IsPresentation.exists_mem_classes`: every connection has a class.
* `Manifold3.SeifertBlocks.IsPresentation.exists_connection`: every class occurs.
* `Manifold3.SeifertBlocks.IsPresentation.gaugeEquivalent`,
  `Manifold3.SeifertBlocks.IsPresentation.class_unique`: it determines the connection up to
  gauge and is determined by the gauge class.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator Quaternion
open Matrix (specialUnitaryGroup)
open Gauge (specialUnitaryToQuaternion)
open Gauge.SeifertLeadingTerm (classes halfTrace)

set_option maxSynthPendingDepth 3

noncomputable section

namespace PathTransport

variable {X G : Type*} [TopologicalSpace X] [Group G]

/-- The holonomy of a loop moved along a path is conjugate to the inverse of its transport. -/
theorem exists_holonomyHom_eq_conj (τ : PathTransport X G) {x y : X} (c : Path y x)
    (p : Path y y) :
    ∃ g : G, τ.holonomyHom x (FundamentalGroup.fundamentalGroupMulEquivOfPath c
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) =
      g * (τ.toFun p)⁻¹ * g⁻¹ := by
  refine ⟨(τ.toFun c)⁻¹, ?_⟩
  change (τ.toFun (c.symm.trans (p.trans c)))⁻¹ = _
  rw [τ.map_trans, τ.map_trans, τ.toFun_symm]
  group

end PathTransport

namespace Gauge

/-- The matrix of an element of `SU(2)` is `(-1) ^ m` exactly when its quaternion is. -/
theorem coe_eq_neg_one_pow_iff (g : specialUnitaryGroup (Fin 2) ℂ) (m : ℕ) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) = (-1) ^ m ↔
      specialUnitaryToQuaternion g = (((-1) ^ m : ℝ) : ℍ[ℝ]) := by
  have h : Quaternion.toMatrix (specialUnitaryToQuaternion g) = g :=
    congrArg Subtype.val (sphereMulEquivSpecialUnitaryGroup.apply_symm_apply g)
  have h' : Quaternion.toMatrix (((-1) ^ m : ℝ) : ℍ[ℝ]) = (-1) ^ m := by simp
  exact ⟨fun hg => Quaternion.toMatrix_injective (by rw [h, hg, h']),
    fun hg => by rw [← h, hg, h']⟩

/-- Inversion and conjugation keep the real part of the quaternion. -/
theorem re_specialUnitaryToQuaternion_conj_inv (g a : specialUnitaryGroup (Fin 2) ℂ) :
    (specialUnitaryToQuaternion (g * a⁻¹ * g⁻¹)).re = (specialUnitaryToQuaternion a).re := by
  rw [re_specialUnitaryToQuaternion_conj, ← zpow_neg_one, specialUnitaryToQuaternion_zpow,
    zpow_neg_one, Quaternion.inv_def, normSq_specialUnitaryToQuaternion, inv_one, one_smul,
    Quaternion.re_star]

/-- Inversion and conjugation keep the central elements. -/
theorem specialUnitaryToQuaternion_conj_inv_eq_iff (g a : specialUnitaryGroup (Fin 2) ℂ)
    (m : ℕ) :
    specialUnitaryToQuaternion (g * a⁻¹ * g⁻¹) = (((-1) ^ m : ℝ) : ℍ[ℝ]) ↔
      specialUnitaryToQuaternion a = (((-1) ^ m : ℝ) : ℍ[ℝ]) := by
  have key : ∀ g a : specialUnitaryGroup (Fin 2) ℂ,
      specialUnitaryToQuaternion a = (((-1) ^ m : ℝ) : ℍ[ℝ]) →
        specialUnitaryToQuaternion (g * a⁻¹ * g⁻¹) = (((-1) ^ m : ℝ) : ℍ[ℝ]) := fun g a h => by
    have hc : ((((-1) ^ m : ℝ) : ℍ[ℝ]))⁻¹ = (((-1) ^ m : ℝ) : ℍ[ℝ]) := by
      rw [← Quaternion.coe_inv, ← inv_pow, inv_neg_one]
    have hi : specialUnitaryToQuaternion a⁻¹ = (((-1) ^ m : ℝ) : ℍ[ℝ]) := by
      rw [← zpow_neg_one, specialUnitaryToQuaternion_zpow, h, zpow_neg_one, hc]
    rw [map_mul, map_mul, hi, ← Quaternion.coe_commutes, mul_assoc, ← map_mul, mul_inv_cancel,
      map_one, mul_one]
  refine ⟨fun h => ?_, key g a⟩
  have h2 := key g⁻¹ _ h
  rwa [show g⁻¹ * (g * a⁻¹ * g⁻¹)⁻¹ * g⁻¹⁻¹ = a by group] at h2

end Gauge

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  {B : SeifertBlocks o α β a b} {x₀ : M} {h : FundamentalGroup M x₀}
  {x : Fin 3 → FundamentalGroup M x₀}

/-- The class `h` of the fibre and the classes `x i` of the circles around the ends present the
fundamental group: `h` is central, `x i ^ β i * h ^ α i = 1` and `x 0 * x 1 * x 2 = 1`. -/
structure IsPresentation (B : SeifertBlocks o α β a b) (x₀ : M) (h : FundamentalGroup M x₀)
    (x : Fin 3 → FundamentalGroup M x₀) : Prop where
  relation : ∀ i, Commute h (x i) ∧ x i ^ β i * h ^ α i = 1
  prod_eq_one : x 0 * x 1 * x 2 = 1
  closure_eq_top : Subgroup.closure (insert h (Set.range x)) = ⊤
  fibre : ∀ (z : ℂ) (hz : z ∈ domain), ∃ c : Path (B.pants (0, z)) x₀,
    FundamentalGroup.fundamentalGroupMulEquivOfPath c
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (B.fibreLoop hz))) = h
  ring : ∀ i, ∃ c : Path (B.pants (0, SeifertBlocks.ring i 0 0)) x₀,
    FundamentalGroup.fundamentalGroupMulEquivOfPath c
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (B.ringLoop i))) = x i
  lift : ∀ (G : Type) [Group G] (H : G) (X : Fin 3 → G),
    (∀ i, Commute H (X i) ∧ X i ^ β i * H ^ α i = 1) → X 0 * X 1 * X 2 = 1 →
      ∃ φ : FundamentalGroup M x₀ →* G, φ h = H ∧ ∀ i, φ (x i) = X i

namespace IsPresentation

/-- The class of a flat connection, read off from its holonomy. -/
theorem hasFibreData_iff (P : B.IsPresentation x₀ h x)
    {A : Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)} (hτ : Gauge.IsTransport A τ)
    (d : ℕ × (Fin 3 → ℕ)) :
    B.HasFibreData A d ↔
      specialUnitaryToQuaternion (τ.holonomyHom x₀ h) = (((-1) ^ d.1 : ℝ) : ℍ[ℝ]) ∧
      ∀ i, (specialUnitaryToQuaternion (τ.holonomyHom x₀ (x i))).re =
        halfTrace (fun i => (β i).toNat) (fun i => -α i) d.2 i := by
  have hfib : ∀ z (hz : z ∈ domain),
      ((τ.toFun (B.fibreLoop hz) : Matrix (Fin 2) (Fin 2) ℂ) = (-1) ^ d.1 ↔
        specialUnitaryToQuaternion (τ.holonomyHom x₀ h) = (((-1) ^ d.1 : ℝ) : ℍ[ℝ])) := by
    intro z hz
    obtain ⟨c, hc⟩ := P.fibre z hz
    obtain ⟨g, hg⟩ := τ.exists_holonomyHom_eq_conj c (B.fibreLoop hz)
    rw [← hc, hg, Gauge.specialUnitaryToQuaternion_conj_inv_eq_iff,
      Gauge.coe_eq_neg_one_pow_iff]
  have hring : ∀ i, (specialUnitaryToQuaternion (τ.holonomyHom x₀ (x i))).re =
      (specialUnitaryToQuaternion (τ.toFun (B.ringLoop i))).re := fun i => by
    obtain ⟨c, hc⟩ := P.ring i
    obtain ⟨g, hg⟩ := τ.exists_holonomyHom_eq_conj c (B.ringLoop i)
    rw [← hc, hg, Gauge.re_specialUnitaryToQuaternion_conj_inv]
  constructor
  · rintro ⟨τ', hτ', h1, h2⟩
    obtain rfl := hτ'.unique hA hτ
    refine ⟨(hfib _ (ring_mem_domain 0 0 0)).1 (h1 _ _), fun i => ?_⟩
    have h3 := h2 i
    rw [Gauge.trace_eq_two_mul_re, Complex.ofReal_inj] at h3
    rw [hring]
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨τ, hτ, fun z hz => (hfib z hz).2 h1, fun i => ?_⟩
    rw [Gauge.trace_eq_two_mul_re, ← hring, h2]

/-- A homomorphism under which the first two circles commute has commutative image. -/
theorem commute_map (P : B.IsPresentation x₀ h x) {G : Type*} [Group G]
    (φ : FundamentalGroup M x₀ →* G) (h01 : Commute (φ (x 0)) (φ (x 1)))
    (u w : FundamentalGroup M x₀) : Commute (φ u) (φ w) := by
  have h2 : φ (x 2) = (φ (x 0) * φ (x 1))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, ← map_mul, P.prod_eq_one, map_one])
  have hh : ∀ i, Commute (φ h) (φ (x i)) := fun i => (P.relation i).1.map φ
  have hxx : ∀ i j, Commute (φ (x i)) (φ (x j)) := by
    have h02 : Commute (φ (x 0)) (φ (x 2)) := by
      rw [h2]; exact ((Commute.refl _).mul_right h01).inv_right
    have h12 : Commute (φ (x 1)) (φ (x 2)) := by
      rw [h2]; exact (h01.symm.mul_right (Commute.refl _)).inv_right
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact Commute.refl _ | exact h01 | exact h01.symm | exact h02 | exact h02.symm |
        exact h12 | exact h12.symm
  have hgen : ∀ g ∈ insert h (Set.range x), ∀ w, Commute (φ g) (φ w) := by
    intro g hg w
    have hw : w ∈ Subgroup.closure (insert h (Set.range x)) := by rw [P.closure_eq_top]; trivial
    induction hw using Subgroup.closure_induction with
    | mem y hy =>
      rcases hg with rfl | ⟨i, rfl⟩ <;> rcases hy with rfl | ⟨j, rfl⟩
      · exact Commute.refl _
      · exact hh j
      · exact (hh i).symm
      · exact hxx i j
    | one => rw [map_one]; exact Commute.one_right _
    | mul y z _ _ hy hz => rw [map_mul]; exact hy.mul_right hz
    | inv y _ hy => rw [map_inv]; exact hy.inv_right
  have hu : u ∈ Subgroup.closure (insert h (Set.range x)) := by rw [P.closure_eq_top]; trivial
  induction hu using Subgroup.closure_induction with
  | mem y hy => exact hgen y hy w
  | one => rw [map_one]; exact Commute.one_left _
  | mul y z _ _ hy hz => rw [map_mul]; exact hy.mul_left hz
  | inv y _ hy => rw [map_inv]; exact hy.inv_left

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

omit [T2Space M] [CompactSpace M] in
/-- An irreducible connection has noncommuting first two circles. -/
theorem not_commute (P : B.IsPresentation x₀ h x)
    {A : Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    (hi : A.IsIrreducible) {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)}
    (hτ : Gauge.IsTransport A τ) :
    ¬ Commute (τ.holonomyHom x₀ (x 0)) (τ.holonomyHom x₀ (x 1)) := by
  have : PathConnectedSpace M := Gauge.pathConnectedSpace_of_boundaryless (I := 𝓡 3)
  obtain ⟨γ, δ, hne⟩ := (hτ.isIrreducible_iff hA x₀).1 hi
  exact fun hc => hne (P.commute_map _ hc γ δ)

omit [T2Space M] in
/-- Every irreducible flat connection has a class. -/
theorem exists_mem_classes (P : B.IsPresentation x₀ h x) (hβ : ∀ i, 0 < β i)
    (A : Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)) (hA : A.IsFlat)
    (hi : A.IsIrreducible) :
    ∃ d ∈ classes (fun i => (β i).toNat) (fun i => -α i), B.HasFibreData A d := by
  obtain ⟨τ, hτ⟩ := Gauge.exists_isTransport A hA
  set f := specialUnitaryToQuaternion
  set ρ := τ.holonomyHom x₀
  have hnc : ¬ Commute (f (ρ (x 0))) (f (ρ (x 1))) := fun hc => P.not_commute hA hi hτ
    (Gauge.injective_specialUnitaryToQuaternion
      ((map_mul f _ _).trans (hc.eq.trans (map_mul f _ _).symm)))
  have hn : ∀ u, Quaternion.normSq (f u) = 1 := Gauge.normSq_specialUnitaryToQuaternion
  have hcomm : ∀ i, Commute (f (ρ h)) (f (ρ (x i))) := fun i => ((P.relation i).1.map ρ).map f
  obtain ⟨m, hm, hH⟩ : ∃ m : ℕ, m ≤ 1 ∧ f (ρ h) = (((-1) ^ m : ℝ) : ℍ[ℝ]) := by
    rcases Quaternion.eq_one_or_neg_one_of_commute (hn _) hnc (hcomm 0) (hcomm 1) with e | e
    · exact ⟨0, zero_le_one, by rw [e]; simp⟩
    · exact ⟨1, le_rfl, by rw [e]; simp⟩
  have hang : ∀ i, ∃ v : ℕ, 0 < v ∧ v < (β i).toNat ∧ v % 2 = m ∧
      (f (ρ (x i))).re = Real.cos (Real.pi * v * (-α i : ℤ) / (β i).toNat) := by
    intro i
    have hp : ((β i).toNat : ℤ) = β i := Int.toNat_of_nonneg (hβ i).le
    have hp0 : (β i).toNat ≠ 0 := by have := hβ i; omega
    have hrel : f (ρ (x i)) ^ (β i).toNat = (-1) ^ ((m : ℤ) * -α i) := by
      have h1 := congrArg (fun u => f (ρ u)) (P.relation i).2
      simp only [map_mul, map_zpow, map_one, f] at h1
      rw [show specialUnitaryToQuaternion (ρ h) = (-1) ^ (m : ℤ) by rw [hH]; simp, ← hp,
        zpow_natCast, ← zpow_mul] at h1
      rw [eq_inv_of_mul_eq_one_left h1, ← zpow_neg, mul_neg]
    obtain ⟨k, hk, hpar, hre⟩ := Quaternion.exists_re_eq_cos_of_pow_eq (hn _) hp0 hrel
    have hnot : ∀ c : ℝ, (c = 1 ∨ c = -1) → (f (ρ (x i))).re = c → False := by
      intro c hc hrc
      have hreal : f (ρ (x i)) = (c : ℍ[ℝ]) := by
        have h2 := hn (ρ (x i))
        rw [Quaternion.normSq_def', hrc] at h2
        have hc2 : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
        apply Quaternion.ext <;> simp [hrc] <;>
          nlinarith [sq_nonneg (f (ρ (x i))).imI, sq_nonneg (f (ρ (x i))).imJ,
            sq_nonneg (f (ρ (x i))).imK]
      have hc' : ∀ u, Commute (f (ρ (x i))) u := fun u => by
        rw [hreal]; exact Quaternion.coe_commutes c u
      fin_cases i
      · exact hnc (hc' _)
      · exact hnc (hc' _).symm
      · have h012 : f (ρ (x 0)) * f (ρ (x 1)) * f (ρ (x 2)) = 1 := by
          rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, P.prod_eq_one, map_one, map_one]
        have hu : f (ρ (x 2)) ≠ 0 := fun h0 => by simp [h0] at h012
        have h01 : f (ρ (x 0)) * f (ρ (x 1)) = ((c⁻¹ : ℝ) : ℍ[ℝ]) := by
          rw [Quaternion.coe_inv]
          exact eq_inv_of_mul_eq_one_left (hreal ▸ h012)
        refine hnc ?_
        have hx0 : f (ρ (x 0)) ≠ 0 := fun h0 => by simp [h0] at h012
        have h1 : f (ρ (x 1)) = (f (ρ (x 0)))⁻¹ * ((c⁻¹ : ℝ) : ℍ[ℝ]) := by
          rw [← h01, inv_mul_cancel_left₀ hx0]
        rw [h1]
        exact (Commute.refl _).inv_right₀.mul_right (Quaternion.coe_commutes _ _).symm
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => hnot 1 (Or.inl rfl) (by simp [hre, h0])
    have hkp : k < (β i).toNat := lt_of_le_of_ne hk fun h0 => hnot (-1) (Or.inr rfl) (by
      rw [hre, h0, show ((β i).toNat : ℝ) * Real.pi / (β i).toNat = Real.pi by
        field_simp, Real.cos_pi])
    obtain ⟨v, h1, h2, h3, h4⟩ := Gauge.SeifertLeadingTerm.exists_cos_eq
      (q := -α i) (hp.symm ▸ (B.isCoprime i).neg_left) hm hk0 hkp
      (by rw [Int.even_coe_nat]; exact hpar)
    exact ⟨v, h1, h2, h3, hre.trans h4.symm⟩
  choose v hv0 hvp hvm hvre using hang
  refine ⟨(m, v), Gauge.SeifertLeadingTerm.mem_classes.2
    ⟨hm, fun i => ⟨hv0 i, hvp i, hvm i⟩, ?_⟩, (P.hasFibreData_iff hA hτ _).2 ⟨hH, hvre⟩⟩
  have hlt := (Quaternion.exists_triple_iff_triangle_lt (Or.inl rfl)
    (a := (f (ρ (x 0))).re) (b := (f (ρ (x 1))).re) (c := (f (ρ (x 2))).re) (ε := 1)
    (sq_re_le_one (hn _)) (sq_re_le_one (hn _))).1
      ⟨_, _, _, hn _, hn _, hn _, rfl, rfl, rfl, by
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, P.prod_eq_one, map_one, map_one,
          Quaternion.coe_one], hnc⟩
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, halfTrace]
  rw [← hvre 0, ← hvre 1, ← hvre 2]
  linarith
where
  sq_re_le_one {X : ℍ[ℝ]} (hX : Quaternion.normSq X = 1) : X.re ^ 2 ≤ 1 := by
    rw [Quaternion.normSq_def'] at hX
    nlinarith

omit [T2Space M] in
/-- The class determines an irreducible flat connection up to gauge. -/
theorem gaugeEquivalent (P : B.IsPresentation x₀ h x) (hβ : ∀ i, 0 < β i)
    {A A' : Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    (hi : A.IsIrreducible) (hA' : A'.IsFlat) {d : ℕ × (Fin 3 → ℕ)}
    (hd : B.HasFibreData A d) (hd' : B.HasFibreData A' d) : Gauge.GaugeEquivalent A A' := by
  have : PathConnectedSpace M := Gauge.pathConnectedSpace_of_boundaryless (I := 𝓡 3)
  obtain ⟨τ, hτ⟩ := Gauge.exists_isTransport A hA
  obtain ⟨τ', hτ'⟩ := Gauge.exists_isTransport A' hA'
  obtain ⟨h1, h2⟩ := (P.hasFibreData_iff hA hτ d).1 hd
  obtain ⟨h1', h2'⟩ := (P.hasFibreData_iff hA' hτ' d).1 hd'
  have hh : τ.holonomyHom x₀ h = τ'.holonomyHom x₀ h :=
    Gauge.injective_specialUnitaryToQuaternion (h1.trans h1'.symm)
  have hrel : ∀ i, Commute h (x i) ∧ x i ^ (β i).toNat * h ^ α i = 1 := fun i =>
    ⟨(P.relation i).1, by
      rw [← zpow_natCast, Int.toNat_of_nonneg (hβ i).le]; exact (P.relation i).2⟩
  have hgen : Subgroup.closure {h, x 0, x 1, x 2} = ⊤ := top_unique <| by
    rw [← P.closure_eq_top]
    refine Subgroup.closure_mono (Set.insert_subset (Set.mem_insert _ _) ?_)
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp
  obtain ⟨g, hg⟩ := Gauge.exists_conj_of_re_eq (φ := τ.holonomyHom x₀)
    (ψ := τ'.holonomyHom x₀) hgen
    (L := [((β 0).toNat, α 0), ((β 1).toNat, α 1), ((β 2).toNat, α 2)]) (b := 0)
    (.cons (hrel 0) (.cons (hrel 1) (.cons (hrel 2) .nil)))
    (by rw [← mul_assoc, P.prod_eq_one, zpow_zero])
    ⟨_, _, P.not_commute hA hi hτ⟩
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro u (rfl | rfl | rfl | rfl)
      · rw [hh]
      all_goals rw [h2, h2'])
    hh
  exact (hτ.gaugeEquivalent_iff hA hA' hτ' x₀).2 ⟨g⁻¹, fun γ => by rw [hg γ, inv_inv]⟩

omit [T2Space M] in
/-- Gauge equivalent connections have the same class. -/
theorem class_unique (P : B.IsPresentation x₀ h x) (hβ : ∀ i, 0 < β i)
    {A A' : Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    (hA' : A'.IsFlat) (he : Gauge.GaugeEquivalent A A') {d d' : ℕ × (Fin 3 → ℕ)}
    (hdc : d ∈ classes (fun i => (β i).toNat) (fun i => -α i))
    (hdc' : d' ∈ classes (fun i => (β i).toNat) (fun i => -α i))
    (hd : B.HasFibreData A d) (hd' : B.HasFibreData A' d') : d = d' := by
  have : PathConnectedSpace M := Gauge.pathConnectedSpace_of_boundaryless (I := 𝓡 3)
  obtain ⟨τ, hτ⟩ := Gauge.exists_isTransport A hA
  obtain ⟨τ', hτ'⟩ := Gauge.exists_isTransport A' hA'
  obtain ⟨c, hc⟩ := (hτ.gaugeEquivalent_iff hA hA' hτ' x₀).1 he
  obtain ⟨h1, h2⟩ := (P.hasFibreData_iff hA hτ d).1 hd
  obtain ⟨h1', h2'⟩ := (P.hasFibreData_iff hA' hτ' d').1 hd'
  have hre : ∀ u, (specialUnitaryToQuaternion (τ'.holonomyHom x₀ u)).re =
      (specialUnitaryToQuaternion (τ.holonomyHom x₀ u)).re := fun u => by
    rw [hc u]
    simpa using Gauge.re_specialUnitaryToQuaternion_conj c⁻¹ (τ.holonomyHom x₀ u)
  obtain ⟨hm, hv, -⟩ := Gauge.SeifertLeadingTerm.mem_classes.1 hdc
  obtain ⟨hm', hv', -⟩ := Gauge.SeifertLeadingTerm.mem_classes.1 hdc'
  have hmm : d.1 = d'.1 := by
    have h3 := hre h
    rw [h1, h1', Quaternion.re_coe, Quaternion.re_coe] at h3
    interval_cases hd1 : d.1 <;> interval_cases hd2 : d'.1 <;>
      first | rfl | norm_num at h3
  refine Prod.ext hmm (funext fun i => ?_)
  refine Gauge.SeifertLeadingTerm.eq_of_cos_eq (p := (β i).toNat) (q := -α i)
    ((Int.toNat_of_nonneg (hβ i).le).symm ▸ (B.isCoprime i).neg_left)
    ⟨(hv i).1, (hv i).2.1⟩ ⟨(hv' i).1, (hv' i).2.1⟩ ((hv i).2.2.trans (hmm ▸ (hv' i).2.2.symm)) ?_
  have h3 := hre (x i)
  rw [h2, h2'] at h3
  exact h3.symm

/-- Every class is the class of an irreducible flat connection. -/
theorem exists_connection (P : B.IsPresentation x₀ h x) (hβ : ∀ i, 0 < β i)
    {d : ℕ × (Fin 3 → ℕ)} (hd : d ∈ classes (fun i => (β i).toNat) (fun i => -α i)) :
    ∃ A : Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat ∧ A.IsIrreducible ∧ B.HasFibreData A d := by
  have : PathConnectedSpace M := Gauge.pathConnectedSpace_of_boundaryless (I := 𝓡 3)
  obtain ⟨-, hv, htri⟩ := Gauge.SeifertLeadingTerm.mem_classes.1 hd
  simp only [Fin.sum_univ_three, Fin.prod_univ_three] at htri
  have hrel : ∀ (i : Fin 3) (X : ℍ[ℝ]), Quaternion.normSq X = 1 →
      X.re = halfTrace (fun i => (β i).toNat) (fun i => -α i) d.2 i →
      X ^ (β i).toNat * (((-1) ^ d.1 : ℝ) : ℍ[ℝ]) ^ α i = 1 := fun i X hX hre =>
    Gauge.SeifertLeadingTerm.pow_mul_zpow_eq_one hX (by have := hβ i; omega) (hv i).2.2 hre
  obtain ⟨φ, hnc, hH, h0, h1, h2⟩ := Gauge.exists_representation_of_triangle_lt
    (y₀ := ((β 0).toNat, α 0)) (y₁ := ((β 1).toNat, α 1)) (y₂ := ((β 2).toNat, α 2)) (b := 0)
    (h := h) (x₀ := x 0) (x₁ := x 1) (x₂ := x 2)
    (a := halfTrace _ _ d.2 0) (c := halfTrace _ _ d.2 1) (d := halfTrace _ _ d.2 2)
    (fun H Xs hXs hprod => by
      obtain ⟨X₀, _, h0, hr0, rfl⟩ := List.forall₂_cons_right_iff.1 hXs
      obtain ⟨X₁, _, h1, hr1, rfl⟩ := List.forall₂_cons_right_iff.1 hr0
      obtain ⟨X₂, _, h2, hr2, rfl⟩ := List.forall₂_cons_right_iff.1 hr1
      obtain rfl := List.forall₂_nil_right_iff.1 hr2
      simp only [List.prod_cons, List.prod_nil, mul_one, zpow_zero, ← mul_assoc] at hprod
      obtain ⟨φ, hφh, hφx⟩ := P.lift _ H ![X₀, X₁, X₂] (fun i => by
        have hz : ∀ (j : Fin 3) (X : specialUnitaryGroup (Fin 2) ℂ),
            X ^ β j = X ^ (β j).toNat := fun j X => by
          rw [← zpow_natCast, Int.toNat_of_nonneg (hβ j).le]
        rw [hz]
        fin_cases i
        · exact h0
        · exact h1
        · exact h2) (by simpa using hprod)
      exact ⟨φ, hφh, by simp [hφx]⟩)
    (neg_one_pow_eq_or ℝ d.1) (Real.cos_sq_le_one _) (Real.cos_sq_le_one _)
    (hrel 0) (hrel 1) (hrel 2) (by rw [zpow_zero, one_mul]; linarith)
  obtain ⟨A, τ, hA, hτ, hhol⟩ := Gauge.exists_isFlat_holonomyHom_eq (I := 𝓡 3)
    (by rw [finrank_euclideanSpace_fin]; norm_num) x₀ φ
  refine ⟨A, hA, (hτ.isIrreducible_iff hA x₀).2 ⟨x 0, x 1, by rw [hhol]; exact hnc⟩,
    (P.hasFibreData_iff hA hτ d).2 ⟨by rw [hhol]; exact hH, fun i => ?_⟩⟩
  rw [hhol]
  fin_cases i <;> assumption

end IsPresentation

end Manifold3.SeifertBlocks
