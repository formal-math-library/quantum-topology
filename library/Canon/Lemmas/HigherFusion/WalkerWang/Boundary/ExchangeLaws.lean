/-
Intertwining and naturality of the exchange of sectors.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.SectorIsometry
import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-!
# The laws of the exchange

An exchange does not depend on the transporters. A transporter into a cone stays one when it is
multiplied by a unitary that commutes with the outside of the cone, and such unitaries span the
commutant of the outside. So the transported first sector fixes this commutant, in which the
transported intertwiners of the second sectors lie, and the exchange is natural. It intertwines,
as every observable of a finite volume lies outside two cones that are pushed far enough and a
sector is unitarily implemented on the algebra of each cone.

## Main definitions

* `HigherFusion.WalkerWang.outsideElements`: what a transporter into a cone commutes past.

## Main results

* `HigherFusion.WalkerWang.IsExchange.intertwines`
* `HigherFusion.WalkerWang.IsExchange.natural`
* `HigherFusion.WalkerWang.IsExchange.natural_comp`
-/

open Quantum.Lattice

namespace HigherFusion.WalkerWang

namespace Cone

variable {θ₀ : ℝ}

/-- Pushed far enough a cone misses a given site. -/
theorem exists_notMem_push (C : Cone θ₀) (s : Site) : ∃ N, ∀ t, N ≤ t → s ∉ (C.push t).sites := by
  set m : ℝ := (C.start + C.finish) / 2 with hm
  set al : ℝ := (C.finish - C.start) / 2 with hal
  have hpi := Real.pi_pos
  have hal0 : 0 < al := by linarith [C.start_lt_finish]
  have halπ : al < Real.pi := by linarith [C.lt_start, C.finish_lt]
  have hκ : 0 < 1 + Real.cos al := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hal0.le le_rfl halπ
    rw [Real.cos_pi] at this
    linarith
  set D : ℝ := |((basePoint s).1 : ℝ) - C.apex.1| + |((basePoint s).2.1 : ℝ) - C.apex.2| with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨max 1 (2 * D / (1 + Real.cos al) + D + 1), fun t ht => ?_⟩
  rintro ⟨u, ⟨hu₁, hu₂⟩, r, hr, hx, hy⟩
  change C.start < u at hu₁
  change u < C.finish at hu₂
  simp only [push, ← hm] at hx hy
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have hd : 0 ≤ 2 * D / (1 + Real.cos al) := by positivity
  have ht2 : 2 * D / (1 + Real.cos al) + D + 1 ≤ t := le_trans (le_max_right _ _) ht
  have hc : Real.cos al < Real.cos (u - m) := by
    rw [← Real.cos_abs (u - m)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) halπ.le
      (abs_lt.2 ⟨by linarith, by linarith⟩)
  set p : ℝ := ((basePoint s).1 : ℝ) - C.apex.1
  set q : ℝ := ((basePoint s).2.1 : ℝ) - C.apex.2
  have h1 : p * Real.cos m + q * Real.sin m = t + r * Real.cos (u - m) := by
    have hp : p = t * Real.cos m + r * Real.cos u := by simp only [p, hx]; ring
    have hq : q = t * Real.sin m + r * Real.sin u := by simp only [q, hy]; ring
    rw [Real.cos_sub, hp, hq]
    linear_combination t * Real.sin_sq_add_cos_sq m
  have h2 : p * Real.cos m + q * Real.sin m ≤ D := by
    have e1 : p * Real.cos m ≤ |p| := le_trans (le_abs_self _)
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one m))
    have e2 : q * Real.sin m ≤ |q| := le_trans (le_abs_self _)
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one m))
    linarith
  have h3 : r ≤ D + t := by
    have hs := Real.sin_sq_add_cos_sq u
    have hr2 : r = (p - t * Real.cos m) * Real.cos u + (q - t * Real.sin m) * Real.sin u := by
      simp only [p, q, hx, hy]
      linear_combination (-r) * hs
    have e1 : p * Real.cos u ≤ |p| := le_trans (le_abs_self _)
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one u))
    have e2 : q * Real.sin u ≤ |q| := le_trans (le_abs_self _)
      (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one u))
    have e3 : -(t * (Real.cos m * Real.cos u + Real.sin m * Real.sin u)) ≤ t := by
      rw [← Real.cos_sub]
      nlinarith [Real.neg_one_le_cos (m - u)]
    linarith
  have h4 : r * Real.cos al < r * Real.cos (u - m) := mul_lt_mul_of_pos_left hc hr
  have h5 : t * (1 + Real.cos al) ≤ 2 * D := by
    rcases le_or_gt 0 (Real.cos al) with h | h
    · nlinarith [mul_nonneg hr.le h, Real.cos_le_one al]
    · nlinarith [mul_le_mul_of_nonpos_right h3 h.le]
  rw [mul_comm, ← le_div_iff₀' hκ] at h5
  linarith

/-- Pushed far enough a cone misses a given finite set of sites. -/
theorem exists_disjoint_push (C : Cone θ₀) (X : Finset Site) :
    ∃ N, ∀ t, N ≤ t → Disjoint (X : Set Site) (C.push t).sites := by
  choose N hN using C.exists_notMem_push
  refine ⟨∑ s ∈ X, |N s|, fun t ht => Set.disjoint_left.2 fun s hs => hN s t ?_⟩
  exact ((le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (N i)) hs)).trans ht

/-- For either orientation some cone comes after another. -/
theorem exists_comesAfter (θ₀ : ℝ) (ccw : Bool) : ∃ C C' : Cone θ₀, C.ComesAfter ccw C' := by
  have := Real.pi_pos
  let E : Cone θ₀ := ⟨(0, 0), θ₀ + Real.pi / 4, θ₀ + Real.pi / 2,
    by linarith, by linarith, by linarith⟩
  let E' : Cone θ₀ := ⟨(0, 0), θ₀ + Real.pi, θ₀ + 3 * Real.pi / 2,
    by linarith, by linarith, by linarith⟩
  have h : E.finish < E'.start := show θ₀ + Real.pi / 2 < θ₀ + Real.pi by linarith
  cases ccw
  · exact ⟨E, E', rfl, h⟩
  · exact ⟨E', E, rfl, h⟩

end Cone

variable {M : Type} [Fintype M] [DecidableEq M] {T : FusionTheory M} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset Site, VolumeOp (localDim T) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (localDim T) ι}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {θ₀ : ℝ}
  {ρ σ τ r : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀}

variable (hι π) in
/-- What a transporter into the cone `C` commutes past: the observables outside the cone and the
algebras of the cones that are disjoint from it. -/
def outsideElements (C : Cone θ₀) : Set (auxiliaryAlgebra hι π θ₀) :=
  {x | (∃ a ∈ hι.regionAlgebra C.sitesᶜ, (x : H →L[ℂ] H) = π a) ∨
    ∃ D : Cone θ₀, Disjoint D.sites C.sites ∧ (x : H →L[ℂ] H) ∈ regionVonNeumann hι π D.sites}

/-- A transporter intertwines the sector with the elements outside the cone. -/
theorem IsTransporter.apply_mul {C : Cone θ₀} {u x : auxiliaryAlgebra hι π θ₀}
    (hu : IsTransporter hι π ρ C u) (hx : x ∈ outsideElements hι π C) : u * ρ x = x * u := by
  rcases hx with ⟨a, ha, hxa⟩ | ⟨D, hD, hxD⟩
  · exact hu.2.1 x a ha hxa
  · exact hu.2.2 D hD x hxD

/-- The adjoint of a transporter intertwines the other way. -/
theorem IsTransporter.apply_star {C : Cone θ₀} {u x : auxiliaryAlgebra hι π θ₀}
    (hu : IsTransporter hι π ρ C u) (hx : x ∈ outsideElements hι π C) :
    star u * x = ρ x * star u := by
  calc star u * x = star u * (x * u) * star u := by
        rw [mul_assoc (star u), mul_assoc x, Unitary.mul_star_self_of_mem hu.1, mul_one]
    _ = ρ x * star u := by
        rw [← hu.apply_mul hx, ← mul_assoc, Unitary.star_mul_self_of_mem hu.1, one_mul]

/-- A transporter times a unitary that commutes with the outside of the cone is a transporter. -/
theorem IsTransporter.mul_left {C : Cone θ₀} {v y : auxiliaryAlgebra hι π θ₀}
    (hv : IsTransporter hι π σ C v) (hy : y ∈ unitary (auxiliaryAlgebra hι π θ₀))
    (hc : ∀ x ∈ outsideElements hι π C, x * y = y * x) : IsTransporter hι π σ C (y * v) := by
  have key : ∀ x ∈ outsideElements hι π C, y * v * σ x = x * (y * v) := fun x hx => by
    rw [mul_assoc, hv.apply_mul hx, ← mul_assoc, ← hc x hx, mul_assoc]
  exact ⟨mul_mem hy hv.1, fun x a ha hx => key x (Or.inl ⟨a, ha, hx⟩),
    fun D hD x hx => key x (Or.inr ⟨D, hD, hx⟩)⟩

/-- The elements outside a cone are closed under adjoints. -/
theorem star_mem_outsideElements {C : Cone θ₀} {x : auxiliaryAlgebra hι π θ₀}
    (hx : x ∈ outsideElements hι π C) : star x ∈ outsideElements hι π C := by
  rcases hx with ⟨a, ha, hxa⟩ | ⟨D, hD, hxD⟩
  · refine Or.inl ⟨star a, star_mem ha, ?_⟩
    change star (x : H →L[ℂ] H) = _
    rw [hxa, map_star]
  · refine Or.inr ⟨D, hD, ?_⟩
    change star (x : H →L[ℂ] H) ∈ _
    exact star_mem hxD

/-- An element that commutes with the outside of a cone is in its centraliser. -/
theorem mem_centralizer_outside {C : Cone θ₀} {z : auxiliaryAlgebra hι π θ₀}
    (h : ∀ x ∈ outsideElements hι π C, x * z = z * x) :
    z ∈ StarSubalgebra.centralizer ℂ (outsideElements hι π C) :=
  (StarSubalgebra.mem_centralizer_iff ℂ).2 fun x hx => ⟨h x hx, h _ (star_mem_outsideElements hx)⟩

/-- The transported first sector of an exchange fixes what commutes with the outside of the cone
of the second. -/
theorem IsExchange.fixes {ccw : Bool} {ε : auxiliaryAlgebra hι π θ₀}
    (h : IsExchange hι π ccw ρ σ ε) (C C' : Cone θ₀) (hC : C.ComesAfter ccw C') :
    ∃ N, ∀ t, N ≤ t → ∀ u, IsTransporter hι π ρ (C.push t) u →
      ∀ z, (∀ x ∈ outsideElements hι π (C'.push t), x * z = z * x) → u * ρ z = z * u := by
  obtain ⟨N, hN⟩ := h.2.2 C C' hC
  refine ⟨N, fun t ht u hu z hz => ?_⟩
  obtain ⟨v, hv⟩ := h.2.1.transportable (C'.push t)
  have hunit : ∀ y ∈ unitary (auxiliaryAlgebra hι π θ₀),
      (∀ x ∈ outsideElements hι π (C'.push t), x * y = y * x) → u * ρ y = y * u := by
    intro y hy hyc
    have e := (hN t ht u v hu hv).symm.trans (hN t ht u (y * v) hu (hv.mul_left hy hyc))
    have hσ := Unitary.map_mem σ hu.1
    have hρ := Unitary.map_mem ρ hv.1
    have e2 := congrArg (fun w => y * (v * (σ u * w * star (ρ v)))) e
    simp only [star_mul, map_mul, mul_assoc] at e2
    simp only [Unitary.mul_star_self_of_mem hρ, mul_one] at e2
    simp only [← mul_assoc (σ u), Unitary.mul_star_self_of_mem hσ, one_mul] at e2
    simp only [← mul_assoc v, Unitary.mul_star_self_of_mem hv.1, one_mul] at e2
    simp only [← mul_assoc y, Unitary.mul_star_self_of_mem hy, one_mul] at e2
    exact e2.symm
  let _ : CStarAlgebra (auxiliaryAlgebra hι π θ₀) :=
    have : IsClosed (auxiliaryAlgebra hι π θ₀ : Set (H →L[ℂ] H)) :=
      StarSubalgebra.isClosed_topologicalClosure _
    StarSubalgebra.cstarAlgebra _
  set K := StarSubalgebra.centralizer ℂ (outsideElements hι π (C'.push t)) with hK
  let _ : CStarAlgebra K :=
    have : IsClosed (K : Set (auxiliaryAlgebra hι π θ₀)) := by
      rw [hK, StarSubalgebra.coe_centralizer]
      exact Set.isClosed_centralizer _
    StarSubalgebra.cstarAlgebra _
  obtain ⟨w, c, hw, -⟩ := CStarAlgebra.exists_sum_four_unitary
    (⟨z, mem_centralizer_outside hz⟩ : K)
  have hz' : z = ∑ i, c i • ((w i : K) : auxiliaryAlgebra hι π θ₀) := by
    simpa using congrArg Subtype.val hw
  rw [hz', map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, mul_smul_comm, smul_mul_assoc, hunit _ ?_ ?_]
  · exact Unitary.mem_iff.2 ⟨congrArg Subtype.val (Unitary.coe_star_mul_self (w i)),
      congrArg Subtype.val (Unitary.coe_mul_star_self (w i))⟩
  · exact fun x hx => ((StarSubalgebra.mem_centralizer_iff ℂ).1 (w i : K).2 x hx).1

/-- An exchange is unitary. -/
theorem IsExchange.mem_unitary {ccw : Bool} {ε : auxiliaryAlgebra hι π θ₀}
    (h : IsExchange hι π ccw ρ σ ε) : ε ∈ unitary (auxiliaryAlgebra hι π θ₀) := by
  obtain ⟨C, C', hC⟩ := Cone.exists_comesAfter θ₀ ccw
  obtain ⟨N, hN⟩ := h.2.2 C C' hC
  obtain ⟨u, hu⟩ := h.1.transportable (C.push N)
  obtain ⟨v, hv⟩ := h.2.1.transportable (C'.push N)
  rw [hN N le_rfl u v hu hv]
  exact mul_mem (mul_mem (mul_mem (Unitary.star_mem (Unitary.map_mem σ hu.1))
    (Unitary.star_mem hv.1)) hu.1) (Unitary.map_mem ρ hv.1)

/-- An exchange `ε` intertwines `ρσ` with `σρ`. -/
theorem IsExchange.intertwines {ccw : Bool} {ε : auxiliaryAlgebra hι π θ₀}
    (h : IsExchange hι π ccw ρ σ ε) : IsIntertwiner hι π (ρ.comp σ) (σ.comp ρ) ε := by
  let _ : CStarAlgebra (auxiliaryAlgebra hι π θ₀) :=
    have : IsClosed (auxiliaryAlgebra hι π θ₀ : Set (H →L[ℂ] H)) :=
      StarSubalgebra.isClosed_topologicalClosure _
    StarSubalgebra.cstarAlgebra _
  have hcont : ∀ φ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀, Continuous φ :=
    fun φ => AddMonoidHomClass.continuous_of_bound φ 1 fun a => by
      simpa using NonUnitalStarAlgHom.norm_apply_le φ a
  have hclosed : IsClosed {x | ε * ρ.comp σ x = σ.comp ρ x * ε} :=
    isClosed_eq (continuous_const.mul (hcont _)) ((hcont _).mul continuous_const)
  obtain ⟨C, C', hC⟩ := Cone.exists_comesAfter θ₀ ccw
  obtain ⟨N, hN⟩ := h.2.2 C C' hC
  set j : A → auxiliaryAlgebra hι π θ₀ := fun a => ⟨π a, apply_mem_auxiliaryAlgebra hι π θ₀ a⟩
  have hobs : ∀ a : A, ε * ρ.comp σ (j a) = σ.comp ρ (j a) * ε := by
    have hπ : Continuous j := Continuous.subtype_mk (AddMonoidHomClass.continuous_of_bound π 1
      fun a => by simpa using NonUnitalStarAlgHom.norm_apply_le π a) _
    intro a
    refine closure_minimal ?_ (hclosed.preimage hπ) (hι.dense a)
    intro b hb
    obtain ⟨X, x, rfl⟩ := Set.mem_iUnion.1 hb
    obtain ⟨N₁, hN₁⟩ := C.exists_disjoint_push X
    obtain ⟨N₂, hN₂⟩ := C'.exists_disjoint_push X
    set t := max N (max N₁ N₂) with ht
    obtain ⟨u, hu⟩ := h.1.transportable (C.push t)
    obtain ⟨v, hv⟩ := h.2.1.transportable (C'.push t)
    have hx : ∀ D : Cone θ₀, Disjoint (X : Set Site) D.sites →
        j (ι X x) ∈ outsideElements hι π D := fun D hD =>
      Or.inl ⟨_, apply_mem_regionAlgebra hι X hD.subset_compl_right x, rfl⟩
    have hu' := hx _ (hN₁ t ((le_max_left _ _).trans (le_max_right _ _)))
    have hv' := hx _ (hN₂ t ((le_max_right _ _).trans (le_max_right _ _)))
    change ε * ρ (σ (j (ι X x))) = σ (ρ (j (ι X x))) * ε
    generalize j (ι X x) = y at hu' hv'
    rw [hN t (le_max_left _ _) u v hu hv]
    calc star (σ u) * star v * u * ρ v * ρ (σ y)
        = star (σ u) * (star v * (u * ρ y)) * ρ v := by
          rw [mul_assoc _ (ρ v), ← map_mul, hv.apply_mul hv', map_mul]
          simp only [mul_assoc]
      _ = star (σ u) * (σ y * star v) * u * ρ v := by
          rw [hu.apply_mul hu', ← mul_assoc (star v), hv.apply_star hv']
          simp only [mul_assoc]
      _ = σ (ρ y) * (star (σ u) * star v * u * ρ v) := by
          rw [← mul_assoc (star (σ u)) (σ y), ← map_star, ← map_mul, hu.apply_star hu', map_mul]
          simp only [mul_assoc]
  refine fun x => closure_minimal ?_ hclosed (dense_cone x)
  rintro y ⟨D, hy⟩
  obtain ⟨D', hD⟩ := D.exists_disjoint
  obtain ⟨p, hp⟩ := h.1.transportable D'
  obtain ⟨q, hq⟩ := h.2.1.transportable D'
  set P := p * ρ q with hP
  set Q := q * σ p with hQ
  have hPu : P ∈ unitary _ := mul_mem hp.1 (Unitary.map_mem ρ hq.1)
  have hQu : Q ∈ unitary _ := mul_mem hq.1 (Unitary.map_mem σ hp.1)
  have hval : ∀ y : auxiliaryAlgebra hι π θ₀, (y : H →L[ℂ] H) ∈ regionVonNeumann hι π D.sites →
      P * ρ (σ y) = y * P ∧ Q * σ (ρ y) = y * Q := fun y hy =>
    have hy' : y ∈ outsideElements hι π D' := Or.inr ⟨D, hD, hy⟩
    ⟨by rw [hP, mul_assoc, ← map_mul, hq.apply_mul hy', map_mul, ← mul_assoc,
        hp.apply_mul hy', mul_assoc],
      by rw [hQ, mul_assoc, ← map_mul, hp.apply_mul hy', map_mul, ← mul_assoc,
        hq.apply_mul hy', mul_assoc]⟩
  set G := Q * ε * star P with hG
  have hiff : ∀ y : auxiliaryAlgebra hι π θ₀, (y : H →L[ℂ] H) ∈ regionVonNeumann hι π D.sites →
      (ε * ρ (σ y) = σ (ρ y) * ε ↔ G * y = y * G) := by
    intro y hy
    obtain ⟨e₁, e₂⟩ := hval y hy
    have eG : ε = star Q * G * P := by
      rw [hG]
      simp only [mul_assoc, Unitary.star_mul_self_of_mem hPu, mul_one]
      rw [← mul_assoc, Unitary.star_mul_self_of_mem hQu, one_mul]
    have er : σ (ρ y) = star Q * y * Q := by
      rw [mul_assoc, ← e₂, ← mul_assoc, Unitary.star_mul_self_of_mem hQu, one_mul]
    rw [eG, er]
    simp only [mul_assoc, e₁]
    simp only [← mul_assoc Q, Unitary.mul_star_self_of_mem hQu, one_mul]
    refine ⟨fun e => ?_, fun e => by rw [← mul_assoc G, e, mul_assoc]⟩
    have e' := congrArg (fun w => Q * (w * star P)) e
    simp only [mul_assoc, Unitary.mul_star_self_of_mem hPu, mul_one] at e'
    simpa only [← mul_assoc Q, Unitary.mul_star_self_of_mem hQu, one_mul] using e'
  refine (hiff y hy).2 (Subtype.ext ?_)
  have hGc : (G : H →L[ℂ] H) ∈ StarSubalgebra.centralizer ℂ
      (Set.range (π.comp (hι.regionAlgebra D.sites).subtype)) := by
    refine (StarSubalgebra.mem_centralizer_iff ℂ).2 ?_
    rintro _ ⟨⟨b, hb⟩, rfl⟩
    have key : ∀ b ∈ hι.regionAlgebra D.sites, π b * (G : H →L[ℂ] H) = G * π b := fun b hb =>
      (congrArg Subtype.val ((hiff (j b) (apply_mem_regionVonNeumann hι π hb)).1 (hobs b))).symm
    exact ⟨key b hb, by
      change star (π b) * _ = _ * star (π b)
      rw [← map_star]
      exact key _ (star_mem hb)⟩
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 hy _ hGc).1

/-- The exchange is natural in the second sector. -/
theorem IsExchange.natural {ccw : Bool} {ε ε' s : auxiliaryAlgebra hι π θ₀}
    (h : IsExchange hι π ccw ρ σ ε) (h' : IsExchange hι π ccw ρ τ ε')
    (hs : IsIntertwiner hι π σ τ s) : ε' * ρ s = s * ε := by
  obtain ⟨C, C', hC⟩ := Cone.exists_comesAfter θ₀ ccw
  obtain ⟨N, hN⟩ := h.2.2 C C' hC
  obtain ⟨N', hN'⟩ := h'.2.2 C C' hC
  obtain ⟨L, hL⟩ := h.fixes C C' hC
  set t := max (max N N') L
  obtain ⟨u, hu⟩ := h.1.transportable (C.push t)
  obtain ⟨v, hv⟩ := h.2.1.transportable (C'.push t)
  obtain ⟨w, hw⟩ := h'.2.1.transportable (C'.push t)
  have hfix := hL t (le_max_right _ _) u hu (w * s * star v) fun x hx => by
    calc x * (w * s * star v) = x * w * s * star v := by simp only [mul_assoc]
      _ = w * (τ x * s) * star v := by rw [← hw.apply_mul hx]; simp only [mul_assoc]
      _ = w * s * (σ x * star v) := by rw [← hs x]; simp only [mul_assoc]
      _ = w * s * star v * x := by rw [← hv.apply_star hx]; simp only [mul_assoc]
  rw [hN' t ((le_max_right _ _).trans (le_max_left _ _)) u w hu hw,
    hN t ((le_max_left _ _).trans (le_max_left _ _)) u v hu hv]
  have e : w * s = w * s * star v * v := by
    rw [mul_assoc, Unitary.star_mul_self_of_mem hv.1, mul_one]
  calc star (τ u) * star w * u * ρ w * ρ s
      = star (τ u) * star w * (u * ρ (w * s * star v)) * ρ v := by
        rw [mul_assoc _ (ρ w), ← map_mul]
        conv_lhs => rw [e, map_mul]
        simp only [mul_assoc]
    _ = star (τ u) * (star w * w) * s * star v * u * ρ v := by
        rw [hfix]; simp only [mul_assoc]
    _ = s * (star (σ u) * star v * u * ρ v) := by
        rw [Unitary.star_mul_self_of_mem hw.1, mul_one, ← map_star, ← hs, map_star]
        simp only [mul_assoc]

/-- The exchange with a composite: for `s` from `r` to `στ`, the exchange of `ρ` with `r`
followed by `s` is `s` carried past `ρ`. -/
theorem IsExchange.natural_comp {ccw : Bool} {εσ ετ εr s : auxiliaryAlgebra hι π θ₀}
    (hσ : IsExchange hι π ccw ρ σ εσ) (hτ : IsExchange hι π ccw ρ τ ετ)
    (hr : IsExchange hι π ccw ρ r εr) (hs : IsIntertwiner hι π r (σ.comp τ) s) :
    σ ετ * εσ * ρ s = s * εr := by
  obtain ⟨C, C', hC⟩ := Cone.exists_comesAfter θ₀ ccw
  obtain ⟨N, hN⟩ := hσ.2.2 C C' hC
  obtain ⟨N', hN'⟩ := hτ.2.2 C C' hC
  obtain ⟨N'', hN''⟩ := hr.2.2 C C' hC
  obtain ⟨L, hL⟩ := hσ.fixes C C' hC
  set t := max (max N N') (max N'' L)
  obtain ⟨u, hu⟩ := hσ.1.transportable (C.push t)
  obtain ⟨v, hv⟩ := hσ.2.1.transportable (C'.push t)
  obtain ⟨w, hw⟩ := hτ.2.1.transportable (C'.push t)
  obtain ⟨z, hz⟩ := hr.2.1.transportable (C'.push t)
  set V := v * σ w with hV
  have hVu : V ∈ unitary _ := mul_mem hv.1 (Unitary.map_mem σ hw.1)
  have hVx : ∀ x ∈ outsideElements hι π (C'.push t), V * σ (τ x) = x * V := fun x hx => by
    rw [hV, mul_assoc, ← map_mul, hw.apply_mul hx, map_mul, ← mul_assoc, hv.apply_mul hx,
      mul_assoc]
  have hfix := hL t ((le_max_right _ _).trans (le_max_right _ _)) u hu (V * s * star z)
    fun x hx => by
    calc x * (V * s * star z) = x * V * s * star z := by simp only [mul_assoc]
      _ = V * (σ (τ x) * s) * star z := by rw [← hVx x hx]; simp only [mul_assoc]
      _ = V * s * (r x * star z) := by
        rw [← StarAlgHom.comp_apply, ← hs x]; simp only [mul_assoc]
      _ = V * s * star z * x := by rw [← hz.apply_star hx]; simp only [mul_assoc]
  have eσ : σ u * εσ = star v * u * ρ v := by
    rw [hN t ((le_max_left _ _).trans (le_max_left _ _)) u v hu hv]
    simp only [← mul_assoc, Unitary.mul_star_self_of_mem (Unitary.map_mem σ hu.1), one_mul]
  have ecomm : σ (ρ w) * εσ = εσ * ρ (σ w) := (hσ.intertwines w).symm
  have e : V * s = V * s * star z * z := by
    rw [mul_assoc (V * s), Unitary.star_mul_self_of_mem hz.1, mul_one]
  rw [hN' t ((le_max_right _ _).trans (le_max_left _ _)) u w hu hw,
    hN'' t ((le_max_left _ _).trans (le_max_right _ _)) u z hu hz]
  calc σ (star (τ u) * star w * u * ρ w) * εσ * ρ s
      = σ (star (τ u)) * σ (star w) * σ u * (σ (ρ w) * εσ) * ρ s := by
        simp only [map_mul, mul_assoc]
    _ = σ (star (τ u)) * σ (star w) * (σ u * εσ) * ρ (σ w) * ρ s := by
        rw [ecomm]; simp only [mul_assoc]
    _ = σ (star (τ u)) * star V * u * ρ (V * s) := by
        rw [eσ, hV, star_mul, map_mul, map_mul, map_star σ w]; simp only [mul_assoc]
    _ = σ (star (τ u)) * star V * (u * ρ (V * s * star z)) * ρ z := by
        conv_lhs => rw [e, map_mul]
        simp only [mul_assoc]
    _ = σ (τ (star u)) * (star V * V) * s * star z * u * ρ z := by
        rw [hfix, map_star τ]; simp only [mul_assoc]
    _ = s * (star (r u) * star z * u * ρ z) := by
        rw [Unitary.star_mul_self_of_mem hVu, mul_one, ← StarAlgHom.comp_apply σ τ, ← hs,
          map_star r]
        simp only [mul_assoc]

end HigherFusion.WalkerWang
