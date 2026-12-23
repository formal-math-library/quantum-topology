/-
First properties of the flat sections of a flat structure given by local gauges.
-/
import Canon.Published2.LocalGauges

/-!
# Flat sections

* `Published2.LocalGauges.isFlatSection_of_eventually`: flatness near each point.
* `Published2.LocalGauges.IsFlatSection.const_mul`,
  `Published2.LocalGauges.IsFlatSection.exists_eq_const_mul`: the flat sections on a connected space
  are the constant multiples of one of them.
* `Published2.LocalGauges.IsFlatSection.comp`, `Published2.LocalGauges.IsFlatSection.mul`,
  `Published2.LocalGauges.IsFlatSection.zpow`: pullbacks, products and powers of flat sections.
-/

open Filter Topology

universe u v w

namespace Published2.LocalGauges

/-- A locally constant function on an open subset is constant near each point of it. -/
theorem eventually_eq_of_isLocallyConstant {X : Type u} [TopologicalSpace X] {V : Set X}
    (hV : IsOpen V) {α : Type*} {f : V → α} (hf : IsLocallyConstant f) (x : V) :
    ∀ᶠ y in 𝓝 (x : X), ∃ hy : y ∈ V, f ⟨y, hy⟩ = f x := by
  rw [← hV.isOpenEmbedding_subtypeVal.map_nhds_eq x]
  exact eventually_map.2 (((IsLocallyConstant.iff_eventually_eq f).1 hf x).mono
    fun z hz => ⟨z.2, hz⟩)

variable {ι : Type w} {X : Type u} [TopologicalSpace X] {G : Type v}

/-- A section is flat when near each point, for one gauge there, it is a constant times the
gauge. -/
theorem isFlatSection_of_eventually [Group G] (A : LocalGauges ι X G) {s : X → G}
    (h : ∀ x, ∃ i, ∃ hx : x ∈ A.baseSet i, ∀ᶠ y in 𝓝 x, ∃ hy : y ∈ A.baseSet i,
      s y * (A.gauge i ⟨y, hy⟩)⁻¹ = s x * (A.gauge i ⟨x, hx⟩)⁻¹) : A.IsFlatSection s := by
  intro j
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  obtain ⟨i, hx, hi⟩ := h x
  have ht := eventually_eq_of_isLocallyConstant ((A.isOpen_baseSet i).inter (A.isOpen_baseSet j))
    (A.isLocallyConstant i j) ⟨x, hx, x.2⟩
  rw [nhds_subtype_eq_comap]
  refine ((hi.and ht).comap _).mono ?_
  rintro ⟨y, hyj⟩ ⟨⟨hyi, h1⟩, _, h2⟩
  have e : s y = s x * (A.gauge i ⟨x, hx⟩)⁻¹ * A.gauge i ⟨y, hyi⟩ := by
    rw [← h1, inv_mul_cancel_right]
  calc s y * (A.gauge j ⟨y, hyj⟩)⁻¹
      = s x * (A.gauge i ⟨x, hx⟩)⁻¹ * (A.gauge i ⟨y, hyi⟩ * (A.gauge j ⟨y, hyj⟩)⁻¹) := by
        rw [e, mul_assoc]
    _ = s x * (A.gauge j x)⁻¹ := by
        rw [h2, mul_assoc, inv_mul_cancel_left]

namespace IsFlatSection

section Group

variable [Group G] {A : LocalGauges ι X G} {s s' : X → G}

/-- A constant times a flat section is a flat section. -/
theorem const_mul (hs : A.IsFlatSection s) (c : G) : A.IsFlatSection fun x => c * s x := fun i => by
  simp only [mul_assoc]
  exact (hs i).comp (c * ·)

/-- On a connected space any two flat sections differ by a constant factor on the left. -/
theorem exists_eq_const_mul [PreconnectedSpace X] [Nonempty X] (hs : A.IsFlatSection s)
    (hs' : A.IsFlatSection s') : ∃ c, ∀ x, s' x = c * s x := by
  have h : IsLocallyConstant fun x => s' x * (s x)⁻¹ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    obtain ⟨i, hi⟩ := A.exists_mem_baseSet x
    filter_upwards [eventually_eq_of_isLocallyConstant (A.isOpen_baseSet i) (hs i) ⟨x, hi⟩,
      eventually_eq_of_isLocallyConstant (A.isOpen_baseSet i) (hs' i) ⟨x, hi⟩]
      with y ⟨hy, h1⟩ ⟨_, h2⟩
    calc s' y * (s y)⁻¹ = s' y * (A.gauge i ⟨y, hy⟩)⁻¹ * (s y * (A.gauge i ⟨y, hy⟩)⁻¹)⁻¹ := by
          simp
      _ = s' x * (s x)⁻¹ := by rw [h1, h2]; simp
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨s' x₀ * (s x₀)⁻¹, fun x => by
    rw [← h.apply_eq_of_preconnectedSpace x x₀, inv_mul_cancel_right]⟩

/-- Flat sections are pulled back to flat sections. -/
theorem comp {Y : Type*} [TopologicalSpace Y] (hs : A.IsFlatSection s) (f : C(Y, X)) :
    (A.pullback f).IsFlatSection (s ∘ f) := fun i => by
  have h := (hs i).comp_continuous (f := fun y : f ⁻¹' A.baseSet i => ⟨f y, y.2⟩) (by fun_prop)
  exact h

end Group

section Comm

variable {κ : Type*} [CommGroup G] {A : LocalGauges ι X G} {B : LocalGauges κ X G} {s s' : X → G}

/-- The product of flat sections is a flat section of the product. -/
theorem mul (hs : A.IsFlatSection s) (hs' : B.IsFlatSection s') :
    (A.mul B).IsFlatSection (s * s') := fun i => by
  have h := (hs i.1).comp_continuous
    (f := fun x : ↥(A.baseSet i.1 ∩ B.baseSet i.2) => ⟨x, x.2.1⟩) (by fun_prop)
  have h' := (hs' i.2).comp_continuous
    (f := fun x : ↥(A.baseSet i.1 ∩ B.baseSet i.2) => ⟨x, x.2.2⟩) (by fun_prop)
  refine (congrArg IsLocallyConstant (funext fun x => ?_)).mpr (h.mul h')
  change s x * s' x * (A.gauge i.1 ⟨x, x.2.1⟩ * B.gauge i.2 ⟨x, x.2.2⟩)⁻¹ =
    s x * (A.gauge i.1 ⟨x, x.2.1⟩)⁻¹ * (s' x * (B.gauge i.2 ⟨x, x.2.2⟩)⁻¹)
  rw [mul_inv, mul_mul_mul_comm]

/-- The power of a flat section is a flat section of the power. -/
theorem zpow (hs : A.IsFlatSection s) (n : ℤ) : (A.zpow n).IsFlatSection (s ^ n) := fun i => by
  refine (congrArg IsLocallyConstant (funext fun x => ?_)).mpr ((hs i).comp (· ^ n))
  change (s x) ^ n * (A.gauge i x ^ n)⁻¹ = (s x * (A.gauge i x)⁻¹) ^ n
  rw [mul_zpow, inv_zpow]

end Comm

end IsFlatSection

end Published2.LocalGauges
