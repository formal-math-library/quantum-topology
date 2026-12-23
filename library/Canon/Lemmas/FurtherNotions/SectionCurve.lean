/-
The curve in which a section of a circle fibration meets a fibred torus.
-/
import Canon.Lemmas.Checks.Seifert.BoundaryPair

/-!
# Section curves on fibred tori

The boundary torus of a fibred solid torus of the type `(p, α)` is fibred by the translates of the
curve `θ ↦ (θ ^ p, θ ^ α)`, on which the function `(u, w) ↦ u ^ α w ^ (-p)` is constant.  A closed
set that meets each of these fibres exactly once is a simple closed curve, on which this function
takes each value once; so its winding numbers `(a, d)` satisfy `α a - p d = 1`.

## Main result

* `FurtherNotions.SectionCurve.exists_curve`: the curve and its winding numbers.
-/

open Set Manifold3 Torus Function Checks.BoundaryPair

noncomputable section

namespace FurtherNotions.SectionCurve

/-- The coordinate of the space of fibres of the torus. -/
def fibreCoordinate (p α : ℤ) : C(Circle × Circle, Circle) :=
  ⟨fun x => x.1 ^ α * x.2 ^ (-p), by fun_prop⟩

/-- Two points of the torus have one coordinate exactly when they lie on one fibre. -/
theorem fibreCoordinate_eq_iff {p α : ℤ} (h : IsCoprime p α) {x y : Circle × Circle} :
    fibreCoordinate p α y = fibreCoordinate p α x ↔ ∃ θ, powerLoop p α θ * x = y := by
  constructor
  · intro hxy
    obtain ⟨m, n, hmn⟩ := h
    obtain ⟨a, ha⟩ : ∃ a, y.1 = a * x.1 := ⟨y.1 / x.1, by rw [div_mul_cancel]⟩
    obtain ⟨b, hb⟩ : ∃ b, y.2 = b * x.2 := ⟨y.2 / x.2, by rw [div_mul_cancel]⟩
    have hab : a ^ α = b ^ p := by
      have h1 : y.1 ^ α * y.2 ^ (-p) = x.1 ^ α * x.2 ^ (-p) := hxy
      rw [ha, hb, mul_zpow, mul_zpow, mul_mul_mul_comm, mul_eq_right, zpow_neg,
        mul_inv_eq_one] at h1
      exact h1
    refine ⟨a ^ m * b ^ n, Prod.ext ?_ ?_⟩
    · show (a ^ m * b ^ n) ^ p * x.1 = y.1
      rw [ha, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm n p, zpow_mul b p n, ← hab, ← zpow_mul,
        ← zpow_add, mul_comm α n, hmn, zpow_one]
    · show (a ^ m * b ^ n) ^ α * x.2 = y.2
      rw [hb, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm m α, zpow_mul a α m, hab, ← zpow_mul,
        ← zpow_add, mul_comm p m, hmn, zpow_one]
  · rintro ⟨θ, rfl⟩
    show (θ ^ p * x.1) ^ α * (θ ^ α * x.2) ^ (-p) = x.1 ^ α * x.2 ^ (-p)
    rw [mul_zpow, mul_zpow, mul_mul_mul_comm, ← zpow_mul, ← zpow_mul, ← zpow_add,
      show p * α + α * -p = 0 by ring, zpow_zero, one_mul]

/-- Every value is the coordinate of a point. -/
theorem fibreCoordinate_surjective {p α : ℤ} (h : IsCoprime p α) :
    Surjective (fibreCoordinate p α) := fun z => by
  obtain ⟨m, n, hmn⟩ := h
  refine ⟨(z ^ n, z ^ (-m)), ?_⟩
  show (z ^ n) ^ α * (z ^ (-m)) ^ (-p) = z
  rw [← zpow_mul, ← zpow_mul, ← zpow_add, show n * α + -m * -p = 1 by linear_combination hmn,
    zpow_one]

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}
  {F : Metric.closedBall (0 : ℂ) 1 × Circle → M} {p α : ℤ}

/-- A closed set that meets each fibre of the boundary torus of a fibred solid torus exactly once
is a simple closed curve there, of winding numbers `(a, d)` with `α a - p d = 1`. -/
theorem exists_curve (hF : Topology.IsClosedEmbedding F) (hpα : IsCoprime p α)
    (hfib : Setoid.comap F S.fibres = fibredSolidTorus p α)
    (hrange : ∀ x y, S.fibres x y → x ∈ range F → y ∈ range F) {σ : Set M} (hσ : IsClosed σ)
    (h : ∀ x, ∃! y, y ∈ σ ∧ S.fibres (torusPoint F x) y) :
    ∃ (c : C(Circle, Circle × Circle)) (a d : ℤ), Injective c ∧
      range (fun t => torusPoint F (c t)) = σ ∩ range (torusPoint F) ∧
      c.Homotopic (powerLoop a d) ∧ α * a - p * d = 1 := by
  have hcont : Continuous (torusPoint F) := hF.continuous.comp (by fun_prop)
  have hinj := torusPoint_injective hF.injective
  -- the trace of `σ` on the torus, which the coordinate maps bijectively to the circle
  let K : Set (Circle × Circle) := torusPoint F ⁻¹' σ
  have : CompactSpace K := isCompact_iff_compactSpace.1 (hσ.preimage hcont).isCompact
  let f : K → Circle := fun x => fibreCoordinate p α x
  have hf : Continuous f := by fun_prop
  have hbij : Bijective f := by
    refine ⟨fun x y hxy => ?_, fun z => ?_⟩
    · obtain ⟨θ, hθ⟩ := (fibreCoordinate_eq_iff hpα).1 hxy
      have hxy' : S.fibres (torusPoint F x) (torusPoint F y) :=
        (fibres_torusPoint_iff hfib hrange).2 ⟨θ, congrArg (torusPoint F) hθ⟩
      exact Subtype.ext (hinj ((h x).unique ⟨x.2, S.fibres.refl' _⟩ ⟨y.2, hxy'⟩))
    · obtain ⟨x, rfl⟩ := fibreCoordinate_surjective hpα z
      obtain ⟨m, ⟨hm, hxm⟩, -⟩ := h x
      obtain ⟨θ, rfl⟩ := (fibres_torusPoint_iff hfib hrange).1 (S.fibres.symm' hxm)
      exact ⟨⟨_, hm⟩, (fibreCoordinate_eq_iff hpα).2 ⟨θ, rfl⟩⟩
  let e : K ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf
  let c : C(Circle, Circle × Circle) := ⟨fun t => e.symm t, by fun_prop⟩
  have hc : ∀ t, fibreCoordinate p α (c t) = t := e.apply_symm_apply
  refine ⟨c, loopClass c 0, loopClass c 1, fun s t hst => by rw [← hc s, hst, hc],
    Subset.antisymm ?_ ?_, homotopic_iff_loopClass_eq.2 ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨(e.symm t).2, mem_range_self _⟩
  · rintro _ ⟨hx, x, rfl⟩
    exact ⟨e ⟨x, hx⟩, congrArg (fun y : K => torusPoint F y) (e.symm_apply_apply ⟨x, hx⟩)⟩
  · rw [loopClass_powerLoop]
    exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  · have h1 := Circle.degree_zpow_mul_zpow (ContinuousMap.fst.comp c) (ContinuousMap.snd.comp c)
      α (-p)
    rw [show (⟨fun z => ContinuousMap.fst.comp c z ^ α * ContinuousMap.snd.comp c z ^ (-p), _⟩ :
      C(Circle, Circle)) = ContinuousMap.id Circle from ContinuousMap.ext hc,
      Circle.degree_id] at h1
    rw [loopClass_zero, loopClass_one]
    linear_combination -h1

end FurtherNotions.SectionCurve
