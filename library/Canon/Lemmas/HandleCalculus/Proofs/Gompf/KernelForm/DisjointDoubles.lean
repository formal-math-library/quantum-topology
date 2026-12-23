/-
Intersection numbers of the cycles of disjoint curves of a surface.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Double
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Suspension
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Surgery

/-!
# The cycles of disjoint curves of a surface

The cycle of a curve of a surface is twice another one after the surgery along the core of its tube.
Modulo two the cycle of a disjoint curve is a torus about the curve, which moves off every compact
part of the complement of the surface.  So the two cycles have an intersection number divisible by
four.

## Main results

* `HandleCalculus.Gompf.exists_homotopy_torus`: the torus moves off compact sets.
* `HandleCalculus.Gompf.exists_twistedForm_eq_four_mul`: the intersection numbers.
-/

open Set Function Filter Topology Metric Canon Canon.EdgeTwist Finsupp
open HandleCalculus.Wall
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HandleCalculus.Gompf

variable {M : ClosedFour} {R : Type} [CommRing R]

/-- The intersection numbers with a class that can be pushed off every compact set vanish. -/
theorem twistedForm_eq_zero_of_forall_exists_homotopy {U : Set M.carrier} (hU : IsOpen U)
    {θ η : EdgeTwist U R} (h : η = θ.inv) (x : θ.Homology univ 2) {Z : Type} [TopologicalSpace Z]
    {g : C(Z, U)} {c : TwistedChains Z R 2} (hc : (η.comap g).boundary 1 c = 0)
    (hK : ∀ K : Set U, IsCompact K → ∃ H : C(I × Z, U), (∀ z, H (0, z) = g z) ∧
      ∀ z, H (1, z) ∉ K) (hg) :
    twistedForm hU h x (relClass η.boundary (twistedWithin R univ) (fun _ => ⊥) 2
      ⟨pushTwisted R g 2 c, hg⟩) = 0 := by
  refine twistedForm_eq_zero hU h x fun K hK' => ?_
  obtain ⟨H, h0, h1⟩ := hK K hK'
  obtain rfl : H.curry 0 = g := ContinuousMap.ext h0
  have hP := η.boundary_prism_of_boundary_eq_zero H hc
  have hz : η.pushEnd H 2 c ∈ relCycles η.boundary (twistedWithin R univ) (fun _ => ⊥) 2 := by
    refine ⟨twistedWithin_univ (R := R).ge trivial, ?_⟩
    have h2 : η.boundary 1 (η.pushEnd H 2 c) = 0 := by
      rw [← sub_add_cancel (η.pushEnd H 2 c) (pushTwisted R (H.curry 0) 2 c), ← hP, map_add,
        boundary_boundary, ← boundary_pushTwisted, hc, map_zero, add_zero]
    exact h2
  exact ⟨_, pushEnd_mem_within η H (A := univ) (fun z _ => h1 z)
    (twistedWithin_univ (R := R).ge trivial), hz, relClass_eq_relClass hP.symm _ _⟩

/-- A positive multiple of a unit vector of the normal plane has a part in it. -/
theorem turnPart_smul_turnVector_ne_zero {a : ℝ} (ha : 0 < a) (z : Circle) :
    turnPart (a • turnVector z) ≠ 0 := by
  rw [turnPart_smul]
  exact smul_ne_zero ha.ne' (Circle.coe_ne_zero z)

/-- The torus about the core of a tube moves off every compact set off the core. -/
theorem exists_homotopy_torus {X : Type} [TopologicalSpace X] [T2Space X] {q : C(CircleModel, X)}
    {U : Set X} (hq : ∀ p, q p ∈ U ↔ turnPart p.1 ≠ 0) {K : Set U} (hK : IsCompact K) :
    ∃ H : C(I × (Circle × Circle), U), (∀ z, (H (0, z) : X) = q (turnVector z.1, z.2)) ∧
      ∀ z, H (1, z) ∉ K := by
  have hturn := continuous_turnVector
  have hc : Continuous fun a : ℝ × (Circle × Circle) => q (a.1 • turnVector a.2.1, a.2.2) := by
    fun_prop
  have h0 : ∀ z ∈ (univ : Set (Circle × Circle)), ∀ᶠ a in 𝓝 ((0 : ℝ), z),
      q (a.1 • turnVector a.2.1, a.2.2) ∉ Subtype.val '' K := fun z _ =>
    hc.continuousAt.preimage_mem_nhds
      ((hK.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds (by
        rintro ⟨w, -, hw⟩
        refine (hq ((0 : ℝ) • turnVector z.1, z.2)).1 (hw ▸ w.2) ?_
        rw [zero_smul]
        rfl))
  have h1 : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ z ∈ (univ : Set (Circle × Circle)),
      q (a • turnVector z.1, z.2) ∉ Subtype.val '' K :=
    isCompact_univ.eventually_forall_of_forall_eventually h0
  obtain ⟨a, ha, ha0, ha1⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT one_pos)).exists
  have hpos : ∀ t : I, 0 < 1 - (t : ℝ) * (1 - a) := fun t => by
    have h1 := t.2.1
    have h2 := t.2.2
    nlinarith
  refine ⟨⟨fun p => ⟨q ((1 - (p.1 : ℝ) * (1 - a)) • turnVector p.2.1, p.2.2),
    (hq _).2 (turnPart_smul_turnVector_ne_zero (hpos p.1) _)⟩, ?_⟩, fun z => ?_,
    fun z hz => ha z trivial ⟨_, hz, ?_⟩⟩
  · fun_prop
  · simp
  · simp

variable {Y P : Type} [TopologicalSpace Y] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {f : C(M.carrier, Y)} {W : Set Y} {θ : EdgeTwist W R} {T T' : CircleModel → M.carrier}
  {φ φ' : C(P × ℂ, Y)} {K K' : C(I × Circle, f ⁻¹' W)} {r r' : R}
  {y y' : TwistedChains (f ⁻¹' W) R 2}

/-- **The cycles of disjoint curves** of a surface have intersection numbers divisible by four. -/
theorem exists_twistedForm_eq_four_mul (hT : IsCurveTube f φ T) (hT' : IsCurveTube f φ' T')
    (hW : IsOpen W) (hφ : ∀ p, φ p ∈ W ↔ p.2 ≠ 0) (hφ' : ∀ p, φ' p ∈ W ↔ p.2 ≠ 0)
    (hd : Disjoint (range T) (range T')) (hθ : ∀ γ : SingularSimplex W 1,
      (∀ t, (γ t : Y) = φ (0, Circle.exp (2 * Real.pi * t 1))) → θ.val γ = -1)
    (hK : ∀ q, (K q : M.carrier) = T (turnVector (Circle.exp (2 * Real.pi * q.1)), q.2))
    (hK' : ∀ q, (K' q : M.carrier) = T' (turnVector (Circle.exp (2 * Real.pi * q.1)), q.2))
    {x : (θ.comap (f.restrictPreimage W)).Homology univ 2}
    {x' : (θ.inv.comap (f.restrictPreimage W)).Homology univ 2}
    (hx : IsDouble (θ.comap (f.restrictPreimage W)) K r y x)
    (hx' : IsDouble (θ.inv.comap (f.restrictPreimage W)) K' r' y' x') :
    ∃ n, twistedForm (η := θ.inv.comap (f.restrictPreimage W)) (hW.preimage f.continuous) rfl x x' =
      4 * n := by
  obtain ⟨M', F, h, e⟩ := hT.isCircleTube.exists_surgery
  obtain ⟨S, -, hS⟩ := exists_carriedSystem e hT hφ hθ
  obtain ⟨v, -, hv⟩ := S.exists_isHalf e hK S.comap_incl S.isTurn hx
  have hcore : ∀ z, f z ∈ W → z ∉ circleCore T := fun z hz => hT.notMem_core hφ hz
  have hη' : S.twist.inv.comap S.incl = θ.inv.comap (f.restrictPreimage W) :=
    congrArg EdgeTwist.inv S.comap_incl
  have h2 := S.twistedForm_pushAlong e hW hcore S.comap_incl hη' rfl rfl x x'
  rw [hv, map_smul, LinearMap.smul_apply] at h2
  suffices h3 : ∃ n, twistedForm (hW.preimage S.map.continuous) rfl v (pushAlong hη' 2 x') =
      2 * n by
    obtain ⟨n, hn⟩ := h3
    exact ⟨n, h2.symm.trans (by rw [hn, smul_eq_mul]; ring)⟩
  obtain ⟨-, hz', rfl⟩ := hx'
  obtain ⟨hw, hw'⟩ := pushAlong_relClass hη' ⟨_, hz'⟩
  rw [hw']
  -- reduction modulo two
  let ψ := Ideal.Quotient.mk (Ideal.span {(2 : R)})
  refine Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  rw [← twistedForm_mapRing (hW.preimage S.map.continuous) rfl ψ rfl]
  -- the torus after the surgery
  have hTT' : ∀ p, T' p ∉ range T := fun p hp => disjoint_left.1 hd hp ⟨p, rfl⟩
  let q : C(CircleModel, M'.carrier) := ⟨fun p => h (T' p), continuous_iff_continuousAt.2 fun p =>
    ContinuousAt.comp (g := h) (e.isLocalDiffeomorphAt _ fun hp =>
      hTT' p (image_subset_range _ _ hp)).contMDiffAt.continuousAt
      hT'.isCircleTube.isLocalDiffeomorph.contMDiff.continuous.continuousAt⟩
  have hq : ∀ p, S.map (q p) ∈ W ↔ turnPart p.1 ≠ 0 := fun p => by
    rw [← hT'.map_mem_iff hφ' p, ← hS _ (hTT' p)]
    rfl
  let G : C(Circle × Circle, S.map ⁻¹' W) := ⟨fun p => ⟨q (turnVector p.1, p.2),
    (hq _).2 (Circle.coe_ne_zero p.1)⟩, by
      have := continuous_turnVector
      fun_prop⟩
  let K₀ : C(I × Circle, Circle × Circle) := ⟨fun p => (Circle.exp (2 * Real.pi * p.1), p.2), by
    have := Circle.exp.continuous
    fun_prop⟩
  have hGK : S.incl.comp K' = G.comp K₀ := ContinuousMap.ext fun p => Subtype.ext (by
    show (S.incl (K' p) : M'.carrier) = h (T' _)
    rw [S.coe_incl, hK']
    rfl)
  let η := S.twist.inv.mapRing ψ
  let c := (η.comap G).prism K₀ 1 (mapCoeffs ψ 1 (r' • single circleEdge 1))
  have key : mapCoeffs ψ 2 (pushTwisted R S.incl 2
      ((2 : R) • y' + (θ.inv.comap (f.restrictPreimage W)).prism K' 1 (r' • single circleEdge 1))) =
        pushTwisted _ G 2 c := by
    have h2 : ψ 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [← hη', map_add, map_smul, pushTwisted_prism, hGK, map_add, map_smulₛₗ, h2, zero_smul,
      zero_add, mapCoeffs_prism, pushTwisted_prism]
  have hcyc : pushTwisted _ G 2 c ∈ relCycles η.boundary (twistedWithin _ univ) (fun _ => ⊥) 2 := by
    refine ⟨twistedWithin_univ.ge trivial, ?_⟩
    show η.boundary 1 _ = 0
    rw [← key, ← boundary_mapCoeffs, show S.twist.inv.boundary 1 _ = 0 from hw.2, map_zero]
  have hGi : Injective G := fun p p' hp => by
    have h1 := hT'.isCircleTube.injective (e.injOn (fun hp => hTT' _ (image_subset_range _ _ hp))
      (fun hp => hTT' _ (image_subset_range _ _ hp)) (congrArg Subtype.val hp))
    exact Prod.ext (Circle.ext (congrArg (fun p : CircleModel => turnPart p.1) h1))
      (congrArg (fun p : CircleModel => p.2) h1)
  refine (congrArg _ (congrArg (relClass _ _ _ 2) (Subtype.ext key))).trans
    (twistedForm_eq_zero_of_forall_exists_homotopy (hW.preimage S.map.continuous) _ _
      (pushTwisted_injective hGi ?_) (fun K₁ hK₁ => ?_) hcyc)
  · rw [boundary_pushTwisted, map_zero]
    exact hcyc.2
  · obtain ⟨H, h0, h1⟩ := exists_homotopy_torus hq hK₁
    exact ⟨H, fun z => Subtype.ext (h0 z), h1⟩

end HandleCalculus.Gompf
