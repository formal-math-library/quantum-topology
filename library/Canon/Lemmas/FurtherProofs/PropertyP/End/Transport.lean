/-
The transport of a twisted connection along maps to its flat part.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FlatExtension
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerTransport
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.CurveTransport
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry

/-!
# The transport of a twisted connection where it is flat

A connection on a framed three-manifold has a path transport over every map to the open set of the
points near which it is flat.  When the connection is twisted, the group of the covering acts on
this set and changes the transports by conjugation.  Over a simply connected space the transport
has a potential, and maps of the space which move the image by an element of the group change the
potential by constants.

## Main definitions and results

* `FurtherProofs.PropertyP.flatPart`: the open set.
* `FurtherProofs.PropertyP.toFun_eq_of_smul_eq`: the action of the group.
* `FurtherProofs.PropertyP.IsTransportPotential`: potentials.
* `FurtherProofs.PropertyP.IsTransportPotential.exists_isSegmentTransport`,
  `FurtherProofs.PropertyP.IsTransportPotential.holonomy_eq`: solutions of the equation of
  parallel transport.
-/

open Set Filter Topology InstantonFloer.Closed FarTopology.InstantonClosed
open FarTopology.InstantonClosed.Casson hiding alongCurve_comp
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} (e : OrientedFrame o)

/-- The points near which a connection is flat. -/
def flatPart (A : Form N) : Set N := {x | ∀ᶠ y in 𝓝 x, ∀ a, starCurvature e A a y = 0}

/-- The transport of the connection along the image of a path from `a` to `b` is
`(w a)⁻¹ * w b`. -/
def IsTransportPotential {X : Type} [TopologicalSpace X] (A : Form N) (j : X → N)
    (w : X → unitary ℍ[ℝ]) : Prop :=
  ∃ τ : PathTransport X (unitary ℍ[ℝ]), IsFlatTransport e A j τ ∧ τ.IsPotentialOn univ w

variable {e} {A : Form N}

section Group

variable {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}

/-- A unit gauge of a twisted connection, moved by an element of the group. -/
theorem isUnitGauge_smul (ht : IsTwist e.toFun q) (hA : IsConnection (𝓡 3) q A) (g : G)
    {u : unitary ℍ[ℝ]} (hu : (u : ℍ[ℝ]) = q g) {V : Set N} (hV : IsOpen V)
    {h : N → unitary ℍ[ℝ]} (hh : IsUnitGauge e A V h) :
    IsUnitGauge e A ((g • ·) ⁻¹' V) fun x => h (g • x) * u := by
  have hg := ht.contMDiff_smul g
  refine ⟨?_, fun x hx a => ?_⟩
  · exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).contMDiff.comp_contMDiffOn
      ((hh.1.comp hg.contMDiffOn fun x hx => hx).prodMk_space contMDiffOn_const)
  · have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => (h y : ℍ[ℝ])) (g • x) :=
      (hh.1.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp)
    have h1 : e.deriv a (fun y => (h (g • y) : ℍ[ℝ])) x =
        e.deriv a (fun y => (h y : ℍ[ℝ])) (g • x) :=
      (ht.isFrameIdentification g).frameDeriv_comp (mem_univ x) a hd
    have h2 := e.deriv_fun_mul a (p := fun y => (h (g • y) : ℍ[ℝ])) (q := fun _ => (u : ℍ[ℝ]))
      (hd.comp x (hg.mdifferentiableAt (by simp))) mdifferentiableAt_const
    have h3 := hh.2 (g • x) hx a
    have hus := (Unitary.mem_iff.1 u.2).1
    have hinv : (q g)⁻¹ = star (u : ℍ[ℝ]) := inv_eq_of_mul_eq_one_left (by rw [← hu, hus])
    rw [(hA a).2.2 g x, ← hu, hu, hinv, ← hu] at h3
    have h0 : e.deriv a (fun _ => (u : ℍ[ℝ])) x = 0 := Manifold.frameDeriv_fun_const e.toFun a _ x
    simp only [Submonoid.coe_mul]
    rw [h2, h0, mul_zero, zero_add, h1, StarMul.star_mul, ← mul_assoc, mul_assoc (star (u : ℍ[ℝ])),
      ← h3, ← mul_assoc, ← mul_assoc, hus, one_mul, mul_assoc, hus, mul_one]

/-- The group acts on the flat part. -/
theorem smul_mem_flatPart (ht : IsTwist e.toFun q) (hA : IsConnection (𝓡 3) q A) (g : G) {x : N}
    (hx : x ∈ flatPart e A) : g • x ∈ flatPart e A := by
  have hc : Tendsto (g⁻¹ • ·) (𝓝 (g • x)) (𝓝 x) := by
    have h := (ht.contMDiff_smul g⁻¹).continuous.tendsto (g • x)
    rwa [inv_smul_smul] at h
  filter_upwards [hc.eventually hx] with y hy a
  have h := hA.isTwisted_curvature (he := e.isFrame) ht (a + 1) (a + 2) g (g⁻¹ • y)
  rw [smul_inv_smul] at h
  refine h.trans ?_
  rw [show curvature e.isFrame A (a + 1) (a + 2) (g⁻¹ • y) = 0 from hy a, mul_zero, zero_mul]

end Group

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {j : X → N} {j' : X' → N}
  {τ : PathTransport X (unitary ℍ[ℝ])} {τ' : PathTransport X' (unitary ℍ[ℝ])}

/-- Paths with the same image have the same transport. -/
theorem toFun_eq_of_eq (hA : InstantonFloer.Closed.IsConnection A) (hj : Continuous j)
    (hflat : ∀ x, j x ∈ flatPart e A) (hτ : IsFlatTransport e A j τ)
    (hτ' : IsFlatTransport e A j' τ') {a b : X} {a' b' : X'} (γ : Path a b) (γ' : Path a' b')
    (h : ∀ t, j' (γ' t) = j (γ t)) : τ'.toFun γ' = τ.toFun γ := by
  let p : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  have h1 := hτ'.comap ⟨γ', γ'.continuous⟩
  rw [show j' ∘ (⟨γ', γ'.continuous⟩ : C(unitInterval, X')) = j ∘ γ from funext h] at h1
  have h2 := h1.unique hA (hj.comp γ.continuous) (fun t => hflat (γ t))
    (hτ.comap ⟨γ, γ.continuous⟩)
  have h3 : ∀ {Y : Type} [TopologicalSpace Y] (ρ : PathTransport Y (unitary ℍ[ℝ])) {c d : Y}
      (δ : Path c d), ρ.toFun δ = (ρ.comap ⟨δ, δ.continuous⟩).toFun p :=
    fun ρ _ _ δ => ρ.toFun_congr _ _ fun _ => rfl
  rw [h3 τ', h3 τ, h2]

variable {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}

/-- **The group changes the transport by conjugation.** -/
theorem toFun_eq_of_smul_eq (ht : IsTwist e.toFun q) (hA : IsConnection (𝓡 3) q A)
    (hj : Continuous j) (hflat : ∀ x, j x ∈ flatPart e A) (hτ : IsFlatTransport e A j τ)
    (hτ' : IsFlatTransport e A j' τ') (g : G) {u : unitary ℍ[ℝ]} (hu : (u : ℍ[ℝ]) = q g)
    {a b : X} {a' b' : X'} (γ : Path a b) (γ' : Path a' b') (h : ∀ t, j' (γ' t) = g • j (γ t)) :
    τ'.toFun γ' = u * τ.toFun γ * u⁻¹ := by
  have hA' : InstantonFloer.Closed.IsConnection A := fun a => ⟨(hA a).1, (hA a).2.1⟩
  have hg := (ht.contMDiff_smul g).continuous
  obtain ⟨σ, hσ⟩ := exists_isFlatTransport_of_flat (X := X) hA' (hg.comp hj) fun x =>
    smul_mem_flatPart ht hA g (hflat x)
  have hs : σ = τ.gauge fun _ => u⁻¹ := by
    choose V k hV hxV hk using fun x => exists_isUnitGauge hA' (smul_mem_flatPart ht hA g (hflat x))
    refine PathTransport.eq_of_forall_isPotentialOn
      (fun x => (hV x).preimage (hg.comp hj)) (fun x => ⟨x, hxV x⟩) (fun x => hσ (hV x) (hk x))
      fun x a b δ hδ => ?_
    have h1 := hτ ((hV x).preimage hg) (isUnitGauge_smul ht hA g hu (hV x) (hk x)) δ hδ
    have key : ∀ X Y : unitary ℍ[ℝ], u⁻¹⁻¹ * ((X * u)⁻¹ * (Y * u)) * u⁻¹ = X⁻¹ * Y :=
      fun X Y => by group
    rw [PathTransport.gauge_toFun, h1]
    exact key _ _
  rw [toFun_eq_of_eq hA' (hg.comp hj) (fun x => smul_mem_flatPart ht hA g (hflat x)) hσ hτ' γ γ' h,
    hs, PathTransport.gauge_toFun, inv_inv]

/-- Potentials exist over simply connected spaces. -/
theorem exists_isTransportPotential [SimplyConnectedSpace X]
    (hA : InstantonFloer.Closed.IsConnection A) (hj : Continuous j)
    (hflat : ∀ x, j x ∈ flatPart e A) (x₀ : X) :
    ∃ w, IsTransportPotential e A j w ∧ w x₀ = 1 := by
  obtain ⟨τ, hτ⟩ := exists_isFlatTransport_of_flat hA hj hflat
  refine ⟨fun x => τ.toFun (PathConnectedSpace.somePath x₀ x), ⟨τ, hτ, fun a b γ _ => ?_⟩, ?_⟩
  · rw [eq_inv_mul_iff_mul_eq, ← τ.map_trans]
    exact τ.map_homotopic (SimplyConnectedSpace.paths_homotopic _ _)
  · exact (τ.map_homotopic (SimplyConnectedSpace.paths_homotopic _ (Path.refl x₀))).trans
      (τ.map_refl x₀)

namespace IsTransportPotential

variable {w : X → unitary ℍ[ℝ]} {w' : X' → unitary ℍ[ℝ]}

/-- Paths with the same image. -/
theorem inv_mul_eq (hA : InstantonFloer.Closed.IsConnection A) (hj : Continuous j)
    (hflat : ∀ x, j x ∈ flatPart e A) (hw : IsTransportPotential e A j w)
    (hw' : IsTransportPotential e A j' w') {a b : X} {a' b' : X'} (γ : Path a b) (γ' : Path a' b')
    (h : ∀ t, j' (γ' t) = j (γ t)) : (w' a')⁻¹ * w' b' = (w a)⁻¹ * w b := by
  obtain ⟨τ, hτ, hτw⟩ := hw
  obtain ⟨τ', hτ', hτw'⟩ := hw'
  rw [← hτw γ fun _ => mem_univ _, ← hτw' γ' fun _ => mem_univ _]
  exact toFun_eq_of_eq hA hj hflat hτ hτ' γ γ' h

/-- Paths whose images differ by an element of the group. -/
theorem inv_mul_eq_smul (ht : IsTwist e.toFun q) (hA : IsConnection (𝓡 3) q A)
    (hj : Continuous j) (hflat : ∀ x, j x ∈ flatPart e A) (hw : IsTransportPotential e A j w)
    (hw' : IsTransportPotential e A j' w') (g : G) {u : unitary ℍ[ℝ]} (hu : (u : ℍ[ℝ]) = q g)
    {a b : X} {a' b' : X'} (γ : Path a b) (γ' : Path a' b') (h : ∀ t, j' (γ' t) = g • j (γ t)) :
    (w' a')⁻¹ * w' b' = u * ((w a)⁻¹ * w b) * u⁻¹ := by
  obtain ⟨τ, hτ, hτw⟩ := hw
  obtain ⟨τ', hτ', hτw'⟩ := hw'
  rw [← hτw γ fun _ => mem_univ _, ← hτw' γ' fun _ => mem_univ _]
  exact toFun_eq_of_smul_eq ht hA hj hflat hτ hτ' g hu γ γ' h

/-- A potential over the image moved by an element of the group. -/
theorem smul (ht : IsTwist e.toFun q) (hA : IsConnection (𝓡 3) q A) (hj : Continuous j)
    (hflat : ∀ x, j x ∈ flatPart e A) (hw : IsTransportPotential e A j w) (g : G)
    {u : unitary ℍ[ℝ]} (hu : (u : ℍ[ℝ]) = q g) :
    IsTransportPotential e A (fun x => g • j x) fun x => w x * u⁻¹ := by
  obtain ⟨τ, hτ, hτw⟩ := hw
  obtain ⟨σ, hσ⟩ := exists_isFlatTransport_of_flat (X := X) (fun a => ⟨(hA a).1, (hA a).2.1⟩)
    ((ht.contMDiff_smul g).continuous.comp hj) fun x => smul_mem_flatPart ht hA g (hflat x)
  refine ⟨σ, hσ, fun a b γ _ => ?_⟩
  rw [toFun_eq_of_smul_eq ht hA hj hflat hτ hσ g hu γ γ fun _ => rfl, hτw γ fun _ => mem_univ _]
  group

/-- A map of the source that keeps the image multiplies the potential by a constant. -/
theorem apply_comp [PathConnectedSpace X] (hA : InstantonFloer.Closed.IsConnection A)
    (hj : Continuous j) (hflat : ∀ x, j x ∈ flatPart e A) (hw : IsTransportPotential e A j w)
    {s : X → X} (hs : Continuous s) (h : ∀ x, j (s x) = j x) {x₀ : X} (h₀ : w x₀ = 1) (x : X) :
    w (s x) = w (s x₀) * w x := by
  have h1 := hw.inv_mul_eq hA hj hflat hw (PathConnectedSpace.somePath x₀ x)
    ((PathConnectedSpace.somePath x₀ x).map hs) fun t => h _
  rwa [h₀, inv_one, one_mul, inv_mul_eq_iff_eq_mul] at h1

/-- A map of the source that moves the image by an element of the group multiplies the potential by
constants on both sides. -/
theorem apply_comp_smul [PathConnectedSpace X] (ht : IsTwist e.toFun q)
    (hA : IsConnection (𝓡 3) q A) (hj : Continuous j) (hflat : ∀ x, j x ∈ flatPart e A)
    (hw : IsTransportPotential e A j w) (g : G) {u : unitary ℍ[ℝ]} (hu : (u : ℍ[ℝ]) = q g)
    {s : X → X} (hs : Continuous s) (h : ∀ x, j (s x) = g • j x) {x₀ : X} (h₀ : w x₀ = 1) (x : X) :
    w (s x) = w (s x₀) * u * w x * u⁻¹ := by
  have h1 := hw.inv_mul_eq_smul ht hA hj hflat hw g hu (PathConnectedSpace.somePath x₀ x)
    ((PathConnectedSpace.somePath x₀ x).map hs) fun t => h _
  rw [h₀, inv_one, one_mul, inv_mul_eq_iff_eq_mul] at h1
  rw [h1]
  group

/-- **The solution over `[-1/2, 1/2]` of the equation of parallel transport.** -/
theorem exists_isSegmentTransport (hA : InstantonFloer.Closed.IsConnection A) (hj : Continuous j)
    (hflat : ∀ x, j x ∈ flatPart e A) (hw : IsTransportPotential e A j w) {c : ℝ → N}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) {a b : X} (γ : Path a b)
    (h : ∀ s : unitInterval, j (γ s) = c (s - 1 / 2)) :
    ∃ W, IsSegmentTransport A e c W ∧ W (1 / 2) = (((w b)⁻¹ * w a : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
  obtain ⟨τ, hτ, hτw⟩ := hw
  have hπ : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  let ψ : ℝ → ℝ := fun r => r / (2 * Real.pi) - 1 / 2
  have hψ : ContDiff ℝ ∞ ψ := by fun_prop
  have hψ' : ∀ r, HasDerivAt ψ (2 * Real.pi)⁻¹ r := fun r =>
    (((hasDerivAt_id r).div_const (2 * Real.pi)).sub_const (1 / 2)).congr_deriv (one_div _)
  have hc₁ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c ∘ ψ) := hc.comp hψ.contMDiff
  have hd := hasDerivAt_curveTransport e hc₁ hA
  refine ⟨fun σ => curveTransport e A (c ∘ ψ) (2 * Real.pi * (σ + 1 / 2)), ⟨?_, fun σ _ => ?_⟩, ?_⟩
  · norm_num [curveTransport_zero e hc₁ hA]
  · have h1 : ψ (2 * Real.pi * (σ + 1 / 2)) = σ := by
      simp only [ψ]
      field_simp
      ring
    have h2 : HasDerivAt (fun σ : ℝ => 2 * Real.pi * (σ + 1 / 2)) (2 * Real.pi) σ :=
      (((hasDerivAt_id σ).add_const (1 / 2)).const_mul (2 * Real.pi)).congr_deriv (mul_one _)
    refine ((hd _).scomp σ h2).hasDerivWithinAt.congr_deriv ?_
    rw [FarTopology.InstantonClosed.alongCurve_comp e A ((hc _).mdifferentiableAt (by simp))
      (hψ' _), h1, neg_mul, smul_neg, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hπ, one_smul,
      neg_mul]
  · have h1 := hτ.coe_inv_eq hA hj hflat γ (hc₁.of_le (by simp)) (fun s => (h s).trans
      (congrArg c (by simp only [ψ]; field_simp))) hd (curveTransport_zero e hc₁ hA)
      (norm_curveTransport e hc₁ hA)
    rw [hτw γ fun _ => mem_univ _, mul_inv_rev, inv_inv] at h1
    rw [h1]
    norm_num

/-- **The holonomy round a closed curve.** -/
theorem holonomy_eq (hA : InstantonFloer.Closed.IsConnection A) (hj : Continuous j)
    (hflat : ∀ x, j x ∈ flatPart e A) (hw : IsTransportPotential e A j w) {c : ℝ → N}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) {a b : X} (γ : Path a b)
    (h : ∀ s : unitInterval, j (γ s) = c (2 * Real.pi * s)) :
    holonomy e A c = (((w b)⁻¹ * w a : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
  obtain ⟨τ, hτ, hτw⟩ := hw
  have hd := hasDerivAt_curveTransport e hc hA
  have h1 := hτ.coe_inv_eq hA hj hflat γ (hc.of_le (by simp)) h hd (curveTransport_zero e hc hA)
    (norm_curveTransport e hc hA)
  rw [hτw γ fun _ => mem_univ _, mul_inv_rev, inv_inv] at h1
  rw [h1]
  exact holonomy_eq_of_isTransport e (fun a => (hA a).1.continuous) (hc.of_le (by simp))
    ⟨curveTransport_zero e hc hA, fun r _ => (hd r).hasDerivWithinAt⟩

end IsTransportPotential

end FurtherProofs.PropertyP

end
