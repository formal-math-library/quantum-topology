/-
Double covers of maps to the circle, and double covers near compact sets.
-/
import Canon.Lemmas.Covering.SublevelPotential
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Degree

/-!
# Double covers of maps to the circle and near compact sets

A map to the circle has a double cover, the pullback of the square.  A path transport whose pullback
to a compact space has a potential, which is one function on the image, has a potential near the
image.

## Main results

* `InstantonKnot.exists_pathTransport_floor`: the double cover of a map to the circle.
* `InstantonKnot.exists_isPotentialOn_of_isCompact`: potentials near the points of a compact set,
  with given values on the set, are one potential.
* `InstantonKnot.exists_potential`: double covers near the image of a compact space.
-/

open Set Filter Function Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

/-- A map to the circle has a double cover: the sign of a path counts how often an angle along it
passes a whole number. -/
theorem exists_pathTransport_floor {Y : Type*} [TopologicalSpace Y] {θ : Y → ℂ}
    (hθ : Continuous θ) (h1 : ∀ y, ‖θ y‖ = 1) :
    ∃ ρ : PathTransport Y ℤˣ, ∀ (x y : Y) (p : Path x y) (φ : unitInterval → ℝ), Continuous φ →
      (∀ t, θ (p t) = Complex.exp (2 * Real.pi * φ t * .I)) →
        ρ.toFun p = (-1) ^ (⌊φ 1⌋ - ⌊φ 0⌋) := by
  let Θ : C(Y, Circle) := ⟨fun y => ⟨θ y, mem_sphere_zero_iff_norm.2 (h1 y)⟩, hθ.subtype_mk _⟩
  choose r hr using fun y => Circle.exp_surjective (Θ y)
  have h0 : ∀ {x y : Y} (p : Path x y), Θ.comp p.toContinuousMap 0 = Circle.exp (r x) := fun p => by
    simp [hr]
  let α : ∀ {x y : Y}, Path x y → unitInterval → ℝ := fun {x y} p t => (2 * Real.pi)⁻¹ *
    Circle.isCoveringMap_exp.liftPath (Θ.comp p.toContinuousMap) (r x) (h0 p) t
  have hα : ∀ {x y : Y} (p : Path x y), Continuous (α p) := fun p =>
    continuous_const.mul (ContinuousMap.continuous _)
  have hαθ : ∀ {x y : Y} (p : Path x y) t, θ (p t) = Complex.exp (2 * Real.pi * α p t * .I) :=
    fun p t => by
      have h := congrArg ((↑) : Circle → ℂ)
        (congrFun (Circle.isCoveringMap_exp.liftPath_lifts _ _ (h0 p)) t)
      simp only [comp_apply, Circle.coe_exp] at h
      refine (show θ (p t) = _ from h.symm).trans ?_
      congr 2
      simp only [α]
      push_cast
      field_simp
  have hval : ∀ {x y : Y} (p : Path x y) {φ : unitInterval → ℝ}, Continuous φ →
      (∀ t, θ (p t) = Complex.exp (2 * Real.pi * φ t * .I)) →
        ⌊α p 1⌋ - ⌊α p 0⌋ = ⌊φ 1⌋ - ⌊φ 0⌋ := fun p φ hφ h => by
    obtain ⟨k, hk⟩ := exists_int_eq_add (hα p) hφ fun t => (hαθ p t).symm.trans (h t)
    rw [hk, hk, Int.floor_add_intCast, Int.floor_add_intCast]
    ring
  refine ⟨⟨fun p => (-1) ^ (⌊α p 1⌋ - ⌊α p 0⌋), fun {x y z} γ γ' => ?_, fun {x y γ γ'} h => ?_⟩,
    fun x y p φ hφ h => congrArg (fun n : ℤ => (-1 : ℤˣ) ^ n) (hval p hφ h)⟩
  · obtain ⟨k, hk⟩ := CircleLattice.turn_eq_turn_iff.1
      ((hαθ γ 1).symm.trans ((congrArg θ (γ.target.trans γ'.source.symm)).trans (hαθ γ' 0)))
    let P : Path (α γ 0) (α γ 1) := ⟨⟨α γ, hα γ⟩, rfl, rfl⟩
    let P' : Path (α γ 1) (α γ' 1 + k) := ⟨⟨fun t => α γ' t + k, by fun_prop⟩, by simp [← hk], rfl⟩
    have e := hval (γ.trans γ') (P.trans P').continuous fun t => by
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs with ht
      · exact hαθ γ _
      · refine (hαθ γ' _).trans ?_
        exact CircleLattice.turn_eq_turn_iff.2 ⟨-k, by simp [P']⟩
    have e' : ⌊α γ 1⌋ = ⌊α γ' 0⌋ + k := by
      rw [← Int.floor_add_intCast, ← hk]
      ring_nf
    rw [e, ← zpow_add, (P.trans P').source, (P.trans P').target, Int.floor_add_intCast, e']
    congr 1
    ring
  · have e := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
      (γ₀ := Θ.comp γ.toContinuousMap) (γ₁ := Θ.comp γ'.toContinuousMap) ?_ (r x) (h0 γ) (h0 γ')
    · have e0 : α γ 0 = α γ' 0 := by simp only [α, IsCoveringMap.liftPath_zero]
      have e1 : α γ 1 = α γ' 1 := congrArg ((2 * Real.pi)⁻¹ * ·) e
      rw [e0, e1]
    · exact h.elim fun H => ⟨H.compContinuousMap Θ⟩

universe u v

variable {X : Type u} [TopologicalSpace X] [LocallyPathConnectedSpace X] [RegularSpace X]
  {G : Type v} [Group G] {τ : PathTransport X G} {K : Set X} {ψ : X → G}

/-- Potentials near the points of a compact set, with given values on the set, are one potential
near the set. -/
theorem exists_isPotentialOn_of_isCompact (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ u, τ.IsPotentialOn U u ∧ EqOn u ψ (U ∩ K)) :
    ∃ u : X → G, EqOn u ψ K ∧ ∀ x ∈ K, ∃ V ∈ 𝓝 x, τ.IsPotentialOn V u := by
  classical
  choose U hUo hxU u hu huψ using fun x : K => h x x.2
  choose C hC hCc hCU using fun x : K => exists_mem_nhds_isClosed_subset ((hUo x).mem_nhds (hxU x))
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => interior (C x))
    (fun _ => isOpen_interior) fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hC ⟨x, hx⟩)⟩
  -- the points where two of the potentials differ
  let B : Set X := ⋃ i ∈ s, ⋃ j ∈ s, {y | y ∈ C i ∩ C j ∧ u i y ≠ u j y}
  have hB : IsClosed B := by
    refine s.finite_toSet.isClosed_biUnion fun i _ => s.finite_toSet.isClosed_biUnion fun j _ => ?_
    refine isClosed_iff_nhds.2 fun y hy => ?_
    have hmem : y ∈ C i ∩ C j := by
      refine (isClosed_iff_nhds.1 ((hCc i).inter (hCc j))) y fun N hN => ?_
      obtain ⟨p, hpN, hp, -⟩ := hy N hN
      exact ⟨p, hpN, hp⟩
    refine ⟨hmem, fun he => ?_⟩
    obtain ⟨V, hVo, hyV, hVsub, hVc⟩ := PathTransport.exists_isOpen_isPathConnected
      (((hUo i).inter (hUo j)).mem_nhds ⟨hCU i hmem.1, hCU j hmem.2⟩)
    obtain ⟨p, hpV, -, hp⟩ := hy V (hVo.mem_nhds hyV)
    exact hp (((hu i).mono fun q hq => (hVsub hq).1).eqOn_of_isPathConnected
      ((hu j).mono fun q hq => (hVsub hq).2) hVc hyV he hpV)
  refine ⟨fun y => if y ∈ K then ψ y else if hy : ∃ i ∈ s, y ∈ interior (C i) then u hy.choose y
    else 1, fun y hy => if_pos hy, fun x hx => ?_⟩
  obtain ⟨i, hi, hxi⟩ : ∃ i ∈ s, x ∈ interior (C i) := by simpa using hs hx
  refine ⟨interior (C i) ∩ Bᶜ,
    (isOpen_interior.inter hB.isOpen_compl).mem_nhds ⟨hxi, fun hxB => ?_⟩,
    ((hu i).mono fun y hy => hCU i (interior_subset hy.1)).congr fun y hy => ?_⟩
  · simp only [B, mem_iUnion] at hxB
    obtain ⟨i, -, j, -, hmem, hne⟩ := hxB
    exact hne ((huψ i ⟨hCU i hmem.1, hx⟩).trans (huψ j ⟨hCU j hmem.2, hx⟩).symm)
  by_cases hyK : y ∈ K
  · rw [if_pos hyK]
    exact huψ i ⟨hCU i (interior_subset hy.1), hyK⟩
  · have hex : ∃ i ∈ s, y ∈ interior (C i) := ⟨i, hi, hy.1⟩
    rw [if_neg hyK, dif_pos hex]
    by_contra hne
    refine hy.2 ?_
    simp only [B, mem_iUnion]
    exact ⟨i, hi, hex.choose, hex.choose_spec.1,
      ⟨interior_subset hy.1, interior_subset hex.choose_spec.2⟩, hne⟩

/-- A transport whose pullback to a compact space has a potential that is one function on the image
has a potential near the image. -/
theorem exists_isPotentialOn_range [T2Space X]
    (hloc : ∀ x, ∃ U ∈ 𝓝 x, ∃ u, τ.IsPotentialOn U u) {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [LocallyPathConnectedSpace A] (f : C(A, X)) {σ : A → G}
    (hσ : ∀ (a b : A) (p : Path a b), τ.toFun (p.map f.continuous) = (σ a)⁻¹ * σ b)
    (hf : ∀ a b, f a = f b → σ a = σ b) :
    ∃ s : X → G, (∀ a, s (f a) = σ a) ∧ ∀ x ∈ range f, ∃ V ∈ 𝓝 x, τ.IsPotentialOn V s := by
  have hψ : ∀ a, extend f σ 1 (f a) = σ a := FactorsThrough.extend_apply (fun a b h => hf a b h) 1
  suffices h : ∀ x ∈ range f, ∃ U, IsOpen U ∧ x ∈ U ∧
      ∃ u, τ.IsPotentialOn U u ∧ EqOn u (extend f σ 1) (U ∩ range f) by
    obtain ⟨s, hs, hV⟩ := exists_isPotentialOn_of_isCompact (isCompact_range f.continuous) h
    exact ⟨s, fun a => (hs (mem_range_self a)).trans (hψ a), hV⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨U, hU, u, hu⟩ := hloc (f a)
  obtain ⟨C, hC, hCc, hCU⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hU)
  have hh := hu.const_mul (σ a * (u (f a))⁻¹)
  set h : X → G := fun x => σ a * (u (f a))⁻¹ * u x
  have hD : IsClosed {b | f b ∈ C ∧ h (f b) ≠ σ b} := by
    refine isClosed_iff_nhds.2 fun y hy => ?_
    have hyC : f y ∈ C := (isClosed_iff_nhds.1 (hCc.preimage f.continuous)) y fun N hN =>
      let ⟨p, hpN, hp, _⟩ := hy N hN
      ⟨p, hpN, hp⟩
    refine ⟨hyC, fun he => ?_⟩
    obtain ⟨V, hVo, hyV, hVU, hVc⟩ := PathTransport.exists_isOpen_isPathConnected
      ((isOpen_interior.preimage f.continuous).mem_nhds (hCU hyC))
    obtain ⟨p, hpV, -, hp⟩ := hy V (hVo.mem_nhds hyV)
    have hj := hVc.joinedIn y hyV p hpV
    have e := (hσ y p hj.somePath).symm.trans
      (hh _ fun t => interior_subset (hVU (hj.somePath_mem t)))
    rw [he] at e
    exact hp (mul_left_cancel e).symm
  have hDa : f a ∉ f '' {b | f b ∈ C ∧ h (f b) ≠ σ b} := by
    rintro ⟨b, ⟨-, hb⟩, hab⟩
    exact hb (by simp [h, hab, hf b a hab])
  refine ⟨interior C ∩ (f '' {b | f b ∈ C ∧ h (f b) ≠ σ b})ᶜ,
    isOpen_interior.inter (hD.isCompact.image f.continuous).isClosed.isOpen_compl,
    ⟨mem_interior_iff_mem_nhds.2 hC, hDa⟩, h,
    hh.mono fun x hx => interior_subset (hCU (interior_subset hx.1)), ?_⟩
  rintro _ ⟨⟨hbC, hbD⟩, b, rfl⟩
  rw [hψ]
  by_contra hne
  exact hbD ⟨b, ⟨interior_subset hbC, hne⟩, rfl⟩

omit [LocallyPathConnectedSpace X] [RegularSpace X] in
/-- **Double covers near compact sets.**  If the pullback of a double cover to a compact space is
trivial, in the same way at points with the same image, then the cover is trivial near the image. -/
theorem exists_potential {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] (ρ : PathTransport Z ℤˣ) {A : Type}
    [TopologicalSpace A] [CompactSpace A] [LocallyPathConnectedSpace A] (f : C(A, Z)) {σ : A → ℤˣ}
    (hσ : ∀ (a b : A) (p : Path a b), ρ.toFun (p.map f.continuous) = σ a * σ b)
    (hf : ∀ a b, f a = f b → σ a = σ b) :
    ∃ s : Z → ℤˣ, (∀ a, s (f a) = σ a) ∧ ∀ z ∈ range f, ∃ N ∈ 𝓝 z, ∀ (x y : Z) (p : Path x y),
      (∀ t, p t ∈ N) → ρ.toFun p = s x * s y := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Z
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Z
  obtain ⟨s, hs, hV⟩ := exists_isPotentialOn_range (τ := ρ)
    (PathTransport.exists_isPotentialOn_of_semilocallySimplyConnected
      (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 3)) Z) ρ) f
    (fun a b p => by rw [hσ, Int.units_inv_eq_self]) hf
  exact ⟨s, hs, fun z hz => (hV z hz).imp fun N hN =>
    ⟨hN.1, fun x y p hp => by rw [hN.2 p hp, Int.units_inv_eq_self]⟩⟩

end FurtherProofs.InstantonKnot
