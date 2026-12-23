/-
From a discrete faithful representation of a manifold bounded by tori to cusp coordinates.
-/
import Canon.FundamentalGroup.Peripheral
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Hyperbolic.CuspRegion
import Canon.Lemmas.Hyperbolic.Endgame.Covering
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Manifold3.Incompressible
import Canon.Manifold3.ToroidalBoundary

/-!
# Discrete faithful representations of manifolds bounded by tori

Let `M` be a compact connected 3-manifold bounded by incompressible tori, at least one, such
that every `ℤ²` in its group is peripheral and peripheral subgroups are nested only trivially.
The orbit space of a faithful representation with free, properly discontinuous,
orientation-preserving image has cusp coordinates: the cusps are those of the tori, and
finitely many horoballs and a compact set meet every orbit.

## Main results

* `Hyperbolic.exists_isCuspCoordinates_of_representation`: the coordinates.
-/

noncomputable section

open Set Topology Function
open scoped MatrixGroups unitInterval
open SmoothEulerStructure (torusExp)

namespace Hyperbolic

open UpperHalfSpace

variable {M E G : Type*} [TopologicalSpace M] [TopologicalSpace E] [Group G] [MulAction G E]
  {p : E → M} [SimplyConnectedSpace E]

/-- On a torus that is `π₁`-injective the translations of the lift are injective. -/
theorem collarLift_injective (hp : IsQuotientCoveringMap p G) {A : Set M}
    (hA : Manifold3.IsPi1Injective A) {n : ℕ} (T : Fin n × (Circle × Circle) ≃ₜ A)
    (k : C(A × I, M)) (hk0 : ∀ y, k (y, 0) = (y : M)) (κ : Fin n → C((ℝ × ℝ) × I, E))
    (α : Fin n → (Multiplicative (ℤ × ℤ) →* G))
    (hκ : ∀ j v s, p (κ j (v, s)) = k (T (j, torusExp v), s))
    (hκα : ∀ j m v s, κ j (v + intVec m, s) = α j (Multiplicative.ofAdd m) • κ j (v, s))
    (j : Fin n) : Injective (α j) := by
  rw [injective_iff_map_eq_one]
  intro m hm
  set a : A := T (j, torusExp 0) with ha
  have hpa : p (κ j (0, 0)) = (a : M) := by rw [hκ, hk0]
  have hτ : Continuous torusExp :=
    (Circle.exp.continuous.comp (continuous_const.mul continuous_fst)).prodMk
      (Circle.exp.continuous.comp (continuous_const.mul continuous_snd))
  let l : Path a a :=
    { toFun := fun t => T (j, torusExp ((t : ℝ) • intVec m.toAdd))
      continuous_toFun := T.continuous.comp (continuous_const.prodMk (hτ.comp (by fun_prop)))
      source' := by simp [ha]
      target' := by
        rw [ha, Icc.coe_one, one_smul,
          (SmoothEulerStructure.torusExp_eq_iff 0 (intVec m.toAdd)).2 ⟨m.toAdd, (zero_add _).symm⟩] }
  let L : Path (κ j (0, 0)) (κ j (0, 0)) :=
    { toFun := fun t => κ j ((t : ℝ) • intVec m.toAdd, 0)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by
        rw [Icc.coe_one, one_smul, ← zero_add (intVec m.toAdd), hκα,
          show Multiplicative.ofAdd m.toAdd = m from rfl, hm, one_smul] }
  -- the loop is null in the manifold, hence in its torus
  have hL : Path.Homotopic.Quotient.mk L = Path.Homotopic.Quotient.mk (Path.refl _) :=
    Subsingleton.elim _ _
  have hl : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)) a
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)) a
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl a))) := by
    show Path.Homotopic.Quotient.mk (l.map continuous_subtype_val) =
      Path.Homotopic.Quotient.mk ((Path.refl a).map continuous_subtype_val)
    have e1 : l.map continuous_subtype_val = (L.map hp.continuous).cast hpa.symm hpa.symm :=
      Path.ext (funext fun t => (by
        show (T (j, _) : M) = p (κ j (_, 0))
        rw [hκ, hk0]))
    have e2 : (Path.refl a).map continuous_subtype_val =
        ((Path.refl (κ j (0, 0))).map hp.continuous).cast hpa.symm hpa.symm :=
      Path.ext (funext fun _ => hpa.symm)
    rw [e1, e2, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_cast]
    exact congrArg (fun q => Path.Homotopic.Quotient.cast q hpa.symm hpa.symm)
      (congrArg (fun q : Path.Homotopic.Quotient (κ j (0, 0)) (κ j (0, 0)) =>
        q.map ⟨p, hp.continuous⟩) hL)
  have hnull := hA a hl
  -- so its windings vanish
  have key : ∀ (g : C(A, Circle)) (c : ℤ), g a = Circle.exp 0 →
      (∀ t : I, g (l t) = Circle.exp (2 * Real.pi * ((t : ℝ) * c))) → c = 0 := by
    intro g c hga hgl
    have hnull' : Path.Homotopic.Quotient.mk (l.map g.continuous) =
        Path.Homotopic.Quotient.mk ((Path.refl a).map g.continuous) :=
      congrArg (fun q : Path.Homotopic.Quotient a a => q.map g) hnull
    let Γ : Path (0 : ℝ) (2 * Real.pi * c) :=
      { toFun := fun t => 2 * Real.pi * ((t : ℝ) * c)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    have h1 := monodromy_eq_of_lift Circle.isCoveringMap_exp (l.map g.continuous) Γ
      fun t => (hgl t).symm
    have h2 := monodromy_eq_of_lift Circle.isCoveringMap_exp ((Path.refl a).map g.continuous)
      (Path.refl (0 : ℝ)) fun _ => hga.symm
    rw [hnull'] at h1
    have h3 := congrArg Subtype.val (h1.symm.trans h2)
    exact_mod_cast (mul_eq_zero.1 h3).resolve_left Real.two_pi_pos.ne'
  refine Multiplicative.toAdd.injective (Prod.ext ?_ ?_)
  · refine key ⟨fun y => (T.symm y).2.1, by fun_prop⟩ m.toAdd.1
      (by simp [ha, torusExp]) fun t => ?_
    show (T.symm (T (j, torusExp ((t : ℝ) • intVec m.toAdd)))).2.1 = _
    rw [T.symm_apply_apply]
    simp [torusExp, intVec]
  · refine key ⟨fun y => (T.symm y).2.2, by fun_prop⟩ m.toAdd.2
      (by simp [ha, torusExp]) fun t => ?_
    show (T.symm (T (j, torusExp ((t : ℝ) • intVec m.toAdd)))).2.2 = _
    rw [T.symm_apply_apply]
    simp [torusExp, intVec]

omit [SimplyConnectedSpace E] in
/-- The group of a cusp is generated by the images of the two basic translations. -/
theorem map_range_eq_closure (ρ : G →* UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (α : Multiplicative (ℤ × ℤ) →* G) :
    α.range.map ρ = Subgroup.closure {ρ (α (Multiplicative.ofAdd (1, 0))),
      ρ (α (Multiplicative.ofAdd (0, 1)))} := by
  have h : (⊤ : Subgroup (Multiplicative (ℤ × ℤ))) = Subgroup.closure
      {Multiplicative.ofAdd ((1, 0) : ℤ × ℤ), Multiplicative.ofAdd (0, 1)} := by
    refine eq_comm.1 (eq_top_iff.2 fun m _ => ?_)
    have e : m = Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) ^ m.toAdd.1 *
        Multiplicative.ofAdd ((0, 1) : ℤ × ℤ) ^ m.toAdd.2 := by
      rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
      refine Multiplicative.toAdd.injective ?_
      ext <;> simp
    rw [e]
    exact Subgroup.mul_mem _
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ)) _)) _)
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))) _)
  rw [MonoidHom.range_eq_map, h, MonoidHom.map_closure, MonoidHom.map_closure, image_pair,
    image_pair]

/-- **Cusp coordinates from a discrete faithful representation.** -/
theorem exists_isCuspCoordinates_of_representation {M : Type} [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (htori : Manifold3.HasToroidalBoundary M) (hne : (TopManifold.boundary 3 M).Nonempty)
    (hinj : Manifold3.IsPi1Injective (TopManifold.boundary 3 M)) (x : M)
    (hperiph : ∀ H : Subgroup (FundamentalGroup M x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M x, ∃ K ∈ C, H ≤ K)
    (hsep : ∀ (a c : TopManifold.boundary 3 M) (γ : Path (a : M) x) (γ' : Path (c : M) x),
      FundamentalGroup.peripheralSubgroupB _ a γ ≤ FundamentalGroup.peripheralSubgroupB _ c γ' →
        c ∈ connectedComponent a ∧ FundamentalGroup.peripheralSubgroupB _ a γ =
          FundamentalGroup.peripheralSubgroupB _ c γ')
    (ρ : FundamentalGroup M x →* UpperHalfSpace ≃ᵢ UpperHalfSpace) (hρ : Injective ρ)
    (hρo : ρ.range ≤ orientationPreserving)
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ ρ.range ∧ (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite)
    (hfree : ∀ g ∈ ρ.range, ∀ q : UpperHalfSpace, g q = q → g = 1) :
    ∃ (n : ℕ) (S : CompleteStructure (MulAction.orbitRel.Quotient ρ.range UpperHalfSpace))
      (m l : Fin n → S.Γ) (g : Fin n → SL(2, ℂ)) (a b : Fin n → ℂ),
      0 < n ∧ S.Γ = ρ.range ∧ S.IsCuspCoordinates m l g a b ∧
      (∀ i, ∃ (c : TopManifold.boundary 3 M) (γ : Path (c : M) x),
        (FundamentalGroup.peripheralSubgroupB _ c γ).map ρ =
          Subgroup.closure {(m i).1, (l i).1}) ∧
      ∀ c : TopManifold.boundary 3 M, ∃ (i : Fin n) (γ : Path (c : M) x),
        (FundamentalGroup.peripheralSubgroupB _ c γ).map ρ =
          Subgroup.closure {(m i).1, (l i).1} := by
  have := hM.t2Space
  have := hM.pathConnectedSpace
  have := hM.locallyPathConnectedSpace
  obtain ⟨n, ⟨T'⟩⟩ := htori
  set T := T'.symm
  obtain ⟨k, hk, hk0, hkb, hko⟩ := TopManifold.exists_boundaryCollar hM
  -- the universal covering
  obtain ⟨E, _, _, p, hp, e₀, he₀⟩ := exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq
    (x₀ := x) (MulEquiv.inv' (FundamentalGroup M x)).toMonoidHom hM.semilocallySimplyConnected
  have : SimplyConnectedSpace E := hp.simplyConnectedSpace_of_bijective e₀ (by
    rw [he₀]; exact (MulEquiv.inv' _).bijective)
  obtain ⟨κ, α, hκ, hκα, hκsep, hgrp⟩ := exists_collarLift hp T k hk.injective hk0 e₀
  choose γ hγ using hgrp
  have hα : ∀ j, (α j).range =
      FundamentalGroup.peripheralSubgroupB _ (T (j, torusExp 0)) (γ j) := fun j => by
    ext g
    rw [hγ]
    constructor
    · rintro ⟨δ, hδ, rfl⟩
      rw [he₀]
      exact inv_mem hδ
    · exact fun hg => ⟨g⁻¹, inv_mem hg, by rw [he₀]; simp⟩
  -- components and classes
  have hcomp : ∀ i j, T (j, torusExp 0) ∈ connectedComponent (T (i, torusExp 0)) → i = j := by
    intro i j h
    have h1 := isPreconnected_connectedComponent.constant
      (f := fun y => (T.symm y).1) (continuous_fst.comp T.symm.continuous).continuousOn
      (mem_connectedComponent (x := T (i, torusExp 0))) h
    simpa using h1
  have hjoin : ∀ c : TopManifold.boundary 3 M, ∃ j, Joined c (T (j, torusExp 0)) := fun c => by
    refine ⟨(T.symm c).1, ?_⟩
    have h1 := (PathConnectedSpace.joined (T.symm c).2 (torusExp 0)).map
      (f := fun z => T ((T.symm c).1, z)) (by fun_prop)
    rwa [T.apply_symm_apply] at h1
  have hn : 0 < n := by
    obtain ⟨c, hc⟩ := hne
    exact Fin.pos (T.symm ⟨c, hc⟩).1
  have hclass : ∀ (j : Fin n) (g : FundamentalGroup M x), ∃ γ' : Path (T (j, torusExp 0) : M) x,
      FundamentalGroup.peripheralSubgroupB _ (T (j, torusExp 0)) γ' =
        (α j).range.map (MulAut.conj g).toMonoidHom := fun j g => by
    rw [hα]
    exact FundamentalGroup.exists_path_peripheralSubgroup_eq_map_conj _ _ _ g
  obtain ⟨P, u, w, hli, htr, hmeet⟩ := exists_cuspSystem ρ hρ hρo hpd hfree α
    (collarLift_injective hp hinj T k hk0 κ α hκ hκα)
    (fun g i j hle => by
      obtain ⟨γ', hγ'⟩ := hclass i g
      rw [← hγ', hα] at hle ⊢
      obtain ⟨hc, heq⟩ := hsep _ _ γ' (γ j) hle
      exact ⟨hcomp i j hc, heq.ge⟩)
    (fun H hH => by
      obtain ⟨C, hC, K, hK, hle⟩ := hperiph H hH
      obtain ⟨c, δ, rfl⟩ := hC
      obtain ⟨j, ⟨η⟩⟩ := hjoin c
      rw [FundamentalGroup.setOf_conj_peripheralSubgroup_of_joined _ η δ (γ j)] at hK
      obtain ⟨g, rfl⟩ := hK
      refine ⟨j, g⁻¹, ?_⟩
      rw [hα]
      refine (Subgroup.map_mono hle).trans_eq ?_
      rw [FundamentalGroup.map_conj_map_conjB, inv_mul_cancel, map_one]
      exact Subgroup.map_id _)
  -- the structure
  let S : CompleteStructure (MulAction.orbitRel.Quotient ρ.range UpperHalfSpace) :=
    ⟨ρ.range, hfree, hpd, Homeomorph.refl _⟩
  let m : Fin n → S.Γ := fun i => ⟨ρ (α i (Multiplicative.ofAdd (1, 0))), _, rfl⟩
  let l : Fin n → S.Γ := fun i => ⟨ρ (α i (Multiplicative.ofAdd (0, 1))), _, rfl⟩
  have hclos : ∀ i, (α i).range.map ρ = Subgroup.closure {(m i).1, (l i).1} := fun i =>
    map_range_eq_closure ρ (α i)
  obtain ⟨h, f, hh, hf, hfar⟩ := exists_collarMap hp T k hk hko κ α hκ hκsep ρ P u w hli htr S rfl
  obtain ⟨K, hK, hcov⟩ := exists_isCompact_cover_of_collarMap hM ⟨0, hn⟩ T k hk hk0 hkb hko S P u w
    hli (fun i j δ hδ p q hp hq hpq => by
      obtain ⟨g, rfl⟩ := hδ
      obtain ⟨rfl, ⟨m, rfl⟩⟩ := hmeet i j g p q hp hq hpq
      exact ⟨rfl, m.toAdd, fun y => htr i m.toAdd y⟩) hh f hf hfar
  refine ⟨n, S, m, l, P, u, w, hn, rfl, ⟨hli, fun i q => ?_, fun i q => ?_, ?_, K, hK, hcov⟩,
    fun i => ⟨_, γ i, by rw [← hα]; exact hclos i⟩, fun c => ?_⟩
  · refine (htr i (1, 0) q).trans (congrArg (P i • ·) (UpperHalfSpace.ext ?_ rfl))
    simp [UpperHalfSpace.shift, translation_apply_z]
  · refine (htr i (0, 1) q).trans (congrArg (P i • ·) (UpperHalfSpace.ext ?_ rfl))
    simp [UpperHalfSpace.shift, translation_apply_z]
  · rintro i j δ ⟨g, rfl⟩ ⟨y, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, ⟨q', hq', hqq⟩⟩
    obtain ⟨rfl, hg⟩ := hmeet i j g q q' hq hq' hqq.symm
    exact ⟨rfl, (hclos i).le ⟨g, hg, rfl⟩⟩
  · obtain ⟨j, ⟨η⟩⟩ := hjoin c
    refine ⟨j, (η.map continuous_subtype_val).trans (γ j), ?_⟩
    rw [FundamentalGroup.peripheralSubgroup_path_in, ← hα]
    exact hclos j

end Hyperbolic

end
