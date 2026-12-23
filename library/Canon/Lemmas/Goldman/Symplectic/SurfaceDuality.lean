/-
The cup product of cocycles of a path transport on a closed surface is nondegenerate on classes.
-/
import Canon.Lemmas.CassonGordon.Filling.OrbitSurface
import Canon.Lemmas.Goldman.Symplectic.EdgePairing
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupCocycle
import Canon.Lemmas.Manifold.FundamentalCycleCover

/-!
# Duality for the cocycles of a path transport on a closed surface

Let a path transport on a closed oriented surface, which need not be connected, act on a vector
space with an invariant nondegenerate symmetric form.  A cocycle of the transport whose pairings
with all cocycles vanish on a fundamental cycle is a coboundary on the loops at every point: the
component of the point carries a part of the cycle which is a fundamental cycle of the component,
a cocycle of its loops extends by zero to the other components, and the cup product of the cocycles
of a surface group is nondegenerate on classes.

## Main results

* `Goldman.exists_isTwistedCocycle_loopValue_eq`: every cocycle of the loops at a point extends.
* `Goldman.bijective_map_connectedComponent`: a component has the fundamental group of the space.
* `Goldman.exists_coboundary_of_forall_linearCombination_edgePairing_eq_zero`: the duality.
-/

open CategoryTheory Simplicial AlgebraicTopology MulOpposite SingularSimplex TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

/-- A component has the fundamental group of the space. -/
theorem bijective_map_connectedComponent {S : Type*} [TopologicalSpace S] (y : S)
    (f : C(connectedComponent y, S)) (hf : ∀ a, f a = a) :
    Function.Bijective (FundamentalGroup.map f ⟨y, mem_connectedComponent⟩) := by
  obtain rfl : f = ⟨Subtype.val, continuous_subtype_val⟩ := ContinuousMap.ext hf
  let yC : connectedComponent y := ⟨y, mem_connectedComponent⟩
  have hmap : ∀ p : Path yC yC,
      FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ yC
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
        FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (p.map continuous_subtype_val)) := fun p => rfl
  refine ⟨fun δ δ' h => ?_, fun δ => ?_⟩
  · obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath δ)
    obtain ⟨p', hp'⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath δ')
    obtain rfl : δ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := by rw [hp]
    obtain rfl : δ' = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p') := by rw [hp']
    obtain ⟨F⟩ := Path.Homotopic.Quotient.eq.1
      (show Path.Homotopic.Quotient.mk (p.map continuous_subtype_val) =
          Path.Homotopic.Quotient.mk (p'.map continuous_subtype_val) from h)
    have hF : ∀ z, F z ∈ connectedComponent y := fun z =>
      (isPreconnected_range F.continuous).subset_connectedComponent
        ⟨(0, 0), by simp [F.apply_zero]⟩ ⟨z, rfl⟩
    refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ⟨?_⟩)
    exact {
      toFun := fun z => ⟨F z, hF z⟩
      continuous_toFun := F.continuous.subtype_mk _
      map_zero_left := fun t => Subtype.ext (F.apply_zero t)
      map_one_left := fun t => Subtype.ext (F.apply_one t)
      prop' := fun s t ht => Subtype.ext (F.prop' s t ht) }
  · obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath δ)
    have hP : ∀ t, p t ∈ connectedComponent y := fun t =>
      (isPreconnected_range p.continuous).subset_connectedComponent ⟨0, p.source⟩ ⟨t, rfl⟩
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      { toFun := fun t => ⟨p t, hP t⟩
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target : Path yC yC }), ?_⟩
    rw [hmap]
    exact congrArg FundamentalGroup.fromPath hp

variable {X : Type} [TopologicalSpace X] {G : Type*} [Group G] {k : Type}
  {V : Type*} [AddCommGroup V]

section Extension

variable [CommRing k] [Module k V] {ρ : Representation k G V} {τ : PathTransport X G}

/-- **Every cocycle of the loops at a point extends to the paths of the space**, by zero off the
points joined to it. -/
theorem exists_isTwistedCocycle_loopValue_eq (y : X) (v : (FundamentalGroup X y)ᵐᵒᵖ → V)
    (hv : ∀ δ δ', v (δ * δ') = v δ + ρ (transportHom τ y δ) (v δ')) :
    ∃ (z : ∀ ⦃a b : X⦄, Path a b → V) (hz : IsTwistedCocycle ρ τ z),
      (∀ δ, hz.loopValue y δ = v δ) ∧ ∀ ⦃a b : X⦄ (p : Path a b), ¬ Joined y a → z p = 0 := by
  classical
  let q : ∀ a, Joined y a → Path y a := fun a h =>
    if e : a = y then (Path.refl y).cast rfl e else h.somePath
  let L : ∀ {a b : X}, Joined y a → Path a b → (FundamentalGroup X y)ᵐᵒᵖ := fun {a b} h p =>
    classElem (Path.Homotopic.Quotient.mk (((q a h).trans p).trans (q b (h.trans ⟨p⟩)).symm))
  let z : ∀ ⦃a b : X⦄, Path a b → V := fun a b p =>
    if h : Joined y a then ρ (τ.toFun (q a h))⁻¹ (v (L h p)) else 0
  have hL : ∀ {a b c : X} (h : Joined y a) (p : Path a b) (p' : Path b c),
      L h (p.trans p') = L h p * L (h.trans ⟨p⟩) p' := by
    intro a b c h p p'
    simp only [L, ← classElem_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (q b _)).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  have hφ : ∀ {a b : X} (h : Joined y a) (p : Path a b), transportHom τ y (L h p) =
      τ.toFun (q a h) * τ.toFun p * (τ.toFun (q b (h.trans ⟨p⟩)))⁻¹ := fun h p => by
    rw [← τ.toFun_symm, ← τ.map_trans, ← τ.map_trans]
    rfl
  have hz : IsTwistedCocycle ρ τ z := by
    refine ⟨fun a b p p' h => ?_, fun a b c p p' => ?_⟩
    · simp only [z, L, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 h]
    · by_cases h : Joined y a
      · simp only [z, dif_pos h, dif_pos (h.trans ⟨p⟩), hL, hv, map_add, hφ, map_mul,
          Module.End.mul_apply]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      · have h' : ¬ Joined y b := fun hb => h (hb.trans ⟨p.symm⟩)
        simp only [z, dif_neg h, dif_neg h', map_zero, add_zero]
  refine ⟨z, hz, fun δ => ?_, fun a b p h => dif_neg h⟩
  obtain ⟨p, rfl⟩ := exists_classElem_mk_eq δ
  have hq : ∀ h, q y h = Path.refl y := fun h => by simp [q]
  show z p = _
  simp only [z, dif_pos (Joined.refl y), L, hq, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl, τ.map_refl, inv_one,
    map_one, Module.End.one_apply, Path.Homotopic.Quotient.refl_trans]
  rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]

end Extension

section Duality

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] [CompactSpace X]
  [T2Space X] {o : Manifold.Orientation (𝓡 2) X} [Field k] [CharZero k] [Module k V]
  [FiniteDimensional k V] {ρ : Representation k G V} {τ : PathTransport X G}
  {B : LinearMap.BilinForm k V} {za : ∀ ⦃x y : X⦄, Path x y → V}

/-- **Duality**: a cocycle of the transport whose pairings with all cocycles vanish on a
fundamental cycle of a closed surface is a coboundary on the loops at every point. -/
theorem exists_coboundary_of_forall_linearCombination_edgePairing_eq_zero
    {z₀ : singularChain X 2} (hz₀ : Manifold.IsFundamentalCycle o z₀)
    (hB : ∀ g a b, B (ρ g a) (ρ g b) = B a b) (hs : ∀ a b, B a b = B b a) (hn : B.Nondegenerate)
    (hza : IsTwistedCocycle ρ τ za)
    (h : ∀ zb : ∀ ⦃x y : X⦄, Path x y → V, IsTwistedCocycle ρ τ zb →
      Finsupp.linearCombination ℤ (edgePairing ρ τ B za zb) z₀ = 0) (y : X) :
    ∃ v : V, ∀ p : Path y y, za p = ρ (τ.toFun p) v - v := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  -- the component of the point and the rest
  let U : Opens X := ⟨connectedComponent y, isOpen_connectedComponent⟩
  let U' : Opens X := ⟨(connectedComponent y)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
  let P : Bool → Opens X := fun b => cond b U U'
  have hd : Pairwise fun i j => Disjoint (P i : Set X) (P j) := by
    intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact absurd rfl hij
  have hcov : ∀ x, ∃ i, x ∈ P i := fun x =>
    if hx : x ∈ connectedComponent y then ⟨true, hx⟩ else ⟨false, hx⟩
  have hPc : ∀ i, CompactSpace (P i) := fun i => isCompact_iff_compactSpace.1 (by
    cases i
    · exact isOpen_connectedComponent.isClosed_compl.isCompact
    · exact isClosed_connectedComponent.isCompact)
  choose zP hzP using fun i =>
    Manifold.exists_isFundamentalCycle_of_compactSpace (o.restrictOpens (P i)) hfin
  obtain ⟨w, hw⟩ := hz₀.exists_boundary_eq_sum_restrictOpens_sub hd hcov hzP
  -- the fundamental group of the component
  let f : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let yU : U := ⟨y, mem_connectedComponent⟩
  obtain ⟨g, hS⟩ := Knot.CassonGordon.exists_isOfType_connectedComponent o y
  have : CompactSpace U := hPc true
  have : PathConnectedSpace U := hS.pathConnectedSpace
  obtain ⟨c, hc⟩ := exists_isFundamentalGroupCycle (o.restrictOpens U) (x := yU) hS
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS yU
  let j : (FundamentalGroup U yU)ᵐᵒᵖ ≃* (FundamentalGroup X y)ᵐᵒᵖ :=
    (MulEquiv.ofBijective (FundamentalGroup.map f yU)
      (bijective_map_connectedComponent y f fun _ => rfl)).op
  have hjτ : ∀ δ, transportHom τ y (j δ) = transportHom (τ.comap f) yU δ := fun δ => by
    obtain ⟨p, rfl⟩ := exists_classElem_mk_eq δ
    rfl
  have hjz : ∀ {z : ∀ ⦃a b : X⦄, Path a b → V} (hz : IsTwistedCocycle ρ τ z) (δ),
      hz.loopValue y (j δ) = (hz.comap f).loopValue yU δ := fun hz δ => by
    obtain ⟨p, rfl⟩ := exists_classElem_mk_eq δ
    rfl
  let ρ' : Representation k (SurfaceGroup g) V :=
    ρ.comp ((transportHom (τ.comap f) yU).comp e.symm.toMonoidHom)
  let u : SurfaceGroup g → V := fun a => (hza.comap f).loopValue yU (e.symm a)
  have hu : ∀ a b, u (a * b) = u a + ρ' a (u b) := fun a b => by
    simp only [u, map_mul, IsTwistedCocycle.loopValue_mul]
    rfl
  obtain ⟨v, hv⟩ := exists_coboundary_of_forall_cup_eq_zero (ρ := ρ') (B := B)
    (fun _ a b => hB _ a b) hn hs hu fun v' hv' => by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp [handleSum]
    obtain ⟨zb, hzb, hval, hout⟩ := exists_isTwistedCocycle_loopValue_eq (ρ := ρ) (τ := τ) y
      (fun δ => v' (e (j.symm δ))) fun δ δ' => by
        simp only [map_mul, hv', ρ', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          e.symm_apply_apply, ← hjτ, j.apply_symm_apply]
    have hvU : ∀ δ, (hzb.comap f).loopValue yU δ = v' (e δ) := fun δ => by
      rw [← hjz hzb, hval, j.symm_apply_apply]
    -- off the component the pairing vanishes
    have h0 : Finsupp.linearCombination ℤ (edgePairing ρ τ B za zb)
        (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ (zP false)) = 0 := by
      rw [linearCombination_edgePairing_push, Finsupp.linearCombination_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hs : ¬ Joined y (toMap s (stdSimplex.vertex 1) : X) := fun hj =>
        (toMap s (stdSimplex.vertex 1)).2 (pathComponent_subset_component y hj)
      simp [edgePairing, hout _ hs]
    have hbd : Finsupp.linearCombination ℤ (edgePairing ρ τ B za zb)
        (singularChainBoundary X 3 w) = 0 := by
      rw [← linearCombination_singularCoboundary_eq (R := k),
        singularCoboundary_edgePairing hB hza hzb]
      simp
    rw [hw, map_sub, h zb hzb, sub_zero, map_sum, Fintype.sum_bool, h0, add_zero,
      linearCombination_edgePairing_push] at hbd
    have hUc := hc.linearCombination_edgePairing (fun g a b => hB g a b) (hza.comap f)
      (hzb.comap f) (hzP true)
    obtain ⟨r, hr, hrel⟩ :=
      exists_forall_linearCombination_eq_handleSum (o.restrictOpens U) k hS hg e
    have hcup := hrel c hc
      (fun a b => B ((hza.comap f).loopValue yU a)
        (ρ (transportHom (τ.comap f) yU a) ((hzb.comap f).loopValue yU b)))
      (fun a b d => by
        simp only [IsTwistedCocycle.loopValue_mul, map_mul, map_add, Module.End.mul_apply,
          LinearMap.add_apply, hB]
        ring)
      (by
        have := (hza.comap f).loopValue_mul yU 1 1
        simp only [mul_one, map_one, Module.End.one_apply, left_eq_add] at this
        rw [this, map_zero, LinearMap.zero_apply])
    rw [← hUc] at hcup
    have hz0 := (mul_eq_zero.1 (hcup.symm.trans hbd)).resolve_left hr
    simpa only [u, hvU, e.apply_symm_apply, ρ', MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom] using hz0
  refine ⟨v, fun p => ?_⟩
  obtain ⟨δ, hδ⟩ := j.surjective (classElem (Path.Homotopic.Quotient.mk p))
  have hp := hv (e δ)
  simp only [u, ρ', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.symm_apply_apply,
    ← hjz hza, ← hjτ, hδ] at hp
  exact hp

end Duality

end Goldman

end
