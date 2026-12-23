import Canon.Bridge.Proofs.Hyperbolic.Endgame.TruncationGroup
import Canon.Bridge.Proofs.Hyperbolic.Truncation
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Centres
import Canon.Lemmas.Links3.Proofs.Hyperbolic.PeripheralStructure
import Canon.Published3.Hyperbolic.PeripheralStructure

/-!
# The peripheral structure of a cusped hyperbolic manifold

An oriented complete hyperbolic 3-manifold whose ends are cusps of rank two is the interior of a
compact 3-manifold.  The official peripheral structure of this manifold consists of the classes of
the groups of the cusps, the stabilisers of the parabolic fixed points.  So marked ends of a lattice
that is the group of such a manifold mark the cusps exactly when they represent this structure.

## Main results

* `Published3.Links.PeripheralStructure.exists_compactCore`: the compact manifold and the classes.
* `Published3.Links.PeripheralStructure.exists_marks_iff`: marked ends and peripheral structures.
-/

noncomputable section

open FundamentalGroup Hyperbolic LowDimensionalTopology LowDimensionalTopology.GraphSystems
open Published3.HyperboloidModel
open scoped MatrixGroups OnePoint

namespace Published3.Links.PeripheralStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- A translation in the coordinate `g` fixes the point at infinity of this coordinate. -/
theorem boundaryAction_eq_of_shift
    {γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} {g : SL(2, ℂ)} {w : ℂ}
    (h : ∀ p, γ (g • p) = g • Hyperbolic.UpperHalfSpace.shift w p) :
    boundaryAction γ (moebiusAtInfinity g ∞) = moebiusAtInfinity g ∞ := by
  rw [eq_conj_translation h, ← moebius_translationMatrix, ← map_mul, ← map_inv, ← map_mul,
    boundaryAction_moebius, ← moebiusAtInfinity_mul, inv_mul_cancel_right, moebiusAtInfinity_mul,
    show moebiusAtInfinity (translationMatrix w) ∞ = ∞ from OnePoint.smul_infty_eq_self_iff.2 rfl]

/-- The group of a cusp is the stabiliser of its point at infinity. -/
theorem mem_closure_iff (hS : S.IsOriented) {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)}
    {a b : Fin k → ℂ} (h : S.IsCuspCoordinates m l g a b) (i : Fin k) (γ : S.Γ) :
    γ ∈ Subgroup.closure {m i, l i} ↔
      boundaryAction γ (moebiusAtInfinity (g i) ∞) = moebiusAtInfinity (g i) ∞ := by
  constructor
  · intro hγ
    induction hγ using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact boundaryAction_eq_of_shift (h.shift_meridian i)
      · exact boundaryAction_eq_of_shift (h.shift_longitude i)
    | one => simp
    | mul x y _ _ hx hy => rw [Subgroup.coe_mul, map_mul, Homeomorph.mul_apply, hy, hx]
    | inv x _ hx =>
      rw [Subgroup.coe_inv, map_inv]
      conv_lhs => rw [← hx]
      exact (boundaryAction x.1).symm_apply_apply _
  · intro hγ
    obtain ⟨A, hA⟩ := MonoidHom.mem_range.1 (hS γ.2)
    rw [← Subgroup.mem_map_iff_mem S.Γ.subtype_injective, MonoidHom.map_closure, Set.image_pair]
    change γ.1 ∈ _
    rw [← hA]
    refine (h.eq_of_centre_eq (j := i) (hA ▸ γ.2) ?_).2
    rw [moebiusAtInfinity_mul, ← boundaryAction_moebius, hA, hγ]

/-- Under an isomorphism the conjugates of the stabiliser of a point are the subgroups that are the
stabiliser up to a conjugation. -/
theorem setOf_map_conj_eq {Γ : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
    {π : Type*} [Group π] (ψ : Γ ≃* π) {Q : Subgroup π} {p : OnePoint ℂ} (c : Γ)
    (h : ∀ γ, ψ (c * γ * c⁻¹) ∈ Q ↔ boundaryAction γ p = p) :
    {K | ∃ z, K = Q.map (MulAut.conj z).toMonoidHom} =
      {K | ∃ g, ∀ γ, ψ (g * γ * g⁻¹) ∈ K ↔ boundaryAction γ p = p} := by
  ext K
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨ψ.symm z * c, fun γ => ?_⟩
    rw [← h, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    simp [mul_assoc]
  · rintro ⟨g, hg⟩
    refine ⟨ψ (g * c⁻¹), Subgroup.ext fun w => ?_⟩
    obtain ⟨w, rfl⟩ := ψ.surjective w
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    have h1 := (hg (g⁻¹ * w * g)).trans (h _).symm
    simpa [mul_assoc] using h1

/-- **The compact core.**  An oriented complete hyperbolic 3-manifold whose ends are cusps is the
interior of a compact manifold.  An isomorphism of its group with the fundamental group of this
manifold carries the classes of the stabilisers of the parabolic fixed points to the classes of the
peripheral structure. -/
theorem exists_compactCore (hS : S.IsOriented) {k : ℕ} (B : S.CuspBasis k) :
    ∃ (N : Type) (_ : TopologicalSpace N) (x : N) (ψ : S.Γ ≃* FundamentalGroup N x),
      CompactSpace N ∧ Nonempty (((TopManifold.boundary 3 N)ᶜ : Set N) ≃ₜ X) ∧
      ∀ C, C ∈ peripheralStructureB 3 N x ↔ ∃ p, IsParabolicFixedPoint S.Γ p ∧
        C = {K | ∃ g, ∀ γ, ψ (g * γ * g⁻¹) ∈ K ↔ boundaryAction γ p = p} := by
  obtain ⟨g, a, b, M₀, e, H, hc, hm, hl, -⟩ := B.exists_isHoroballTruncationBy
  obtain ⟨-, y, ψ, h1, h2⟩ := H.exists_peripheralMulEquiv
  have key {Q : Subgroup (FundamentalGroup M₀ y)} {i : Fin k} {δ : otherGroup S.Γ}
      (hQ : Q.map ψ.toMonoidHom = (Subgroup.closure {H.translation i 0 1, H.translation i 1 0}).map
        (MulAut.conj δ).toMonoidHom) (A : S.Γ) :
      {K | ∃ z, K = Q.map (MulAut.conj z).toMonoidHom} =
        {K | ∃ g', ∀ γ, (otherGroupEquiv S.Γ).trans ψ.symm (g' * γ * g'⁻¹) ∈ K ↔
          boundaryAction γ (boundaryAction A (moebiusAtInfinity (g i) ∞)) =
            boundaryAction A (moebiusAtInfinity (g i) ∞)} := by
    refine setOf_map_conj_eq _ ((otherGroupEquiv S.Γ).symm δ * A⁻¹) fun γ => ?_
    have h3 : Subgroup.closure {H.translation i 0 1, H.translation i 1 0} =
        (Subgroup.closure {B.meridian i, B.longitude i}).map (otherGroupEquiv S.Γ).toMonoidHom := by
      rw [MonoidHom.map_closure, Set.image_pair, ← hm, ← hl]
      rfl
    rw [MulEquiv.trans_apply, ← Subgroup.mem_map_equiv (f := ψ), hQ, h3, Subgroup.mem_map_equiv,
      Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    have h4 : (otherGroupEquiv S.Γ).symm (δ⁻¹ * otherGroupEquiv S.Γ
        ((otherGroupEquiv S.Γ).symm δ * A⁻¹ * γ * ((otherGroupEquiv S.Γ).symm δ * A⁻¹)⁻¹) * δ) =
          A⁻¹ * γ * A := by
      simp [mul_assoc]
    rw [h4, mem_closure_iff hS hc, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul,
      map_mul, map_inv, Homeomorph.mul_apply, Homeomorph.mul_apply]
    exact (boundaryAction A.1).symm_apply_eq
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  obtain ⟨hM₀, -, -⟩ := H.isManifold_and_manifoldInterior_eq hE
  have hint := (TopManifold.IsTopologicalManifold.ofOther hM₀).compl_boundary_eq_other
  obtain ⟨f, -⟩ := H.exists_interior_homeomorph
  refine ⟨M₀, _, y, (otherGroupEquiv S.Γ).trans ψ.symm, H.compactSpace,
    ⟨((Homeomorph.setCongr hint).trans f).trans S.otherHomeomorph.symm⟩, fun C => ⟨?_, ?_⟩⟩
  · rintro ⟨c, γ, rfl⟩
    obtain ⟨i, γ', δ, hQ⟩ := h1 c
    refine ⟨_, ?_, (setOf_conj_peripheralSubgroup_eq _ c γ γ').trans (key hQ 1)⟩
    have h3 := hc.isParabolicFixedPoint_centre hS (A := 1) (by rw [map_one]; exact one_mem _) i
    rwa [Subgroup.coe_one, map_one, Homeomorph.one_apply, ← one_mul (g i)]
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨A, i, hA, rfl⟩ := hc.exists_centre_eq hS hp
    obtain ⟨c, γ, δ, hQ⟩ := h2 i
    refine ⟨c, γ, ?_⟩
    rw [key hQ ⟨_, hA⟩, boundaryAction_moebius, moebiusAtInfinity_mul]

/-- **Marked ends and peripheral structures.**  Let a lattice with a certificate be the group of an
oriented complete hyperbolic 3-manifold whose ends are cusps.  This manifold is the interior of a
compact manifold, and marked ends mark the cusps of the lattice exactly when they represent the
official peripheral structure of the compact manifold. -/
theorem exists_marks_iff {G J : Type*} [Group G] {D : LatticeData G J} {L : Subgroup G}
    {σ : G →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)} [Finite J] [L.Normal]
    [L.FiniteIndex] (htf : ∀ g ∈ L, IsOfFinOrder g → g = 1)
    (h : D.IsCertificate (conjUpperHalfSpace.comp σ) L) (hσ : σ.range = S.Γ) (hS : S.IsOriented)
    {k : ℕ} (B : S.CuspBasis k) :
    ∃ (N : Type) (_ : TopologicalSpace N) (x : N) (ψ : G ≃* FundamentalGroup N x),
      CompactSpace N ∧ Nonempty (((TopManifold.boundary 3 N)ᶜ : Set N) ≃ₜ X) ∧
      ∀ (ends : List ℕ) (m : ℕ → MarkedEnd G), D.Marks ends m ↔ Hyperbolic.IsPeripheralStructure
        fun e : {e // e ∈ ends} => ψ.toMonoidHom.comp (marking (m e)) := by
  obtain ⟨N, _, x, ψ, hN, hX, hC⟩ := exists_compactCore hS B
  have hinj : Function.Injective σ := fun a b e => h.injective (congrArg conjUpperHalfSpace e)
  let E : G ≃* S.Γ := (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hσ)
  refine ⟨N, _, x, E.trans ψ, hN, hX, fun ends m => (marks_iff htf h).trans ?_⟩
  have hmem (e : ℕ) (p : OnePoint ℂ) : ((E.trans ψ).toMonoidHom.comp (marking (m e))).range ∈
      {K | ∃ g, ∀ γ, ψ (g * γ * g⁻¹) ∈ K ↔ boundaryAction γ p = p} ↔
        ∃ g, ∀ z, g * z * g⁻¹ ∈ (m e).range ↔ boundaryAction (σ z) p = p := by
    have key (g z : G) : ψ (E g * E z * (E g)⁻¹) ∈
        ((E.trans ψ).toMonoidHom.comp (marking (m e))).range ↔ g * z * g⁻¹ ∈ (m e).range := by
      rw [← map_mul, ← map_inv, ← map_mul, ← MulEquiv.trans_apply, MonoidHom.range_comp,
        range_marking]
      exact Subgroup.mem_map_iff_mem (E.trans ψ).injective
    refine ⟨fun ⟨g, hg⟩ => ?_, fun ⟨g, hg⟩ => ⟨E g, fun γ => ?_⟩⟩
    · obtain ⟨g, rfl⟩ := E.surjective g
      exact ⟨g, fun z => (key g z).symm.trans (hg (E z))⟩
    · obtain ⟨z, rfl⟩ := E.surjective γ
      exact (key g z).trans (hg z)
  rw [hσ]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun e => (E.trans ψ).injective.comp ((injective_marking_iff _).2 (h1 e e.2)),
      fun e => ?_, fun C hCp => ?_⟩
    · obtain ⟨p, hp, hg⟩ := h2 e e.2
      exact ⟨_, (hC _).2 ⟨p, hp, rfl⟩, (hmem e p).2 hg⟩
    · obtain ⟨p, hp, rfl⟩ := (hC _).1 hCp
      obtain ⟨e, ⟨he, hg⟩, hu⟩ := h3 p hp
      exact ⟨⟨e, he⟩, (hmem e p).2 hg, fun e' h' => Subtype.ext (hu e' ⟨e'.2, (hmem e' p).1 h'⟩)⟩
  · intro hφ
    refine ⟨fun e he => (injective_marking_iff _).1 (Function.Injective.of_comp
      (f := E.trans ψ) (hφ.injective ⟨e, he⟩)), fun e he => ?_, fun p hp => ?_⟩
    · obtain ⟨C, hCp, hr⟩ := hφ.exists_mem ⟨e, he⟩
      obtain ⟨p, hp, rfl⟩ := (hC _).1 hCp
      exact ⟨p, hp, (hmem e p).1 hr⟩
    · obtain ⟨e, he, hu⟩ := hφ.existsUnique _ ((hC _).2 ⟨p, hp, rfl⟩)
      exact ⟨e, ⟨e.2, (hmem e p).1 he⟩, fun e' h' =>
        congrArg Subtype.val (hu ⟨e', h'.1⟩ ((hmem e' p).2 h'.2))⟩

end Published3.Links.PeripheralStructure
