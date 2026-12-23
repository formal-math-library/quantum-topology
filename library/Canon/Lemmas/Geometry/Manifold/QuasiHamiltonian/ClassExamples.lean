/-
Values of the two-form on generating fields, and spaces built from conjugacy classes and doubles.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CoadjointOrbitExample
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceIso
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceQuotient
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.DoublePair
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.SpaceConstructions

/-!
# The formula of conjugacy classes and further examples

In every quasi-Hamiltonian space the two-form pairs generating fields by the formula of conjugacy
classes; it vanishes on them where the square of the moment value is central.

## Main results

* `LieGroup.IsQuasiHamiltonian.apply_generatingVectorField_pair`.
* `LieGroup.QuasiHamiltonianSpace.exists_conjugacyClass_generated`,
  `LieGroup.QuasiHamiltonianSpace.exists_doublePair`,
  `LieGroup.QuasiHamiltonianSpace.exists_fusion_point`.
* `LieGroup.HamiltonianLoopSpace.exists_classLoopSpace`.
-/

open Set Function
open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace LieGroup

section Pair

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] {m : OrthogonalStructure I G}
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
  [MulAction G M] {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G}

/-- **The value on two generating fields** is the formula of conjugacy classes at the value of
the moment map. -/
theorem IsQuasiHamiltonian.apply_generatingVectorField_pair (h : IsQuasiHamiltonian J m σ Φ)
    (x : M) (ξ η : GroupLieAlgebra I G) :
    σ x ![generatingVectorField I J ξ x, generatingVectorField I J η x] =
      1 / 2 * (m.form (adjointRep I (Φ x) ξ) η - m.form (adjointRep I (Φ x) η) ξ) := by
  have := h.contMDiffSMul
  refine (h.moment x ξ (infinitesimalAt (G := G) I J x η)).trans ?_
  erw [momentDeriv_infinitesimalAt ((h.contMDiff_momentMap x).mdifferentiableAt (by simp))
    (fun g => h.momentMap_smul g x)]
  rw [one_div]
  exact (QuasiHamiltonian.skew_eq_moment (B := m.bilin) (m.bilin_adjointEquiv (Φ x)) m.bilin_comm
    ξ η).symm

/-- Where the square of the moment value is central the generating fields pair to zero. -/
theorem IsQuasiHamiltonian.apply_generatingVectorField_pair_eq_zero
    (h : IsQuasiHamiltonian J m σ Φ) (x : M) (hc : ∀ g : G, Commute (Φ x * Φ x) g)
    (ξ η : GroupLieAlgebra I G) :
    σ x ![generatingVectorField I J ξ x, generatingVectorField I J η x] = 0 := by
  rw [h.apply_generatingVectorField_pair]
  have hA : adjointRep I (Φ x) (adjointRep I (Φ x) η) = η := by
    rw [← adjointRep_mul]
    unfold adjointRep
    rw [show (fun b : G => Φ x * Φ x * b * (Φ x * Φ x)⁻¹) = id from funext fun b => by
      rw [(hc b).eq, mul_inv_cancel_right]; rfl, mfderiv_id]
    rfl
  have e := m.adjoint_invariant (Φ x) ξ (adjointRep I (Φ x) η)
  rw [hA] at e
  rw [e, show m.form ξ (adjointRep I (Φ x) η) = m.form (adjointRep I (Φ x) η) ξ from
    m.isSymm.eq _ _, sub_self, mul_zero]

end Pair

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {m : OrthogonalStructure 𝓘(ℝ, E) G}

/-- A conjugacy class as a space: its moment map is a homeomorphism onto the class and the
generating fields span every tangent space. -/
theorem QuasiHamiltonianSpace.exists_conjugacyClass_generated [CompactSpace G] [T2Space G]
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (c : G) :
    ∃ (d : ℕ) (M : QuasiHamiltonianSpace.{0} m d) (e : M.carrier ≃ₜ conjugatesOf c),
      (∀ p, (e p : G) = M.momentMap p) ∧
      (∀ (g : G) (p : M.carrier), (e (g • p) : G) = g * e p * g⁻¹) ∧
        ∀ p : M.carrier, Surjective fun ξ : GroupLieAlgebra 𝓘(ℝ, E) G =>
          generatingVectorField 𝓘(ℝ, E) (𝓡 d) ξ p := by
  obtain ⟨d, hch, hman, -, hsurj, τ, -, -, hτ⟩ := exists_isQuasiHamiltonian_conjugacyClass m hm c
  have hmem : ∀ k : G, k ∈ MulAction.orbit (ConjAct G) c ↔ k ∈ conjugatesOf c := fun k =>
    ConjAct.mem_orbit_conjAct.trans isConj_comm
  exact ⟨d,
    { carrier := MulAction.orbit (ConjAct G) c
      chartedSpace := hch
      isManifold := hman
      mulAction := MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
      form := τ
      momentMap := Subtype.val
      isQuasiHamiltonian := hτ },
    Homeomorph.setCongr (Set.ext hmem), fun _ => rfl, fun _ _ => rfl, hsurj⟩

/-- The double with the action of two copies of the group, as a space. -/
theorem QuasiHamiltonianSpace.exists_doublePair [T2Space G]
    [ChartedSpace (E × E) (G × G)] [LieGroup 𝓘(ℝ, E × E) ∞ (G × G)]
    (m₂ : OrthogonalStructure 𝓘(ℝ, E × E) (G × G)) {σ : (p : G × G) →
      TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, E)) p [⋀^Fin 2]→L[ℝ] ℝ}
    (h : letI := doublePairAction G
      IsQuasiHamiltonian (𝓘(ℝ, E).prod 𝓘(ℝ, E)) m₂ σ
        (fun p : G × G => (p.1 * p.2, p.1⁻¹ * p.2⁻¹))) :
    ∃ (d : ℕ) (M : QuasiHamiltonianSpace.{0} m₂ d) (e : M.carrier ≃ₜ G × G),
      ContMDiff (𝓡 d) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ e ∧
      (∀ (g : G × G) p,
        e (g • p) = (g.1 * (e p).1 * g.2⁻¹, g.2 * (e p).2 * g.1⁻¹)) ∧
      (∀ p, M.momentMap p = ((e p).1 * (e p).2, (e p).1⁻¹ * (e p).2⁻¹)) ∧
      M.form = Manifold.pullback (𝓡 d) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) e σ := by
  let act : MulAction (G × G) (G × G) := doublePairAction G
  obtain ⟨d, ch, mf, hf, hg⟩ :=
    (Homeomorph.refl (G × G)).exists_euclidean_chartedSpace (𝓘(ℝ, E).prod 𝓘(ℝ, E))
  have hq := h.comap hf hg (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  exact ⟨d,
    { carrier := G × G
      chartedSpace := ch
      isManifold := mf
      mulAction := act
      form := _
      momentMap := _
      isQuasiHamiltonian := hq },
    Homeomorph.refl (G × G), hf, fun _ _ => rfl, fun _ => rfl, rfl⟩

/-- **The point is a unit**: fusing a space with a point of moment value `1` gives the space. -/
theorem QuasiHamiltonianSpace.exists_fusion_point (hm : ∀ X, X ≠ 0 → 0 < m.form X X) {d : ℕ}
    (M : QuasiHamiltonianSpace.{v} m d) (P : QuasiHamiltonianSpace.{v} m 0)
    [Subsingleton P.carrier] (p₀ : P.carrier) (hP : ∀ p, P.momentMap p = 1) :
    ∃ (d' : ℕ) (F : QuasiHamiltonianSpace.{v} m d') (e : F.carrier ≃ₜ P.carrier × M.carrier),
      (∀ q, F.momentMap q = P.momentMap (e q).1 * M.momentMap (e q).2) ∧
      F.form = Manifold.pullback (𝓡 d') ((𝓡 0).prod (𝓡 d)) e
        (m.fusionForm ((𝓡 0).prod (𝓡 d))
          (Manifold.pullback ((𝓡 0).prod (𝓡 d)) (𝓡 0) Prod.fst P.form +
            Manifold.pullback ((𝓡 0).prod (𝓡 d)) (𝓡 d) Prod.snd M.form)
          (fun p => P.momentMap p.1) fun p => M.momentMap p.2) ∧
      F.IsIsomorphic M := by
  obtain ⟨d', F, e, hf, hg, hsmul, hmom, hform⟩ := exists_quasiHamiltonianSpace_fusion hm P M
  refine ⟨d', F, e, hmom, hform, ⟨⟨fun q => (e q).2, fun q => e.symm (p₀, q),
    fun q => e.injective (by rw [e.apply_symm_apply]; exact Prod.ext (Subsingleton.elim _ _) rfl),
    fun q => by simp⟩, contMDiff_snd.comp hf, hg.comp (contMDiff_const.prodMk contMDiff_id)⟩,
    fun g q => congrArg Prod.snd (hsmul g q), ?_, fun q => ?_⟩
  · rw [hform]
    have hz : m.fusionForm ((𝓡 0).prod (𝓡 d))
        (Manifold.pullback ((𝓡 0).prod (𝓡 d)) (𝓡 0) Prod.fst P.form +
          Manifold.pullback ((𝓡 0).prod (𝓡 d)) (𝓡 d) Prod.snd M.form)
        (fun p => P.momentMap p.1) (fun p => M.momentMap p.2) =
        Manifold.pullback ((𝓡 0).prod (𝓡 d)) (𝓡 d) Prod.snd M.form := by
      have h0 : Manifold.pullback ((𝓡 0).prod (𝓡 d)) (𝓡 0)
          (Prod.fst : P.carrier × M.carrier → P.carrier) P.form = 0 := funext fun x => by
        ext w
        exact (P.form x.1).map_coord_zero 0
          (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
      rw [h0, zero_add, show (fun p : P.carrier × M.carrier => P.momentMap p.1) = fun _ => 1 from
        funext fun p => hP _]
      refine eq_of_toBilin_eq fun x u w => ?_
      rw [fusionForm_toBilin, momentDeriv_const, momentDeriv_const]
      have h0' : ∀ z : E, m.bilin 0 z = 0 := fun z => LinearMap.map_zero₂ m.bilin z
      simp only [h0', sub_self, mul_zero, add_zero]
    rw [hz, ← Manifold.pullback_comp_form mdifferentiable_snd (hf.mdifferentiable (by simp))]
    rfl
  · show M.momentMap (e q).2 = _
    rw [hmom, hP, one_mul]

variable [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- **The loop group space over a conjugacy class, identified**: the holonomy manifold is
homeomorphic to the class by the moment map and has the formula of the class as two-form. -/
theorem HamiltonianLoopSpace.exists_classLoopSpace [ConnectedSpace G] (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (c : G) :
    ∃ (d : ℕ) (M : QuasiHamiltonianSpace.{0} m d) (N : HamiltonianLoopSpace.{0} m s)
      (q : N.carrier → M.carrier) (e : M.carrier ≃ₜ conjugatesOf c),
      N.IsFibreProduct M q ∧ M.IsHolonomyManifoldOf N q ∧ IsProperMap N.momentMap ∧
      (∀ p, (e p : G) = M.momentMap p) ∧
      ∀ p, (Surjective fun ξ : GroupLieAlgebra 𝓘(ℝ, E) G =>
          generatingVectorField 𝓘(ℝ, E) (𝓡 d) ξ p) ∧
        ∀ ξ η, M.form p ![generatingVectorField 𝓘(ℝ, E) (𝓡 d) ξ p,
            generatingVectorField 𝓘(ℝ, E) (𝓡 d) η p] =
          1 / 2 * (m.form (adjointRep 𝓘(ℝ, E) (e p : G) ξ) η -
            m.form (adjointRep 𝓘(ℝ, E) (e p : G) η) ξ) := by
  obtain ⟨d, M, e, he, -, hsurj⟩ := QuasiHamiltonianSpace.exists_conjugacyClass_generated hm c
  have hc : IsCompact (Set.range fun g : G => g * c * g⁻¹) :=
    isCompact_range ((((contMDiff_id (I := 𝓘(ℝ, E)) (n := ∞)).mul contMDiff_const).mul
      contMDiff_id.inv).continuous)
  have hr : (Set.range fun g : G => g * c * g⁻¹) = conjugatesOf c := Set.ext fun k =>
    ⟨fun ⟨g, hg⟩ => isConj_iff.2 ⟨g, hg⟩,
      fun h => let ⟨g, hg⟩ := isConj_iff.1 (h : IsConj c k); ⟨g, hg⟩⟩
  have : CompactSpace (conjugatesOf c) := isCompact_iff_compactSpace.1 (hr ▸ hc)
  have : CompactSpace M.carrier := e.symm.compactSpace
  obtain ⟨N, q, hF, hH, hp⟩ := M.exists_isFibreProduct (s := s) hm
  exact ⟨d, M, N, q, e, hF, hH, hp, he, fun p => ⟨hsurj p, fun ξ η => by
    rw [he]; exact M.isQuasiHamiltonian.apply_generatingVectorField_pair p ξ η⟩⟩

/-- Two loop group spaces with proper moment maps and one holonomy manifold are isomorphic. -/
theorem HamiltonianLoopSpace.isIsomorphic_of_isHolonomyManifoldOf [ConnectedSpace G] {d : ℕ}
    {M : QuasiHamiltonianSpace.{v} m d} {N N' : HamiltonianLoopSpace.{v} m s}
    {q : N.carrier → M.carrier} {q' : N'.carrier → M.carrier}
    (hN : IsProperMap N.momentMap) (hN' : IsProperMap N'.momentMap)
    (h : M.IsHolonomyManifoldOf N q) (h' : M.IsHolonomyManifoldOf N' q') :
    N.IsIsomorphic N' := by
  refine (h.1.exists_diffeomorph_iff m hN hN' h.2 h'.1 h'.2).2
    ⟨Diffeomorph.refl (𝓡 d) M.carrier ∞, fun _ _ => rfl, funext fun p => ?_, fun _ => rfl⟩
  ext w
  rw [Manifold.pullback_apply, Diffeomorph.coe_refl, mfderiv_id]
  rfl

/-- For a proper moment map the holonomy manifold is homeomorphic to the quotient by the based
loops. -/
theorem QuasiHamiltonianSpace.IsHolonomyManifoldOf.exists_homeomorph [ConnectedSpace G]
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) {d : ℕ} {M : QuasiHamiltonianSpace.{v} m d}
    {N : HamiltonianLoopSpace.{v} m s} {q : N.carrier → M.carrier}
    (h : M.IsHolonomyManifoldOf N q) (hN : IsProperMap N.momentMap) :
    ∃ f : HolonomyQuotient E G s N.carrier ≃ₜ M.carrier, ∀ x, f (Quotient.mk _ x) = q x := by
  have : CompactSpace (HolonomyQuotient E G s N.carrier) :=
    (N.isHamiltonian.exists_holonomyManifold hm hN).2.2.1
  have hw : ∀ x y : N.carrier,
      (MulAction.orbitRel (SobolevLoop.basedSubgroup E G s) N.carrier).r x y ↔ q x = q y :=
    fun x y => by
      rw [eq_comm (a := q x), IsHolonomyManifold.eq_iff h.1]
      exact ⟨fun ⟨γ, hγ⟩ => ⟨γ, γ.2, hγ⟩, fun ⟨γ, hγ, e⟩ => ⟨⟨γ, hγ⟩, e⟩⟩
  let f : HolonomyQuotient E G s N.carrier → M.carrier :=
    Quotient.lift q fun x y e => (hw x y).1 e
  have hb : Bijective f := ⟨fun u v => Quotient.inductionOn₂ u v fun x y e =>
    Quotient.sound ((hw x y).2 e), fun p => by
      obtain ⟨x, rfl⟩ := IsHolonomyManifold.surjective h.1 p
      exact ⟨Quotient.mk _ x, rfl⟩⟩
  have hc : Continuous f := h.1.contMDiff.continuous.quotient_lift _
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hc, fun x => rfl⟩

/-- The invariant open preimage of an open set of moment values invariant under the gauge
action. -/
theorem HamiltonianLoopSpace.exists_restrict_preimage (N : HamiltonianLoopSpace.{v} m s)
    (U : Set (LoopConnection E s)) (hU : IsOpen U)
    (hinv : ∀ (γ : SobolevLoop E G s), ∀ A ∈ U, γ.gaugeAction A ∈ U) :
    ∃ (V : TopologicalSpace.Opens N.carrier)
      (hV : ∀ (γ : SobolevLoop E G s), ∀ x ∈ V, γ • x ∈ V),
      (∀ x, x ∈ V ↔ N.momentMap x ∈ U) ∧
        Set.range (N.restrict V hV).momentMap = Set.range N.momentMap ∩ U := by
  refine ⟨⟨N.momentMap ⁻¹' U, hU.preimage N.isHamiltonian.contMDiff_momentMap.continuous⟩,
    fun γ x hx => ?_, fun x => Iff.rfl, Set.ext fun A => ⟨?_, ?_⟩⟩
  · show N.momentMap (γ • x) ∈ U
    rw [N.isHamiltonian.momentMap_smul]
    exact hinv γ _ hx
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x.1, rfl⟩, x.2⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨⟨x, hx⟩, rfl⟩

end LieGroup

end
