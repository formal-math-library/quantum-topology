/-
Almost all cocycles of an outer piece extend to the manifold.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.OuterGroups
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Proofs.TorusPieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.Arcs

/-!
# The groups of the outer pieces are an outer family

Let `A` be a three-manifold with boundary `S`, injective on fundamental groups, which is cut along
tori, and let the fundamental group of `A` lie in a group with separating finite quotients.  Almost
all cocycles of an outer piece, with values in functions on a finite quotient, extend to cocycles of
`A` which are coboundaries on the tori of `S` in the piece and on the components of `S` in other
pieces.

## Main results

* `UniversalPairing.exists_finset_linearMap_extension_arc`: almost all cocycles of a piece extend.
* `UniversalPairing.isOuterFamily_pieceHom`: the groups of the outer pieces are an outer family.
-/

open BordismB Canon.ProfiniteBoundary Filter FundamentalGroup NormalSurfaces.TorusUniqueness Set
  Topology FieldTheoryResults.UniversalPairing

open Function (Injective)

noncomputable section

namespace Canon.ProfiniteBoundary

variable {X Y G : Type*} [Group X] [Group Y] [Group G] {f : X →* G} {z : X → G → ℝ} {S : Set X}

/-- A cocycle that is a coboundary on a set is one on every conjugate of the set. -/
theorem IsCocycle.isCoboundaryOn_conj (hz : IsCocycle f z) (h : IsCoboundaryOn f z S) (q : X) :
    IsCoboundaryOn f z ((fun s => q * s * q⁻¹) '' S) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨fun x => u (x * f q) - z q x, ?_⟩
  rintro _ ⟨s, hs, rfl⟩ x
  beta_reduce
  rw [hz, hz, hu s hs, hz.map_inv]
  simp only [map_mul, _root_.map_inv, mul_assoc, inv_mul_cancel, mul_one]
  ring

/-- Coboundaries pull back. -/
theorem IsCoboundaryOn.comp (h : IsCoboundaryOn f z S) (p : Y →* X) {S' : Set Y}
    (hS : MapsTo p S' S) : IsCoboundaryOn (f.comp p) (fun g => z (p g)) S' :=
  h.imp fun _ hu _ hg => hu _ (hS hg)

end Canon.ProfiniteBoundary

namespace UniversalPairing

section Space

variable {N M G : Type} [TopologicalSpace N] [TopologicalSpace M] [Group G] {P : Set M} {s : N}
  {bd : C(N, M)} {a : M} {x₀ : P}

/-- The peripheral group of a component outside a piece, seen from the piece. -/
theorem exists_eq_map_of_notMem (hP : ∀ t ∈ connectedComponent s, bd t ∉ P)
    (h : Path a (inclusionMap P x₀)) (g : Path a (bd s)) (ℓ : FundamentalGroup N s) :
    ∃ ℓ', fundamentalGroupMulEquivOfPath h (peripheral bd g ℓ) =
      fundamentalGroupMulEquivOfPath (g.symm.trans h) (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Pᶜ, M)) ⟨bd s, hP s mem_connectedComponent⟩
          ℓ') := by
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective ℓ
  have hq : ∀ t, bd (q t) ∉ P := fun t => hP _ ((isPreconnected_range
    q.continuous).subset_connectedComponent ⟨0, q.source⟩ ⟨t, rfl⟩)
  refine ⟨fromPath (.mk ⟨⟨fun t => ⟨bd (q t), hq t⟩, by fun_prop⟩,
    Subtype.ext (congrArg bd q.source), Subtype.ext (congrArg bd q.target)⟩), ?_⟩
  rw [fundamentalGroupMulEquivOfPath_trans]
  refine congrArg _ ?_
  obtain ⟨c, hc⟩ := (fundamentalGroupMulEquivOfPath g).surjective
    (FundamentalGroup.map bd s (Path.Homotopic.Quotient.mk q))
  have h1 := fundamentalGroupMulEquivOfPath_symm_apply g c
  rw [hc] at h1
  refine Eq.trans ?_ h1.symm
  exact (congrArg (fundamentalGroupMulEquivOfPath g).symm hc).symm.trans
    (MulEquiv.symm_apply_apply _ c)

/-- A cocycle that is a coboundary on a peripheral group is one along every arc. -/
theorem isCoboundaryOn_range_peripheral {f : FundamentalGroup M a →* G}
    {z : FundamentalGroup M a → G → ℝ} (hz : IsCocycle f z) {g : Path a (bd s)}
    (h : IsCoboundaryOn f z (range (peripheral bd g))) (g' : Path a (bd s)) :
    IsCoboundaryOn f z (range (peripheral bd g')) := by
  refine (hz.isCoboundaryOn_conj h (fromPath (.mk (g.trans g'.symm)))).mono ?_
  rintro _ ⟨ℓ, rfl⟩
  exact ⟨_, mem_range_self ℓ, (peripheral_eq_conj _ g g' ℓ).symm⟩

/-- The group of a torus. -/
theorem exists_mulEquiv_of_torus (hs : Nonempty (connectedComponent s ≃ₜ Circle × Circle)) :
    Nonempty (Multiplicative ℤ × Multiplicative ℤ ≃*
      FundamentalGroup (connectedComponent s) (componentPoint s)) := by
  obtain ⟨τ⟩ := hs
  exact ⟨((MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective τ
    (componentPoint s))).trans (torusEquiv _ _)).symm⟩

end Space

variable {S : ClosedOrientedManifold 2} {A : SigmaManifold S} {F : TopBandFamily A.carrier}
  {a : A.carrier}

/-- **Almost all cocycles of a piece extend** to the manifold, by coboundaries on the tori of the
boundary in the piece and on the components of the boundary outside it. -/
theorem exists_finset_linearMap_extension_arc {x : A.carrier} (hx : x ∈ F.cut) {x₀ : F.piece x}
    (h : Path a x₀) (hinj : ∀ s, Injective (FundamentalGroup.map (boundaryInclusion A) s))
    (g : ∀ c : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out c)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Finset (FundamentalGroup A.carrier a), 1 ∉ B ∧ ∀ {G : Type} [Group G] [Finite G]
      (f : FundamentalGroup A.carrier a →* G), (∀ c ∈ B, f c ≠ 1) →
        ∃ (n : ℕ) (Φ : (FundamentalGroup (F.piece x) x₀ → G → ℝ) →ₗ[ℝ] Fin n → ℝ),
          n ≤ ε * Nat.card G ∧
          ∀ w, IsCocycle (f.comp (peripheral (inclusionMap (F.piece x)) h)) w → Φ w = 0 →
            ∃ W, IsCocycle f W ∧
              (∀ c, W (peripheral (inclusionMap (F.piece x)) h c) = w c) ∧
              ∀ c, (c ∈ nonTori S → boundaryInclusion A (Quotient.out c) ∉ F.piece x) →
                IsCoboundaryOn f W (range (peripheral (boundaryInclusion A) (g c))) := by
  classical
  have hloc := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hfin : Finite (ConnectedComponents S.carrier) := finite_of_compact_of_discrete
  have := secondCountableTopology_carrier A
  let κ := fundamentalGroupMulEquivOfPath h
  -- the tori of the boundary in the piece
  let ι' := {c : ConnectedComponents S.carrier //
    c ∉ nonTori S ∧ boundaryInclusion A (Quotient.out c) ∈ F.piece x}
  have hι' (c : ι') : ∀ t ∈ connectedComponent (Quotient.out c.1),
      boundaryInclusion A t ∈ F.piece x := fun t ht =>
    (connectedComponentIn_eq c.2.2).superset (boundaryInclusion_mem_piece A F ht)
  have hE (c : ι') : Nonempty (Multiplicative ℤ × Multiplicative ℤ ≃*
      FundamentalGroup (connectedComponent (Quotient.out c.1)) (componentPoint _)) :=
    exists_mulEquiv_of_torus (not_isEmpty_iff.1 c.2.1)
  let E (c : ι') := (hE c).some
  have : PathConnectedSpace (F.piece x) := by
    have := connectedSpace_piece A hx
    exact (isTopologicalManifold_piece A hx).pathConnectedSpace
  let γ (c : ι') : Path x₀ (componentMap (boundaryInclusion A) (hι' c) (componentPoint _)) :=
    PathConnectedSpace.somePath _ _
  let ψ (c : ι') : Multiplicative ℤ × Multiplicative ℤ →* FundamentalGroup (F.piece x) x₀ :=
    (peripheral (componentMap (boundaryInclusion A) (hι' c)) (γ c)).comp (E c).toMonoidHom
  have hψ (c : ι') : Injective (ψ c) := by
    refine Function.Injective.comp (g := peripheral (componentMap (boundaryInclusion A) (hι' c))
      (γ c)) ((peripheral_injective_iff _ _).2 ?_) (E c).injective
    refine Canon.fundamentalGroup_map_injective_of_comp
      (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(F.piece x, A.carrier))) ?_
    have h : ⇑(FundamentalGroup.map ((boundaryInclusion A).comp ⟨Subtype.val,
        continuous_subtype_val⟩) (componentPoint (Quotient.out c.1))) =
        FundamentalGroup.map (boundaryInclusion A) (Quotient.out c.1) ∘ componentEquiv _ :=
      funext fun q => FundamentalGroup.map_comp_apply _ _ _ q
    exact h ▸ (hinj _).comp (componentEquiv _).injective
  obtain ⟨B, hB1, hB⟩ := exists_finset_linearMap_extension_piece F hx hψ hε
  refine ⟨B.image κ.symm, fun h1 => ?_, fun f hf => ?_⟩
  · obtain ⟨b, hb, hb1⟩ := Finset.mem_image.1 h1
    exact hB1 ((MulEquiv.map_eq_one_iff κ.symm).1 hb1 ▸ hb)
  obtain ⟨n, Φ, hn, hΦ⟩ := hB (f.comp κ.symm.toMonoidHom) fun c hc =>
    hf _ (Finset.mem_image_of_mem _ hc)
  refine ⟨n, Φ, hn, fun w hw h0 => ?_⟩
  obtain ⟨z, hz, hz1, hz2, hz3⟩ := hΦ w hw h0
  have hκ : (f.comp κ.symm.toMonoidHom).comp κ.toMonoidHom = f :=
    MonoidHom.ext fun c => congrArg f (κ.symm_apply_apply c)
  have hW : IsCocycle f fun c => z (κ c) := hκ ▸ hz.comp κ.toMonoidHom
  have hmap {S' : Set (FundamentalGroup A.carrier x₀)} {S'' : Set (FundamentalGroup A.carrier a)}
      (h : IsCoboundaryOn (f.comp κ.symm.toMonoidHom) z S') (hS : MapsTo κ S'' S') :
      IsCoboundaryOn f (fun c => z (κ c)) S'' :=
    hκ ▸ h.comp κ.toMonoidHom hS
  refine ⟨fun c => z (κ c), hW, fun c => (congrArg z (κ.apply_symm_apply _)).trans (hz1 c),
    fun c hc => ?_⟩
  by_cases hcx : boundaryInclusion A (Quotient.out c) ∈ F.piece x
  · let i : ι' := ⟨c, fun h => hc h hcx, hcx⟩
    refine isCoboundaryOn_range_peripheral hW
      (g := h.trans ((γ i).map (inclusionMap _).continuous)) (hmap (hz2 i) ?_) _
    rintro _ ⟨ℓ, rfl⟩
    obtain ⟨ℓ, rfl⟩ := (componentEquiv _).surjective ℓ
    obtain ⟨q, rfl⟩ := (E i).surjective ℓ
    exact ⟨q, ((congrArg κ (peripheral_componentMap (boundaryInclusion A) (hι' i) h (γ i)
      (E i q))).symm.trans (κ.apply_symm_apply _)).symm⟩
  · refine hmap (hz3 ⟨_, hcx⟩ ((g c).symm.trans h)) ?_
    rintro _ ⟨ℓ, rfl⟩
    obtain ⟨ℓ', hℓ⟩ := exists_eq_map_of_notMem (P := F.piece x) (fun t ht htx => hcx
      ((connectedComponentIn_eq htx).superset (boundaryInclusion_mem_piece A F
        (connectedComponent_eq ht ▸ mem_connectedComponent)))) h (g c) ℓ
    exact ⟨ℓ', hℓ.symm⟩

/-- **The groups of the outer pieces are an outer family.** -/
theorem isOuterFamily_pieceHom {P : Type*} [Group P] {G : ℕ → Type} [∀ k, Group (G k)]
    [∀ k, Fintype (G k)] {π : ∀ k, P →* G k} (hπ : ∀ p ≠ 1, ∀ᶠ k in atTop, π k p ≠ 1)
    {e : FundamentalGroup A.carrier a →* P} (he : Injective e) (Γ : OuterArcs A F a)
    (hinj : ∀ s, Injective (FundamentalGroup.map (boundaryInclusion A) s))
    {g : ∀ c : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out c))}
    (hg : ∀ i : nonTori S, g i = Γ.toSurface i) :
    IsOuterFamily π e (fun c => peripheral (boundaryInclusion A) (g c)) Γ.pieceHom
      Γ.componentHom where
  apply_eq v₀ i c := by rw [Γ.pieceHom_componentHom, hg]
  exists_extend v₀ ε hε := by
    obtain ⟨i₀, rfl⟩ : ∃ i₀, outerPiece A F i₀ = v₀ := by
      obtain ⟨_, i, rfl⟩ := v₀
      exact ⟨i, rfl⟩
    obtain ⟨B, hB1, hB⟩ := exists_finset_linearMap_extension_arc
      (boundaryInclusion_mem_cut A F (Quotient.out i₀.1)) (Γ.arc (outerPiece A F i₀)) hinj g hε
    have hBk : ∀ᶠ k in atTop, ∀ c ∈ B, π k (e c) ≠ 1 :=
      (eventually_all_finset B).2 fun c hc => hπ _ fun h => hB1
        (he (h.trans (map_one e).symm) ▸ hc)
    filter_upwards [hBk] with k hk
    obtain ⟨n, Φ, hn, hΦ⟩ := hB ((π k).comp e) hk
    refine ⟨n, Φ, by rwa [Nat.card_eq_fintype_card] at hn, fun w hw h0 => ?_⟩
    obtain ⟨W, hW, hW1, hW2⟩ := hΦ w hw h0
    have key (c : ConnectedComponents S.carrier) : ∃ t : G k → ℝ,
        (∀ h : c ∈ nonTori S, outerPiece A F ⟨c, h⟩ = outerPiece A F i₀ → t = 0) ∧
        ((∀ h : c ∈ nonTori S, outerPiece A F ⟨c, h⟩ ≠ outerPiece A F i₀) →
          ∀ q x, W (peripheral (boundaryInclusion A) (g c) q) x =
            t (x * π k (e (peripheral (boundaryInclusion A) (g c) q))) - t x) := by
      by_cases hc : ∀ h : c ∈ nonTori S, outerPiece A F ⟨c, h⟩ ≠ outerPiece A F i₀
      · obtain ⟨t, ht⟩ := hW2 c fun h hx => hc h (Subtype.ext (connectedComponentIn_eq hx).symm)
        exact ⟨t, fun h hx => absurd hx (hc h), fun _ q => ht _ (mem_range_self q)⟩
      · exact ⟨0, fun _ _ => rfl, fun h => absurd h hc⟩
    choose t ht0 ht using key
    refine ⟨W, t, hW, fun i q x => ?_, ht⟩
    rw [ht0 _ i.1.2 i.2, hg, ← Γ.pieceHom_componentHom]
    exact (congrFun (hW1 _) x).trans (by simp)

end UniversalPairing

end
