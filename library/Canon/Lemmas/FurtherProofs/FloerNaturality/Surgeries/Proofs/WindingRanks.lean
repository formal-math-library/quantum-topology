/-
Ranks of the windings that die in two handlebodies.
-/
import Canon.Lemmas.Combinatorics.BipartiteFlow
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.ExchangeWindings
import Canon.Lemmas.Surface.PuncturedBorderedType

/-!
# Ranks of windings

The windings that die in two handlebodies with the same boundary are a free abelian group: the dual
of the first homology of the three-manifold.  Its rank drops by at most one when one circle is
exchanged, and grows by one with a handle over which a circle bounds on both sides.  It is zero if
the windings that die on one of the sides span all windings modulo two.

## Main results

* `FurtherProofs.FloerNaturality.BasedSurface.exists_isOfType`: the genus of a based surface;
* `FurtherProofs.FloerNaturality.IsCircleExchange.finrank_le`: the exchange of one circle;
* `FurtherProofs.FloerNaturality.Cut.finrank_addCut`: one more handle on both sides;
* `FurtherProofs.FloerNaturality.inf_windings_eq_bot`: rank zero.
-/

noncomputable section

open Set Canon Bruschlinsky FloerAnalysis.BDC Module
open BipartiteFlow (finrank_range_add_finrank_ker)
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface}

variable (F) in
/-- A based surface is a closed surface of some genus. -/
theorem BasedSurface.exists_isOfType : ∃ g, Surface.IsOfType F g 0 0 := by
  let e := Manifold.OverHalfSpace.diffeomorph 2 F ∞
  obtain ⟨o, -⟩ := (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
    (.ofOther F.surface.orientation) e).exists
  have := e.toHomeomorph.t2Space
  have := e.toHomeomorph.compactSpace
  have : ConnectedSpace (Manifold.OverHalfSpace 2 F) :=
    e.toHomeomorph.surjective.connectedSpace e.toHomeomorph.continuous
  obtain ⟨g, hg⟩ := Surface.exists_isOfType_connectedComponent_of_boundary_eq_empty o
    ModelWithCorners.Boundaryless.boundary_eq_empty (e F.point)
  exact ⟨g, hg.of_homeomorph (((Homeomorph.setCongr
    (PreconnectedSpace.connectedComponent_eq_univ _)).trans (Homeomorph.Set.univ _)).trans
      e.toHomeomorph.symm)⟩

/-- The classes of maps from a based surface to the circle are finitely generated. -/
instance : Module.Finite ℤ (H1 F) := F.exists_isOfType.choose_spec.finrank_H1.1

/-- The classes of maps from a based surface to the circle are a free abelian group. -/
instance : Module.Free ℤ (H1 F) :=
  have := StableMappingClass.Moduli.isTorsionFree_H1 F
  Module.free_of_finite_type_torsion_free'

variable {V X X' : Body F} {γ : SimpleClosedCurve (𝓡 2) F}

/-- **The exchange of one circle** lowers the rank of the windings that die on both sides by at most
one. -/
theorem IsCircleExchange.finrank_le (h : IsCircleExchange X X' γ) :
    finrank ℤ ↥(V.windings ⊓ X.windings) ≤ finrank ℤ ↥(V.windings ⊓ X'.windings) + 1 := by
  obtain ⟨β, A, -, -, -, hX, hX'⟩ := h.exists_windings
  set N := Submodule.span ℤ ((fun α => degree (curveMap α)) '' A) with hN
  let f : ↥(V.windings ⊓ X.windings) →ₗ[ℤ] (H1 F →ₗ[ℤ] ℤ) ⧸ N := N.mkQ ∘ₗ Submodule.subtype _
  rw [← finrank_range_add_finrank_ker f, add_comm]
  refine add_le_add ?_ ?_
  · rw [(Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨L, hL, rfl⟩
    refine ⟨L.2.1, ?_⟩
    rw [hX']
    exact Submodule.span_mono (subset_insert _ _) ((Submodule.Quotient.mk_eq_zero N).1 hL)
  · refine (Submodule.finrank_mono (t := Submodule.span ℤ {N.mkQ (degree (curveMap β))}) ?_).trans
      ((finrank_span_le_card _).trans (by rw [toFinset_singleton, Finset.card_singleton]))
    rintro _ ⟨L, rfl⟩
    obtain ⟨k, u, hu, hL⟩ := Submodule.mem_span_insert.1 (hX.le L.2.2)
    refine Submodule.mem_span_singleton.2 ⟨k, ?_⟩
    rw [← map_smul, eq_comm]
    refine (Submodule.Quotient.eq N).2 ?_
    rwa [Submodule.subtype_apply, hL, add_sub_cancel_left]

/-- **One more handle** over which a circle bounds on both sides adds one to the rank of the
windings that die on both sides. -/
theorem Cut.finrank_addCut (K : Cut F) (V X : Body K.base) :
    finrank ℤ ↥((K.addCut V).windings ⊓ (K.addCut X).windings) =
      finrank ℤ ↥(V.windings ⊓ X.windings) + 1 := by
  let P : Submodule ℤ ((H1 K.base →ₗ[ℤ] ℤ) × (H1 F →ₗ[ℤ] ℤ)) := AddSubgroup.toIntSubmodule
    { carrier := {z | z.1 ∈ V.windings ⊓ X.windings ∧ K.IsWinding K.curve.range z.1 z.2}
      zero_mem' := ⟨zero_mem _, isWinding_zero K.notMem⟩
      add_mem' := fun h h' => ⟨add_mem h.1 h'.1, h.2.add h'.2⟩
      neg_mem' := fun h => ⟨neg_mem h.1, h.2.neg⟩ }
  let p := LinearMap.fst ℤ _ _ ∘ₗ P.subtype
  let q := LinearMap.snd ℤ _ _ ∘ₗ P.subtype
  have hq : Function.Injective q := fun z z' hz => by
    obtain ⟨⟨L₀, L⟩, h₀, h⟩ := z
    obtain ⟨⟨L₀', L'⟩, h₀', h'⟩ := z'
    obtain rfl : L = L' := hz
    exact Subtype.ext (Prod.ext (h.unique h' subset_rfl subset_rfl) rfl)
  have hq' : LinearMap.range q = (K.addCut V).windings ⊓ (K.addCut X).windings := by
    ext L
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨mem_windings_addCut.2 ⟨_, z.2.1.1, z.2.2⟩, mem_windings_addCut.2 ⟨_, z.2.1.2, z.2.2⟩⟩
    · rintro ⟨hL, hL'⟩
      obtain ⟨L₀, h₀, h⟩ := mem_windings_addCut.1 hL
      obtain ⟨L₁, h₁, h'⟩ := mem_windings_addCut.1 hL'
      obtain rfl := h.unique h' subset_rfl subset_rfl
      exact ⟨⟨(L₀, L), ⟨h₀, h₁⟩, h⟩, rfl⟩
  have hp : LinearMap.range p = V.windings ⊓ X.windings := by
    ext L
    constructor
    · rintro ⟨z, rfl⟩
      exact z.2.1
    · intro hL
      obtain ⟨e⟩ := K.nonempty_dual
      obtain ⟨M, hM⟩ := exists_isWinding e hL.1
      exact ⟨⟨(L, M), hL, hM.mono subset_union_left⟩, rfl⟩
  have hD : (LinearMap.ker p).map q = Submodule.span ℤ {degree (curveMap K.curve)} := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · rintro _ ⟨⟨⟨L₀, L⟩, _, h⟩, h₀, rfl⟩
      obtain rfl : L₀ = 0 := h₀
      obtain ⟨m, hm⟩ := h.exists_smul_eq
      exact Submodule.mem_span_singleton.2 ⟨m, hm.symm⟩
    · obtain ⟨L₀, h₀, h⟩ := mem_windings_addCut.1 (bounds_addCut (⊥ : Body K.base)).degree_mem
      obtain ⟨x, hx, rfl⟩ := Body.mem_windings.1 h₀
      rw [Subgroup.mem_bot.1 hx, winding_one] at h
      exact ⟨⟨(0, _), zero_mem _, h⟩, rfl, rfl⟩
  have hD0 : degree (curveMap K.curve) ≠ 0 := fun h0 => by
    obtain ⟨e⟩ := K.nonempty_dual
    obtain ⟨δ, -, hδ⟩ := exists_dualClass e.curve
    have h1 := hδ K.curve e.isTransverse.symm (inter_comm _ _ ▸ e.crossing)
    rw [h0] at h1
    simp at h1
  rw [← hq', ← hp, ← (LinearEquiv.ofInjective q hq).finrank_eq, ← finrank_range_add_finrank_ker p,
    (Submodule.equivMapOfInjective q hq _).finrank_eq, hD,
    ← (LinearEquiv.toSpanNonzeroSingleton ℤ _ _ hD0).finrank_eq, finrank_self]

/-- **No winding dies on both sides** if those that die on one of the sides span all windings modulo
two. -/
theorem inf_windings_eq_bot
    (hV : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), V.IsCompleteSystem a)
    (hX : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), X.IsCompleteSystem a)
    (h : ∀ L : H1 F →ₗ[ℤ] ℤ, ∃ L₁ ∈ V.windings, ∃ L₂ ∈ X.windings, ∃ N, L₁ + L₂ + (N + N) = L) :
    V.windings ⊓ X.windings = ⊥ := by
  obtain ⟨g, hg⟩ := F.exists_isOfType
  have hM : finrank ℤ (H1 F →ₗ[ℤ] ℤ) = 2 * g := by
    rw [finrank_linearMap, finrank_self, mul_one, hg.finrank_H1.2.2 rfl]
  have hg' : ∀ {W : Body F}, (∃ (n : ℕ) (a : Fin n → SimpleClosedCurve (𝓡 2) F),
      W.IsCompleteSystem a) → finrank ℤ W.windings ≤ g := by
    rintro W ⟨n, a, ha⟩
    obtain rfl := ha.isOfType.genus_unique hg
    rw [ha.isOfSystem.windings_eq, windingSpan_range]
    exact (finrank_range_le_card _).trans (Fintype.card_fin _).le
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(2 : ℤ)}) (⊤ : Submodule ℤ ((H1 F →ₗ[ℤ] ℤ) ⧸ (V.windings ⊔ X.windings)))
    Module.Finite.fg_top fun L _ => by
      obtain ⟨L, rfl⟩ := Submodule.Quotient.mk_surjective _ L
      obtain ⟨L₁, h₁, L₂, h₂, N, rfl⟩ := h L
      rw [show (Submodule.Quotient.mk (L₁ + L₂ + (N + N)) :
        (H1 F →ₗ[ℤ] ℤ) ⧸ (V.windings ⊔ X.windings)) = (2 : ℤ) • Submodule.Quotient.mk N by
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, two_smul, add_sub_cancel_right]
          exact Submodule.add_mem_sup h₁ h₂]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self 2) trivial
  have hr0 : r ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.1 hr
    omega
  have hs : finrank ℤ (H1 F →ₗ[ℤ] ℤ) ≤ finrank ℤ ↥(V.windings ⊔ X.windings) :=
    LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict _
      (LinearMap.lsmul ℤ (H1 F →ₗ[ℤ] ℤ) r) fun L => (Submodule.Quotient.mk_eq_zero _).1
        (hr' (Submodule.Quotient.mk L) trivial)) fun L L' hL =>
          smul_right_injective _ hr0 (congrArg Subtype.val hL)
  have h1 := Submodule.rank_sup_add_rank_inf_eq V.windings X.windings
  simp only [← finrank_eq_rank] at h1
  norm_cast at h1
  have h2 := hg' hV
  have h3 := hg' hX
  exact Submodule.finrank_eq_zero.1 (by omega)

end FurtherProofs.FloerNaturality

end
