/-
Surgeries of pairs of handlebodies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BodyPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryTheory

/-!
# Surgeries of pairs of handlebodies

Let some circles of a complete system of a handlebody be exchanged for dual ones, while the other
handlebody with the same boundary stays.  The two closed manifolds are joined by two-handles.  When
the relations among the windings that die in the three handlebodies come from relations between two
of them, the second homology of these handles comes from the boundary.  This is kept by
diffeomorphisms and by more handles on both sides.

## Main definitions

* `FurtherProofs.FloerNaturality.IsSurgery`: surgeries of handlebodies.
* `FurtherProofs.FloerNaturality.BodyPair.IsUpperSurgery`,
  `FurtherProofs.FloerNaturality.BodyPair.IsLowerSurgery`: surgeries of pairs without torsion.

## Main results

* `FurtherProofs.FloerNaturality.IsSurgery.addCut`,
  `FurtherProofs.FloerNaturality.IsSurgery.addDual`: surgeries with one more handle.
* `FurtherProofs.FloerNaturality.isSurgery_dual`: the circle of a handle for a dual one.
-/

noncomputable section

open Set Canon Bruschlinsky FloerAnalysis.BDC
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface}

/-- Some circles of a complete system of `X` are exchanged for dual ones, which gives one of `X'`,
and up to multiples every relation among windings that die in `V`, `X` and `X'` is a sum of
relations between two of these handlebodies. -/
structure IsSurgery (V X X' : Body F) : Prop where
  exists_system : ∃ (g : ℕ) (b b' : Fin g → SimpleClosedCurve (𝓡 2) F),
    IsExchangeSystem (⊤ : Body F) X X' b b'
  exists_relation : ∀ L ∈ X.windings, ∀ L' ∈ X'.windings, L + L' ∈ V.windings →
    ∃ k : ℤ, k ≠ 0 ∧ ∃ N ∈ X.windings ⊓ X'.windings, k • L + N ∈ V.windings

/-- Exchanges for circles that bound in a handlebody are such in a larger one. -/
theorem IsExchangeSystem.mono {V V' X X' : Body F} {g : ℕ}
    {b b' : Fin g → SimpleClosedCurve (𝓡 2) F} (h : IsExchangeSystem V X X' b b') (hV : V ≤ V') :
    IsExchangeSystem V' X X' b b' :=
  ⟨h.left, h.right, h.disjoint, fun i => (h.exchange i).imp_right (And.imp_left (·.mono hV))⟩

/-- All circles bound in the whole group. -/
theorem Body.bounds_top (γ : SimpleClosedCurve (𝓡 2) F) : Body.Bounds (⊤ : Body F) γ := by
  obtain ⟨_, h⟩ := Body.exists_loopRepresents γ
  exact Body.bounds_iff.2 ⟨_, Subgroup.mem_top _, h⟩

/-- Exchanges back. -/
theorem IsExchangeSystem.symm {X X' : Body F} {g : ℕ} {b b' : Fin g → SimpleClosedCurve (𝓡 2) F}
    (h : IsExchangeSystem (⊤ : Body F) X X' b b') : IsExchangeSystem (⊤ : Body F) X' X b' b :=
  ⟨h.right, h.left, fun i j hij => (h.disjoint j i hij.symm).symm, fun i => (h.exchange i).imp
    Eq.symm fun ⟨_, ht, x, hx⟩ => ⟨Body.bounds_top _, ht.symm, x, (inter_comm _ _).trans hx⟩⟩

namespace Cut

variable {K : Cut F} {e : K.Dual} {X : Body K.base} {L : H1 F →ₗ[ℤ] ℤ}

/-- **Windings of a handlebody with one more handle**, over which a dual circle bounds. -/
theorem mem_windings_addDual : L ∈ (K.addDual e X).windings ↔ ∃ L₀ ∈ X.windings, ∃ L₁,
    K.IsWinding (K.curve.range ∪ e.curve.range) L₀ L₁ ∧
      ∃ m : ℤ, L₁ + m • degree (curveMap e.curve) = L := by
  have hA : F.point ∉ K.curve.range ∪ e.curve.range := fun h => h.elim K.notMem e.notMem
  constructor
  · intro hL
    have h1 : L ∈ (K.windings hA X).toIntSubmodule ⊔
        Submodule.span ℤ {degree (curveMap e.curve)} := by
      refine Submodule.span_le.2 ?_ (Body.mem_windings_normalClosure.1 hL)
      rintro _ ⟨_, ⟨p, q, hp, hq, hV, rfl⟩ | ⟨u, p, hp, rfl⟩, rfl⟩
      · exact Submodule.mem_sup_left
          ⟨_, Body.mem_windings.2 ⟨_, hV, rfl⟩, p, q, hp, hq, rfl, rfl⟩
      · refine Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨1, ?_⟩)
        rw [one_smul]
        refine (winding_conj u p fun t => ?_).symm
        rw [curveMap_exp, hp, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    obtain ⟨L₁, ⟨L₀, h₀, h₁⟩, L₂, h₂, hL⟩ := Submodule.mem_sup.1 h1
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 h₂
    exact ⟨L₀, h₀, L₁, h₁, m, hL⟩
  · rintro ⟨L₀, h₀, L₁, h₁, m, rfl⟩
    exact add_mem (h₁.mem_addDual h₀) (Submodule.smul_mem _ _ (bounds_add (some e) X).degree_mem)

/-- Windings after surgery come from windings along loops off the circle and a dual circle. -/
theorem exists_isWinding (e : K.Dual) {L₀ : H1 K.base →ₗ[ℤ] ℤ} (h : L₀ ∈ X.windings) :
    ∃ L, K.IsWinding (K.curve.range ∪ e.curve.range) L₀ L := by
  obtain ⟨x, -, rfl⟩ := Body.mem_windings.1 h
  obtain ⟨p, q, hp, hq, -, rfl⟩ := K.exists_loop_off e finite_empty (notMem_empty _) x
  exact ⟨_, p, q, hp, hq, rfl, rfl⟩

/-- The windings along multiples of a loop. -/
theorem IsWinding.smul {A : Set F} {L₀ : H1 K.base →ₗ[ℤ] ℤ} (h : K.IsWinding A L₀ L)
    (hA : F.point ∉ A) (k : ℤ) : K.IsWinding A (k • L₀) (k • L) :=
  let G : AddSubgroup ((H1 K.base →ₗ[ℤ] ℤ) × (H1 F →ₗ[ℤ] ℤ)) :=
    { carrier := {z | K.IsWinding A z.1 z.2}
      zero_mem' := isWinding_zero hA
      add_mem' := fun h h' => h.add h'
      neg_mem' := fun h => h.neg }
  G.zsmul_mem (x := (L₀, L)) h k

/-- Windings off the circle of a cut have no part along a dual circle. -/
theorem IsWinding.dual_eq_zero {L₀ L₀' : H1 K.base →ₗ[ℤ] ℤ} {m : ℤ}
    (h : K.IsWinding K.curve.range L₀ L)
    (h' : K.IsWinding K.curve.range L₀' (L + m • degree (curveMap e.curve))) : m = 0 := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_dualClass K.curve
  have h0 : ∀ {L₀ L}, K.IsWinding K.curve.range L₀ L → L δ = 0 := by
    rintro _ _ ⟨p, q, hp, -, -, rfl⟩
    exact hδ p hp
  have h3 := h0 h'
  have h4 := hδ' e.curve e.isTransverse e.crossing
  rw [LinearMap.add_apply, h0 h, zero_add, LinearMap.smul_apply, smul_eq_mul] at h3
  exact (mul_eq_zero.1 h3).resolve_right fun h0 => by simp [h0] at h4

end Cut

/-- The surgery on no circle. -/
theorem IsSurgery.refl (V : Body F) {X : Body F}
    (h : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) F), X.IsCompleteSystem a) :
    IsSurgery V X X where
  exists_system := let ⟨g, a, ha⟩ := h; ⟨g, a, a, .refl ha⟩
  exists_relation L _ L' hL' hV := ⟨1, one_ne_zero, L', ⟨hL', hL'⟩, by rwa [one_smul]⟩

/-- Surgeries back. -/
theorem IsSurgery.symm {V X X' : Body F} (h : IsSurgery V X X') : IsSurgery V X' X where
  exists_system := let ⟨g, b, b', hb⟩ := h.exists_system; ⟨g, b', b, hb.symm⟩
  exists_relation L hL L' hL' hV := by
    obtain ⟨k, hk, M, hM, hkM⟩ := h.exists_relation L' hL' L hL (add_comm L L' ▸ hV)
    refine ⟨k, hk, -M, ⟨neg_mem hM.2, neg_mem hM.1⟩, ?_⟩
    have e : k • L + -M = k • (L + L') - (k • L' + M) := by module
    exact e ▸ sub_mem (zsmul_mem hV k) hkM

namespace IsSurgery

variable {K : Cut F} {V X X' : Body K.base}

/-- Surgeries with one more handle, over which the circle of the cut bounds in all handlebodies. -/
theorem addCut (h : IsSurgery V X X') : IsSurgery (K.addCut V) (K.addCut X) (K.addCut X') where
  exists_system := by
    obtain ⟨g, b, b', hb⟩ := h.exists_system
    obtain ⟨c, c', hc⟩ := (hb.exists_handle inferInstance K.nonempty_dual.some).1
    exact ⟨_, c, c', hc.mono le_top⟩
  exists_relation L hL L' hL' hV := by
    obtain ⟨M, hM, h₁⟩ := Cut.mem_windings_addCut.1 hL
    obtain ⟨M', hM', h₁'⟩ := Cut.mem_windings_addCut.1 hL'
    obtain ⟨N, hN, h₂⟩ := Cut.mem_windings_addCut.1 hV
    obtain rfl := h₂.unique (h₁.add h₁') subset_rfl subset_rfl
    obtain ⟨k, hk, N, hNX, hNV⟩ := h.exists_relation M hM M' hM' hN
    obtain ⟨e⟩ := K.nonempty_dual
    obtain ⟨R, hR⟩ := Cut.exists_isWinding e hNX.1
    have hR' := hR.mono subset_union_left
    exact ⟨k, hk, R, ⟨Cut.mem_windings_addCut.2 ⟨N, hNX.1, hR'⟩,
      Cut.mem_windings_addCut.2 ⟨N, hNX.2, hR'⟩⟩,
      Cut.mem_windings_addCut.2 ⟨_, hNV, (h₁.smul K.notMem k).add hR'⟩⟩

/-- Surgeries with one more handle, over which a dual circle bounds in the handlebodies with the
surgery. -/
theorem addDual (h : IsSurgery V X X') (e : K.Dual) :
    IsSurgery (K.addCut V) (K.addDual e X) (K.addDual e X') where
  exists_system := by
    obtain ⟨g, b, b', hb⟩ := h.exists_system
    obtain ⟨c, c', hc⟩ := (hb.exists_handle inferInstance e).2.1
    exact ⟨_, c, c', hc.mono le_top⟩
  exists_relation L hL L' hL' hV := by
    obtain ⟨M, hM, L₁, h₁, m, rfl⟩ := Cut.mem_windings_addDual.1 hL
    obtain ⟨M', hM', L₁', h₁', m', rfl⟩ := Cut.mem_windings_addDual.1 hL'
    obtain ⟨N, hN, h₂⟩ := Cut.mem_windings_addCut.1 hV
    have hA : F.point ∉ K.curve.range ∪ e.curve.range := fun h => h.elim K.notMem e.notMem
    obtain rfl : m' = -m := eq_neg_of_add_eq_zero_right <|
      ((h₁.add h₁').mono subset_union_left).dual_eq_zero (e := e) (by
        rwa [add_smul, add_add_add_comm])
    have e₁ : L₁ + m • degree (curveMap e.curve) + (L₁' + -m • degree (curveMap e.curve)) =
        L₁ + L₁' := by module
    rw [e₁] at h₂
    obtain rfl := h₂.unique (h₁.add h₁') subset_rfl subset_union_left
    obtain ⟨k, hk, N, hNX, hNV⟩ := h.exists_relation M hM M' hM' hN
    obtain ⟨R, hR⟩ := Cut.exists_isWinding e hNX.1
    refine ⟨k, hk, R + (-(k * m)) • degree (curveMap e.curve),
      ⟨Cut.mem_windings_addDual.2 ⟨N, hNX.1, R, hR, _, rfl⟩,
        Cut.mem_windings_addDual.2 ⟨N, hNX.2, R, hR, _, rfl⟩⟩,
      Cut.mem_windings_addCut.2 ⟨_, hNV, ?_⟩⟩
    have e₂ : k • (L₁ + m • degree (curveMap e.curve)) +
        (R + -(k * m) • degree (curveMap e.curve)) = k • L₁ + R := by module
    exact e₂ ▸ ((h₁.smul hA k).add hR).mono subset_union_left

/-- Surgeries with one more handle, over which a dual circle bounds in the other handlebody. -/
theorem addDual_left (h : IsSurgery V X X') (e : K.Dual) :
    IsSurgery (K.addDual e V) (K.addCut X) (K.addCut X') where
  exists_system := h.addCut.exists_system
  exists_relation L hL L' hL' hV := by
    obtain ⟨M, hM, h₁⟩ := Cut.mem_windings_addCut.1 hL
    obtain ⟨M', hM', h₁'⟩ := Cut.mem_windings_addCut.1 hL'
    obtain ⟨hN, -⟩ := (h₁.add h₁').of_mem_addDual hV
    obtain ⟨k, hk, N, hNX, hNV⟩ := h.exists_relation M hM M' hM' hN
    obtain ⟨R, hR⟩ := Cut.exists_isWinding e hNV
    have hR' := (hR.mono subset_union_left).add (h₁.smul K.notMem k).neg
    rw [add_neg_cancel_comm] at hR'
    exact ⟨k, hk, R + -(k • L), ⟨Cut.mem_windings_addCut.2 ⟨N, hNX.1, hR'⟩,
      Cut.mem_windings_addCut.2 ⟨N, hNX.2, hR'⟩⟩,
      by rw [add_comm R, add_neg_cancel_left]; exact hR.mem_addDual hNV⟩

/-- Surgeries with one more handle, over which the circle of the cut bounds after the surgery and a
dual circle before. -/
theorem addDual_addCut (h : IsSurgery V X X') (e : K.Dual) :
    IsSurgery (K.addCut V) (K.addDual e X) (K.addCut X') where
  exists_system := by
    obtain ⟨g, b, b', hb⟩ := h.exists_system
    obtain ⟨c, c', hc⟩ := (hb.exists_handle inferInstance e).2.2
    exact ⟨_, c, c', hc.mono le_top⟩
  exists_relation L hL L' hL' hV := by
    obtain ⟨M, hM, L₁, h₁, m, rfl⟩ := Cut.mem_windings_addDual.1 hL
    obtain ⟨M', hM', h₁'⟩ := Cut.mem_windings_addCut.1 hL'
    obtain ⟨N, hN, h₂⟩ := Cut.mem_windings_addCut.1 hV
    have h₃ := (h₁.mono subset_union_left).add h₁'
    obtain rfl : m = 0 := h₃.dual_eq_zero (e := e) (by rwa [add_right_comm])
    rw [zero_smul, add_zero] at h₂ ⊢
    obtain rfl := h₂.unique h₃ subset_rfl subset_rfl
    obtain ⟨k, hk, N, hNX, hNV⟩ := h.exists_relation M hM M' hM' hN
    obtain ⟨R, hR⟩ := Cut.exists_isWinding e hNX.1
    have hR' := hR.mono subset_union_left
    exact ⟨k, hk, R, ⟨hR.mem_addDual hNX.1, Cut.mem_windings_addCut.2 ⟨N, hNX.2, hR'⟩⟩,
      Cut.mem_windings_addCut.2 ⟨_, hNV, ((h₁.mono subset_union_left).smul K.notMem k).add hR'⟩⟩

end IsSurgery

/-- The windings of the image of a handlebody. -/
theorem Body.mem_windings_map {V : Body F} {g : Diffeo F F'} {L : H1 F' →ₗ[ℤ] ℤ} :
    L ∈ Body.windings (V.map g.loops) ↔ ∃ L₀ ∈ V.windings, L₀ ∘ₗ g.pullback = L := by
  constructor
  · intro h
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := Body.mem_windings.1 h
    exact ⟨_, Body.mem_windings.2 ⟨x, hx, rfl⟩, (g.winding_loops x).symm⟩
  · rintro ⟨L₀, h, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Body.mem_windings.1 h
    exact Body.mem_windings.2 ⟨_, Subgroup.mem_map_of_mem _ hx, g.winding_loops x⟩

/-- Diffeomorphisms carry surgeries along. -/
theorem IsSurgery.map {V X X' : Body F} (h : IsSurgery V X X') (g : Diffeo F F') :
    IsSurgery (V.map g.loops) (X.map g.loops) (X'.map g.loops) where
  exists_system := by
    obtain ⟨n, b, b', hb⟩ := h.exists_system
    exact ⟨n, _, _, (hb.map inferInstance g).mono le_top⟩
  exists_relation L hL L' hL' hV := by
    obtain ⟨M, hM, rfl⟩ := Body.mem_windings_map.1 hL
    obtain ⟨M', hM', rfl⟩ := Body.mem_windings_map.1 hL'
    obtain ⟨N, hN, h₁⟩ := Body.mem_windings_map.1 hV
    rw [← LinearMap.add_comp, LinearMap.cancel_right g.pullback_surjective] at h₁
    obtain ⟨k, hk, N, hNX, hNV⟩ := h.exists_relation M hM M' hM' (h₁ ▸ hN)
    exact ⟨k, hk, N ∘ₗ g.pullback, ⟨Body.mem_windings_map.2 ⟨N, hNX.1, rfl⟩,
      Body.mem_windings_map.2 ⟨N, hNX.2, rfl⟩⟩, Body.mem_windings_map.2 ⟨_, hNV, rfl⟩⟩

/-- **The exchange of the circle of a cut for a dual one.** -/
theorem isSurgery_dual {K : Cut F} (e : K.Dual) {V X : Body K.base}
    (h : ∃ (g : ℕ) (a : Fin g → SimpleClosedCurve (𝓡 2) K.base), V.IsCompleteSystem a) :
    IsSurgery (K.addDual e X) (K.addCut V) (K.addDual e V) where
  exists_system := by
    obtain ⟨g, a, ha⟩ := h
    obtain ⟨c, c', hc⟩ := ((IsExchangeSystem.refl (V := ⊤) ha).exists_handle inferInstance e).2.2
    exact ⟨_, c', c, (hc.mono le_top).symm⟩
  exists_relation L hL L' hL' hX := by
    obtain ⟨M, hM, h₁⟩ := Cut.mem_windings_addCut.1 hL
    obtain ⟨M', hM', L₁, h₁', m, rfl⟩ := Cut.mem_windings_addDual.1 hL'
    have h₂ : L + L₁ ∈ (K.addDual e X).windings := by
      have h₃ := sub_mem hX (Submodule.smul_mem _ m (Cut.bounds_add (some e) X).degree_mem)
      rwa [← add_assoc, add_sub_assoc, show K.rim (some e) = e.curve from rfl, sub_self,
        add_zero] at h₃
    obtain ⟨-, h₃⟩ := (h₁.add (h₁'.mono subset_union_left)).of_mem_addDual h₂
    have h₄ := h₃.add h₁'.neg
    rw [add_neg_cancel_right, add_neg_cancel_right] at h₄
    exact ⟨1, one_ne_zero, -L, ⟨neg_mem hL, neg_mem (h₄.mem_addDual hM)⟩, by simp⟩

namespace Cut.IsCrossed

variable {K L : Cut F} {θ : Diffeo K.base L.base}

/-- Crossed cuts in the other order. -/
theorem symm (h : K.IsCrossed L θ) : L.IsCrossed K θ.symm where
  isTransverse := h.isTransverse.symm
  crossing := inter_comm K.curve.range _ ▸ h.crossing
  loops_eq hp hq hq' := by
    rw [← h.loops_eq (fun t => union_comm L.curve.range _ ▸ hp t) hq' hq]
    exact DFunLike.congr_fun θ.loops_symm_comp _

/-- The handlebody in which the second circle bounds over the new handle. -/
theorem addCut_map (h : K.IsCrossed L θ) (V : Body K.base) :
    L.addCut (V.map θ.loops) = K.addDual h.dual V := by
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal (union_subset ?_ ?_))
  · have hn : (K.addDual h.dual V).Normal := Cut.normal_add (some h.dual) V
    let ρ := QuotientGroup.mk' (K.addDual h.dual V)
    have hρ : ρ.ker = K.addDual h.dual V := QuotientGroup.ker_mk' _
    obtain ⟨ρ', h₁⟩ := L.exists_lifts (ρ := ρ) (hρ.symm ▸ Cut.bounds_add (some h.dual) V)
    have h₂ : V.map θ.loops ≤ ρ'.ker := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨p, q, hp, hq, -, rfl⟩ := K.exists_loop_off h.dual finite_empty (notMem_empty _) x
      have hp' : ∀ t, p t ∉ L.curve.range := fun t ht => hp t (.inr ht)
      obtain ⟨q', hq'⟩ := L.exists_image p hp'
      rw [h.loops_eq hp hq hq', MonoidHom.mem_ker, ← h₁.apply_eq p q' hp' hq', ← MonoidHom.mem_ker,
        hρ]
      exact Subgroup.subset_normalClosure (.inl ⟨p, q, hp, hq, hx, rfl⟩)
    refine (Subgroup.normalClosure_le_normal ?_).trans hρ.le
    rintro _ ⟨p, q, hp, hq, hV, rfl⟩
    exact (h₁.apply_eq p q hp hq).trans (h₂ hV)
  · rintro _ ⟨p, q, hp, hq, hV, rfl⟩
    obtain ⟨q', hq'⟩ := L.exists_image p fun t ht => hp t (.inr ht)
    exact Subgroup.subset_normalClosure ⟨p, q', fun t ht => hp t (.inr ht), hq',
      h.loops_eq hp hq hq' ▸ Subgroup.mem_map_of_mem _ hV, rfl⟩
  · rintro _ ⟨u, p, hp, rfl⟩
    exact (L.bounds_addCut _).mem inferInstance ⟨p, u, hp, rfl⟩

end Cut.IsCrossed

namespace BodyPair

/-- The Chern class vanishes on the windings that die on both sides. -/
def IsTorsion (P : BodyPair F) : Prop := ∀ z ∈ P.label, z.2 = 0

/-- A surgery of the second handlebody of a pair, with torsion Chern classes. -/
structure IsUpperSurgery (P Q : BodyPair F) : Prop where
  lower_eq : Q.lower = P.lower
  left : P.IsTorsion
  right : Q.IsTorsion
  isSurgery : IsSurgery P.lower P.upper Q.upper

/-- A surgery of the first handlebody of a pair, with torsion Chern classes. -/
structure IsLowerSurgery (P Q : BodyPair F) : Prop where
  upper_eq : Q.upper = P.upper
  left : P.IsTorsion
  right : Q.IsTorsion
  isSurgery : IsSurgery P.upper P.lower Q.lower

variable {P Q : BodyPair F}

/-- The surgery on no circle. -/
theorem IsUpperSurgery.refl (h : P.IsTorsion) : P.IsUpperSurgery P :=
  ⟨rfl, h, h, .refl _ P.exists_upper⟩

/-- Surgeries of the second handlebody back. -/
theorem IsUpperSurgery.symm (h : P.IsUpperSurgery Q) : Q.IsUpperSurgery P :=
  ⟨h.lower_eq.symm, h.right, h.left, h.lower_eq ▸ h.isSurgery.symm⟩

/-- Surgeries of the first handlebody back. -/
theorem IsLowerSurgery.symm (h : P.IsLowerSurgery Q) : Q.IsLowerSurgery P :=
  ⟨h.upper_eq.symm, h.right, h.left, h.upper_eq ▸ h.isSurgery.symm⟩

/-- Diffeomorphisms carry torsion classes to such classes. -/
theorem IsTorsion.move (h : P.IsTorsion) (g : Diffeo F F') : (P.move g).IsTorsion := by
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz

/-- Diffeomorphisms carry surgeries of the second handlebody along. -/
theorem IsUpperSurgery.move (h : P.IsUpperSurgery Q) (g : Diffeo F F') :
    (P.move g).IsUpperSurgery (Q.move g) :=
  ⟨congrArg (Subgroup.map g.loops) h.lower_eq, h.left.move g, h.right.move g, h.isSurgery.map g⟩

/-- Diffeomorphisms carry surgeries of the first handlebody along. -/
theorem IsLowerSurgery.move (h : P.IsLowerSurgery Q) (g : Diffeo F F') :
    (P.move g).IsLowerSurgery (Q.move g) :=
  ⟨congrArg (Subgroup.map g.loops) h.upper_eq, h.left.move g, h.right.move g, h.isSurgery.map g⟩

variable (K : Cut F) (e : K.Dual) {P Q : BodyPair K.base}

/-- Torsion classes with one more handle on both sides. -/
theorem IsTorsion.sum (h : P.IsTorsion) : (P.sum K).IsTorsion := fun _ ⟨_, h₀, _⟩ => h _ h₀

/-- Torsion classes after a bend. -/
theorem IsTorsion.bend (h : P.IsTorsion) : (P.bend K e).IsTorsion := fun _ ⟨_, h₀, _⟩ => h _ h₀

/-- Surgeries of the second handlebody with one more handle. -/
theorem IsUpperSurgery.sum (h : P.IsUpperSurgery Q) : (P.sum K).IsUpperSurgery (Q.sum K) :=
  ⟨congrArg K.addCut h.lower_eq, h.left.sum K, h.right.sum K, h.isSurgery.addCut⟩

/-- Surgeries of the second handlebody after a bend. -/
theorem IsUpperSurgery.bend (h : P.IsUpperSurgery Q) : (P.bend K e).IsUpperSurgery (Q.bend K e) :=
  ⟨congrArg K.addCut h.lower_eq, h.left.bend K e, h.right.bend K e, h.isSurgery.addDual e⟩

/-- Surgeries of the second handlebody with one more handle, over which a dual circle is exchanged
for the circle of the cut. -/
theorem IsUpperSurgery.bend_sum (h : P.IsUpperSurgery Q) : (P.bend K e).IsUpperSurgery (Q.sum K) :=
  ⟨congrArg K.addCut h.lower_eq, h.left.bend K e, h.right.sum K, h.isSurgery.addDual_addCut e⟩

/-- Surgeries of the first handlebody after a bend. -/
theorem IsLowerSurgery.bend (h : P.IsLowerSurgery Q) : (P.bend K e).IsLowerSurgery (Q.bend K e) :=
  ⟨congrArg (K.addDual e) h.upper_eq, h.left.bend K e, h.right.bend K e, h.isSurgery.addDual_left e⟩

variable {K} {L : Cut F} {θ : Diffeo K.base L.base}

/-- **The exchange of two dual circles** in the first handlebody, when one of them bounds in the
second. -/
theorem isLowerSurgery_crossed (hθ : K.IsCrossed L θ) (hQ : Q.IsTorsion) :
    (Q.bend K hθ.dual).IsLowerSurgery ((Q.move θ).sum L) where
  upper_eq := hθ.addCut_map Q.upper
  left := hQ.bend K hθ.dual
  right := (hQ.move θ).sum L
  isSurgery := by
    have h := isSurgery_dual hθ.dual (X := Q.upper) Q.exists_lower
    rwa [← hθ.addCut_map Q.lower] at h

end BodyPair

end FurtherProofs.FloerNaturality

end
