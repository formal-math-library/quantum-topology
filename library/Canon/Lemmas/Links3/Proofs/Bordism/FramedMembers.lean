/-
Framed members of the proofs as families of framed submanifolds.
-/
import Canon.Lemmas.Links3.Proofs.Bordism.FamilyFramings
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FramedMember

/-!
# Framed families of manifolds

The framed members of the proofs over a simplex are the framed families of submanifolds of
`ℝ^r × ℝ^n` over it, for all `r`.  Officially they are, near each of their points, the continuous
families of submanifolds with the tangential structure that is given by frames.

## Main definitions

* `Published3.Links.FramedMembers.IsIn r T`: the framed member `T` lies in `ℝ^r × ℝ^n`.

## Main results

* `Published3.Links.FramedMembers.exists_isIn`: every framed member lies in some `ℝ^r × ℝ^n`.
* `Published3.Links.FramedMembers.existsUnique_graph_eq_iff`: those that do are the official
  families.
* `Published3.Links.FramedMembers.isOpenPart_iff`: open parts of pullbacks.
-/

open Canon.Bordism CategoryTheory Filter Set
open Published3.Links.FamilyFramings Published3.Links.LocalFamilies
open scoped Topology

namespace Published3.Links.FramedMembers

variable {r n : ℕ} {a b : SimplexCategory}

/-- The framed member lies in `ℝ^r × ℝ^n`, as a family of submanifolds. -/
def IsIn (r : ℕ) (T : Canon.FramedMember n a) : Prop :=
  (∀ p ∈ T.carrier, ∀ j, r ≤ j → p.1.1 j = 0) ∧
    IsFibrewiseSubmanifold n (inclPoint r ⁻¹' T.carrier)

theorem exists_isIn (T : Canon.FramedMember n a) : ∃ r, IsIn r T :=
  T.exists_chart

/-- **Framed members.**  A set over the simplex is the graph of exactly one framed member in
`ℝ^r × ℝ^n` if and only if it is officially, near each of its points, a continuous family of
submanifolds with the tangential structure of frames. -/
theorem existsUnique_graph_eq_iff
    {W : Canon.TopologicalSimplex a.len → Set (((Fin r → ℝ) × (Fin n → ℝ)) × Frame r n)} :
    (∃! T : Canon.FramedMember n a, IsIn r T ∧ graph r T.framing = W) ↔
      IsLocalFamily n Frame.plane W := by
  refine ⟨fun ⟨T, ⟨hT, h⟩, _⟩ => h ▸ isLocalFamily_graph hT.1 hT.2 T.framing, fun hW => ?_⟩
  let C : Set (Point n a.len) := inclPoint r '' {q | q.1 ∈ Prod.fst '' W q.2}
  have hC (q : ((Fin r → ℝ) × (Fin n → ℝ)) × Canon.TopologicalSimplex a.len) :
      inclPoint r q ∈ C ↔ q.1 ∈ Prod.fst '' W q.2 := inclPoint_injective.mem_set_image
  have hr : ∀ p ∈ C, ∀ j, r ≤ j → p.1.1 j = 0 := by
    rintro _ ⟨q, -, rfl⟩ j hj
    exact dif_neg hj.not_gt
  have hC' : IsFibrewiseSubmanifold n (inclPoint r ⁻¹' C) := by
    convert hW.isFibrewiseSubmanifold using 1
    exact Set.ext hC
  obtain ⟨φ, hφ⟩ := exists_graph_eq hr hC' hW fun s => Set.ext fun x => (hC (x, s)).symm
  refine ⟨⟨C, ⟨r, hr, hC'⟩, φ⟩, ⟨⟨hr, hC'⟩, hφ⟩, ?_⟩
  rintro ⟨D, hD, ψ⟩ ⟨hDr, hψ⟩
  have hD' (q : ((Fin r → ℝ) × (Fin n → ℝ)) × Canon.TopologicalSimplex a.len) :
      inclPoint r q ∈ D ↔ inclPoint r q ∈ C := by
    rw [hC, ← hψ, fst_image_graph hDr.1]
    rfl
  obtain rfl : D = C := Set.ext fun p =>
    ⟨fun hp => have ⟨q, hq⟩ := exists_inclPoint (hDr.1 p hp); hq ▸ (hD' q).1 (hq.symm ▸ hp),
      fun hp => have ⟨q, hq⟩ := exists_inclPoint (hr p hp); hq ▸ (hD' q).2 (hq.symm ▸ hp)⟩
  obtain rfl : ψ = φ := graph_injective hr (hψ.trans hφ.symm)
  rfl

/-- The points of a framed member are those under its graph. -/
theorem mem_carrier_iff {T : Canon.FramedMember n a} (hT : IsIn r T) (p : Point n a.len) :
    p ∈ T.carrier ↔
      (∀ j, r ≤ j → p.1.1 j = 0) ∧ ∃ v, (projLinear n r p.1, v) ∈ graph r T.framing p.2 := by
  have h (hp : ∀ j, r ≤ j → p.1.1 j = 0) :
      p ∈ T.carrier ↔ ∃ v, (projLinear n r p.1, v) ∈ graph r T.framing p.2 := by
    have h1 := Set.ext_iff.1 (fst_image_graph hT.1 T.framing p.2) (projLinear n r p.1)
    rw [mem_ofPred_eq, inclPoint_projLinear hp] at h1
    exact h1.symm.trans ⟨fun ⟨⟨x, v⟩, hv, hx⟩ => ⟨v, hx ▸ hv⟩, fun ⟨v, hv⟩ => ⟨_, hv, rfl⟩⟩
  exact ⟨fun hp => ⟨hT.1 p hp, (h (hT.1 p hp)).1 hp⟩, fun ⟨hp, hv⟩ => (h hp).2 hv⟩

/-- **Open parts.**  A framed member is an open part of the pullback of another one, in the sense of
the proofs, if and only if near each point of its graph this graph is the pullback of the other. -/
theorem isOpenPart_iff {f : a ⟶ b} {T : Canon.FramedMember n a} {T' : Canon.FramedMember n b}
    (hT : IsIn r T) (hT' : IsIn r T') : T.IsOpenPart f T' ↔
      ∀ s, ∀ z ∈ graph r T.framing s, ∀ᶠ q : ((Fin r → ℝ) × (Fin n → ℝ)) ×
        Canon.TopologicalSimplex a.len in 𝓝 (z.1, s), ∀ v, (q.1, v) ∈ graph r T.framing q.2 ↔
          (q.1, v) ∈ graph r T'.framing (Canon.TopologicalSimplex.map f q.2) := by
  constructor
  · rintro ⟨h, hφ⟩ s ⟨x, v⟩ ⟨hx, -⟩
    filter_upwards [(continuous_inclPoint r).continuousAt.eventually (h _ hx).2] with q hq w
    rw [hφ, graph_pull]
    exact and_iff_left_of_imp fun ⟨hw, _⟩ => hq.2 hw
  · intro h
    have key (p : Point n a.len) (hp : p ∈ T.carrier) : ∀ᶠ q in 𝓝 p, ∀ v,
        (projLinear n r q.1, v) ∈ graph r T.framing q.2 ↔ (projLinear n r q.1, v) ∈
          graph r T'.framing (Canon.TopologicalSimplex.map f q.2) := by
      obtain ⟨-, v, hv⟩ := (mem_carrier_iff hT p).1 hp
      have hc : Continuous fun p : Point n a.len => (projLinear n r p.1, p.2) := by fun_prop
      exact (hc.tendsto p).eventually (h p.2 _ hv)
    have hf : IsOpenPullback f T.carrier T'.carrier := fun p hp => by
      have h1 : ∀ᶠ q in 𝓝 p,
          q ∈ T.carrier ↔ (q.1, Canon.TopologicalSimplex.map f q.2) ∈ T'.carrier := by
        filter_upwards [key p hp] with q hq
        rw [mem_carrier_iff hT, mem_carrier_iff hT']
        exact and_congr_right fun _ => exists_congr hq
      exact ⟨h1.self_of_nhds.1 hp, h1⟩
    refine ⟨hf, graph_injective hT.1 (funext fun s => Set.ext fun ⟨x, v⟩ => ?_)⟩
    rw [graph_pull]
    refine ⟨fun hv => ⟨((h s _ hv).self_of_nhds v).1 hv, hv.1⟩, fun ⟨hv, hx⟩ => ?_⟩
    obtain ⟨-, w, hw⟩ := (mem_carrier_iff hT _).1 hx
    rw [inclPoint_eq, projLinear_inclLinear] at hw
    exact ((h s _ hw).self_of_nhds v).2 hv

end Published3.Links.FramedMembers
