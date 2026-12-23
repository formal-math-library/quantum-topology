/-
Auxiliary surfaces with arcs in two closures of one genus correspond.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.AuxiliarySurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.OneGenus.Proofs.BoundaryArcs

/-!
# Auxiliary surfaces with arcs

In closures of knot exteriors an arc of the auxiliary surface, from one boundary circle to the
other, completes the Seifert surface.  The auxiliary surfaces of two closures of one genus are
homeomorphic, circle to circle and point by point, and arc to arc.

## Main results

* `InstantonKnot.HasRims.reindex`: rims with the circles turned and numbered anew.
* `InstantonKnot.exists_homeomorph_auxiliary_arc`: the homeomorphism.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Sutured

/-- The circles of a surface with rims may be numbered anew and turned. -/
theorem HasRims.reindex {n n' : ℕ} {S T : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] [TopologicalSpace T]
    {o : Manifold.Orientation (𝓡 2) S} {j : T → S} {edge : Fin n' → C(Circle, T)}
    {κ : Fin n' → Circle × ℝ → S} (h : HasRims o j edge κ) (e : Fin n → Fin n')
    (c : Fin n → Circle) :
    HasRims o j (fun i => (edge (e i)).comp ⟨fun z => c i * z, by fun_prop⟩)
      fun i p => κ (e i) (c i * p.1, p.2) where
  continuous := h.continuous
  exists_injOn := h.exists_injOn
  continuousOn i := (h.continuousOn (e i)).comp (by fun_prop) fun p hp => hp
  injOn i p hp q hq hpq := by
    have h1 := h.injOn (e i) (show (c i * p.1, p.2) ∈ {p : Circle × ℝ | 0 ≤ p.2} from hp)
      (show (c i * q.1, q.2) ∈ {p : Circle × ℝ | 0 ≤ p.2} from hq) hpq
    rw [Prod.mk.injEq, mul_right_inj] at h1
    exact Prod.ext h1.1 h1.2
  apply_zero i z := h.apply_zero (e i) _
  eventually_ne i z := (h.eventually_ne (e i) (c i * z)).mono fun y hy p hp =>
    hy (c i * p.1, p.2) hp
  hasLocalSign i x hx := by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective (c i)
    have h1 := Manifold.Orientation.HasLocalSign.comp_linear_add (.refl ℝ _)
      (EuclideanSpace.single 0 θ) (y := x) (d := 1)
      (.inl ⟨rfl, LinearMap.det_id (M := EuclideanSpace ℝ (Fin 2)) (A := ℝ) ▸ one_pos⟩)
      (h.hasLocalSign (e i) (x + EuclideanSpace.single 0 θ) (by simpa using hx))
    simpa [Circle.exp_add, hθ, mul_comm] using h1

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M']
  [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'} {Y Z : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {oY : Manifold.Orientation (𝓡 3) Y} [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z]
  {oZ : Manifold.Orientation (𝓡 3) Z}

/-- **The auxiliary surfaces of two closures correspond**, suture by suture and point by point, if
they have one genus. -/
theorem exists_homeomorph_auxiliary_turned (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    (hb' : ∀ x ∈ (𝓡∂ 3).boundary M',
      (connectedComponentIn ((𝓡∂ 3).boundary M') x ∩ γ'.annuli).Nonempty)
    (C : γ.Closure oY) (D : γ'.Closure oZ) (h : C.genusT = D.genusT)
    (e : Fin γ.numAnnuli ≃ Fin γ'.numAnnuli) (c : Fin γ.numAnnuli → Circle) :
    ∃ τ : C.T ≃ₜ D.T, ∀ i z, τ (C.edge i z) = D.edge (e i) (c i * z) := by
  obtain ⟨S, _, _, _, _, _, _, g, s, u, -, hs, hu, hd, ho⟩ := exists_closureCollar hb C
  obtain ⟨S', _, _, _, _, _, _, g', s', u', -, hs', hu', hd', ho'⟩ := exists_closureCollar hb' D
  obtain ⟨j, κ, hj⟩ := exists_hasRims C hu hs ho hd
  obtain ⟨j', κ', hj'⟩ := exists_hasRims D hu' hs' ho' hd'
  have hn : γ'.numAnnuli = γ.numAnnuli := (Fin.equiv_iff_eq.1 ⟨e⟩).symm
  let edge : Fin γ.numAnnuli → C(Circle, D.T) := fun i =>
    (D.edge (e i)).comp ⟨fun z => c i * z, by fun_prop⟩
  have hc : ∀ i, range (edge i) = range (D.edge (e i)) := fun i =>
    (Homeomorph.mulLeft (c i)).surjective.range_comp _
  exact HasRims.exists_homeomorph (e' := edge) C.isOfType (hn ▸ h ▸ D.isOfType) C.edge_isEmbedding
    C.edge_disjoint C.boundary_eq
    (fun i => (D.edge_isEmbedding (e i)).comp (Homeomorph.mulLeft (c i)).isEmbedding)
    (fun i k hik => by
      show Disjoint (range (edge i)) (range (edge k))
      rw [hc, hc]
      exact D.edge_disjoint (e.injective.ne hik))
    (by rw [D.boundary_eq, ← e.surjective.iUnion_comp]; exact iUnion_congr fun i => (hc i).symm)
    hj (hj'.reindex e c)

/-- **The auxiliary surfaces of two closures of one genus correspond, with arcs.**  There are two
sutures, and in each closure an arc joins the two boundary circles of the auxiliary surface. -/
theorem exists_homeomorph_auxiliary_arc (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    (hb' : ∀ x ∈ (𝓡∂ 3).boundary M',
      (connectedComponentIn ((𝓡∂ 3).boundary M') x ∩ γ'.annuli).Nonempty)
    (C : γ.Closure oY) (D : γ'.Closure oZ) (h : C.genusT = D.genusT) (hγ : γ.numAnnuli = 2)
    (e : Fin γ.numAnnuli ≃ Fin γ'.numAnnuli) (c : Fin γ.numAnnuli → Circle)
    {a : C(unitInterval, C.T)} {a' : C(unitInterval, D.T)} (ha : IsEmbedding a)
    (ha' : IsEmbedding a') (hab : ∀ s, a s ∈ TopManifold.boundary 2 C.T → s = 0 ∨ s = 1)
    (hab' : ∀ s, a' s ∈ TopManifold.boundary 2 D.T → s = 0 ∨ s = 1) {i k : Fin γ.numAnnuli}
    (hik : i ≠ k) {z w : Circle} (h0 : a 0 = C.edge i z) (h1 : a 1 = C.edge k w)
    (hz : D.edge (e i) (c i * z) ∈ range a') (hw : D.edge (e k) (c k * w) ∈ range a') :
    ∃ τ : C.T ≃ₜ D.T, (∀ i z, τ (C.edge i z) = D.edge (e i) (c i * z)) ∧
      τ '' range a = range a' := by
  obtain ⟨τ, hτ⟩ := exists_homeomorph_auxiliary_turned hb hb' C D h e c
  have hall : ∀ l, l = e i ∨ l = e k := by
    have h2 : ∀ l, l = i ∨ l = k := by
      intro l
      have := l.2
      have := i.2
      have := k.2
      simp only [Fin.ext_iff, ne_eq] at hik ⊢
      omega
    intro l
    obtain ⟨m, rfl⟩ := e.surjective l
    exact (h2 m).imp (congrArg e) (congrArg e)
  -- the second arc starts where the first one does, or is reversed
  obtain ⟨b, hb1, hb2, hb3, hb4, hb5⟩ : ∃ b : C(unitInterval, D.T), IsEmbedding b ∧
      (∀ s, b s ∈ TopManifold.boundary 2 D.T → s = 0 ∨ s = 1) ∧ range b = range a' ∧
        b 0 = D.edge (e i) (c i * z) ∧ b 1 = D.edge (e k) (c k * w) := by
    obtain ⟨s, hs⟩ := hz
    obtain ⟨t, ht⟩ := hw
    have hmem : ∀ l u, D.edge l u ∈ TopManifold.boundary 2 D.T := fun l u =>
      D.boundary_eq ▸ mem_iUnion.2 ⟨l, u, rfl⟩
    have hst : s ≠ t := by
      rintro rfl
      exact disjoint_left.1 (D.edge_disjoint (e.injective.ne hik)) ⟨_, hs.symm⟩ ⟨_, ht.symm⟩
    rcases hab' s (hs ▸ hmem _ _) with rfl | rfl <;> rcases hab' t (ht ▸ hmem _ _) with rfl | rfl
    · exact absurd rfl hst
    · exact ⟨a', ha', hab', rfl, hs, ht⟩
    · refine ⟨a'.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
        ha'.comp unitInterval.symmHomeomorph.isEmbedding, fun s hs => ?_,
        unitInterval.symmHomeomorph.surjective.range_comp _, ?_, ?_⟩
      · have : unitInterval.symm s = 0 ∨ unitInterval.symm s = 1 := hab' _ hs
        rwa [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm] at this
      · simpa using hs
      · simpa using ht
    · exact absurd rfl hst
  have hτb : ∀ x, τ x ∈ TopManifold.boundary 2 D.T → x ∈ TopManifold.boundary 2 C.T := by
    intro x hx
    rw [D.boundary_eq, ← e.surjective.iUnion_comp] at hx
    obtain ⟨l, u, hu⟩ := mem_iUnion.1 hx
    rw [← mul_inv_cancel_left (c l) u, ← hτ] at hu
    exact C.boundary_eq ▸ mem_iUnion.2 ⟨l, _, τ.injective hu⟩
  obtain ⟨h, hh, hha⟩ := exists_homeomorph_image_arc D.isOfType D.edge_isEmbedding D.edge_disjoint
    D.boundary_eq (e.injective.ne hik) hall (a := (τ : C(C.T, D.T)).comp a) (a' := b)
    (τ.isEmbedding.comp ha) (fun s hs => hab s (hτb _ hs)) hb1 hb2 ((congrArg τ h0).trans (hτ i z))
    ((congrArg τ h1).trans (hτ k w)) hb4 hb5
  refine ⟨τ.trans h, fun l u => by rw [Homeomorph.trans_apply, hτ, hh], ?_⟩
  rw [← hb3, ← hha, ← range_comp, ← range_comp]
  rfl

end FurtherProofs.InstantonKnot
