import Canon.Lemmas.Surface.ClosedTypes.Boundary
import Canon.Lemmas.Surface.ClosedTypes.Gluing
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact
import Canon.Published2.ClosedGluing

/-!
# Closed surfaces made by crosscaps and tubes

In the proofs the boundary circles of a compact surface are glued by a map which identifies the
antipodal points of some circles and joins the others in pairs.  The circles are disjoint and as
many as the boundary circles, so they fill the boundary.  The images of these maps which are
Hausdorff are officially the surfaces made by crosscaps and tubes.

## Main results

* `Published2.Links.ClosedGluing.isCircleGluing_iff`: the maps.
* `Published2.Links.ClosedGluing.isGluing_iff`: the surfaces.
-/

open Function Set Surface Topology

namespace Published2.Links.ClosedGluing

variable {F X : Type*} [TopologicalSpace F] [TopologicalSpace X] {g a b : ℕ}

/-- The circles of the crosscaps and the two ends of the tubes, as one map. -/
def circles (γfold : Fin a → Circle → F) (γtube : Fin b → Bool → Circle → F)
    (p : (Fin a ⊕ Fin b ⊕ Fin b) × Circle) : F :=
  Sum.elim γfold (Sum.elim (γtube · false) (γtube · true)) p.1 p.2

/-- The circles of crosscaps and tubes are indexed in two ways. -/
def indexEquiv (a b : ℕ) : Fin a ⊕ Fin b ⊕ Fin b ≃ Fin a ⊕ (Fin b × Bool) ⊕ Fin 0 where
  toFun := Sum.elim .inl (Sum.elim (fun j => .inr (.inl (j, false))) fun j => .inr (.inl (j, true)))
  invFun := Sum.elim .inl (Sum.elim (fun p => .inr (bif p.2 then .inr p.1 else .inl p.1)) Fin.elim0)
  left_inv := by rintro (i | j | j) <;> rfl
  right_inv := by rintro (i | ⟨j, _ | _⟩ | i) <;> first | rfl | exact i.elim0

variable {γfold : Fin a → Circle → F} {γtube : Fin b → Bool → Circle → F}

omit [TopologicalSpace F] in
/-- The two ways to index the circles agree. -/
theorem gluingCircles_indexEquiv (k : Fin a ⊕ Fin b ⊕ Fin b) (z : Circle) :
    gluingCircles γfold γtube (fun i : Fin 0 => i.elim0) (indexEquiv a b k) z =
      circles γfold γtube (k, z) := by
  rcases k with i | j | j <;> rfl

/-- **The gluing maps.**  Let `F` be a compact surface of genus `g` with `a + 2 b` boundary circles.
The maps which in the proofs glue `a` circles of `F` antipodally and the others in pairs are the
continuous maps with the official identifications, and the circles are a parametrisation of the
boundary. -/
theorem isCircleGluing_iff (hF : IsOfType F g (a + 2 * b) 0) {q : F → X} :
    IsCircleGluing γfold γtube (fun i : Fin 0 => i.elim0) q ↔
      IsEmbedding (circles γfold γtube) ∧
      range (circles γfold γtube) = TopManifold.boundary 2 F ∧ Continuous q ∧
      ∀ x y, q x = q y ↔ x = y ∨ (∃ i z, x = γfold i z ∧ y = γfold i (-z)) ∨
        ∃ j z, s(x, y) = s(γtube j false z, γtube j true z) := by
  have := hF.compactSpace
  have := hF.t2Space
  have htube (x y : F) : (∃ i s z, x = γtube i s z ∧ y = γtube i (!s) z) ↔
      ∃ j z, s(x, y) = s(γtube j false z, γtube j true z) := by
    constructor
    · rintro ⟨i, _ | _, z, rfl, rfl⟩
      exacts [⟨i, z, rfl⟩, ⟨i, z, Sym2.eq_swap⟩]
    · rintro ⟨j, z, h⟩
      rcases Sym2.eq_iff.1 h with h | h
      exacts [⟨j, false, z, h⟩, ⟨j, true, z, h⟩]
  constructor
  · intro h
    have hc : Continuous (circles γfold γtube) := continuous_prod_of_discrete_left.2 fun k =>
      (h.continuous_circle (indexEquiv a b k)).congr (gluingCircles_indexEquiv k)
    have hi : Injective (circles γfold γtube) := by
      rintro ⟨k, z⟩ ⟨l, w⟩ hkl
      rw [← gluingCircles_indexEquiv, ← gluingCircles_indexEquiv] at hkl
      obtain rfl : k = l := by
        by_contra hne
        exact disjoint_left.1 (h.pairwise_disjoint ((indexEquiv a b).injective.ne hne)) ⟨z, rfl⟩
          ⟨w, hkl.symm⟩
      exact Prod.ext rfl (h.injective_circle _ hkl)
    refine ⟨(hc.isClosedEmbedding hi).isEmbedding, ?_, h.continuous, fun x y =>
      (h.eq_iff x y).trans (or_congr_right (or_congr_right (htube x y)))⟩
    rw [hF.topManifold_boundary_eq_setOf_not_isPlanarAt]
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨⟨k, z⟩, rfl⟩
      rw [← gluingCircles_indexEquiv]
      exact h.not_isPlanarAt _ z
    · let e : Fin (a + 2 * b) ≃ Fin a ⊕ (Fin b × Bool) ⊕ Fin 0 :=
        (Fintype.equivFinOfCardEq (by simp [mul_comm])).symm
      obtain ⟨i, z, rfl⟩ := hF.exists_eq_of_not_isPlanarAt
        (γ := fun i => gluingCircles γfold γtube (fun i : Fin 0 => i.elim0) (e i))
        (fun i => h.continuous_circle _) (fun i => h.injective_circle _)
        (fun i => h.not_isPlanarAt _)
        (fun i j hij => h.pairwise_disjoint (e.injective.ne hij)) hx
      exact ⟨((indexEquiv a b).symm (e i), z), by
        rw [← gluingCircles_indexEquiv, Equiv.apply_symm_apply]⟩
  · rintro ⟨hψ, hb, hq, hqe⟩
    have hk : ∀ k, gluingCircles γfold γtube (fun i : Fin 0 => i.elim0) k =
        fun z => circles γfold γtube ((indexEquiv a b).symm k, z) := fun k => funext fun z => by
      rw [← gluingCircles_indexEquiv, Equiv.apply_symm_apply]
    refine ⟨fun k => ?_, fun k => ?_, fun k z => ?_, fun k l hkl => ?_, hq, fun x y =>
      (hqe x y).trans (or_congr_right (or_congr_right (htube x y).symm))⟩
    · rw [hk]
      exact hψ.continuous.comp (Continuous.prodMk_right _)
    · rw [hk]
      exact fun z w h => (Prod.mk.inj (hψ.injective h)).2
    · have : circles γfold γtube ((indexEquiv a b).symm k, z) ∈ TopManifold.boundary 2 F :=
        hb ▸ mem_range_self _
      rw [hF.topManifold_boundary_eq_setOf_not_isPlanarAt] at this
      rwa [hk]
    · show Disjoint (range _) (range _)
      rw [hk, hk, disjoint_left]
      rintro _ ⟨z, rfl⟩ ⟨w, h⟩
      exact hkl ((indexEquiv a b).symm.injective (Prod.mk.inj (hψ.injective h)).1).symm

/-- **Crosscaps and tubes.**  A space is officially made from a compact surface of genus `g` by `a`
crosscaps and `b` tubes exactly when it is Hausdorff and glued in this way in the proofs. -/
theorem isGluing_iff :
    ClosedGluing.IsGluing X g a b ↔ T2Space X ∧ IsClosedGluing X g a b := by
  constructor
  · rintro ⟨F, _, ψ, q, hF, hψ, hψb, hq, hqe⟩
    have := hF.compactSpace
    have := hF.t2Space
    let γfold : Fin a → Circle → F := fun i z => ψ (.inl i, z)
    let γtube : Fin b → Bool → Circle → F := fun j s z =>
      ψ (.inr (bif s then .inr j else .inl j), z)
    have heq : circles γfold γtube = ψ := funext (by rintro ⟨i | j | j, z⟩ <;> rfl)
    have h : IsCircleGluing γfold γtube (fun i : Fin 0 => i.elim0) q :=
      (isCircleGluing_iff hF).2 ⟨heq ▸ hψ, heq ▸ hψb, hq.continuous, hqe⟩
    refine ⟨?_, F, inferInstance, hF.compactSpace, hF.t2Space, γfold, γtube, q, hF, h,
      hq.surjective⟩
    -- the space maps bijectively to a Hausdorff space with the same identifications
    obtain ⟨Y, _, _, _, r, hr, -, hre⟩ :=
      exists_circle_gluing γfold γtube h.continuous_circle h.injective_circle h.pairwise_disjoint
    have hqr (x y : F) : q x = q y ↔ r x = r y := (h.eq_iff x y).trans (hre x y).symm
    have hs := surjInv_eq hq.surjective
    refine T2Space.of_injective_continuous (f := fun x => r (surjInv hq.surjective x))
      (fun x y hxy => by rw [← hs x, ← hs y, hqr]; exact hxy) (hq.continuous_iff.2 ?_)
    exact hr.congr fun x => (hqr _ _).1 (hs (q x)).symm
  · rintro ⟨_, F, _, _, _, γfold, γtube, q, hF, hq, hqs⟩
    obtain ⟨hψ, hψb, hqc, hqe⟩ := (isCircleGluing_iff hF).1 hq
    exact ⟨F, inferInstance, circles γfold γtube, q, hF, hψ, hψb,
      hqc.isClosedMap.isQuotientMap hqc hqs, hqe⟩

end Published2.Links.ClosedGluing
